//! \[VER-026\] AC3: the premise of rest transitions, on both executors. `next` models the step
//! of a host that puts a token into `s`; here the host takes that step itself, on the net
//! without `next`. Taken at rest, every marking is one the verified net reaches. Taken while
//! the action of `u` runs, the net reaches `bad`, which the verifier proves unreachable: the
//! verdict speaks only for a host that waits.
//!
//! Lives in the umbrella crate so it can run the executors and the verifier together. The
//! same runs as TypeScript's `tests/verification/rest-transitions.test.ts`.

#![cfg(all(feature = "tokio", feature = "z3"))]

use std::collections::BTreeMap;
use std::sync::Arc;

use libpetri::core::action::{BoxedAction, async_action, fork, sync_action};
use libpetri::core::input::one;
use libpetri::core::output::out_place;
use libpetri::core::petri_net::PetriNet;
use libpetri::core::place::Place;
use libpetri::core::token::{ErasedToken, Token};
use libpetri::core::transition::Transition;
use libpetri::event::event_store::{EventStore, InMemoryEventStore};
use libpetri::event::net_event::NetEvent;
use libpetri::runtime::compiled_net::CompiledNet;
use libpetri::runtime::environment::ExecutorSignal;
use libpetri::runtime::executor::{BitmapNetExecutor, ExecutorOptions};
use libpetri::runtime::executor_handle::ExecutorHandle;
use libpetri::runtime::marking::{Marking, SnapshotResult};
use libpetri::runtime::precompiled_executor::PrecompiledNetExecutor;
use libpetri::runtime::precompiled_net::PrecompiledNet;
use libpetri::verification::marking_state::MarkingStateBuilder;
use libpetri::verification::property::SmtProperty;
use libpetri::verification::result::VerificationResult;
use libpetri::verification::smt_verifier::SmtVerifier;
use tokio::sync::Notify;
use tokio::sync::mpsc::unbounded_channel;

#[derive(Debug, Clone, Copy)]
enum Backend {
    Bitmap,
    Precompiled,
}

const BACKENDS: [Backend; 2] = [Backend::Bitmap, Backend::Precompiled];

/// When the host takes its step.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Host {
    AtRest,
    WhileTheActionRuns,
}

fn step(name: &str, ins: &[&str], to: &'static str, action: BoxedAction) -> Transition {
    let b = ins.iter().fold(Transition::builder(name), |b, i| b.input(one(&Place::<()>::new(*i))));
    b.output(out_place(&Place::<()>::new(to))).action(action).build()
}

fn into(to: &'static str) -> BoxedAction {
    sync_action(move |ctx| {
        ctx.output(to, ())?;
        Ok(())
    })
}

/// `u: p → q`, then `w: q + s → bad` or `v: q → t`.
fn own(u: BoxedAction) -> [Transition; 3] {
    [step("u", &["p"], "q", u), step("w", &["q", "s"], "bad", into("bad")), step("v", &["q"], "t", into("t"))]
}

/// Whether the marked places of `marking` are ever marked together, with `next: r → s` a rest
/// transition.
fn never_together(marking: &BTreeMap<String, usize>) -> VerificationResult {
    let net = PetriNet::builder("premise")
        .transitions(own(fork()))
        .transition(step("next", &["r"], "s", fork()))
        .build();
    let marked = marking.iter().filter(|(_, n)| **n > 0).map(|(p, _)| p.clone()).collect();
    SmtVerifier::for_net(&net)
        .initial_marking(MarkingStateBuilder::new().tokens("p", 1).tokens("r", 1).build())
        .property(SmtProperty::unreachable(marked))
        .rest_transition("next")
        .verify()
}

/// Waits for a marking the host looks for; each reply comes from a cycle of the executor.
async fn until(handle: &ExecutorHandle, seen: impl Fn(&SnapshotResult) -> bool) {
    loop {
        let reply = handle.snapshot().expect("the executor runs").await.expect("a snapshot");
        if seen(&reply) {
            return;
        }
        tokio::task::yield_now().await;
    }
}

fn marked(s: &SnapshotResult, place: &str) -> bool {
    s.marking.get(place).is_some_and(|tokens| !tokens.is_empty())
}

/// The host of one run: it opens the gate `u` waits at and puts its token into `s`.
async fn drive(mut handle: ExecutorHandle, gate: Arc<Notify>, host: Host) {
    let token = || ErasedToken::from_typed(&Token::at((), 0));
    match host {
        Host::AtRest => {
            gate.notify_one();
            until(&handle, |s| !s.action_in_flight && marked(s, "t")).await;
            assert!(handle.inject("s".into(), token()));
        }
        Host::WhileTheActionRuns => {
            until(&handle, |s| s.action_in_flight).await;
            assert!(handle.inject("s".into(), token()));
            until(&handle, |s| marked(s, "s")).await;
            gate.notify_one();
        }
    }
    handle.drain();
}

/// The markings of a run: after every firing and after the host's step. `r` holds the step the
/// host has not taken yet.
fn markings(events: &[NetEvent]) -> Vec<BTreeMap<String, usize>> {
    let mut now = BTreeMap::from([("p".to_string(), 1usize), ("r".to_string(), 1)]);
    let mut seen = Vec::new();
    for event in events {
        match event {
            NetEvent::TokenAdded { place_name, .. } if &**place_name == "s" => {
                now.insert("r".into(), 0);
                now.insert("s".into(), 1);
                seen.push(now.clone());
            }
            NetEvent::TokenAdded { place_name, .. } => *now.entry(place_name.to_string()).or_default() += 1,
            NetEvent::TokenRemoved { place_name, .. } => {
                *now.get_mut(&**place_name).expect("a token removed was there") -= 1;
            }
            NetEvent::TransitionCompleted { .. } => seen.push(now.clone()),
            _ => {}
        }
    }
    seen
}

async fn run(backend: Backend, host: Host) -> Vec<BTreeMap<String, usize>> {
    let gate = Arc::new(Notify::new());
    let opened = Arc::clone(&gate);
    let net = PetriNet::builder("premise")
        .transitions(own(async_action(move |mut ctx| {
            let opened = Arc::clone(&opened);
            async move {
                opened.notified().await;
                ctx.output("q", ())?;
                Ok(ctx)
            }
        })))
        .build();
    let mut initial = Marking::new();
    initial.add(&Place::<()>::new("p"), Token::at((), 0));
    let (tx, rx) = unbounded_channel::<ExecutorSignal>();
    let driver = drive(ExecutorHandle::new(tx), gate, host);
    match backend {
        Backend::Bitmap => {
            let options = ExecutorOptions::default().environment_places(["s"]);
            let mut ex = BitmapNetExecutor::<InMemoryEventStore>::new(&net, initial, options);
            tokio::join!(async { ex.run_async(rx).await.into_owned() }, driver);
            markings(ex.event_store().events())
        }
        Backend::Precompiled => {
            let program = PrecompiledNet::from_compiled(CompiledNet::compile(&net));
            let mut ex = PrecompiledNetExecutor::<InMemoryEventStore>::builder(&program, initial)
                .environment_places(["s".into()].into())
                .build();
            tokio::join!(async { ex.run_async(rx).await.into_owned() }, driver);
            markings(ex.event_store().events())
        }
    }
}

#[tokio::test]
async fn a_host_that_injects_at_rest_stays_within_the_verified_markings() {
    for backend in BACKENDS {
        let seen = run(backend, Host::AtRest).await;
        assert_eq!(seen.len(), 3, "{backend:?}: {seen:?}");
        for marking in &seen {
            let r = never_together(marking);
            assert!(r.is_violated(), "{backend:?}: {marking:?} is not a verified marking\n{}", r.report);
        }
    }
}

#[tokio::test]
async fn a_host_that_injects_while_an_action_runs_leaves_the_verified_markings() {
    for backend in BACKENDS {
        let seen = run(backend, Host::WhileTheActionRuns).await;
        let last = seen.last().expect("the run fires");
        assert_eq!(last["bad"], 1, "{backend:?}: {seen:?}");
        let r = never_together(last);
        assert!(r.is_proven(), "{backend:?}: {}", r.report);
        assert!(r.report.contains("The verifier cannot check the host."), "{}", r.report);
    }
}
