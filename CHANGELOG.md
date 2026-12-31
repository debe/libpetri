# Changelog

## Java 12.1.0 / TypeScript 10.4.0 / Rust 12.4.0 / Python 8.4.0 — 2026-12-31

### Added

- **Rest transitions: verify a session that never ends ([VER-026]; Java, TypeScript, Rust, Python).** Name the transitions that model a step of the host, such as the next turn. They fire only where the arcs enable no unlisted transition, on every route, so work that outlives an answer finishes before the next turn and the state space can close. The verdict speaks for a host that waits for rest; the report says so and names a listed transition a closed graph never fires. List every step the host can take at rest: an unlisted one that competes with a listed one keeps it from ever firing. A net the option cannot answer for ends `Unknown` and names the transition.
  - Java and TypeScript: `restTransitions(...)`. Rust: `rest_transitions(...)`. Python: `rest_transitions=[...]` on `verify`, `encode_smt_scripts` and `SubnetDef.verify`.
- **Python: `split_in_flight(net, coloured_places=None, environment_transitions=None)`** returns the net the verifier checks once actions in flight are split ([VER-004]), and the names of the split transitions.

### Fixed

- **No wrong verdict on a net in which two transitions share a name ([VER-001], [CORE-021]; Java, TypeScript, Rust, Python).** The verifier takes and reports transitions by name and could read one transition as the other, on several routes and in both directions, a wrong `Proven` included. It now answers `Unknown` on every route and names the transition; rename one of them. Such a net can lose a verdict that was correct. Executors still accept it.
  - `encodeScripts()` / `encode_scripts()` / `encode_smt_scripts()` reject the net, `TimePetriNetAnalyzer` reports neither liveness property, and a graph route called on its own (`verifyViaStateClassGraph` and its siblings) answers `Unknown`.
  - TypeScript, Rust: the XOR branch analysis no longer counts the branches of one transition for another of the same name ([VER-021]).
  - Java: `NameStateClassGraph.build` throws when its net is not the one the fragment was classified on. Classify and build the same `PetriNet`.
  - Java, TypeScript: `StateClassGraph` no longer merges or splits the timed state classes of transitions that share a name ([VER-010]).
  - `splitInFlight` / `split_in_flight` / `InFlight.split` refuse to split a transition that shares its name with another ([VER-004]).

## Python 8.3.1 — 2026-12-03

### Changed

- **Python: wheels for Linux, macOS and Windows; one wheel serves every CPython 3.11 or newer.** The binding builds against the stable ABI (`abi3`), and each release ships wheels for Linux x86_64 and aarch64 (glibc 2.28 or newer), Linux x86_64 musl, macOS x86_64 and arm64, and Windows x86_64. `pip install libpetri` no longer needs a Rust toolchain on these platforms; elsewhere pip builds the sdist.

## Java 12.0.0 / TypeScript 10.3.0 / Rust 12.3.0 / Python 8.3.0 — 2026-12-02

### Breaking

- **Java (major, 12.0.0): `SmtVerificationResult` gains the record component `attempts` ([VER-003]).** A constructor with the old eleven arguments remains and sets `attempts` to an empty list; deconstruction patterns and canonical-constructor calls with all components must add it.

### Added

**Every verification result lists the phases that ran ([VER-003]; Java, TypeScript, Rust, Python).** One entry per route or phase, in order, with outcome (`decided`, `declined`, `truncated`, `stopped`, `unknown`, `refused`), reason, and where it applies the limit reached (name and value), transition and place. `by_name` is true when the deciding attempt read names exactly (Route B, or Route A on the name-coloured encoding).

- Java: `SmtVerificationResult.attempts()` of `RouteAttempt` (`Outcome`, `Limit`), and `byName()`.
- TypeScript: optional `attempts` of `RouteAttempt` (`AttemptOutcome`, `AttemptLimit`), and `byName(result)`.
- Rust: `VerificationResult::attempts` of `RouteAttempt` (`AttemptOutcome`, `AttemptLimit`), and `by_name()`.
- Python: `VerificationResult.attempts` of `RouteAttempt` (`limit` is a `(name, value)` tuple or `None`), and `by_name`.

### Changed

- **An `Unknown` reason names every attempt, not only the last ([VER-003]; all languages).**
- **A solver `unknown` at the query timeout says so: `Z3 answered unknown at the query timeout` ([VER-003], [VER-013]; all languages).** The fixpoint query and the linear bound read an `unknown` that arrives at or after the timeout as the timeout, and their attempt carries the `timeout_ms` limit (`timeoutMs` in Java and TypeScript).
- **The Route B truncation reason names the limit and its value, for example `nu_max_classes=50` ([NU-050], [VER-012]; all languages; `nuMaxClasses` in Java and TypeScript).** It advises declaring a budget place only when none is declared; with one declared, it names the places with the highest token count in the explored classes instead.

### Fixed

- **A budgeted reachability-safety `Unknown` on a ν-net tries Route B ([NU-050], [NU-053], [VER-015]; all languages).** When Route A or the name-blind pipeline ends `Unknown` and Route B has not run in the call, Route B runs once within the total budget. Its `Proven` or `Violated` decides; its `Unknown` keeps the `Unknown` with both reasons.

## Java 11.2.0 / TypeScript 10.2.0 / Rust 12.2.0 / Python 8.2.0 — 2026-12-01

### Added

**Viewer: click an arc to trace it** (ELK layout, also in the debug-ui and doc pages).

- The arc turns one colour end to end, arrowhead included, keeps its dash pattern, is drawn above the arcs it crosses (still below the places and transitions), and its two ends are outlined; the rest fades. Click it again or the background to clear.
- Through an XOR/AND junction the trace follows the clicked branch back to its transition, not its siblings; clicking the trunk traces the whole output group.
- The click goes to the arc whose line passes nearest the pointer. With merged edges, a click on a stretch several arcs share selects all of them, never one arbitrary branch; click past the split to narrow it to one. Arcs that only cross there, or that converge on the same node beside it, stay out.
- Each arc has a 10-unit invisible click band, so a 1px line need not be hit exactly. The sidebar toggle, now "Click node/arc → highlight", covers arcs too and removes the band while off. Arcs inside a collapsed subnet are never traced.
- `ViewerHandle` gains `highlightArcs([{ src, dst }, …])` and `highlightedArcs`, which holds only arcs present in the diagram; arcs and a node highlight replace each other, and the arcs survive the edge-routing re-mounts. New theming variables `--lpv-arc-select-stroke` and `--lpv-arc-select-glow`.

### Changed

- **The Python binding is no longer marked beta.** PyPI classifier `Development Status :: 5 - Production/Stable`; README, spec index and libpetri.org list it as Production.
- **`CONFLICT` priority keeps conflict pruning on for a budgeted ν-join net ([NU-052]; Java, TypeScript, Rust, Python).** Every budgeted reachability-safety call is split in flight for all routes, so its scripts, report lines and possibly its verdict can differ even when Route B never runs.
- **The EXTENDED decline note says the net is verified via the name-blind pipeline ([NU-050], [NU-051]; Java, TypeScript, Rust, Python)**, not a sound over-approximation, and names a coloured place marked in the initial marking, as does the `Unknown` reason.

### Fixed

- **No false `Proven` on a ν-net whose join drains a match key ([NU-050]; Java, TypeScript, Rust, Python).** An `at_least` or `all` input on a key place of a matched transition takes one name's tokens at run time, but the name-blind encoding empties the place. Every name-blind `Proven` of such a net (IC3/PDR, linear bound) is now `Unknown`, with a reason naming each join and key place.
- **No false `Violated` from the name-blind pipeline on a ν-net ([NU-050], [VER-025]; Java, TypeScript, Rust, Python).** With a budget place, a name-blind counterexample is decided by Route B: its `Proven` or `Violated` is the answer, with its own trace. When Route B cannot decide (including a total-budget stop or a cancellation, [VER-013]), the `Violated` stands only if the run fires no matched transition; otherwise `Unknown`, naming the matched transitions. The "may be spurious" note is gone.
- **Python: the `verify()` docstring describes the NU-050 name-blind fallback** after an EXTENDED decline, not a sound over-approximation.

## Java 11.1.0 / TypeScript 10.1.0 / Rust 12.1.0 / Python 8.1.0 — 2026-11-26

### Added

**Viewer: search places and transitions by name**, in the viewer controls (`chrome: true`) and the debug-ui header.

- Case-insensitive match on the node label; every hit is outlined and the first is zoomed to and centred.
- Enter / Shift+Enter or ‹ › step through the hits with wrap-around; Esc clears; `/` or Ctrl/Cmd+F jumps into the box.
- Junctions, hidden nodes and nodes in collapsed clusters never match; each replica of a shared place is its own hit.
- `ViewerHandle` gains `search(query)`, `searchNext()`, `searchPrev()`, `clearSearch()` and `searchState`; the search survives re-mounts. New theming variables `--lpv-search-stroke` and `--lpv-search-glow`.

**Event-store query helpers ([EVT-030]; Java, TypeScript, Rust)**, with the Python binding's semantics.

- Java: default methods `EventStore.placeEvents(String...)`, `filter(predicate, offset, limit)` and `counters()`.
- TypeScript: `queryEvents(store, query)` with `EventQuery` (types, transitions, places, offset, limit), `placeEvents`, `countEvents`, `counters` and `eventPlaceName`.
- Rust: `InMemoryEventStore::query(&EventQuery)`, `events_of_type`, `place_events`, `count_of_types`, `counters` and `NetEvent::event_type`.

### Fixed

**Every entry of the runtime ledger (`spec/runtime-defects.md`) is fixed in the runtimes it names, except RD-50, which needs a breaking change.** Python gets every Rust fix through the binding. Four calls that used to be accepted are now refused: `action(null)` (Java, TypeScript), one caller transition bound to two channels (all languages), a flush after the firing ended (Rust, Python), and a mint or carrier declaration the caller's net does not hold (Rust, Python; `verify` answers `Unknown`).

#### All languages, or several

- **The debug replay cache is dropped after an eviction ([EVT-032]; all languages).** Seek and step-backward after the debug store evicts events return the replay of the retained events, not a stale snapshot.
- **Rust and Python emit `MarkingSnapshot` ([EVT-014]).** Both backends emit it right after `ExecutionStarted` and right before `ExecutionCompleted` (token counts per place). A store that records several runs now holds each run's start snapshot. Session archives read the event back instead of an `unknown` `TransitionEnabled`.
- **One caller transition bound to two channels is rejected ([MOD-020]).** Java and TypeScript throw, Rust panics and Python raises `ValueError`, all with `Transition '<t>' is already bound to channel '<c1>'; it cannot also be bound to channel '<c2>' (MOD-020)`.
- **A channel merge keeps the declared places of both sides ([MOD-031]; all languages).** A side without a correspondence contributes its own places, so after a later fusion or instantiation of the retrofitted net the caller's action still resolves `ctx.input(...)` on its declared place instead of failing the firing.
- **A fusion set that repeats its first member keeps that member ([MOD-061], [MOD-026]; Java, TypeScript, Rust).** `[a, b, a]` keeps the declared place `a` and its membership entry.
- **Cluster keys with an empty `/` segment export ([EXP-016]; all languages).** Names such as `a//x`, `/a/p` and `http://host/x` draw instead of panicking (Rust, and `PanicException` from Python's `dot_export` and archive writer) or throwing (Java, TypeScript). Keys without an empty segment draw as before.
- **Ghost edges are deduplicated by the ordered pair of cluster keys ([EXP-017]; Java, TypeScript).** Two pairs whose keys contain a NUL character no longer share one edge.
- **The timeout outcome is deposited, not validated ([EXEC-021], [IO-013]; Java, TypeScript).** `And(A, Timeout(d, B))` deposits `B` on timeout instead of failing the firing; only the join-relay check ([NU-054]) runs on that outcome, as in Rust.
- **The timeout branch deposits on the bound place ([MOD-031], [IO-014]; Java, TypeScript).** Under a port-name collision (port `a` bound to `b`, port `b` bound to `c`) the timeout token lands on `b`, and a `ForwardInput` reads from its bound place.
- **A write after the action completed is dropped ([CONC-003]; Java, TypeScript).** The output collector is detached when the action's future or promise completes, so a token written later from a thread or timer the action started is not deposited. Java's `PrecompiledNetExecutor` gives every firing a fresh context instead of pooling them; the linear JMH benches show no regression.
- **A flush after the firing ended is refused ([EXEC-022]; Rust, Python).** A flush made after the action returned, failed or timed out returns an error naming EXEC-022 (Python: `RuntimeError`) and deposits nothing. A batch flushed before the end is still deposited.
- **One firing-clock reading per cycle ([TIME-010], [TIME-014], [CONC-010]; Java, TypeScript).** Java's deadline step, firing pass and decision to wait judge at the reading the enablement update takes, so a `Deadline` or `Window` transition past its latest bound plus the tolerance is reaped and never fires. TypeScript's wait uses the cycle reading too, so a boundary that falls due during the wait setup while an action is in flight gets its timer.
- **`CONFLICT` priority does not refuse a net that compiles ([CORE-043]; all languages).** The in-flight split gives the start half of a passthrough sink a placeholder action, so verification fails exactly when compiling the submitted net does. A reused Java `SmtVerifier` checks the caller's net on every call.
- **The Route B environment decline follows conflict priority ([NU-052], [VER-006]; all languages).** On a net where conflict pruning does not apply (a reapable transition), a shared environment input under `CONFLICT` no longer turns the verdict into `Unknown`; it matches the `NONE` verdict. Where pruning applies, the decline stands.
- **State-class keys escape place names ([VER-010], [VER-012]; Rust, TypeScript, Python).** A place named `a:1, b` no longer shares a class key with the marking `{a:1, b:1}`. Rust escapes `\`, `,`, `:`, `|` and `#` in place and clock names; TypeScript keys classes by the new `MarkingState.key()`. `reachableMarkings()` still returns display strings.
- **Mint and carrier declarations are judged on the caller's net ([NU-010], [NU-051]; Rust, Python).** `verify` answers `Unknown` with `declared carrier place 'x' not in the net (NU-051)` for an unknown carrier in both fragment modes and on every route, `verify_open_net` included; `encode_scripts` panics and Python's `encode_smt_scripts` raises `ValueError` with the same reason. A mint naming a transition only the verifier adds (`complete:t`, `env:arrive[0]:p0`) is refused with the NU-010 reason, as `encode_scripts` already did.
- **A match key that throws yields no name ([NU-054], [EXEC-041]; Java, TypeScript).** The token correlates with nothing and the run goes on, as in Python, instead of `run()` raising the key's exception (Java ended with `STOPPED`). Java read only `ClassCastException` as no name, TypeScript nothing.
- **An `Xor` of fewer than two children or an empty `And` does not build ([IO-012], [IO-011]; Rust, TypeScript, Python).** The transition builders re-run the `xor()` and `and()` arity checks, at any depth and with the factories' messages, so a spec written with Rust's public `Out` variants or as a TypeScript object literal is rejected. Python's `xor_outputs` and `and_outputs` raise `ValueError` with the same messages.
- **The total verification budget is polled on the clamp's whole-millisecond clock ([VER-013]; Java, TypeScript).** With less than one millisecond left no `z3` process starts, and the `Unknown` names `exhausted during <phase>`. Java also polls after a call whose timeout was not clamped, so a budget spent during it is charged to that step.

#### Java

- `Transition.Builder.action(null)` throws `NullPointerException` ([CORE-051]). Leave the call out for the passthrough default.
- The executor builders copy the environment-place set ([ENV-002]); changing the caller's set after `build()` no longer adds or removes a registration.
- `awaitTermination` answers `true` at once after a run whose submit was rejected (for example after `close()`) or whose event store threw at boot ([ENV-016]).
- Archive V2/V3 header tags and the metadata histogram, `NetEventInfo.details`, `SessionSummary.tags` and `DebugSessionRegistry.tagsFor` are in ascending code-point key order, and `SubnetInstanceInfo` keeps the build order of its name sets ([EVT-025], [EVT-014]). The output no longer varies from one JVM to the next.
- `EventStore.transitionEvents` skips an event with no transition name instead of throwing ([EVT-030]).
- `MarkingCache.computeAt` and the debug protocol's replay fallback clamp an index past the stream length ([EVT-032]).
- `compose(SubnetDef)` rejects a body place when any host place of that name has another token type ([MOD-025]).
- A name-coloured `Violated` leaves `counterexampleConfirmed` absent and reports `Counterexample replay: not applicable (name-coloured encoding, NU-053)` ([VER-003]), as Rust and TypeScript do.
- `TransitionContext` gains `isDetachedForTimeout()` and `detachAtCompletion()`, which the executors call. The `input` javadoc states that several tokens yield the oldest value ([CORE-060]); behaviour is unchanged.

#### TypeScript

- `TransitionBuilder.action()` throws `TypeError` on `null` or `undefined` ([CORE-051]).
- `bindActionsWithResolver` (on `PetriNet` and `SubnetDef`) treats `undefined` as `null`; the resolver's return type widens to `TransitionAction | null | undefined` ([CORE-042]).
- `PetriNetBuilder.build()` hands the net copies of its sets, so later builder calls, a channel `compose` included, leave a built net intact ([CORE-041]).
- Places are identified by name throughout: two `place('A')` objects are one place in the builder, the fusion build, the transition place sets and the output-spec place sets, so `fork` and `transform` write `A` once ([CORE-002], [CORE-040]).
- `TransitionStarted` carries a copy of the consumed tokens ([EVT-001]).
- `Instance.bindActions` leaves a transition the mapping does not name with its own action, also beside a same-named sibling ([MOD-030]).
- `SubnetDef.verify` applies the selected environment mode on every call, also for a subnet with no input port ([MOD-051]).
- Verification under `arrivals(k)` with environment places skips the state-space cache, which never hit there, and says so in the report ([VER-017]); `arrivals(0)` still uses it.
- After `run(timeoutMs)` expires, `terminationReason()` reads `stopped` only until the loop left running finishes; then it reports that finish's own cause (`quiescent`, `terminal` or `closed`), as Java does ([EXEC-041]). The returned promise still rejects.

#### Python

- `Transition` defines `__eq__` and `__hash__` on its `TransitionId`, so `net.transitions[0] == net.transitions[0]` ([CORE-021]).
- `SessionArchiveWriter` gains `write_v1(path, *, session_id, net, store)` and `write_v2(..., tags=None)` beside `write_from_store`, which writes version 3 ([EVT-025]).
- `write_from_store` keeps every event of a store over 10,000 events, its header's `structure` lists the net's places and transitions, and an empty store gets start time 0 and no end time, so two archives of one empty session are byte-identical.
- The action context resolves a name through the subnet correspondence before the given name ([MOD-031]), so under a port-name collision `ctx.input`, `ctx.read` and `ctx.output` answer for the bound place. Error messages still name the given name.

## Java 11.0.0 / TypeScript 10.0.0 / Rust 12.0.0 / Python 8.0.0 — 2026-11-10

**Breaking in all languages:** output specs that used to build and fail or misbehave at runtime are now rejected when the transition is built.

### Changed

- **Ambiguous output specs are rejected at build ([IO-012]).** A spec in which two different `Xor` choices claim the same set of places, at any depth (`Xor(P, P)`, `Xor(And(A, B), And(B, A))`, `Xor(P, Timeout(d, P))`), fails with `output spec of transition '<t>' is ambiguous: output branches <i> and <j> both claim {...}; no write can tell them apart (IO-012)`. Composition that binds two output ports in different alternatives to one host place ([MOD-020]), and fusion of two places a transition chooses between, are rejected the same way. Place identity is each language's `Place` equality, so Java still builds `Xor(P<Integer>, P<String>)` ([MOD-024]).
- **At most one `Timeout` per output spec ([IO-013]).** A nested `Timeout`, or a second one anywhere in the spec, fails at build. Rust used to panic at the first timeout firing.
- **No `Xor` inside a `Timeout` child ([IO-013]).** `Timeout(d, Xor(A, B))`, or an `Xor` at any depth of the child, fails at build with `output spec of transition '<t>' has a Xor node inside the child of its Timeout node; the timeout outcome deposits one fixed set of places (IO-013)`. Java, TypeScript and Rust used to throw only when the timeout fired.
- **`ForwardInput` only inside a `Timeout` child ([IO-014]).** A bare forward fails at build.
- **Forwarded tokens keep their `created_at` (Java, TypeScript, [IO-014]).** A timeout forward deposits the consumed token, not a re-minted copy, as Rust and Python already did. Forwarded tokens are therefore no longer stamped from an injected clock, a forwarded token now wins the [NU-022] tie-break over newer names, and recorded event streams that contain forwards may differ.
- **Spec:** [CONC-026] states that the validation skip covers single-leaf specs, the [NU-054] relay check and the [IO-016] multiplicity warning, as every implementation already did; deposits are compared per place, so several tokens into one place of the chosen branch conform ([CORE-036]).
- **Spec:** [CORE-022] concerns transitions that build; [CORE-030], [IO-002], [IO-003] and [IO-004] state how many tokens an input place that is not an output place ends with; [CORE-034] states that a reset arc neither adds nor removes a deposit; the glossary gains *Same set of places*, *Build-time checks* and *Builds*.
- **Spec:** [IO-011] defines which place the duplicate-place error names: the place the builders' left-to-right walk reports first (`And(Xor(A, B), Xor(B, A))` names `B`). No builder changed.
- **Spec:** [MOD-020] AC8 and [NU-054] AC4 use buildable specs; the platform matrix and [IO-014]'s implementation status list the new checks and token forwarding as done everywhere.
- **Lean:** the glossary model gains the build-time checks (`Builds`, `WellFormedOut`) and the reference builder `refBuild`, which emits every build message byte for byte. IO-012 now constrains the builder as IO-013 and IO-014 do, and joins `spec_consistent_coreIO`. The conflicts CORE-022/IO-012, CORE-036/IO-015 and IO-011/CONC-026 and the two nested-`Timeout` readings of IO-013 are replaced by consistency theorems. `firstDup` is the builders' IO-011 walk, and a built transition has one timeout outcome (`timeoutOutcome_unique`).
- **Conformance corpus:** the Lean reference loader rejects the four new build errors with the same messages, and its IO-011 refusal names the place as the builders do; and the corpus generators redraw an ambiguous output; 61 `gen-*` nets are regenerated.
- **`deadline(by)` and a `window`'s latest bound above the maximum duration are rejected at construction ([TIME-001] AC4).** They fail with `Deadline must be at most MAX_DURATION_MS (3153600000000): <by>` after the positivity check, and `Latest must be at most MAX_DURATION_MS (3153600000000): <latest>` after the window's other checks (Java: `MAX_DURATION (PT876000H)`). `deadline(MAX)`, `window(MAX, MAX)` and `window(0, MAX)` are still accepted; use `delayed(e)` for no upper bound. [TIME-005] states `earliest <= latest <= maximum`.
- **Spec (timing):** [TIME-001]–[TIME-006] and [TIME-010]–[TIME-015] gain EARS sentences and a Kind line. `hasDeadline()` is defined by variant; reaping is keyed on reapability (`Deadline` / `Window`). The glossary gains the timing terms, among them *Armed* (enabled and holding a clock), *Reaped* and *Deadline tolerance*.
- **Spec (timing):** [TIME-003], [TIME-005] and [EXEC-001] step 4 reap past `latest` plus the tolerance, strictly; [TIME-015] AC6 now reads "first cycle strictly past the bound". A reaped transition is armed again when any of its arc places is written, not only an input place ([TIME-013] AC4). [TIME-012]'s intermediate marking comes from the live marking, so a token a synchronous action deposited earlier in the same pass counts, as every runtime already does; the enablement recheck of [EXEC-003] still does not count it. [EXEC-040] waits on armed, not enabled, transitions.
- **Spec (timing):** [TIME-010] states the stamp: the firing-clock reading of the enablement update that newly arms the transition, also after a clock restart. [TIME-012]: a transition the pass recheck finds disabled loses its clock even if a same-pass deposit refilled its place; a reset keeps the clock of a transition that a deposit the reset does not take keeps enabled. [TIME-003], [TIME-005] and [TIME-013] AC1 state reaping as safety: a transition still armed past the bound does not fire after it. The glossary's *Maximum duration* bounds a `Window`'s latest bound.
- **Spec:** [EXEC-002] gains a Kind line and EARS sentences; the order is priority, then stamp ([TIME-010]), then declaration order, among ready transitions.
- **Spec:** dependency fixes: [TIME-003], [TIME-013] on [EVT-009]; [EXEC-022] on [EVT-010]; [EXEC-030] on [EVT-008]. The index lists them and the new TIME dependencies. [VER-002] and [EVT-009] describe the reap as [TIME-013] does.
- **Lean:** `Timing.Valid` bounds a deadline by `MAX_DURATION_MS`. New atomic timed reference step `RefTStep` (delay, fire, reap) projecting onto `RefFire`, the timing glossary model and a [TIME-010] requirement block; `spec_consistent_coreIO_time` adds TIME-010 to the consistency theorem. TIME-010 states that only a firing that writes an arc place newly arms a transition, with the current reading; mutants for resuming a clock and for re-arming on any firing are killed.
- **Conformance corpus:** the Lean reference loader rejects a timing bound above the maximum duration, as the builders do.
- **An input arc and a read arc on the same place are rejected at build ([EXEC-012]).** Building the transition fails with `Transition '<t>' declares an input arc and a read arc on place '<p>'. A read of a place the same firing consumes from has no coherent semantics and is rejected (EXEC-012). Remove the read arc: the input arc already hands the consumed tokens to the action.`, the same text in every language. The check runs after the input-arc checks and before the timing and output-spec checks, names the first read arc in declaration order whose place is an input place, and covers composition and fusion.
- **Spec:** [EXEC-010], [EXEC-012], [EXEC-013], [EXEC-020] and [EXEC-021] gain a Kind line and EARS sentences. [EXEC-010] excludes ν-correlated inputs ([NU-020]) from oldest-first consumption. [EXEC-020] deposits only an admitted completion, never one abandoned by a timeout, a terminal stop or `terminateNow()`. [EXEC-021] validates before it deposits, as every runtime already does; a failed validation is `TransitionFailed` ([EVT-008]) and tokens published by `ctx.flush()` survive it. Such tokens enter the marking when the executor processes the publication; one still queued when a terminal place stops the run is discarded. The glossary gains *Queue order* and *Admitted completion*.

### Added

- **Bounded witness phase ([VER-025]), on by default in all languages.** Directly before the fixpoint query on the flat encoding, one bounded run of at most 8 steps looks for a counterexample, where a step is a transition firing or an environment injection ([VER-006]). A run found is replayed, trimmed of the steps it does not need and reported `Violated`, confirmed, with `inject(<place>)` steps. It runs on a ν-net under the name-blind encoding and on nets with injected environment places, where no earlier phase searches for a counterexample and the fixpoint query took minutes for a seven-step run, at a cost that varied with the place names.
  - It only ever adds a `Violated`. `no run of at most 8 steps reaches a violation (not a proof)` leaves the pipeline as it was, at the cost of one query (0.05 to 0.5 s on a 169-place net).
  - New option `witnessDepth(n)` (Java, TypeScript), `witness_depth(n)` (Rust), `witness_depth=` (Python): default 8, `0` disables. A query without a run gets expensive quickly as the depth grows.
  - The bounded run of [VER-019] gains one selector value per injection step; scripts for nets without injection are byte for byte unchanged. New dump phase `witness` ([VER-013]).
  - **Breaking (Java, Rust):** `EncodedScripts` gains `witness`, a new record component in Java and a new public field in Rust. TypeScript and Python gain the same key additively.
  - A counterexample the fixpoint query used to report unconfirmed, or with `counterexampleReplay(false)`, can now arrive confirmed from this phase. Tests that pin the replay after the fixpoint query need `witnessDepth(0)`.

### Implementations

- **All:** `deadline(by)` checks `by <= MAX_DURATION_MS`, and so does building a transition whose `Deadline` timing was written without the factory. Python raises `ValueError` with the Rust message.
- **All:** the build checks run in the order IO-011, IO-013 count, IO-013 `Xor` in `Timeout`, IO-014 placement, IO-014 non-input forward, IO-012, with byte-identical messages, on every construction path. The IO-012 check does not enumerate branches: an `And` of `Xor`s is checked in linear time.
- **Java:** new `TransitionContext.inputTokens(Place)` and `forwardToHarvest(Place, Token)`. The run-time nested-`Timeout` and `Xor`-under-`Timeout` errors are unreachable.
- **TypeScript:** the nested-`Timeout` and `Xor` throws in `produceTimeoutOutput` are unreachable from a built transition.
- **Rust:** the run-time "Nested Out::Timeout" and "Out::Xor is not allowed inside Out::Timeout child" panics are now `unreachable!`.
- **Python:** `Transition(...).build()` and `NetBuilder.compose` raise `StructureError` for the four new rejections. The `skip_output_validation` docstring states the [CONC-026] scope, as the Java, TypeScript and Rust docs do.


## Java 10.0.1 / TypeScript 9.0.1 / Rust 11.0.1 / Python 7.3.1 — 2026-11-03

### Added

- **Edge-routing toggles in the diagram viewer (Java javadoc, Rust docgen, TypeScript doclet, dev-preview).** Two new buttons in the viewer's controls, and matching `mount()` options. The debug UI mounts without controls (`chrome: false`) and keeps the old routing.
  - **Merge edges** (`mergeEdges`, default `true`, the old behaviour) sets ELK's `layered.mergeEdges`. On, all arcs entering a node share one connection point and all arcs leaving it share another, so arcs of different types run on one line until they branch. Off, each arc gets its own.
  - **Ports per arc type** (`arcPorts`, default `false`) gives every place and transition one connection point per arc type and direction (input, output, read, inhibitor, reset). Arcs of one type still share a line; arcs of different types never do. On a place the points sit around the centre of a side, so they land on the drawn circle.
  - Both are kept when the viewer re-mounts, and `ViewerHandle.setEdgeRouting({ mergeEdges, arcPorts })` changes them from code. A toggle keeps the highlighted node, so the same place can be compared across settings.

### Changed

- **Arcs that would miss a small shape are fitted onto it together (viewer).** All arcs meeting one side of a node are scaled onto the drawn shape as a group, centred and in ELK's order, instead of each one that misses being pulled to the shape's centre on top of the others. A lone arc still lands on the centre, and a side whose arcs all hit the shape is unchanged. With the default settings the Marvin text and voice nets draw every edge exactly as before; with merging off the arrowheads that share a tip with another drop from 103 to 37 and from 90 to 6.

### Fixed

- **A timeout branch's unit token is read as `None` (Python, [IO-014]).** An `out` leaf under a timeout branch deposits a token the executor mints, with no value. Python raised `Expected python.object token, found ()` wherever that token crossed the boundary: the final marking, a snapshot, a downstream action's input and a token event. It now reads as `None`.

## Java 10.0.0 / TypeScript 9.0.0 / Rust 11.0.0 / Python 7.3.0 — 2026-10-08

**Breaking for exhaustive matches in Java, TypeScript and Rust:** `SmtProperty` gains two members (a new permitted record in Java, a new union member in TypeScript, a new enum variant in Rust). Python is additive.

### Added

- **Name alignment, `NameAligned(S)` and `QuiescentNameAligned(S)` (all languages, [NU-055]).** The first ν properties that compare names instead of counting tokens: the places of a non-empty list `S` together hold at most one distinct name, in every reachable marking or in every reachable quiescent one. A singleton `S` says that its place never holds two names. A search box whose list must show the results of the query in the box is the motivating case: a stale reply breaks it while every count stays in range.

  ```java
  var result = SmtVerifier.forNet(net)
      .fragmentMode(FragmentMode.EXTENDED)
      .mintTransitions("sendA", "sendB")
      .carrierPlaces(inflightA, inflightB, list)
      .property(SmtProperty.quiescentNameAligned(box, list))
      .verify();
  ```

  - Only Route B, the name-partition state-class graph, decides them. Every other route, and `encodeScripts()`, gives no verdict, and a Route B `Unknown` is final. A name-alignment query goes to Route B on any net, a net without a matched transition or with a declared budget place included.
  - An empty `S` is rejected at construction; a repeated place counts once, at its first occurrence.
  - Every place of `S` must be coloured (a match key, a declared carrier or a relay target). An uncoloured or absent place, a coloured place marked in the initial marking, or a net outside the fragment is `Unknown` with a reason naming the cause; under BASE the reason points to EXTENDED. When several apply, the reason is the first in the refusal order of [NU-055], so every language names the same place.
  - `QuiescentNameAligned` with a registered environment place under `AlwaysAvailable` or `Bounded(k)` is `Unknown` naming the place; model the input with `Arrivals(k)`.
  - Java `SmtProperty.nameAligned` / `quiescentNameAligned` (varargs or a collection), TypeScript `nameAligned` / `quiescentNameAligned` (rest parameters), Rust `SmtProperty::name_aligned` / `quiescent_name_aligned` (any iterable of names), Python `name_aligned` / `quiescent_name_aligned` (an iterable, also from `libpetri`).
  - Lean: `routeB_untimed_nameAligned_sound` and `routeB_untimed_quiescentNameAligned_sound` (`Novel/RouteB/Aligned.lean`) prove a `Proven` sound for the untimed, environment-free, atomic executor. The fixtures are `spec/verification-fixtures/nu-aligned-fixtures.json`.

- **Stubborn-set reduction of the state-space enumeration (all languages, [VER-024]).** For a quiescence property (`deadlockFree`, `terminatesAtSink`, `joinedOrDeadLettered`, `quiescentCount`) the enumeration route now expands, at each class, only the enabled transitions of one stubborn set. Every reachable dead marking is kept, so verdicts are unchanged, and a net that forks into independent subnets closes in about the sum of their state spaces instead of the product: six independent 10-cycles close in 11 classes instead of a million.
  - On by default; `partialOrderReduction(false)` (Python `partial_order_reduction=False`) restores the full graph. A witness is the shortest path in the reduced graph, which may be longer than the shortest run.
  - Safety properties, ν-nets, timed nets and nets with a drained forward keep the full graph. The state-space cache keeps reduced and full graphs apart.
  - Lean: `stubborn_preserves_dead`, `reduced_enumeration_exact_quiescence` and `closure_enumeration_exact_quiescence` (`Novel/Stubborn.lean`) prove that the reduced graph's quiescent classes are exactly the reachable dead markings.

### Changed

- **The linear bound runs before the state-space enumeration on untimed nets (all languages, [VER-015], [VER-017]).** A reachability-safety property (`placeBound`, `branchPlaceBound`, `mutualExclusion`, `unreachable`) now tries the one-query state-equation bound first, so a graph that does not close no longer spends the whole class budget before the bound proves the claim. On a 134-transition composed agent net each `placeBound` claim went from about 17 s (200 000 classes) to under 0.1 s.
  - A proof is route `structural`; anything else falls through to the enumeration, and the run sends the `bound` query once.
  - Nets with a drained forward ([IO-014]), timed nets, ν-nets and nets with environment places keep the old order. Without a usable z3 the early bound is skipped and the enumeration runs solver-free as before.
  - `linearBound(false)` / `linear_bound=False` restores enumeration-first for these nets.

## Rust 10.1.0 / Python 7.2.0 — 2026-10-06

Both releases are minor: everything below is additive.

### Added

- **`SteppedClock`, a clock the host steps by hand (Rust and Python, [TIME-015]).** The executor parks on it until the host calls `advance_ms`. `settle_after` runs a host action (an advance or an inject) and then waits until the executor has parked again, or the run has ended, so a test can step time and check what fired. Only a park that starts after the action counts, so a settle never returns on the park the action just ended.

  ```rust
  let clock = Arc::new(SteppedClock::new());
  // run the executor with `.clock(clock.clone())` on another thread or task
  assert!(clock.settle(Some(Duration::from_secs(5))));            // first park
  assert!(clock.settle_after(|| clock.advance_ms(1000.0), Some(Duration::from_secs(5))));
  // a delayed(1000) transition has fired; call clock.mark_finished() when the run returns
  ```

  Rust also gets `settle_since(park_count, timeout)` for a host that reads `park_count()` itself, and async forms `settled`, `settled_after` and `settled_since` under the `tokio` feature. A Rust host must call `mark_finished()` when the run returns. A `SteppedClock` serves one run.

- **Clocks in Python ([TIME-015]).** `ExecutorOptions(clock=...)` takes an `lp.ManualClock` or an `lp.SteppedClock`; anything else raises `TypeError`. A Python-implemented clock is still not supported. `ManualClock` jumps to each timing boundary, so a `delayed(10_000)` run finishes at once. `SteppedClock` adds `settle`, `settle_after`, `asettle` and `asettle_after`, each with `timeout_s` in seconds:

  ```python
  clock = lp.SteppedClock()
  handle, done = lp.start_async(
      net, initial={"queued": [job]},
      options=lp.ExecutorOptions(clock=clock, deadline_tolerance_ms=0),
  )
  await clock.asettle(5.0)
  assert await clock.asettle_after(lambda: clock.advance_ms(1000), 5.0)
  ```

  The binding marks a `SteppedClock` finished when the run ends, on every path, so settle waiters return. Reusing a `SteppedClock` for a second run raises `ValueError`. Under a clock, legacy `initial` values, `handle.inject` / `inject_many` values and tokens published by `ctx.flush()` are stamped from the clock's `epoch_ms()`. Structured `initial` tokens keep their `created_at`.

- **Event stores written in Python.** `event_store=` accepts any object with an `append(event)` method (`lp.EventStoreProtocol`), so stores can wrap each other, and `InMemoryEventStore.append` lets a chain end in the Rust store. Events reach `append` in order on a libpetri thread, in batches with one GIL acquisition each, and all of them have been delivered when `run_sync` returns or the run's awaitable resolves. Optional `is_enabled` and `captures_tokens` members are read once at run start.

  ```python
  class Audit:
      def __init__(self, inner: lp.InMemoryEventStore) -> None:
          self.inner = inner
      def append(self, event: lp.NetEvent) -> None:
          audit_log.write(event.type)
          self.inner.append(event)

  handle, done = lp.start_async(net, initial=..., event_store=Audit(lp.InMemoryEventStore()))
  await done
  assert handle.event_store_error is None
  ```

- **`ExecutorHandle.event_store_error`.** An exception raised by a Python store's `append` does not stop the run. It is logged to the `libpetri` logger, later events are still delivered, and on an async run the first one is kept here. A sync run only logs it.

- **Token values on events.** `InMemoryEventStore(capture_tokens=True)`, or a list of place names, puts the token value on `TokenAdded` and `TokenRemoved` as `event.token`. It is the same object as the token in the marking. A Python store asks for the same with a `captures_tokens` attribute; the outermost store decides.

- **`lp.action_on_loop(coro)`.** Runs a coroutine on the asyncio loop captured by `run_async` / `start_async` and returns an awaitable for its result. Inside the coroutine `asyncio.get_running_loop()` and `create_task()` work, which they do not inside an `async def` action itself.

  ```python
  async def call_tool(ctx: lp.TransitionContext) -> None:
      ctx.output("reply", await lp.action_on_loop(client.send(ctx.input("request"))))
  ```

## Java 9.0.0 / TypeScript 8.1.0 / Rust 10.0.0 / Python 7.1.0 — 2026-10-05

**Rust 10.0.0 and Java 9.0.0 are major** (the plan-builder signature below); TypeScript 8.1.0 and Python 7.1.0 are minor.

### Changed

- **Route A's colour-slot bound is a linear program, solved in exact arithmetic (all languages, [NU-053]).** The name-coloured encoding gives every coloured place `k` colour columns, and `k` must bound the names live at once. It used to be the least `y·M0` over the enumerated P-semiflows that weight every coloured place. That enumeration is worst-case exponential and stopped at 8192 laws: on a composed 255-place order-fulfilment net it ran for about 10 s, truncated, and fell back to `k = 1188`. Now `k` is the floor of the least `y·M0` over every weighting `y ≥ 0` that weights each coloured place at least 1 and that no flat transition increases. The verifier solves it with its own exact rational simplex (Bland's rule), so `encode_scripts()` still starts no solver, and it uses the weighting only after re-checking it against every flat transition in arbitrary-precision arithmetic. On that net a prototype of the program gave `k = 6`; the seeded stand-in of the same size in the shared fixtures takes about 1.3 ms for solve plus re-check in a release build.

  - `k` is never larger than before, and often much smaller. The scatter-gather parity net goes from `k = 10` to `k = 4`, shrinking its HORN script from 24 to 12 columns (goldens `spec/verification-fixtures/scripts/nu-scatter-gather-*/horn.smt2`).
  - More nets get a plan. A reset or `all()` / `atLeast(n)` arc on an uncoloured place, an `Arrivals(k)` source, or a transition that destroys tokens no longer refuses it. An infeasible program (a genuine colour leak) still falls back to the flat encoding.
  - Three limits bound the solve's time with or without a total budget (well under a second on sparse nets, a few seconds at worst on dense weighted ones): 4096 places or 16384 transitions after the presolve, 4000000 tableau entry updates, and 63-bit coefficients. A refused program falls back to the flat encoding, as an infeasible one does. The solve is its own step, `colour-slot bound`, under the total budget and cancellation of [VER-013].
  - The report gains a `Colour-slot bound:` line before `colour-slot bound k=<k>`, for example:

    ```
      Colour-slot bound: LP optimum 14/3 over 3 places and 2 transitions, so k=4 (re-checked in exact arithmetic)
      Colour-slot bound: none (LP infeasible over 4 places and 3 transitions: no weighting bounds the coloured tokens)
    ```

  - The coloured plan and its slot bound are built only when the [VER-015] linear bound does not prove the property.
  - `SemiflowMode::Off` (the default) never enumerates semiflows. Only the [VER-007] union computes them.
  - **Potential break (Rust): `name_coloured_encoder::build_plan` takes the solver and a report sink** in place of the semiflow thunk. Whatever the solver returns is re-checked; `k` never comes from an unchecked answer:

    ```rust
    let plan = name_coloured_encoder::build_plan(
        &net, &flat, &initial, &mints, FragmentMode::Base, &carriers,
        |coloured| slot_bound_lp::solve(&flat, &initial, coloured),
        |bound| if let Some(line) = bound.report_line() { println!("{line}") },
    );
    ```

    The new module `slot_bound_lp` holds `solve`, the checker `check_cover`, `checked` and the answer types `LpAnswer`, `SlotBound` and `CheckedCover`, all `#[non_exhaustive]`; `solve_counted` is `#[doc(hidden)]`. `exact` holds the arbitrary-precision `BigInt` and `Rational`, so the crate still has no third-party dependency.
  - **Potential break (Java): `NameColouredEncoder.buildPlan` takes the solver and a report sink** in place of the semiflow list:

    ```java
    var plan = NameColouredEncoder.buildPlan(net, flat, initial, mints, FragmentMode.BASE, carriers,
        coloured -> SlotBoundLp.solve(flat, initial, coloured),
        bound -> { if (bound.reportLine() != null) System.out.println(bound.reportLine()); });
    ```

    New public types `SlotBoundLp` (`solve`, `checkCover`, `checked`, the answer types) and `Rational`, on `BigInteger`. TypeScript's plan builder is internal, so TypeScript and Python users only see the report line and the smaller `k`.

## Java 8.0.0 / TypeScript 8.0.0 / Rust 9.0.0 / Python 7.0.0 — 2026-09-30

**A major version in every language.** Most of this release changes verdicts, because the verifier now models the executor more closely. A late executor can reap a `deadline` or `window` transition and rest where the old model saw no rest. An action in flight lets other transitions fire before its outputs land, and a terminal place can stop the run before they land at all. A ν route reads a transition as a mint only when you declare it, and `bounded(k)` answers only for nets within its premises. Each of these can turn an old `Proven` into `Violated` or `Unknown`, and each has a declaration (`mintTransitions`) or an opt-out that the report then names (`assumeNoReaping`, `assumeAtomicFiring`). Several nets that used to build are now rejected when built: duplicate input arcs, a place named twice in one AND branch, two ports of one instance colliding on one host place, an arc on a port that `compose` bound away, a match that keys one place twice, an input that requires no token, and a timing whose earliest bound lies past the maximum duration. The source breaks are few: Rust's `EnvironmentAnalysisMode`, `OpenNetOptions` and `FlatTransition` are `#[non_exhaustive]`, and Rust's `FlushFn` returns a `Result`; TypeScript's `MatchSpec` has a required field; Java's `SmtVerificationResult` and `OpenNetOptions` records gained components, and `NameFragment.classify` takes the declared mints. The entries marked **Potential break** say what to do.

### Added

- **Join relay: a ν-join can hand the name it matched on to a later join (all languages, [NU-054]).** A matched join consumes a name, and the analysers read any coloured output of a join as a fresh mint, so they fell back to the over-approximation. That caught two routine shapes: a **join chain**, whose join passes the matched name to a later join, and a **correlated self-loop**, whose join writes the name back onto one of its own keys. Every quiescence property on such a net came back `Unknown`. A match specification can now declare **relay targets**: output places that receive the matched name, each with a key projection like a match key's.

  ```ts
  const e = Transition.builder('e')
    .inputs(one(C1), one(D1))
    .outputs(outPlace(P5))
    .match(matchSpec(matchKey(C1, byCase), matchKey(D1, byCase), relayKey(P5, byCase)))
    .build();

  await SmtVerifier.forNet(net).fragmentMode('extended').property(deadlockFree()).verify();
  ```

  A relay target must be an output of the transition and may be declared once; both are checked when the transition is built. It may be one of the join's own keys (the self-loop). Composition remaps relay targets like keys, and a binding or fusion that maps two relay targets of one join onto one place is rejected.

  **The executor checks the contract on every firing.** A token in a relay target whose key projects to another name, or to no name, fails the firing like any output-validation failure:

  ```
  'e': relay target 'P5' received a token with name 'y', but the join matched name 'x' (NU-054)
  ```

  The check covers every token the firing deposits there, including `Out.forwardInput` and `Out.timeout` branches and batches published mid-action. An absent value (`null` / `undefined` / `None`) has no name and fails without calling the projection. The check is always on, and skipped only where output validation is skipped ([CONC-026]).

  **The analysis reads relays only under the EXTENDED fragment.** Relay targets then join the coloured set: Route B moves the matched name onto them, and Route A produces its colour there. Under BASE the declarations are ignored, the verdict is the one without them, and the report says so and names EXTENDED. On the PNID figures (arXiv 2212.07363):

  - Fig. 12(c): `deadlockFree` and `placeBound(OR, 2)` are `Proven`; both were `Unknown`.
  - S union N ⊕ M: `deadlockFree` is `Violated` with the trace `a`, now for the right reason rather than by reading a join as a mint.
  - Fig. 6(a) N1, correlated: `deadlockFree` is `Violated` with the trace `A, C`: `C` moves the case's `Y1` token before `B` can join on it, and the `p` token strands. **This disagrees with the paper, which labels N1 identifier sound.** We report the disagreement rather than tune the model to match the label.

  Route A agrees with Route B wherever it decides, and returns `Unknown` (from Spacer) on the proven quiescence cases, where Route B decides. The relay nets used for the cross-language script parity are in `spec/verification-fixtures/nu-relay-fixtures.json`, with goldens under `spec/verification-fixtures/scripts/nu-relay-*/`.

  Java: `MatchSpec.builder().key(C1, fn).key(D1, fn).relayTo(P5, fn).build()`, `.fragmentMode(FragmentMode.EXTENDED)`. Rust: `MatchSpec::builder().key(&c1, f).key(&d1, f).relay_to(&p5, f).build()`. Python: `match_spec(keys=[(c1, fn), (d1, fn)], relay_to=[(p5, fn)])`, with `fragment_mode="extended"` on `verify()`. TypeScript: `MatchSpec` gains a `relays` field (see Changed).
- **State-space cache for the enumeration route (all languages, [VER-017]).** Asking many questions of one net no longer rebuilds its state-class graph for every question. Create a cache, pass it to each verification, and the graph is built once per net and initial marking. A graph that exceeded the class budget is remembered too, with the part it explored, so later queries at the same or a smaller budget skip the rebuild: they check the remembered part for a violation and otherwise go straight to the SMT pipeline, instead of paying the full attempt again. On a 47-place agent net, that attempt cost 3–4.6 s per query.

  ```java
  var cache = new StateSpaceCache();
  for (var property : properties) {
      SmtVerifier.forNet(net).property(property).stateSpaceCache(cache).verify();
  }
  ```

  Verdicts, witnesses and routes are identical with and without the cache. The report adds one line when the cache answered. Parallel queries sharing a cache build each graph once. Without a cache nothing changes, and the caller owns the cache's memory (`clear()` drops it). Java and TypeScript key on the net instance and on the initial marking in the order it lists its places, so pass the same `PetriNet` object and build the marking the same way each time; an equal marking listed in another order misses. TypeScript: `new StateSpaceCache()` from `libpetri/verification` and `.stateSpaceCache(cache)`. Rust: `libpetri::verification::state_space_cache::StateSpaceCache::new()` and `.state_space_cache(&cache)`, keyed on a structural fingerprint, so a clone of the net hits. Python: `cache = StateSpaceCache()`, then `verify(..., state_space_cache=cache)` on each query; it wraps the Rust cache and keys the same way.
- **A total time budget for `verify()` (all languages, [VER-013]).** The solver timeout is per `z3` process, and one verification starts several: the bound query, the state-equation phase and its certificate check, the firing bound, the fixpoint query and its certificate check. Together they can take about 7.5 timeouts, plus the enumeration and graph routes, which no timeout bounds. A total budget caps the whole call:

  ```java
  var result = SmtVerifier.forNet(net)
      .property(property)
      .timeout(Duration.ofSeconds(30))      // per z3 process, as before
      .totalBudget(Duration.ofSeconds(60))  // the whole verify() call
      .verify();
  // Unknown: "total verification budget of 60000 ms exhausted during horn"
  ```

  Every `z3` process gets whatever is left, at most its usual timeout, and none starts once the budget is spent. The graph builds and the siphon and Farkas searches check the clock too. A verdict reached in time stands. A graph build the budget cut short is not cached as a truncation. Off by default, and nothing changes while it is off. Under a total budget the fixpoint query no longer gets its full timeout after the earlier phases have run. TypeScript: `.totalBudget(ms)`. Rust: `.total_budget(ms)`. Python: `verify(..., total_budget_ms=60_000)`.
- **Cancel a running verification (all languages, [VER-013]).** Cancellation stops `verify()` at the same points the total budget does, whether or not a budget is set. A running `z3` process is killed at once rather than at its timeout, no further process starts, and the result is `Unknown` with the reason `verification cancelled during <phase>`. A verdict reached before the cancel stands.

  ```ts
  const controller = new AbortController();
  setTimeout(() => controller.abort(), 5_000);
  const result = await SmtVerifier.forNet(net).property(p).signal(controller.signal).verify();
  // Unknown: "verification cancelled during horn"
  ```

  Rust: `let token = CancelToken::new();` then `.cancel_token(&token)`, and `token.cancel()` from any thread. Python: `token = libpetri.CancelToken()`, `verify(..., cancel=token)` or `verify_subnet(..., cancel=token)`; `token.cancel()` works from another thread, or from an asyncio task while `verify()` runs in `asyncio.to_thread` / `loop.run_in_executor`, since the verification runs with the GIL released. Java has no token: interrupt the thread running `verify()`. The running `z3` is destroyed, the result is the same `Unknown`, and the interrupt flag is still set when `verify()` returns. Open-net verification and `SubnetDef.verify` honour cancellation too.
- **Results say whether a counterexample survives timing (all languages, [VER-003], [VER-023]).** The verifier decides the untimed abstraction, so a `Violated` on a timed net can rest on a run the timing forbids, and until now `counterexampleConfirmed` was `true` for it anyway: it only ever meant "replays in the untimed abstraction". A new field, `counterexampleTiming`, set on every `Violated`, says what the counterexample means for the timed net: `UNTIMED_NET` (nothing is timed), `UNTIMED_ABSTRACTION` (timed net, not checked under timing), `TIMED_EXACT` (Route B, a run of the timed semantics), and, with the new opt-in check, `TIMED_CONFIRMED`, `SPURIOUS_UNDER_TIMING` or `TIMED_UNDECIDED`.

  The check builds the timed state-class graph and asks it the same question. A call answering within `window(0, 2)`, raced by a watchdog at `delayed(5)`, never times out:

  ```java
  var result = SmtVerifier.forNet(watchdog)
      .property(SmtProperty.unreachable(Set.of(TIMEOUT)))
      .timedCounterexampleCheck(true)
      .verify();

  result.verdict();              // Violated: the untimed contract, unchanged
  result.counterexampleTiming(); // SPURIOUS_UNDER_TIMING: the timed graph closed, no TIMEOUT
  ```

  The verdict never changes: `Proven` means "holds without timing", and the timed graph can only show the weaker claim. When the timed graph does reach a violation, the trace is replaced by its shortest timed path (`TIMED_CONFIRMED`).

  **The timed graphs ignore priority.** `TIMED_CONFIRMED` and `TIMED_EXACT` (Route B honours priority only in part, and only under the conflict-only mode of [NU-052]) mean the trace is feasible under timing, not that the executor will take it. If your net relies on priority to rule the trace out, you can still get `TIMED_CONFIRMED`: with `hi: A → OK` at priority 10 and `lo: A → BAD` at priority 0, both `delayed(1)`, `unreachable(BAD)` comes back `TIMED_CONFIRMED` with the trace `lo`, although the executor always fires `hi`. `SPURIOUS_UNDER_TIMING` is not affected: ignoring priority only adds runs, so a spurious result is spurious for the executor too.

  The check skips nets with environment places or ν-joins. It runs within the class budget and the total budget. Off by default. TypeScript: `.timedCounterexampleCheck(true)`; `counterexampleTiming` is `'untimed-net'`, `'spurious-under-timing'`, … Rust: `.timed_counterexample_check(true)`; `counterexample_timing: Option<CounterexampleTiming>`, a `#[non_exhaustive]` enum. Python: `verify(..., timed_counterexample_check=True)`; `result.counterexample_timing` is a string or `None`.
- **`arrivals(k)` and `arrivals(min, max)`: how many tokens each environment place receives over the whole run (all languages, [VER-006]).** `bounded(k)` never meant that: it caps the tokens *sitting* in an environment place at `k` and refills it forever, so the total injected is unbounded. `arrivals(k)` bounds the total at `k`. `arrivals(min, max)` also requires `min` of them, so `arrivals(k, k)` means exactly `k`. The mode closes the net before verification with an arrival group per environment place, the same construction as open-net verification ([VER-022]). The net has no environment places left, so every route, P-invariants and quiescence apply as on a closed net.

  ```java
  SmtVerifier.forNet(net)
      .environmentPlaces(IN)
      .environmentMode(EnvironmentAnalysisMode.arrivals(3))
      .property(SmtProperty.placeBound(OUT, 3))
      .verify();                          // Proven; under bounded(3) it is Violated
  ```

  Counterexamples show each required arrival as an `env:arrive[i]:<place>` firing, each optional one as `env:arrive?[i]:<place>`, and `env:decline[i]` where the environment stops early. A run can rest only once every required arrival has happened, so quiescence properties see every count from `min` to `max`. That is what exact accounting on an open subnet needs: "`k` inputs arrive, so `k` outcomes at quiescence" is `Proven` under `arrivals(k, k)`, while under `arrivals(k)` a run that declines always violates it. `arrivals(k)` is `arrivals(0, k)`; `min < 0` or `max < min` is rejected. TypeScript: `arrivals(3)`, `arrivals(2, 2)`. Rust: `arrivals(3)`, and `ArrivalsBetween { min_tokens, max_tokens }` through `arrivals_between(2, 2)`. Python: `environment_mode=libpetri.arrivals(3)`, `libpetri.arrivals(2, 2)`. Also available in `SubnetDef.verify`, whose docs wrongly said `bounded(k)` bounds the input to `k` tokens.
- **`SubnetDef.verify` takes options, and `SubnetDef.bindActions` (all languages, [MOD-051]).** A `configure` hook receives each per-property verifier after libpetri's own setup, together with the synthetic net, so anything `SmtVerifier` offers can be set for a subnet: timeout, total budget, cancellation, sinks, ν options. The existing signatures still work.

  ```ts
  const result = await def.verify(harness, {
    environmentMode: arrivals(2),
    configure: (v, synth) => v
      .totalBudget(10_000)
      .fragmentMode('extended')
      .carrierPlaces(...[...synth.places].filter(p => p.name === 'sut/relay')),
  });
  ```

  **ν subnets need this.** Without carrier places and the EXTENDED fragment, a subnet that relays a correlation name is verified in BASE, where the relay reads as a fresh mint, and a safety property can come back `Proven` although the subnet violates it. Java: `verify(harness, SubnetVerifyOptions)`. Rust: `SubnetVerifyOptions` through `verify_with_options`, whose `configure` hook takes the verifier and the synthetic net. Python cannot hand a callback the Rust builder, so `verify_subnet` forwards keyword arguments (`timeout_ms`, `total_budget_ms`, `cancel`, `carrier_places`, `fragment_mode`, …) to each property's verification; place names are the synthetic net's, as in the properties (`sut/relay`).

  `def.bindActions(...)` works like `PetriNet.bindActions` on the definition's own transition names and returns a new definition, so a structure-only subnet can get its actions before it is instantiated or verified.
- **Warnings for read, inhibitor and reset arcs that can never matter (all languages, [CORE-037]).** An arc on a place that nothing produces into or consumes from, that is not an environment place and that starts empty does nothing: a read blocks its transition forever, an inhibitor never blocks, a reset clears nothing. It is legal, and often deliberate when the initial marking seeds the place, so it is never an error. But it is also what a stale or misspelled reference looks like. Executors now emit one `WARN` log-message event per such arc at construction, the same way they report tokens on an undeclared place, and `verify()` adds one report line:

  ```
  WARNING: reset arc of 'hub_kill' on 'answer/IN': no transition produces into or consumes from it and it starts empty; the arc has no effect.
  ```
- **`subnetOf(name)`: which subnet a node belongs to, for both kinds of composition (all languages, [MOD-040]).** Direct composition records subnet membership; instance composition leaves it empty and relies on the `prefix/` in the name. `subnetOf` combines the two: the membership entry if there is one, else the longest prefix of the name, cut at a `/`, under which the net has a transition, else nothing.

  ```java
  net.subnetOf("b1/inner/p");   // Optional["b1/inner"]
  net.subnetOf("s1/obs/TURN");  // Optional["s1"]: s1's own place obs/TURN; no transition lives under s1/obs
  net.subnetOf("pipe");         // Optional.empty(): a place shared by two subnets
  ```

  Walking up to a prefix that has a transition keeps a subnet's own `/`-names from reading as subnets of their own, which made encapsulation checks report false warnings. It is the one place where `subnetOf` differs from the DOT exporter's clustering, which is unchanged and still groups `s1/obs/TURN` under `s1/obs`. TypeScript: `net.subnetOf(name)` returns `string | undefined`, and `instancePrefixOf` is now exported from `libpetri/export`. Rust: `net.subnet_of(name)`. Python: `net.subnet_of(name)`, plus `net.subnet_membership`, the membership mapping as a `dict`, which Python could not read before.

### Changed

- **Verification accounts for deadline reaping (all languages, [VER-002], [VER-004], [TIME-013]). Potential break.** An executor that falls behind reaps a `deadline` / `window` transition past its latest bound: the transition is disabled, its input tokens stay where they are, and it is not enabled again until one of its input places changes. The run can then stop at a marking that still enables the transition. The untimed verifier did not see that stop, because it counted a marking as quiescent only when nothing was enabled there, so a quiescence proof did not cover a late executor. The smallest case is one transition:

  ```java
  // p0 --t--> p1, t = window(3, 5), one token on p0, p1 a sink
  var result = SmtVerifier.forNet(net)
      .initialMarking(MarkingState.builder().tokens(p0, 1).build())
      .property(SmtProperty.deadlockFree())
      .sinkPlaces(p1)
      .verify();
  // was Proven; now Violated, trace [] (the run rests at {p0} once t is reaped)
  ```

  Every quiescence property (`deadlockFree`, `terminatesAtSink`, `quiescentCount`, `joinedOrDeadLettered`, the conditional sinks of [VER-014] and the open-net contracts of [VER-022]) now treats a marking as quiescent when every transition it enables is a `deadline` or `window` one. Every route reads it that way: the encoders leave such a transition out of the quiescence clause, the graph routes rest where only such transitions are enabled, Route B drops their latest bound so it explores what a late executor does after a reap (for every property, see Fixed), and the structural (Commoner) route no longer decides a net that has one. The report of such a verdict names the transitions that can be reaped.

  **Nothing changes for a net without a `deadline` or `window` transition**: same scripts, verdicts and reports. The marking properties (`placeBound`, `unreachable`, `mutualExclusion`) are unchanged on the untimed routes, since a reap never changes the marking; Route B is the exception (see Fixed). On a net with such a transition, a quiescence proof that relied on the transition always firing now fails. To keep the old reading, opt out; the option assumes an on-time executor, one that reaps no transition and fires none after its latest bound, and the report says so:

  ```java
  SmtVerifier.forNet(net).property(SmtProperty.deadlockFree()).assumeNoReaping(true).verify();
  // Proven. "ASSUMPTION: no transition is reaped (the assume-no-reaping option) and none fires after
  //   its latest bound, i.e. an on-time executor. A late executor can reap or fire late t ..."
  ```

  TypeScript: `.assumeNoReaping(true)`, and `verifyOpenNet(net, contract, { assumeNoReaping: true })`. Rust: `.assume_no_reaping(true)`, and `OpenNetOptions::default().with_assume_no_reaping(true)`. Python: `verify(..., assume_no_reaping=True)`, also on `verify_subnet`, `verify_open_net` and `encode_smt_scripts`. Java: `OpenNetOptions.DEFAULT.withAssumeNoReaping(true)`. The timed counterexample check of [VER-023] reads a class whose enabled transitions are all reapable as resting too, so the example above is `TIMED_CONFIRMED`; its graph still fires every transition on time.

  Also changed: Rust's `FlatTransition` and Java's `FlatTransition` record gain a `reapable` field, TypeScript's `FlatTransition` a `reapable` property, and Rust's and Java's `OpenNetOptions` an `assume_no_reaping` / `assumeNoReaping` field (Java keeps the four-argument constructor; see Changed for the Rust setters and the Java record components). Three new shared parity fixtures pin the scripts: `reaping-window-deadlock-violated`, `reaping-window-no-reaping-proven` and `reaping-shadowed-deadlock-free`. The helper that builds Route B's relaxed net is `reaping::relax_late` (Rust), `Reaping.relaxLate` (Java) and `relaxLate` (TypeScript), next to `has_latest_bound` / `hasLatestBound` and `late_transitions` / `lateTransitions`.

- **Duplicate input arcs are rejected when the transition is built (all languages, [CORE-030]). Potential break.** Two input arcs on one place have no coherent meaning, and until now only the executor's compile step rejected them. A net that was only verified or exported built fine and then got a different answer from every consumer: Java and TypeScript's state-class graph failed with an internal "Cannot remove 1 tokens", Rust's consumed one token, and the flattener kept one arc in Java and TypeScript but summed them in Rust. The transition builder now throws, with the message the compile step used, so a net that only ever reached the verifier or the exporter now fails at the transition:

  ```java
  Transition.builder("join").inputs(In.one(p), In.one(p)).build();
  // Transition 'join' declares two input arcs on place 'p'. ... Use a single arc with exactly(n) / atLeast(n) instead.

  Transition.builder("join").inputs(In.exactly(2, p)).build();   // what was meant
  ```

  Java: `Transition.Builder.build()`. TypeScript: `TransitionBuilder.build()`. Rust: `TransitionBuilder::build()` panics. Python: `TransitionBuilder.build()` raises `StructureError`, as compiling did before, rather than a panic. Composition already merged colliding arcs, so only hand-written duplicates are affected.
- **A place named twice in one AND branch is rejected (all languages, [IO-011]). Potential break.** Outputs are sets of places, so `And(P, P)` never produced two tokens into `P`: every implementation collapsed it to `And(P)` without a word, and every analysis read one token. Building a transition with such a spec now fails:

  ```java
  Transition.builder("t").outputs(Out.and(Out.place(P), Out.place(P))).build();
  // output spec of transition 't' names place 'P' twice in one AND branch; outputs are sets (IO-015) —
  // a weighted output is not supported, add a second place or a follow-up transition
  ```

  Nested `And`s count as one branch. The same place in different `Xor` alternatives is still fine. A net that relied on the collapse must drop the duplicate. Composition that binds two output ports of one instance to the same host place inside one AND branch fails with a message naming both ports, like the input-side collision below ([MOD-020]).
- **Binding two ports of one instance to the same host place is rejected when a transition would consume from both (all languages, [MOD-020]). Potential break.** The rewrite gave that transition two input arcs on the host place, which the duplicate-input check above would reject with a message naming only the rewritten transition. `compose` now fails first and names the binding:

  ```
  ports 'a' and 'b' of instance 's' are both bound to host place 'X'; transition 's/join' would consume from 'X' through two input arcs. Bind them to distinct places or use one port.
  ```

  Two ports on one place that no single transition consumes from are still accepted.
- **An arc naming a port that `compose` bound away is rejected at build (all languages, [MOD-027]). Potential break.** Binding port `in` of instance `answer` to host place `A_IN` replaces `answer/IN` in every arc of the instance; afterwards `answer/IN` is not in the net. `answer.port("in")` still returns it, though, so a host arc written against the port named a fresh, unconnected place and silently did nothing:

  ```java
  builder.compose(answer, b -> b.bindPort("in", A_IN));
  builder.transition(Transition.builder("hub_kill")
      .reset(answer.port("in", String.class))   // answer/IN no longer exists
      .build());
  builder.build();
  // place 'answer/IN' is port 'in' of instance 'answer', bound to host place 'A_IN' at compose; reference 'A_IN' instead

  builder.transition(Transition.builder("hub_kill").reset(A_IN).build());  // the fix
  ```

  The check runs at `build()`, so it catches the arc whether it was added before or after `compose`, and whatever its kind: input, output, read, inhibitor or reset. A port bound to its own place is not affected. Python raises `StructureError`.
- **Rust: `EnvironmentAnalysisMode` is `#[non_exhaustive]` and has two new variants, `Arrivals` and `ArrivalsBetween` ([VER-006]). Potential break.** A `match` on it without a wildcard arm no longer compiles; add `_ => …`. Later modes will then not break it again.
- **TypeScript: `MatchSpec` has a required `relays` field ([NU-054]). Potential break.** `matchSpec(...)` fills it. An object literal typed as `MatchSpec` must now add `relays: []`.
- **Java: `SmtVerificationResult` has a new record component, `counterexampleTiming`, after `counterexampleConfirmed` ([VER-003]). Potential break.** The old constructor is kept, so `new SmtVerificationResult(…)` still compiles. A record pattern that deconstructs the result (`case SmtVerificationResult(var verdict, …)`) needs the extra component.
- **Rust: `OpenNetOptions` and `FlatTransition` are `#[non_exhaustive]` ([VER-022], [VER-004]). Potential break.** Both gained fields in this release and will gain more, and each field broke every struct literal. A struct literal no longer compiles outside the crate, `..Default::default()` included. Build them with setters instead:

  ```rust
  // before
  let options = OpenNetOptions { max_classes: 0, assume_atomic_firing: true, ..Default::default() };
  // now
  let options = OpenNetOptions::default().with_max_classes(0).with_assume_atomic_firing(true);

  let t = FlatTransition::new("t", pre, post).with_inhibitor_places(vec![2]).with_reapable(true);
  ```

  `OpenNetOptions` has `with_max_classes`, `with_smt`, `with_configure_smt`, `with_termination_timeout_ms`, `with_cancel`, `with_assume_no_reaping` and `with_assume_atomic_firing`; `FlatTransition` has `new(name, pre, post)` and `with_inhibitor_places`, `with_read_places`, `with_reset_places`, `with_consume_all` and `with_reapable`. The fields stay public for reading. A `FlatTransition` is one flat row per outcome of its transition, named `<name>_b<i>` when there are several. The new public enums of this release (`in_flight::InFlight`, `branch_outcomes::Deposit`, `branch_outcomes::TimeoutWrite`) are `#[non_exhaustive]` from the start.
- **Java: `OpenNetOptions` has two more record components, `assumeNoReaping` and `assumeAtomicFiring` ([TIME-013], [VER-004]). Potential break.** The four- and five-argument constructors and `OpenNetOptions.DEFAULT.with...()` keep compiling. A record pattern that deconstructs the options (`case OpenNetOptions(var max, var smt, var configure, var timeout)`) needs the two extra components.
- **Conflict priority prunes only while no pruning transition is in flight (all languages, [NU-052], [VER-004]). Potential break.** Conflict priority on Route B skips a lower-priority transition `L` while a higher-priority `H` that competes for its input is enabled. The executor sees something else while an action runs. A transition that feeds `H` has not deposited yet, so `H` is still disabled and `L` fires. And Java and TypeScript never start `H` again while its own action runs, so a refill of the contested place goes to `L`. The graph pruned `L` in both cases:

  ```rust
  // t: a -> p (async); H: p + b -> ok at priority 10; L: b + inhibitor(a) -> bad at priority 0;
  // a declared ν pair beside them (MINT, JOIN), so Route B decides it. M0 = {a, b, SEED}.
  SmtVerifier::for_net(&net).initial_marking(m0).mint_transition("MINT")
      .priority_semantics(PrioritySemantics::Conflict)
      .property(SmtProperty::unreachable(vec!["bad".into()])).verify();
  // was Proven; now Violated. The executors mark bad.
  // In-flight actions (VER-004): t, H are verified in two steps, ...
  ```

  Under conflict priority, `verify()` now splits every pruner and every transition that deposits into a pruner's input or read place, and a pruner pre-empts nothing while its own action is in flight. When one of them cannot be split (a ν-join, or a writer into a coloured place), conflict priority is off for that call, every enabled transition is explored, and the report names the transition:

  ```
  Conflict priority (NU-052) is off: it holds only while no pruning transition, and no transition depositing into the input or read places of one, has an action in flight, which the verifier models by splitting them (VER-004), and transition '<t>' cannot be split: <cause>. Every enabled transition is explored.
  ```

  **The usual idiom hits this.** In a ν-join that out-prioritises a dead-letter drain, the join is the pruner and cannot be split, so `verify()` now gives the verdict it gives without conflict priority, often the stall conflict priority was meant to rule out. To keep the pruning, state that firings are atomic; nothing is split and the report names the assumption:

  ```java
  SmtVerifier.forNet(net).prioritySemantics(PrioritySemantics.CONFLICT).assumeAtomicFiring(true).verify();
  ```

  TypeScript: `.prioritySemantics('conflict').assumeAtomicFiring(true)`. Rust: `.priority_semantics(PrioritySemantics::Conflict).assume_atomic_firing(true)`. Python: `verify(..., priority_semantics="conflict", assume_atomic_firing=True)`. A direct call to Route B (Rust `verify_via_name_scg`, TypeScript `verifyViaNameScg`) splits nothing and prunes as before. No other route reads conflict priority.
- **A reaped transition stays disabled on every executor (Java, Rust precompiled, Python, [TIME-013]). Behaviour change.** When an executor falls behind and reaps a `deadline` or `window` transition, the transition keeps its input tokens and stays disabled until a token on one of its input places changes. The TypeScript executors and Rust's bitmap executor did that. Java's two executors and Rust's precompiled executor, which Python runs, marked the reaped transition for re-examination instead, so on the next cycle it was enabled again on a fresh clock and fired late. With `t_w: p_window -> out` at `window(50, 120)` and a synchronous action elsewhere that holds the orchestrator for 400 ms, those executors reaped `t_w` and then fired it late (at about 450 ms on Rust's precompiled executor); now every executor reaps it and ends with the token still on `p_window`. A run that fell behind therefore rests at the reaped marking, which is the rest the verifier's reap-aware quiescence already accounts for. Bitmap and precompiled executors now agree on this, and the timed differential tests compare them without an exception for reaps.
- **Python: invalid factory arguments raise `ValueError` ([TIME-001], [IO-002], [IO-004], [IO-013]).** `delayed`, `window` and `exact` past the maximum duration, `deadline(0)`, `window` with its latest bound below its earliest, `exactly(0, p)`, `at_least(0, p)` and `timeout_output(0, ...)` raised `pyo3_runtime.PanicException`, which is not an `Exception` subclass and escaped `except Exception`. They now raise `ValueError` with the same message. `mint_transitions` given a bare string, which Python would iterate character by character, raises `TypeError` at `verify`, `verify_subnet`, `verify_open_net` and `encode_smt_scripts`; pass a list. `verify_subnet(mint_transitions=[...])` also takes `Transition` objects of the subnet, which it names `sut/<name>` as the synthetic net does.
- **Rust and Python: `ctx.flush()` reports a relay violation ([NU-054]). Potential break.** Rust's `FlushFn` now returns `Result<(), ActionError>`, and `flush()` returns `Err` with the relay message when a flushed batch puts a token of another name, or of no name, into a relay target; later flushes of that firing are refused the same way. Python's `ctx.flush()` raises `RuntimeError` in that case. The firing fails as before; the action now finds out at the flush instead of only at completion. Code that implements `FlushFn` itself must return `Ok(())`.
- **A graph route that runs out of classes still reports a violation it found (all languages, [VER-012], [VER-017], [VER-023]).** Route B, the enumeration route and the timed counterexample check used to discard the explored graph when it hit the class budget. Every explored class is reachable, so the same check now runs over what was explored. PNID Fig. 11(b), `placeBound(order_clerk, 2)`, was `Unknown` at any budget; it is now `Violated` with the three-step trace `create_order ×3`, at a budget of 50. For deadlock-style properties only fully expanded classes count, so an unexplored frontier never looks like a deadlock. A truncated graph never gives `Proven`. The report says the graph was truncated and the violation found in the explored part. The timed check reports such a hit as `TIMED_CONFIRMED`.
- **Route B is much faster on join-heavy nets (all languages, [VER-012]).** A join produced one successor per enabling name and then merged them all into one class, which made the build roughly quadratic in the class count. It now produces one successor per distinct kind of name. On PNID Fig. 11(b) in TypeScript, 8 000 classes take 0.49 s instead of 14.5 s, and 100 000 classes about 19 s instead of about 35 minutes. Classes and verdicts are unchanged; only duplicate parallel edges are gone.
- **Route B stops at the first safety violation (all languages, [VER-012]).** For `placeBound`, `branchPlaceBound`, `unreachable` and `mutualExclusion`, Route B now checks each class as it finds it and stops at the first one that violates the property, instead of filling the class budget and checking afterwards. Verdict, route and witness are the same; only the time changes. PNID Fig. 11(b), `placeBound(order_clerk, 2)` at the default budget, took 1.8 s and now answers after a handful of classes. The report says `Route B stopped at the first violating class after N classes (VER-012).` in place of the truncation note. Deadlock-style properties explore as before.

### Fixed

- **The TypeScript state-class graphs missed an environment place named by a second `Place` object ([VER-006], [NU-050], [MOD-051]).** A TypeScript place is identified by its name, so `place('E')` and `environmentPlace('E').place` are the same place. The state-class graph and Route B's name-partition graph compared the objects instead, so an arc that named a different `E` object than the one registered as an environment place read `E` as an ordinary empty place and never fired from it. That gave a wrong `Proven`:

  ```ts
  const envE = environmentPlace<string>('E');
  // t: place('E') -> out, beside a declared mint and a ν-join, so Route B decides it.
  await SmtVerifier.forNet(net).environmentPlaces(envE).mintTransitions('mint')
    .property(unreachable(new Set([place('out')]))).verify();
  // was Proven (nu-scg); now Violated: inject(E), t
  ```

  `SubnetDef.verify` hit this on its own: it registers each input port as `environmentPlace('harness_in_<port>')` and binds the port to another object of that name, so a ν subnet verified on Route B never received any input and every safety property came back `Proven`. `StateClassGraph.build` and `TimePetriNetAnalyzer` had the same fault. All three now match environment places by name. `SubnetDef.builder().build()` and `SubnetDef.fromNet` also compared port places by object, and rejected a port whose place was another object of a body place as "not in the body"; they now compare names. The verification statistics count a place once when the net holds two objects of it. The flat encoders, the other verifier declarations and the open-net verifier already compared names, and Java and Rust were not affected.
- **Every route proved properties the executor breaks while an action is in flight (all languages, [VER-004]). Potential break.** The verifier read each firing as one step. The executor consumes a firing's inputs when the action starts and deposits the outputs when it completes, and fires other transitions in between. When one of those tests an output of the running transition with an inhibitor, reset or drain (`all`, `atLeast`), it sees the place emptier than any one-step order leaves it. The usual one-at-a-time guard shows it:

  ```rust
  // start: req -> busy, inhibitor(busy), async action, two tokens on req.
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::place_bound("busy", 1)).verify();
  // was Proven (enumeration and state equation alike); now Violated:
  // start, start, complete:start, complete:start
  ```

  The Rust executor runs that trace: it starts `start` again while the first action is in flight. The Java and TypeScript executors never start a transition again while it is in flight, so on them this trace is a false alarm. The model allows the restart because that is sound for all three executors, and the report says when a counterexample relies on it:

  ```
  NOTE (CONC-002): the counterexample starts 'start' again while its earlier firing is still in flight (inflight:start marked). The Rust executor starts a transition again while its action runs; the Java and TypeScript executors never do, so on them this counterexample may be a false alarm.
  ```

  The guard fails on every executor once two transitions share it: `start1` and `start2`, both inhibited by `busy`, both start before either deposits.

  The same happened with `t: p -> p` in flight and `u: q + inhibitor(p) -> r` (`Unreachable(r)` was proven, the executor marks `r`), and with `u` resetting or draining `p` instead. A synchronous action is not safe either: a drain later in the same firing pass does not see its deposit ([EXEC-003] AC5), so the reset and drain cases happen without any `await`. Each transition whose output some transition tests that way, or that marks a terminal place, is now verified in two steps: the transition itself, whose only output is `inflight:<name>`, and an immediate `complete:<name>` that deposits its outputs. In a counterexample, `t` then means the action started and consumed its inputs, and `complete:t` means it finished and deposited. The report names the split transitions: `In-flight actions (VER-004): start is verified in two steps, ...`. Every route sees the split net, the open-net verifier and the time Petri net analyzer included; an arrival or an open-net environment transition stays one step. The analyzer reports the branches of a split XOR transition, and the transitions its liveness check expects, under the caller's names, never as `complete:t`. To build a state-class graph of your own on the model the verifier uses, split first: `InFlight.split(net, coloured, environment)` in Java, `splitInFlight(net)` in TypeScript, `in_flight::split_in_flight(&net, &coloured, &environment)` in Rust. A net where no transition tests another's output that way verifies and scripts exactly as before. Among the shared fixtures only `terminal-fork-in-flight-proven` changes: its `finish` marks the terminal, so its scripts gained `inflight:finish` and `complete:finish`, and it is still proven.

  A transition the split would have to cut but cannot is refused with `Unknown` on every route, naming it: a ν-join, a writer into a match key, relay target or carrier, and a `Timeout` that forwards an `exactly(n)`, `all` or `atLeast` input. To keep the old reading, opt out; the report then says the verdict assumes atomic firings:

  ```rust
  SmtVerifier::for_net(&net).assume_atomic_firing(true)                    // Rust
  OpenNetOptions::default().with_assume_atomic_firing(true)
  ```
  ```java
  SmtVerifier.forNet(net).assumeAtomicFiring(true)                         // Java
  OpenNetOptions.DEFAULT.withAssumeAtomicFiring(true)
  ```
  ```ts
  SmtVerifier.forNet(net).assumeAtomicFiring(true)                         // TypeScript
  verifyOpenNet(net, contract, { assumeAtomicFiring: true })
  ```
  ```python
  lp.verify(net, prop, assume_atomic_firing=True)   # also verify_subnet, verify_open_net, encode_smt_scripts
  ```

  Java's `OpenNetOptions` record gained the component `assumeAtomicFiring`; its five-argument constructor keeps compiling. In Rust and Python, tokens an action publishes early with `ctx.flush()` are not modelled for a split transition, and the report of every split verdict says so.

  **A terminal stop abandons an action in flight, and a lower bound now sees it ([EXEC-042]).** A terminal place ends the run without waiting for the actions still running, so their outputs never land. Every other quiescence property is unaffected, since a terminal excuses the marking it ends in and missing tokens only help an upper bound. A lower bound could be proved wrongly:

  ```ts
  // t: a -> ok with a 100 ms action; f: s -> done with a 10 ms action; done is terminal.
  await SmtVerifier.forNet(net).initialMarking(m => m.tokens(a, 1).tokens(s, 1))
    .property(quiescentCount([a, ok], 1, 1)).verify();
  // was Proven; now Violated. The executor stops at done with a = ok = 0.
  ```

  When a `quiescentCount` has a lower bound above 0 and the net has a terminal place the property does not list in `waivedBy`, every transition that deposits into a counted or waiver place is split too, and the report says why. With `done` in `waivedBy` the bound is waived where the run stops, nothing more is split, and the example is `Proven`.
- **The ν routes read any producer of a match key as a fresh-name mint (all languages, [NU-010], [NU-050]). Potential break.** Route A and Route B gave a globally fresh name to every write into a coloured place (a match key, carrier or relay target) by a transition that consumes none. Nothing checked that the action mints: the stock `fork()` copies its input, and an action that copies a correlation id out of its payload is routine. Two such copies of one id join at run time and never in the analysis:

  ```rust
  // mA: S1 -> A and mB: S2 -> B, both fork(); J joins A and B by name into DONE.
  // The executor, from S1 = S2 = "order-7", ends at DONE = 1.
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::place_bound("DONE", 0)).verify();
  // was Proven (Route B); now Unknown: off the ν routes, a budget-less ν-net is not decided
  ```

  A transition is now read as a mint only when it is declared: named with the new verifier option, or consuming a declared budget place, whose token is what a fork consumes when it mints ([NU-040]). A declared mint promises that its action writes a name it minted with `fresh_name` into every coloured place it writes. An undeclared producer keeps the net off both ν routes. Nets whose mints consume a declared budget place, the idiom of [NU-040], keep their verdicts; a budget-less net that Route B used to decide needs the declaration:

  ```rust
  SmtVerifier::for_net(&net).mint_transition("fork")                       // Rust
  ```
  ```java
  SmtVerifier.forNet(net).mintTransitions("fork")                          // Java, also Transition...
  ```
  ```ts
  SmtVerifier.forNet(net).mintTransitions('fork')                          // TypeScript, also Transition
  ```
  ```python
  lp.verify(net, prop, mint_transitions=["fork"])   # also verify_subnet, verify_open_net, encode_smt_scripts
  ```

  A name that is not a transition of the net is rejected at every entry point with `declared mint transition 'x' not in the net (NU-010)`: Java throws where the mint is declared, the open-net hook included; TypeScript throws where it is declared on a verifier, and `verifyOpenNet` answers `Unknown`; Rust answers `Unknown` from `verify()` and `verify_open_net`, and `encode_scripts()` panics; Python answers `Unknown` from `verify` and `verify_open_net` and raises `ValueError` from `encode_smt_scripts`. When Route B declines a net only because a producer is undeclared, the report names it and points at the declaration:

  ```
  ν-net Route B declined: 'mA', 'mB' write a coloured place without consuming one and are not declared to mint (NU-010); if the action writes a name minted with fresh_name, declare them with mint_transitions.
  ```

  Java and TypeScript spell the option `mintTransitions`. The report of a ν verdict now names what it assumes: `Mint contract (NU-010) assumed for mA, mB: each writes a freshly minted name into every coloured place it writes.`, and for EXTENDED consumers `Relay contract (NU-051) assumed for ...`. A subnet's relay that BASE used to read as a fresh mint, and so prove a bound it violates, is no longer read so (the MOD-051 AC7 tests of every language now assert `not Proven` for BASE). The shared fixtures gained an optional `mintTransitions` field, and Rust's `name_coloured_encoder::build_plan`, `nu_scg_verifier::verify_via_name_scg` and `verify_via_name_scg_reaping` take the declared mints (`name_fragment::declared_mints`) where they took the budget places or nothing. Java's `NameFragment.classify` takes them as a fourth argument, and its one- and three-argument forms are gone; TypeScript's `classify` and `buildColouredPlan` likewise. **Java's `NameColouredEncoder.buildPlan` keeps its signature, but its fourth argument changed meaning**: the `Set<String>` that held budget place names now holds the declared mints (`NameFragment.declaredMints(net, budgetPlaces, explicit)` computes them). Code that still passes budget places compiles and reads no transition as a mint. `ColouredPlan` gains `mints()` and `relays()` in Java and Rust, and `NameFragment` in Java gains `mints()`, `relays()`, `declaredMints`, `unknownMintReason`, `undeclaredMints` and `undeclaredMintsPointer`.
- **A timeout write into a match key was read as a fresh mint or a relay (all languages, [IO-013], [IO-014], [NU-051]).** When a transition's `Timeout` fires, the executor writes the timeout child's places itself: a `forwardInput` copies the consumed token, name included, and an `Out.place` writes a unit token that has no name. Both routes read such a write as the action's, so a timeout that forwards a request into a join key counted as a fresh name even with the transition declared:

  ```rust
  // t1: budget, reqA -> xor(okA, timeout(20, forward_input(reqA, a))); t2 the same into b;
  // join: a, b -> done by name. From reqA = reqB = "x" both actions time out and done = 1.
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::place_bound("done", 0))
      .budget_places(["budget".to_string()]).verify();
  // was Proven (Route A, name-coloured); now Violated from the name-blind over-approximation
  ```

  A transition whose timeout writes a coloured place is now never a mint, and an EXTENDED coloured consumer is a relay on timeout only when it forwards the coloured input it consumed. Any other coloured timeout write keeps the net off both ν routes. Nets whose timeouts write no coloured place are unchanged.
- **Route A lost track of a coloured consumer that relays into its own input (all languages, [NU-053]).** A rule updates each column once, and the consumer's rule wrote `a - 1` and then `a + 1` for the same column, keeping only `a + 1`. Under any law that weights `a` the rule could never fire:

  ```rust
  // EXTENDED. mint: budget -> a, b (one fresh name); spin: a, tick -> a, tock; join: a, b -> done
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::place_bound("tock", 0))
      .budget_places(["budget".to_string()]).fragment_mode(FragmentMode::Extended).verify();
  // was Proven (name-coloured); now Violated, as the executor reaches tock = 1
  ```

  The self-loop column now keeps its `>= 1` guard and is carried over unchanged, as a join's key that is also a relay target already was. The scripts of every other net are unchanged, and a second write to one column now fails an assertion instead of passing silently.
- **Route A's report claimed more than it proves (all languages, [NU-050], [NU-053]).** It printed `ν-encoding: name-coloured (exact within budget k=...)` and a note calling the verdict "sound and complete within the budget bound". `k` is the colour-slot bound of a covering P-semiflow, not the budget, and the soundness holds only while the declared mints and relays keep their contracts. The line now reads `ν-encoding: name-coloured (colour-slot bound k=...; N coloured place(s))`, followed by the contract lines, and the note says the encoding rules out counterexamples that equate two different names and assumes the contracts named above. Code that matched the old text must match the new one.
- **Route B could prove a marking property that a late executor violates (all languages, [VER-002], [TIME-006], [TIME-013]).** Route B keeps timing, and it built its graph under strong semantics for `placeBound`, `unreachable` and `mutualExclusion`: every transition fired by its latest bound. An executor that runs late does not. It reaps a `deadline` or `window` transition and fires the others later, and it fires an `exact` transition after its target (TIME-006 enforces `exact` softly). Two transitions racing for one token show it:

  ```rust
  // t1: p -> a at deadline(5) (or window(3, 5), or exact(5)); t2: p -> b at delayed(10);
  // a same-mint fork/join beside them, so the query runs on Route B; M0 = {p: 1, source: 1}
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::unreachable(vec!["b".into()])).verify();
  // was Proven (NuScg); now Violated, trace [.., t2]
  // Note: the latest bound of t1 was lifted, so the graph holds the runs of a late executor ...
  ```

  Route B now drops the latest bound of every `deadline`, `window` and `exact` transition for every property, not only for the quiescence properties and not only for `deadline` / `window`: `deadline(d)` is read as `immediate()`, `window(e, l)` as `delayed(e)` and `exact(a)` as `delayed(a)`. Its report names the transitions whose bound it dropped. `assumeNoReaping(true)` (`assume_no_reaping=True`) keeps the strong graph and says the verdict assumes an on-time executor; on a ν-net an `exact` transition alone now brings that line. **A net timed only with `immediate` and `delayed` is unchanged**, byte for byte.

  On Route B, `assumeNoReaping` assumes one thing more: Route B reads each firing as one instant step, so it gives an action no duration. An action that runs past a latest bound lets other transitions fire before its outputs land, and the strong graph cannot see that. The report of such a Route B verdict now says so, and a closed graph there is called exact only for an on-time executor whose actions take no time, where it used to say "sound AND complete":

  ```rust
  // t: a -> p at deadline(20) with a 150 ms action; h: p + b -> ok at deadline(20);
  // v: b -> bad at delayed(60); a declared ν pair beside them. The executor marks bad.
  SmtVerifier::for_net(&net).initial_marking(m0).mint_transition("MINT")
      .property(SmtProperty::unreachable(vec!["bad".into()])).assume_no_reaping(true).verify();
  // Proven, with: "ASSUMPTION: no transition is reaped (the assume-no-reaping option), none fires
  //   after its latest bound, and an action takes no time, i.e. an on-time executor with atomic firings. ..."
  // Without assume_no_reaping: Violated.
  ``` The flat and open-net graph routes are untimed and were not affected.
- **Route B gave a ν-join a clock while its inputs shared no name (all languages, [NU-020], [NU-050], [TIME-012]).** The executor enables a join only while one name is present in every correlated input. Route B clocked it as soon as the counts allowed, so the join's latest bound held back every other firing, and its clock ran from the wrong moment:

  ```rust
  // forkA: sourceA -> branchA and forkB: sourceB -> branchB mint one name each, deadline(1);
  // join matches branchA and branchB on the name, window(0, 5); watchdog: W -> BAD, delayed(10)
  SmtVerifier::for_net(&net).initial_marking(m0).property(SmtProperty::unreachable(vec!["BAD".into()]))
      .assume_no_reaping(true).verify();
  // was Proven (NuScg); now Violated, trace [.., watchdog]. The executor marks BAD at 10 ms.
  ```

  A join now holds a clock in Route B only while it has a binding. A firing that takes the bound name out of a correlated input restarts the join's clock even when the input still holds tokens, as the executor does, and a join whose inputs come to share a name starts a fresh clock then. With the latest bounds relaxed for a late executor (the default) the example above was already `Violated`; the clock start still moved. Untimed nets and nets without a ν-join are unchanged.
- **A match could key one place twice (all languages, [NU-020]). Potential break.** `MatchSpec.builder().key(a, f).key(a, f)` was accepted. Route B then removed the matched name from `a` twice where the executor takes one token, and could prove a reachable place unreachable. Building such a match now fails, and so does building a transition whose match keys one place twice through any other path (Rust `MatchSpec::from_keys`, a composition remap in Java, a `{ keys }` literal in TypeScript): `IllegalArgumentException` in Java, `Error` in TypeScript, a panic in Rust and `ValueError` from Python's `match_spec`. The message reads `MatchSpec correlates input place 'a' twice`. Set the count with the input's cardinality instead, for example `exactly(2, a)`.
- **An input that requires no token could be built (Rust and TypeScript, [IO-002], [IO-004]). Potential break.** `exactly(0, p)` and `at_least(0, p)` were rejected, but `In::Exactly { count: 0 }` (a public Rust variant) and the TypeScript literal `{ type: 'exactly', place, count: 0 }` were not. On a join key, Route B read such an input as always satisfied and proved `DeadlockFree` for a join the executor never fires. Building the transition now rejects an input whose count or minimum is below 1 (`input 'B' of transition 'join' requires 0 tokens`). Java's `In` records and Python's `exactly` / `at_least` already rejected it.
- **`delayed(after)` accepted a delay past the maximum duration (all languages, [TIME-001], [VER-023]). Potential break.** `delayed(after)` has the interval `[after, MAX_DURATION]`, so a delay above `MAX_DURATION` (about 100 years) made it empty. The state-class graph then closed after one class: the timed check of [VER-023] called a real counterexample `SPURIOUS_UNDER_TIMING` and reported a timed deadlock the net does not have. `delayed`, `window` and `exact` now reject an earliest bound above the maximum duration at construction, as they reject a negative one: `IllegalArgumentException` in Java, `Error` in TypeScript, a panic in Rust and `ValueError` in Python (`Delay must be at most MAX_DURATION_MS ...`). `window` and `exact` follow because Route B reads them as `delayed(earliest)` once it drops the latest bound.

  A timing written out without a factory skipped these checks in Rust and TypeScript, whose variants are public. The transition builder now runs the factory's check again when it builds the transition and fails with the same message (Java's timing records already check in their constructors):

  ```rust
  // Built, and reached the verifier: a wrong SPURIOUS_UNDER_TIMING on Unreachable(b).
  Transition::builder("t").timing(Timing::Delayed { after_ms: MAX_DURATION_MS + 1 })...build();
  // now panics: Delay must be at most MAX_DURATION_MS (3153600000000): 3153600000001
  ```
  ```ts
  Transition.builder('t').timing({ type: 'window', earliestMs: 5, latestMs: 3 }).build();
  // now throws: Latest (3) must be >= earliest (5)
  ```

  A Rust `Timing::Window` with its earliest bound above the maximum also made the verifier panic inside `reaping::relax_late`, which rebuilds the window as `delayed(earliest)`; such a net can no longer be built. `Timing::Deadline { by_ms: 0 }` is rejected the same way ([TIME-001] AC5). Python builds timings only through the factories and was not affected.
- **The timed check's `SPURIOUS_UNDER_TIMING` now says what it assumes (all languages, [VER-023]).** The timed graph fires every transition by its latest bound and gives an action no duration, so its claim does not cover a late executor or a long action. On `t1: p -> a` at `window(3, 5)`, `t2: p -> b` at `delayed(10)`, `unreachable(b)` is `SPURIOUS_UNDER_TIMING`, yet an executor blocked past 5 ms reaps `t1` and marks `b`. The verdict already stayed `Violated`; the report now adds `The timed claim assumes an on-time executor with atomic firings: ...`.
- **A stray initial token could make `deadlockFree` `Proven`, depending on the class budget (all languages, [VER-001], [CORE-072]).** An initial marking may put tokens on a place the net does not declare. The executor keeps them, inert, and the enumeration route saw them, but the SMT pipeline built its place list from the net alone and dropped them. So the same question got two answers:

  ```ts
  // t: c -> d, sink d; `a` is on no arc and not declared
  const v = () => SmtVerifier.forNet(net).initialMarking(m => m.tokens(a, 1))
    .sinkPlaces(d).property(deadlockFree());
  await v().verify();                           // Violated (enumeration)
  await v().enumerationMaxClasses(0).verify();  // was Proven (SMT), now Violated
  ```

  Every such place is now part of the verified net, as a place with no arcs, after the declared places in the order the marking lists them. Every route sees it: `deadlockFree` counts its token as stranded, `placeBound` counts it, and it is its own P-invariant. A property may now name a place that the initial marking marks even if the net does not declare it; one naming a place that is neither declared nor marked is still refused. Nets whose marking names only declared places get the same verdicts and scripts as before.
- **A timeout that forwards several tokens could make a bound `Proven` (all languages, [IO-014], [VER-001]).** When a transition's `Timeout` fires, a `forwardInput(from, to)` puts one token in `to` for every token the firing consumed from `from`. Every analysis put one, so a net whose timeout forwards an `exactly(n)` batch was verified against a net that cannot reach what the executor reaches:

  ```ts
  // t: exactly(2, a) -> xor(c, timeout(50, forwardInput(a, b))), M0 = {a: 2}; the executor ends at b = 2
  await SmtVerifier.forNet(net).initialMarking(m => m.tokens(a, 2))
    .property(placeBound(b, 1)).verify();
  // was Proven (linear bound, state-equation phase, IC3/PDR and enumeration alike)
  // now Violated, trace [t_b2] ending at {b: 2}
  ```

  The analyses now expand a transition into the branches its action may write, one token per place as before, followed by the **timeout outcome** when it deposits differently: the timeout child's places only, and a forward's full batch. The flat net, the state-class graph and Route B read this one expansion, so every route agrees. Two more kinds of net see new behaviour. A `Timeout` with a sibling, as in `and(c, timeout(50, d))`, now also explores the timed-out firing that deposits `d` alone, which is what the executor does. A transition that gains a timeout row is named `t_b0`, `t_b1`, … in traces and SMT scripts. Nets whose timeout outcome equals one of their branches get the same rows and scripts as before. The expansion is public in Java as `org.libpetri.analysis.BranchOutcomes` and in Rust as `branch_outcomes`.

  A forward from an `all(...)` or `atLeast(n, ...)` input deposits however many tokens the firing drained, a transfer. The state-space enumeration and Route B count that batch from the marking each firing drains, exactly as the executor does, and decide such a net:

  ```ts
  // t: all(a) -> xor(c, timeout(50, forwardInput(a, b))), M0 = {a: 2}
  const v = (p: SmtProperty) =>
    SmtVerifier.forNet(net).initialMarking(m => m.tokens(a, 2)).property(p);
  await v(placeBound(b, 1)).verify();   // Violated (enumeration), trace [t] ending at {b: 2}
  await v(placeBound(b, 2)).verify();   // Proven (enumeration)
  ```

  **Potential break:** no flat encoding can express the drained count, so when the enumeration does not decide (off, truncated, a timed net, environment places) the routes that read the flat net (the structural check, P-invariants, the linear bound, the state-equation and firing-bound phases, IC3/PDR and Route A) answer `Unknown`, with route unavailable: `transition 't' forwards its All/AtLeast input 'a' to 'b' on timeout, which deposits one token per token drained (IO-014), a marking-dependent count the flat encodings cannot express; refusing to certify on the linear routes (the state-space graphs decide it exactly: VER-017 enumeration, Route B)`. The open-net firing bound refuses the same way. On the 305-net conformance corpus (see Lean below) the enumeration route now decides every one of the 263 queries where the Lean reference decides and it used to answer `Unknown`.
- **A mutual exclusion over three or more places meant different things on different routes (Rust, Python, [VER-002]).** `mutual_exclusion` takes a list. The SMT encoder read it as "every listed place marked", the enumeration as "two of them marked", so a net marking two of three places was `Violated` at the default budget and `Proven` with the enumeration off. The property is now pairwise on every route, violated as soon as any two listed places are marked at once:

  ```rust
  // t: s -> a + b, c never marked, M0 = {s: 1}
  let me = SmtProperty::mutual_exclusion(vec!["c".into(), "a".into(), "b".into()]);
  // was Proven with enumeration_max_classes(0) (SMT: "all three marked" is unreachable)
  // now Violated on every route, trace [t]
  ```

  Two places mean what they always did, with the same scripts. A place listed twice pairs with itself, so any token there violates, as `MutualExclusion(p, p)` does in Java and TypeScript; one entry is never violated. The linear bound proves a longer list pair by pair. Java and TypeScript keep their two-place `mutualExclusion(p1, p2)`.
- **A fixpoint-query `Violated` at the initial marking carried no trace (all languages, [VER-003]).** When the initial marking already violated the property, IC3/PDR's refutation had no step to decode, and the verdict came back with no counterexample at all, which no one could replay (29 queries of the conformance corpus). It now carries the empty firing sequence: one marking, the initial one, no transition, `counterexampleConfirmed` `true`, and the report line `Counterexample: the initial marking violates the property (empty firing sequence)`, whether or not the counterexample replay is on.
- **A net with no transition could be proven deadlock-free (all languages, [VER-020]).** Commoner's condition holds vacuously on a net without transitions: each marked place is a siphon and is its own marked trap. So a net with one place `a` and no transition, from `{a: 1}`, came back `Proven` from the structural route for `deadlockFree` once the enumeration was off (`enumerationMaxClasses(0)`), although it is quiescent from the start with a stranded token. The structural check now never answers for a net with no transition, and the verdict is `Violated`.
- **Java: one `SmtVerifier` can now run `verify()` on several threads at once ([VER-013]).** The total budget's deadline and the running route were instance fields, so two concurrent calls on one verifier read each other's deadline and could fail with a `NullPointerException`. Both are now per call.
- **ν verification: trivially true bounds no longer time out (all languages, [VER-015], [NU-053]).** On a ν-net with a declared budget, the name-coloured encoding went straight to IC3 over its colour slots, often two to four times the budget, and skipped the linear state-equation bound. The bound reads the net name-blind, which only over-approximates, so its `Proven` holds on ν-nets too; it now runs first, and anything it cannot prove goes to the coloured query as before. On six PNID nets, `placeBound(X, 1000)` under a budget of 2 was `Unknown` after about 8 s and is now `Proven` (structural) in about 12 ms. `encodeScripts()` now returns the `bound` script for these nets too.
- **Python: a witness now starts in the order you listed `initial_marking`.** `verify()` and `encode_smt_scripts()` read the dict through a hash map, so the first state of a counterexample trace listed its places in an order that changed from call to call. The dict is now read in insertion order, with or without a cache. A key that is neither a `Place` nor a place name, or a count that is not a non-negative int, raises `TypeError`.
- **Java: `PetriNet.places()` now includes places that only a reset arc touches.** `PetriNet.Builder.transition(...)` collected a transition's input, output, read and inhibitor places but not its reset places, so a place only ever reset was missing from `places()` and from everything that reads it. TypeScript and Rust already included it.
- **Rust: a `Violated` from the fixpoint query now carries the untimed warning.** Java and TypeScript ended such a report with `WARNING: This counterexample is in UNTIMED semantics.`; the Rust (and so Python) horn path printed nothing. It now prints the same two lines.
- **The state-space cache let a graph of the atomic net answer for the split one (all languages, [VER-017], [VER-004]).** The cache keyed an entry on the net as the caller passed it, before the in-flight split. A query with `assume_atomic_firing` built its graph from the atomic net, and a later query on the same net and marking without it reused that graph instead of the split net's. With `t: p0 -> p1` and `u: q -> r` inhibited by `p0` and `p1`, from `{p0, q}`, `Unreachable(r)` is `Violated` (the executor fires `u` while `t` is in flight), but after an atomic query it came back `Proven` from the cache. The other order returned the split net's `Violated` for the atomic query. The key now covers the split: Rust fingerprints the net after the split, and Java and TypeScript add the list of transitions the split rewrote to the key. A net the split does not rewrite, or a cache used with one mode only, hits exactly as before.

- **A join whose timeout wrote a relay target without its key was proved (all languages, [NU-054]).** The executor checks every token a join deposits in a relay target, timeout branches included. A timeout that writes a unit token there (`Out.place` under `Timeout`), or forwards an input that is not a match key, fails the firing and deposits nothing. Route B and Route A still read that branch as relaying the matched name, so a later join fired in the graph and not at run time:

  ```rust
  // fork: S -> A, B, D (mint). j1 on A, B relays to C, output xor(C, timeout(10, C)).
  // j2 on C, D -> done. When j1 times out the executor fails the firing and D is stranded.
  SmtVerifier::for_net(&net).budget_places(["S".into()]).sink_places(["done".into()])
      .property(SmtProperty::DeadlockFree).verify();
  // was Proven (Route B); now Unknown, both ν routes decline the net
  ```

  Both ν routes now decline a join whose timeout writes a relay target by anything other than a forward of one of its match keys, the same rule the coloured consumer and the declared mint already follow. `timeout(forwardInput(A, C))` carries the matched name and is still decided.

- **`Bounded(k)` answered for nets outside its premises (all languages, [VER-006]). Potential break.** Every route reads a `Bounded(k)` environment place as a source that holds at most `k`. The flat encoding caps each successor there at `k`, the state-class graphs enable an environment input exactly when it demands at most `k`, and the quiescence clause calls a larger demand permanently disabled. That is the executor only when no transition deposits into an environment place and the initial marking holds at most `k` on each one. Nothing checked either, so a net outside them got a wrong `Proven` or a spurious `Violated`:

  ```rust
  // t0: a -> E, t1: exactly(2, E) -> out, E registered, Bounded(1), M0 = {a: 2}.
  // The executor fires t0 twice, then t1, and marks out.
  SmtVerifier::for_net(&net).initial_marking(m0)
      .environment_places(vec!["E".into()])
      .environment_mode(EnvironmentAnalysisMode::Bounded { max_tokens: 1 })
      .property(SmtProperty::place_bound("out", 0)).verify();
  // was Proven (IC3/PDR, and on Route B with a ν-join beside it); now Unknown:
  // environment place 'E' is outside the Bounded(1) premises (VER-006 AC3): transition 't0' deposits into it. ...
  ```

  The verifier now checks both premises before any route and returns `Unknown` naming the place when one fails: `the initial marking holds 2 tokens there, more than 1`, or `transition 't0' deposits into it` (the first depositing transition in code-point order, named as you wrote it even when the in-flight split made `complete:t0` the depositor). An initial count above `k` also made `DeadlockFree` a spurious `Violated`; it is `Unknown` now. Nets within the premises keep their verdicts and scripts. To analyse a net that deposits into a source place, register a different place as the environment place, or use `Arrivals(k)`, which rewrites the net and has no such premise. `SubnetDef.verify` and Python's `verify` go through the same check. Open-net verification ([VER-022]) registers no environment places and is unaffected.

### Lean

`lean/` now builds on Mathlib. CI fetches the cached oleans of the imported modules only and never builds Mathlib. New files under `Libpetri/Novel/` prove properties of models of the shipped Rust functions, each pinned by the fidelity check so a change to the Rust fails CI until the model is re-read: the enumeration route decides exactly (`net_enumeration_exact`, [VER-017], assuming the untimed successor step is the CHC firing rule and the class key is marking equality) and every class it discovers is reachable whether or not the graph closed (`run_reach`, `build_reach`), which is what lets a truncated graph report a violation from its explored part (see Changed), Commoner's theorem for ordinary nets with the arc-weight and marked-trap conditions shown necessary (`commoner`, [VER-020]), exact DBM emptiness detection (`empty_iff_flagged`, [VER-011]), reset-arc semantics (`reset_arc_semantics`, [CORE-034]), `canonical_key` as a complete orbit invariant, and soundness of the Farkas semiflow enumeration. `spec/coverage-matrix.md` lists which requirements now carry a proof fragment. `scripts/lean-fidelity-check.py` now scans the subdirectories of `Libpetri/` too; before, citations from `Novel/` and `Refinement/` went unchecked. The check pins 229 Rust items and has tests of its own (`python3 -m unittest scripts/test_lean_fidelity_check.py`), which CI runs before it.

**A verified reference and a conformance corpus.** `lean/Libpetri/Reference/` is an executable reference (`lake exe reference`) written from the spec's firing rules alone. It is proved to explore exactly the reachable markings of the untimed net (`explored_eq_reachable`) and to decide each property by its meaning (`verdict_proven_iff`, `verdict_violated_run`). It writes the expected verdicts of a corpus of 305 nets under `spec/verification-fixtures/conformance/`, generated nets and named regression cases. A new CI job, `conformance`, builds the reference, re-derives every expected verdict, and then runs the Rust, Java, TypeScript and Python verifiers over the corpus on every route. No language may answer `Proven` where the reference says `Violated`, and every trace a language reports must replay under the reference's firing rule. Each runner checks the corpus twice. The first pass sets `assumeAtomicFiring`, since the reference fires atomically, and applies every rule. The second keeps the default in-flight split and checks that no `Proven` contradicts the reference; a trace through `inflight:` / `complete:` steps is replayed on the split net, since the reference has no such steps.

**Models of the new verifier behaviour.** The routes this release changes have Lean models too, each pinned the same way: Route A (`routeA_safety_sound`, `routeA_quiescence_sound`) and Route B (`routeB_untimed_safety_sound`, `routeB_untimed_quiescence_sound`) with the refusals that keep them sound (`copyingMint_refused`, `dupKey_refused`), reap-aware quiescence (`rest_sound`, `reap_aware_ac3`), the in-flight split (`split_covers_executor`, `split_safety_sound`, `split_stop_sound`, and `quiescent_count_stop_sound` for the lower bound beside a terminal), the terminal rewrite (`terminal_rewrite_exact`), the `Bounded(k)` premises (`bounded_initial_overflow_wrong_proven`, `bounded_producer_overflow_wrong_proven` show what goes wrong without them), the siphon search behind the structural check (`structural_check_sound`), and the firing bound. `Priority.lean` shows the conflict pruner's in-flight guard is needed (`inFlight_guard_is_necessary`). Three gaps remain, and the modules name them: conflict pruning on the split net is argued in the Rust source but not proved, since the modelled step relation has no priorities; the split is untimed, so Route B with actions that take time is not modelled; and `ctx.flush()` is not modelled.

The three verification fixes above are covered too. `Novel/TransferRows.lean` proves that the graph routes' marking-dependent rows are exactly what the executor deposits, drained forwards included (`transfer_step_simulated`), and that a closed enumeration's `Proven` over them holds for every concrete run (`transfer_enumeration_sound`). That is the coverage the fixed-row results lacked for `all` / `atLeast` forwards. The pairwise `MutualExclusion` term is exact on covered markings for lists of any length (`pairMarkedBad_iff` in `Novel/Seam/Bad.lean`, over `Novel/Pairwise.lean`), and the linear bound's pair-by-pair proof is sound (`pairwise_linear_bound_sound`). The reference takes a pairwise `mutual-exclusion` over two or more places, and the corpus has two regression nets (`bug-mutex-pairwise`, `bug-drained-forward`); Java and TypeScript skip the three-place properties their two-place API cannot state, and every runner now fails a `Violated` without a trace.

The [interactive proof graph](https://libpetri.org/proof-graph/) shows, per requirement, which declarations each proof depends on. `scripts/regen-proof-graph.sh` regenerates it, and CI fails when it is stale.

## Java 7.0.0 / TypeScript 7.0.0 / Rust 8.0.0 / Python 6.1.0 — 2026-09-25

### Breaking

- **Java: `TerminationReason` gains `TERMINAL`; TypeScript: `NodeCategory` gains `'terminal'` ([EXEC-042]).** An exhaustive `switch` over either needs the new case.
- **Rust: `ExecutorBackend` gains a required `terminal_reached()` method.** Only code that implements its own executor backend is affected. `run_sync` and `run_async` keep their return types.
- **Rust: `structural_check` takes the initial marking.** `structural_check(flat, initial: &MarkingState)`: Commoner's condition needs each minimal siphon's trap marked at M0 ([VER-020]). Callers of the free function pass the net's initial marking.

### Added

- **Terminal places: a net can say when it is done (all languages, [EXEC-042]).** Declare a place as terminal, and the run ends the moment it is marked. That includes a net with environment places, which otherwise never quiesces. In-flight actions are abandoned, and anything queued behind the deposit is refused.

  ```java
  var net = PetriNet.builder("order")
      .transition(submit).transition(approve).transition(ship)
      .terminal(DONE)           // the run is over once DONE holds a token
      .build();

  executor.run();
  executor.terminationReason(); // TERMINAL — a completed run, like QUIESCENT
  ```

  The check is strict: once a deposit marks the place, nothing fires, not even a transition already enabled later in the same pass. The verifier applies terminals automatically: each terminal inhibits every transition and excuses the marking it ends in. So `deadlockFree()` proves such a net without any `sinkPlaces`/`sinkPlacesWhen` options. A transition that consumes or reads a terminal place is rejected at build time, and so is a subnet body that declares one. DOT export draws terminal places as heavy double circles.
- **TypeScript, Rust and Python report why a run ended ([EXEC-041] AC3).** A quiesced run is now distinguishable from a terminal, closed or stopped one, as it already was in Java. TypeScript: `executor.terminationReason()`. Rust: `Executor::termination_reason()`, or `run_sync_outcome()` / `run_async_outcome()` returning a `RunOutcome { marking, termination_reason }`. Python: `termination_reason` on the run result and on `ExecutorHandle`.

### Changed

- **Java: reading the marking of a parked executor no longer waits ([ENV-014] AC9).** A `marking()` or `snapshot()` from another thread used to ask the orchestrator for a snapshot and wait for it, up to 2 s. Under a host that owns the wait ([TIME-015]) and holds a lock the orchestrator needs to return — a workflow runtime answering a query, for example — that wait always ran out, and the reader got a stale marking. While the orchestrator is parked, the read is now answered directly and is exact. Monitoring threads polling an idle long-running net no longer wake it either.
- **[TIME-015]: completing an action's future from inside the host wait is now specified.** A host that runs actions itself may complete them inside `awaitWork`. The result is admitted on the next cycle's completion phase, just as an `inject()` from the same place is.

### Fixed

- **ν verification: Route B no longer proves what it cannot see (all languages, [VER-006] AC8).** Under `alwaysAvailable` or `bounded(k)` the name-partition state-class graph keeps an environment place at its initial count, with no injected names. A property naming an environment place, an inhibitor on one, a join keyed on one, or conflict priority on a shared environment input could come back vacuously `Proven`; Route B now returns `Unknown` with the reason, and its quiescence verdicts carry the [VER-006] AC6 vacuity note. Rust state-class graphs now gate read arcs on environment places, and `Bounded(k)` demand (`required ≤ k`), as Java and TypeScript do.
- **ν verification: Route A no longer ignores environment injection (all languages, [VER-006] AC7).** The name-coloured encoding has no injection rule, so on a ν-net with a declared budget and environment places under `alwaysAvailable` or `bounded(k)`, environment places stayed empty and safety queries came back vacuously `Proven`. Route A now declines under injection and the flat encoding, which models it, answers; the report says so.
- **Verification: the structural deadlock shortcut no longer proves dead nets (all languages, [VER-020] AC4).** Commoner's check needs every minimal siphon, each with a trap marked in the initial marking. The siphon search committed to one input per producer (Java, TypeScript: the first; Rust: all of them) and could miss the empty siphon, and Rust never checked the trap was initially marked. `DeadlockFree` with enumeration off (timed nets, `enumerationMaxClasses(0)`, or past the class budget) could then return a structural `Proven` for a net dead at its initial marking. The search now branches on every input, under a 10 000-node budget past which it is inconclusive and the SMT pipeline answers. It runs only for a `DeadlockFree` query it could prove. TypeScript `findMinimalSiphons` returns every minimal siphon and takes an optional node budget.
- **The root `libpetri` npm entry no longer pulls in `node:child_process`.** `SubnetDef.verify()` imported the verifier statically, so every browser bundle of `libpetri` contained the z3 process transport, and the debug-ui crashed on load under the Vite dev server. The verifier now loads on first use.

- **ν verification: a join that consumes a correlated place off-key is no longer proven (all languages, [NU-051] AC7).** A matched transition may consume a place that is another join's key (or a declared carrier) through an input that is not one of its own keys. That input takes the oldest token whatever its name, but the name-aware graph (Route B) removed nothing from it, and the coloured encoding (Route A) forced the join's own colour on it. Both could miss a reachable stranding and report `Proven`. Such nets now fall back to the sound over-approximation in BASE and EXTENDED mode. Non-key inputs on uncorrelated places (budgets, permits) are unaffected.

## Java 6.1.0 / TypeScript 6.1.0 / Rust 7.0.0 / Python 6.0.0 — 2026-09-21

### Breaking

Rust and Python take a major. Java and TypeScript take a minor — nothing you *call* changed shape there — but the first item reaches every language, and the last one reaches you if you implement the executor interface yourself.

**Everyone: minted ν-names changed format ([NU-011]).** `ctx.freshName()` (`fresh_name()` in Rust and Python) used to return `<transition>#<n>`. It now returns `<transition>#<scope>:<n>`, and unless you pin it the scope is random:

```
before   fork#0
now      fork#3f9c2a6e51b04d7f8a1c0e9b7d2f4a61:0
```

If you stored minted names, parse them, or assert on them in a test or a golden event log, this is visible. Names already inside a persisted marking are carried through a restore untouched and still correlate with each other; only *newly minted* names have the new shape. The reason, and how to get reproducible names back, is under "Changed: minted ν-names carry a scope" below.

#### Rust 7.0.0

**`ExecutorOptions` is `#[non_exhaustive]`.** It has gained an option at each of the last three releases, and every one of those broke callers who wrote a struct literal. Construct it from `Default` and the setters, and the next option costs you nothing:

```rust
let options = ExecutorOptions::default()
    .environment_places(["requests"])
    .deadline_tolerance_ms(0.0)
    .clock(Arc::new(ManualClock::new()));
```

Code already using `ExecutorOptions::default()` and assigning fields is unaffected — the fields stay public. Only cross-crate struct-literal syntax (including `..Default::default()`) stops compiling.

**`ExecutorHandle::snapshot()` resolves to a `SnapshotResult`, not a `Marking`.** The marking now arrives with the answer to "may I checkpoint this?":

```rust
let snap = handle.snapshot().expect("executor is running").await?;

// before: snap was a Marking            snap.count("done")
// now:    snap.marking is a MarkingSnapshot, snap.action_in_flight a bool
if snap.is_restore_point() {
    let marking = Marking::from_snapshot(&snap.marking);
}
```

If you drive the signal channel yourself, `ExecutorSignal::Snapshot` carries a `oneshot::Sender<SnapshotResult>` accordingly.

**`NetEvent::MarkingSnapshot.marking` is a `BTreeMap<Arc<str>, usize>`** (was `HashMap`). Constructing the event, or matching it into a typed `HashMap` binding, needs the new type; iterating it is unchanged and now comes out in place-name order.

**`libpetri-debug` swapped its hash maps for ordered ones**, so a debug frame or a session archive written twice from the same data is byte-identical instead of differing per process:

| Item | Was | Now |
|---|---|---|
| `NetEventInfo.details` | `HashMap<String, serde_json::Value>` | `BTreeMap<…>` |
| `DebugResponse::Subscribed.current_marking` | `HashMap<String, Vec<TokenInfo>>` | `BTreeMap<…>` |
| `DebugResponse::MarkingSnapshot.marking` | `HashMap<String, Vec<TokenInfo>>` | `BTreeMap<…>` |
| `ComputedState.marking` | `HashMap<String, Vec<TokenInfo>>` | `BTreeMap<…>` |
| `marking_cache::apply_events(marking, …)` | `&mut HashMap<…>` | `&mut BTreeMap<…>` |

`ComputedState.enabled_transitions` / `in_flight_transitions` and `NetStructure.places` keep their types and are now sorted; session `tags` stay a `HashMap` and serialize in key order. The JSON on the wire has the same shape as before — no archive version change, and a reader still must not depend on JSON key order.

#### Python 6.0.0

**`await handle.snapshot()` returns a `SnapshotResult`, not a `MarkingView`.** What you had before is on `.marking`; what you did not have before is whether it is safe to keep:

```python
snap = await handle.snapshot()

# before (5.0.0)                         # now
snap["done"]                             snap.marking["done"]
lp.run_sync(net, initial=snap)           lp.run_sync(net, initial=snap.marking)   # after checking snap.is_restore_point
```

`SnapshotResult` is a frozen dataclass, not a mapping, so the old forms fail loudly rather than quietly restoring a marking taken mid-action. `snap["done"]` is `TypeError: 'SnapshotResult' object is not subscriptable`. `initial=snap` — on `run_sync`, `start_async` and `run_async` alike — and `MarkingView(snap)` / `MarkingView.from_snapshot(snap)` raise a `TypeError` that says what to write instead: pass `result.marking`, after checking `result.is_restore_point`. It is never unwrapped for you, not even when nothing was in flight; forcing that check is what the type is for. If you call the native extension directly, `_libpetri.ExecutorHandle.snapshot()` now resolves to `{"marking": {...}, "action_in_flight": bool}` instead of the bare place dict.

**`MarkingView.snapshot()` is canonical.** Places come out in ascending code-point order whatever order the view was built in, and a place holding no tokens is **omitted** where it used to appear as `[]`. A restore accepts both forms identically, so stored snapshots keep working; code comparing a snapshot to a literal dict containing empty places does not. `to_dict()` is sorted too and still includes empty places. Iterating the view itself keeps construction order.

**`created_at` is validated, identically whether it goes through `MarkingView(...)` or straight into `initial=`.** Accepted: an integer (anything with `__index__`, so numpy ints work) or an integral float such as `1700000000000.0`, in `0 <= ms < 2**64`. What used to slip through and no longer does:

| Value | 5.0.0 | Now |
|---|---|---|
| `1.5` | view truncated it to `1` | `ValueError` |
| `"3"` | view parsed it | `TypeError` |
| `True` | accepted as `1` | `TypeError` |
| `-1`, `2**64` | view accepted; engine raised `TypeError: must be an int` | `ValueError` in both |
| `nan`, `inf` | leaked `ValueError` / `OverflowError` from `int()` | `ValueError` naming `created_at` |
| `1700000000000.0` | engine raised `TypeError` | accepted in both |

#### Java 6.1.0 / TypeScript 6.1.0 — only if you implement `PetriNetExecutor` yourself

Callers of the two shipped executors have no break. A wrapper, decorator or test double that *implements* the interface must add the members it gained, which is a compile error on a minor and we would rather say so than have you find it:

- **Java**: `TerminationReason terminationReason()` and `SnapshotResult snapshot()`. Both are abstract on purpose — a default could only lie about a run it knows nothing about.
- **TypeScript**: `snapshot(): SnapshotResult` and `injectNoAwait<T>(place, value): void`.

### Added: snapshot a marking, restore it, resume ([CORE-073], [ENV-014])

A marking can now be captured and handed to a new executor in **every** language — it was Rust and Python only. The form is the same everywhere: place **name** → that place's tokens in FIFO order, each token its value and its `created_at`. The engine imposes no codec. Your values stay yours to encode, and a closure or a native handle round-trips in-process untouched.

```ts
// TypeScript
const snap = marking.snapshot();                                  // ReadonlyMap<string, readonly Token[]>
const resumed = new BitmapNetExecutor(net, new Map(), { restore: snap });
```

```java
// Java
Map<String, List<Token<?>>> snap = marking.snapshot();
var resumed = BitmapNetExecutor.builder(net, Map.of()).restore(snap).build();
```

```rust
// Rust — no `restore` option: the restored marking IS the initial marking
let snap: MarkingSnapshot = marking.snapshot();                   // BTreeMap<Arc<str>, Vec<ErasedToken>>
let mut resumed = BitmapNetExecutor::<NoopEventStore>::new(&net, Marking::from_snapshot(&snap), options);
```

```python
# Python — likewise, through `initial=`
snap = marking.snapshot()                                         # {place: [{"value": …, "created_at": …}]}
final = lp.run_sync(net, initial=snap)
```

`PrecompiledNetExecutor` takes the same option / builder call in each language, and the two executors snapshot key for key.

**Java's `Marking.fromSnapshot(snapshot, places)` takes the net's places; nobody else's does.** A snapshot holds names. TypeScript and Rust compare places by name, so a name is enough to rebuild a usable key. Java's `Place` is a record with structural `(name, tokenType)` equality ([MOD-024]), so a place synthesised from a name alone would not equal the net's own place and the restored tokens would land where no transition could see them. Pass `net.places()`; `Builder.restore(snap)` does that for you. The same fact has one hard edge: a Java net that declares two places with one name and different token types cannot be snapshotted or restored — `executor.snapshot()` throws `IllegalStateException` and `restore(…).build()` / `fromSnapshot` throw `IllegalArgumentException`, on your thread, naming the place. Building and running such a net is unchanged.

**Ask a running executor, and check the answer before you persist it.** `snapshot()` on a live executor does not stop the net, and returns the marking *together with* whether it is a restore point — one value, captured at one instant, so you cannot pair a marking with a flag from a different moment:

```ts
const snap = executor.snapshot();                                 // TypeScript
if (isRestorePoint(snap)) await save(JSON.stringify([...snap.marking]));
```

```java
var snap = executor.snapshot();                                   // Java
if (snap.isRestorePoint()) save(snap.marking());
```

```rust
let snap = handle.snapshot().expect("running").await?;            // Rust
if snap.is_restore_point() { save(&snap.marking); }
```

```python
snap = await handle.snapshot()                                    # Python
if snap.is_restore_point:
    save(snap.marking.snapshot())
```

The question reads the same in all four. In TypeScript `SnapshotResult` is a plain `{ marking, actionInFlight }` object, so `isRestorePoint` is a function you import from `libpetri` rather than a method — it is exactly `!result.actionInFlight`.

`actionInFlight` / `action_in_flight` means **work in flight**, and there are two kinds:

- **An action is running.** Its firing already consumed its inputs and its outputs have not landed, so those tokens are in *no* place. Restoring from that marking drops them without a sound — and the link between the action and whatever external work it started is not something a marking can hold at all.
- **An event you injected was accepted but has not reached its place yet.** `inject` told you "accepted"; a checkpoint that omits the token loses an event you were promised. Java and TypeScript fold the pending queue into the flag. In Rust and Python the case cannot arise — injects and snapshot requests travel one FIFO channel, so every event accepted before the request is already *in* the marking.

A `true` is never an error. It is a perfectly good observation for a dashboard or a debugger; for a checkpoint, ask again a little later.

Worth knowing:

- **Clocks do not come back.** `created_at` is restored verbatim and never re-stamped, even under an injected clock — but every transition the restored marking enables starts its timing interval fresh. A `delayed` lower bound is simply re-waited. A `deadline` or `window` **upper** bound gets a fresh full budget, so a timeout the net promised can be missed across a restore. A hard bound that must survive one belongs in the token payload or an action timeout, not in net timing.
- **Restore occasionally, not routinely.** A `delayed(d)` whose clock is restarted more often than every `d` never fires at all. Sound for a suspend boundary or a checkpoint; unsound for a scheduler that parks and resumes as a matter of course.
- **Places come out in ascending code-point order, and empty places are left out** — on every snapshot in all four languages, on both executors, and on the `marking-snapshot` event in Java and TypeScript (Rust, and Python with it, does not emit that event yet). Same marking, same keys, same order, so one codec gives one artefact you can diff, hash or content-address. A restore accepts a place that is absent and one that is present-but-empty as the same thing.
- **In TypeScript, persist the snapshot as an array of entries**, as above: `JSON.stringify([...snap])` out, `new Map(JSON.parse(stored))` back. `Object.fromEntries(snap)` still restores correctly, but a JavaScript object hoists integer-like keys (`'9'`, `'10'`) ahead of everything else, so the stored artefact loses its canonical order — and a place named `__proto__` needs care.
- **JSON session archives and the JSON debug protocol are not canonically ordered**, and their format did not change. A JSON object is an unordered medium. What they now guarantee is that writing the same data twice gives the same bytes; the per-process hash ordering that broke that is gone in Java, Rust and Python.
- **A restore and a non-empty initial marking together is an error**, not a merge (Java, TypeScript). Pass `Map.of()` / `new Map()` alongside `restore`.
- **A restored token on a place the net no longer declares is kept**, inert, and reported once with the same `WARN` an unknown initial place gets ([CORE-072]) — so a snapshot survives a net that has since lost a place.
- **Calling `snapshot()` from inside an action** works and always reports work in flight — the calling firing has consumed its inputs. In TypeScript that holds from the moment of consumption, including the action's synchronous prefix and any `EventStore.append` during the firing; a checkpoint saver written as an event-store decorator should key on `transition-completed`, which is emitted from a settled marking. In Java the call returns at once on the orchestrator thread instead of waiting for itself. In Rust and Python an `async` action may await the reply and is reported in flight. A *sync* action under `run_async` / `start_async` is different: it runs inline in the executor's loop, so it may send the request but must not block on the reply — the executor cannot answer until the action returns, and the answer then describes the marking after that firing.
- **In Java, a `snapshot()` from another thread waits for the orchestrator — for at most two seconds.** Normally that is microseconds. If the orchestrator is stuck inside a long inline action and has not served the request by then, you get the last marking it published with `actionInFlight = true`, whatever that older marking was published with: a request that was not served is never a restore point. `marking()` has the same cap and hands back the same marking.
- **After `drain()` or `close()`, `snapshot()` refuses**: it throws in Java and TypeScript, raises `RuntimeError` in Python, and returns `Err` in Rust. The marking `run()` returned is your final state.
- **If you restore while an injected epoch clock is in play**, seed that clock at or above the largest `created_at` in the snapshot. [NU-022] breaks ties between correlated groups on `created_at`; with a clock that starts below the restored timestamps, the order between restored and fresh groups is unspecified. Nothing is ever re-stamped to paper over it.

### Changed: minted ν-names carry a scope ([NU-011])

A resume is a new execution. An executor that counts minted names from zero would re-mint `fork#0` on top of the `fork#0` already sitting in its restored marking — and because a join correlates on name equality alone, that is not an error. It is a restored token silently merged with an unrelated fresh one.

So every minted name now carries the scope of the execution that minted it: `<transition>#<scope>:<n>`.

- **By default the scope is random**: 128 bits as exactly 32 lowercase hex characters, drawn per executor. That makes a resume collision-safe with no action from you, *including across a process restart* — which is where resumes usually happen, and where a per-process counter restarts at zero and collides exactly.
- **It is not the execution id.** `executionId` / `execution_id` stays the small reproducible per-process counter of [TIME-015]. One value cannot be both reproducible and unique across processes, so they are now two values.
- **`<n>` is a plain per-executor counter from 0**, under any scope. Randomness lives in the default scope and nowhere else.

**For a replay, pin the scope.** With a fixed scope and a fixed firing order the minted sequence is reproducible — `fork#run-a:0`, `fork#run-a:1`, …:

```ts
new BitmapNetExecutor(net, new Map(), { restore: snap, executionScope: 'segment-2' });   // TypeScript
```

```java
BitmapNetExecutor.builder(net, Map.of()).restore(snap).executionScope("segment-2").build();   // Java
```

```rust
ExecutorOptions::default().execution_scope("segment-2")   // Rust — also on both precompiled builders
```

```python
lp.ExecutorOptions(execution_scope="segment-2")           # Python
```

A pinned scope must be **fresh per run segment**. Resuming under the scope the snapshot was minted under is the very collision this exists to prevent, and nothing can detect it for you.

**What a scope may contain** is the same in all four: not empty, no `:`, no `#`. Whitespace is legal — the test is length zero, not blankness. With both separators banned a minted name parses uniquely whatever the transition is called: the last `:` splits off the counter, then the last `#` before it splits off the scope. A bad scope is rejected where you wrote it, not at the first mint: `IllegalArgumentException` (Java), `Error` (TypeScript), `ValueError` from both `lp.ExecutorOptions` and the native options (Python). **Rust panics** at executor construction, as documented on every setter; for a scope that comes from outside your program call `validate_execution_scope(scope)` first — it returns `Result<(), InvalidExecutionScope>` and never panics.

### Added: inject the executor's clock ([TIME-015])

An executor can now take its time from you instead of from the machine, **per executor** — two executors in one process run on independent clocks. That makes a timed net testable in virtual time, and a run reproducible on a replay.

```ts
// TypeScript
const clock: Clock = {
  now: () => virtualMs,                    // firing clock, monotonic
  epochNow: () => 1_700_000_000_000,       // stamps tokens and events
  sleep: (delayMs, ready, signal) => advanceTo(virtualMs + delayMs),
};
new BitmapNetExecutor(net, initial, { clock, deadlineToleranceMs: 0 });
```

```java
// Java
BitmapNetExecutor.builder(net, initial).environment(myExecutionEnvironment).build();
```

```rust
// Rust
let options = ExecutorOptions::default().clock(Arc::new(ManualClock::new()));
```

There are **two** clocks, not one, and they are not interchangeable: a monotonic **firing clock** drives enablement stamps, elapsed-time decisions and deadline enforcement, while an epoch clock stamps token `created_at` and event timestamps. The seam also owns the **wait** — a clock that only reported the time would leave a `delayed(1000)` costing a real second.

Three things worth knowing before you use it:

- **Set the deadline tolerance to `0`.** It defaults to 5ms to absorb real timer jitter, which under your own clock masks exactly the deadline behaviour you are trying to observe.
- **Action timeouts are not virtualized.** `timeout(after, recovery)` in an output spec still elapses in real time; only its recovery *tokens* follow the epoch clock. A net declaring one is not fully replayable.
- **Seed your initial marking through the clock.** A marking is built before any executor exists, so the ordinary token constructor stamps wall time and differs on every replay attempt — inside the marking. Use the clock-stamped seed helper (`seedToken` / `seed_token`), or construct tokens at an explicit timestamp.

- **TypeScript: the `signal` handed to `sleep` belongs to that one wait.** It is aborted when *the wait is over or the executor is closing* — your sleep resolved, another wake source won the race, or `close()` was called. So abort means "this wait no longer matters", not "tear down": resolve (never reject), release what this call registered, keep the clock, and do not hold the signal across calls. A `sleep` written that way leaks nothing however long the net idles; `systemClock()` already is.
- **TypeScript: never `await inject(...)` from inside `sleep`.** The orchestrator is the one waiting on you, so awaiting its admission suspends the only thing that can grant it. Use the new `injectNoAwait(place, value)` there — same admission, no acknowledgement to deadlock on.
- **Rust: a clock implementing only the required methods is safe on the async path.** The inherited `await_work_async` yields before it blocks and stays pending when there is no boundary to wait for, so it cannot park the orchestrator on an idle net. A clock that really sleeps should still override it with a runtime-native sleep, as `SystemClock` does. `OwnedPrecompiledExecutorBuilder` takes `.clock(...)` too. Python has no clock seam.

With no clock supplied, nothing changes: the default path reads the real clocks directly, with no indirection added.

### Fixed: a set interrupt flag made a Java run report success having done nothing ([EXEC-041])

**Java only.** Both executors guarded the orchestrator loop on the calling thread's interrupt flag, and emitted `ExecutionCompleted` regardless. So with that flag set, `run()` executed **zero cycles** and reported a successful completion holding the initial marking — indistinguishable from a net that had nothing to do. It returned normally and threw nothing.

The worse half was reachable without any thread of your own. Actions run inline on the orchestrator thread, so an action using the standard idiom for not swallowing an interrupt —

```java
catch (InterruptedException e) { Thread.currentThread().interrupt(); }
```

— set the flag on the loop's own thread and silently truncated the net mid-chain, again reported as a completed run. The flag also survived `run()`, so a caller looping over several runs poisoned every subsequent one.

The loop no longer consults the flag, and a flag that is merely *set* can no longer end a run at its first wait either. Both executors take the flag down — and remember it — when the run starts, after every inline action returns and before every wait (the hosted wait of an injected `ExecutionEnvironment` included), and put it back when `run()` returns. So a flag set before `run()`, or by an action, never truncates the net, and you still find it set afterwards. Stopping is `close()`, `terminateNow()` or a stop request; an interrupt ends the run only when it arrives **during** a wait that was entered with the flag clear.

**`terminationReason()`** now reports `QUIESCENT`, `CLOSED`, `INTERRUPTED` or `STOPPED` (and `RUNNING` until a run has finished), so a truncated run is no longer indistinguishable from a finished one. An interrupted run additionally emits a `WARN` log message, because that is the stop nobody asked for; a `close()` you called yourself stays silent.

What that costs, so it does not surprise you:

- An interrupt from another thread that lands **while an inline action is executing** cannot be told from one the action set itself. It is deferred: the run carries on, and the flag is handed back when `run()` returns.
- A net that never waits is therefore not interruptible. Stop it with `terminateNow()` or `close()`.
- Under an injected `ExecutionEnvironment` the host owns the wait, and `awaitWork` cannot throw `InterruptedException`. The executor enters it with the flag clear and reads the flag when it returns: set on return means the interrupt arrived during the wait, and the run ends `INTERRUPTED` exactly as it does on a built-in wait. So a host that blocks interruptibly should catch the exception, re-interrupt and return. One that swallows it makes the run uninterruptible while it waits — and anything the host runs on the orchestrator thread inside `awaitWork` that sets the flag ends the run too.
- A later action in the same run does not see a flag an earlier one set.

### Fixed — smaller, across languages

- **Execution ids were clock readings** (Java, TypeScript). `executionId` was a hex-formatted monotonic-clock reading, so two executors started at the same instant — routine under an injected clock, and the whole point of running two — collided. It is now a process-wide counter assigned at construction. **The field's format changes**: a long hex timestamp becomes a short hex counter. It identifies a run within a process and nothing more — in particular the ν-name scope above is *not* derived from it.
- **An `inject()` made from inside an event-store callback could vanish** (TypeScript; present in 6.0.0). Injecting from `EventStore.append` while the executor was admitting external events put the new event behind a queue that was then cleared: accepted, never deposited, and its promise never settled. It is now admitted on the next cycle and resolves `true`.
- **`PrecompiledNetExecutor.getMarking()` went stale mid-run** (TypeScript). The first call during a run was cached for the rest of it. It now rebuilds on every call while running — a fresh copy each time, where `BitmapNetExecutor.getMarking()` is a live reference — and after `run()` resolves it is the marking `run()` resolved with.
- **Debug markings and archives differed from run to run** (Java, Rust, Python). Per-process hash ordering decided the place order of `NetEventConverter.convertMarking(...)` and `ComputedState.marking` in Java, of debug frames, `NetStructure.places` and archive tags in Rust, and of `ComputedState.marking`, `InMemoryEventStore.counters()`, `SessionArchive.tags` and `SessionSummary.tags` in Python. All are now in ascending key order. No format change.
- **A place named `__proto__` disappeared from the debug protocol** (TypeScript). `subscribed.currentMarking` and every `markingSnapshot.marking` dropped it; they now keep it. The wire JSON is otherwise identical. The debug UI had the same hole on the receiving side, and a worse one: its markings were ordinary objects, so a token arriving on a place named `__proto__` or `constructor` threw instead of rendering. Its markings are now prototype-less, and the bundled copy the debug server serves is rebuilt from that source.
- **The debug UI could not be rebuilt, and misrouted server messages when it was** (debug UI source). Its message handlers told their messages apart with input guards. Against a core without guards `debug-ui/` no longer type-checked, and at runtime the predicate was silently ignored, so every handler competed for every message: an `eventBatch` could be taken by the session-list handler, which failed with `msg.sessions is not iterable` while the events never reached the log. The bundles already released were built against the older core, guards included, and route correctly; this is what stood in the way of shipping a new one. Messages now pass through a classifier transition whose XOR output has one leg per message type, so each reaches its own handler, in arrival order. A frame of a type the UI does not know, an `event` that arrives between two sessions, and a handler that throws are logged to the console and dropped — none of them can stall the messages behind it. The routing is proven on the UI's own net (nothing strands, in any session state), and `debug-ui` now type-checks and runs its tests in CI.
- **Switching sessions in the debug UI left the old session's mode behind** (debug UI; in every released bundle). Whether a session is live or a replay, and whether a replay is paused, playing or stopped at a breakpoint, was injected by the UI's own actions and never taken back. After a replay session, the play button of a live session could be taken by the replay that had been left, so the live session never got its resume; and a second replay session started with two "paused" tokens. The modes are outputs of the transitions that enter them now, and leaving a session consumes exactly what it holds: that a session is in one phase and one mode, and a replay in one playback mode, is proven on the whole UI net. With it:
  - Replay could run at double speed. A playback tick that arrived just after a pause stayed queued and ran beside the first tick of the next play. A tick that finds nothing playing is now consumed, and only one timer is ever armed.
  - A panel repainted once per event, not once per frame. Frames nobody needed were kept — sixty a second while the page sat idle — and then paid for one repaint per event with no throttle at all; without that backlog the three panels took turns on a single frame. Each panel now repaints at most once a frame, however many events the frame covers, and an unused frame is dropped.
  - If the connection closed between selecting a session and the server's answer, no session could be selected again until the page was reloaded. The outstanding subscribe is now abandoned, and a selection made while disconnected is sent once the connection is back. A session already on screen stays there, as before.
  - An action that threw (a corrupt event under the seek slider, say) took the UI state token with it: the log stopped, and the session could not be left. Such an action now leaves the state as it was and logs to the console.
- **`await handle.snapshot()` from inside an `async def` action failed the firing** (Python; present in 5.0.0). It raised `RuntimeError: no running event loop` — actions run on Tokio threads, which have none — so the action failed, the token it had consumed was gone and nothing was deposited. It now returns, from the action's first statement as well as after a real suspension, and reports work in flight. Called with no event loop to bind to at all, it raises before sending the request instead of leaving an unanswerable one queued.
- **Python's type stubs had drifted from the runtime.** `ExecutorOptions()` with no arguments failed type-checking because the stub had lost `deadline_tolerance_ms`'s default; `libpetri/__init__.pyi` was missing names the package exports (`Interface`, `MarkingCache`, `SessionArchive`, `EventStream`, `SnapshotResult`, …); and `initial=view.snapshot()` was a type error. All fixed, `libpetri.PlaceLike` now exists at runtime as the stub always claimed, and a test now compares every stub against its module.
- **A channel-composition conflict named an arbitrary place** (Java, Rust). When more than one declared place conflicted, which one the error named depended on hash order. All conflicts are now collected, sorted and reported together.
- **`drain()` could be lost** (TypeScript). The wake-up was edge-triggered, so a drain issued while the executor was not parked in its wait was dropped and the net slept to its run budget. It now latches. Four `await sleep(...)` workarounds per executor came out of the test suite with it.
- **Composing many subnet instances was quadratic** (Python). `NetBuilder.compose` rebuilt the whole net on every call. It now accumulates: 400 chained instances went from 262ms to 10.8ms, and per-instance cost is flat instead of doubling with net size. **Behaviour change**: a failed *merge* now leaves the builder unusable and says so, where previously it was left untouched. A bad port or channel name is still reported at the `compose` call and leaves the builder usable.
- **Python's restore documentation said the opposite of the contract.** `libpetri.runtime` told you a restore was "timestamp-faithful" and that "deadlines, windows … survive the round-trip", and that you could "resume a timed net without losing clocks". Only the `created_at` half was ever true: [CORE-073] restarts every clock at the resuming executor's enablement, so a `deadline` or `window` gets a **fresh full budget** and the original bound does not survive. Corrected. Nothing about the behaviour changed — the documentation was wrong, and it was the reference documentation for that requirement.
- **The JMH entry point ignored its arguments** (Java, benchmarks only). `-Pjmh` silently discarded filters, fork counts and output paths, so every run measured all 78 benchmarks at low rigour — and produced plausible-looking numbers rather than an error.

### Added — Python reaches composition parity

Python could not express three composition features the other languages had. All three now work, so `MOD-013` nested instantiation and `MOD-021` channel composition are reachable from Python for the first time:

```python
iface = lp.Interface().input_port("in", req).channel_by_name("attempt", "inner/attempt").build()
sub   = lp.SubnetDef.from_net(composed_net, iface)          # retrofit a built net as a subnet
host  = lp.NetBuilder("host").compose("i1", sub, {"in": p}, channel_bindings={"attempt": t})
```

`Net.places` and `Net.transitions` are also exposed.

### Fixed: a composed action could consume its tokens and then lose them ([MOD-031])

An action that names places by their **declared** constants — the ones visible when the subnet was authored — could stop resolving them after two or more composition passes. The failure mode was the bad one: the transition became enabled, fired, **consumed its inputs**, and only then failed its declared-place check. Under no-rollback ([EXEC-031]) those tokens were gone. Nothing failed at build time, and with no action-failure handler installed the only symptom was a silently empty sink.

The trigger is a place whose name survives a pass unchanged — most often a port bound to a host place that happens to carry the port place's own declared name. Its entry in the declared→actual correspondence was dropped as redundant, a later pass renamed the place, and by then there was nothing left to rewrite.

```ts
const output = place<string>('output');
const sink   = place<string>('sink');

// The middle level binds the inner port to a place that is ALSO named 'output'.
const middle = PetriNet.builder('middle').place(output)
  .compose(inner.instantiate('inner'), b => b.bindPort('out', output))
  .build();

// The host level then renames it to 'sink'.
const host = PetriNet.builder('host').place(sink)
  .compose(SubnetDef.fromNet(middle, iface).instantiate('outer'), b => b.bindPort('o', sink))
  .build();

// before: ctx.output(output, v) threw
//           Place 'output' not in declared outputs: [sink]
//         — after the action had already consumed its inputs
// now:    resolves to 'sink' and produces
```

Fixed in Java, TypeScript and Rust; Python inherits the fix through its Rust bindings.

**Also fixed — channel composition no longer invents conflicts.** Merging two transitions ([MOD-021]) rejected the merge when one side mapped a declared place to itself and the other renamed it. An identity mapping asserts nothing, so the renaming side now wins and the merge succeeds. Two *differing* non-identity mappings are still a conflict, with the same error.

**Visible change you may want to check.** A composed transition's correspondence now carries one entry per place rather than one per *changed* place. `placeAlias` (Java, TypeScript) and `local_name_map` (Rust) therefore return wider maps in two situations:

- a port bound to a place carrying its own declared name — this is the case that was broken;
- a partial remap: place fusion, or direct composition where some arc places are not remapped.

Composing prefixed instances is **byte-identical** to 6.0.0. Place resolution behaves the same everywhere; only code asserting on the correspondence's *contents* can see a difference.

One cross-language note, unchanged in substance but now explicit in the spec: "is this mapping the identity?" is answered by each implementation's own place equality, because it has to agree with that implementation's lookup. Java's `Place` is a record with structural `(name, tokenType)` equality, so a place rebound to a same-named place of a *different* token type stays a real entry there; TypeScript and Rust compare names only, so it is the identity. That is the existing [MOD-024] divergence, not a new one.

### Known divergence: forwarded tokens on a timeout retry

`ForwardInput(from, to)` inside a `timeout(…)` branch reproduces each consumed token onto `to` so a retry does not lose it. **[IO-014] now says what such a token carries**, because two implementations had answered differently and the requirement was silent:

- **Rust** forwards the token and preserves its original `created_at`.
- **Java** forwards the *value* — `TransitionContext.inputs` returns values, so the timestamp is already gone at that boundary — and re-mints from the clock.

Both are conforming and both are replay-deterministic. But the same net under the same clock gives forwarded tokens whose `created_at` is the original in one and the retry instant in the other, so don't compare that field across languages. Closing the gap needs a token-level forward path in the affected context API, which is a breaking change and is not in this release. Forwarding is the one exception to the clock-stamping rule above: a token that is *forwarded* keeps its timestamp, a token that is *minted* takes the epoch clock.

### Spec

Four requirements behind this release are now **implemented in all four languages**, and the spec says so — their `Status: Proposed` lines are gone, and `00-index.md` now states the convention (a requirement with no Status line is accepted and implemented; `Proposed` means an implementation is still pending somewhere).

- **[NU-011] Resume-safe fresh-name minting.** A resume is a new execution, and a restore lineage crosses processes. The default scope MUST therefore be unique across processes — 128 bits as 32 lowercase hex — and is deliberately *not* the run identifier; the earlier "default the scope to the run identifier" is withdrawn, because one value cannot be both reproducible ([TIME-015]) and unique across processes. Also new: the name format, the scope validation rule and the unique parse rule, identical everywhere. [NU-010]'s replay stability is now stated "for a fixed firing order **and a fixed scope**".
- **[ENV-014]** separates *observation* from a *restore point*, and "in flight" now means an action **or an accepted external event not yet injected**. A firing counts from the moment its inputs are consumed; a snapshot requested from inside an action must not deadlock on itself and reports in flight.
- **[CORE-073]**: an emitted snapshot MUST omit empty places and a restore MUST accept both forms (was "MAY either way"). Code-point order is guaranteed on the snapshot form and on the [EVT-014] event; JSON archives and the debug protocol ([EVT-025]) are an unordered medium that owes reproducibility across runs instead. An implementation with structural place equality MUST reject a snapshot or restore over two same-named places, on the caller's thread. It also states what the fresh-clock rule costs: lower bounds (`delayed`, `exact`) are re-waited and still satisfied; hard upper bounds (`deadline`, `window`) get a fresh full budget; restore is only sound when it is *infrequent*; and a timed proof does not cross a restore — re-verify with the restored marking as the initial marking.
- **[TIME-015]** contract 4: the wait's abort signal is raised "when the wait is over or the executor is closing", and a host must not read abort as teardown. **[EXEC-041]**'s text is unchanged; its Java status now describes the clear-and-restore of the interrupt flag above, the hosted wait's flag-on-return rule included. **[EVT-014]** records that Java and TypeScript *produce* the marking-snapshot event; Rust, and Python with it, declares and consumes it but has no producer yet.

The index's priority tally was corrected to 143 MUST / 60 SHOULD / 16 MAY. The total is unchanged at 219.

## Java 6.0.0 / TypeScript 6.0.0 / Rust 6.0.0 / Python 5.0.0 — 2026-09-17

### Breaking

Two verification types grew, so every language takes a major.

- **`SmtProperty` has a new member, `QuiescentCount`** (Java sealed subtype, TypeScript union member, Rust enum variant). An exhaustive `switch` or `match` over property kinds without a default arm stops compiling; add the case.
- **`EncodedScripts` carries the state-equation script** (Java record component `stateEquation`, TypeScript required field `stateEquation`, Rust `pub state_equation: Option<String>`). Code that builds the value or deconstructs all of its components must add it. Reading it from `encodeScripts()` is unaffected.
- **Changed (Rust, Python):** the default SMT timeout is 60 s, up from 30 s, as in Java and TypeScript (`SmtVerifier::timeout`, `timeout_ms`).
- **Python** has no API break. It takes the major for the timing and verdict changes below.

### Timing: clock restarts follow the intermediate marking ([TIME-012])

When a firing takes a transition's input or read token and puts one back, the transition is disabled between the firing's two halves, so its clock restarts. All executors and state-class graphs now agree on this.

- **Fixed (Java, Rust, Python):** a synchronous action kept the old clock, because its outputs landed before the executor looked; an asynchronous one restarted it. TypeScript already restarted.
- **Fixed (all verifiers):** the state-class graph kept a clock whenever the transition was enabled before and after a firing, and ignored reset-arc restarts. Persistence now also requires enablement in `M - Pre(t)` ([VER-010] AC4). Verdicts on timed nets with a consume-and-return or reset refresh can change.
- Read arcs count. Surplus tokens keep the clock: a place that still satisfies the transition restarts nothing.
- **Behaviour change:** to keep a clock running while another transition uses a shared token, have that transition read the token. Immediate transitions follow the rule too, so they move later in FIFO order within their priority, and Java, Rust and Python emit more `TransitionClockRestarted` events.

### Verification: the state equation proves most workflow nets before Spacer starts (all languages)

`SmtVerifier` now asks one linear question before the fixpoint query: can a marking that satisfies the marking equation violate the property? If not, the property is proven, usually in tens of milliseconds. On 23 compiled workflow nets (28–370 places, deadlock freedom with conditional sinks), 21 prove this way in 10–220 ms, including two that took the fixpoint query 277 s and 410 s.

When the equation admits a marking the net cannot reach, the phase refines it away: typically a join's skip that fired after the data arrived, excluded by the inequality the skip's inhibitor makes true. The proof passes the same certificate check as an IC3 proof:

```text
  State-equation phase (VER-018):
    Refinement (inductive): Merge/hasdata <= Merge/ready_0 + Merge/ready_1
    Queries: 3
    Status: no marking the equation admits violates the property
  Certificate check: PASSED (init, consecution, safety)
```

```ts
const result = await SmtVerifier.forNet(net).property(deadlockFree()).sinkPlaces(done).verify();
result.verdict;              // { type: 'proven', method: 'state-equation', ... }
result.discoveredInvariants; // ['Merge/hasdata <= Merge/ready_0 + Merge/ready_1']
```

A second phase bounds the length of every run: if a weighting of the places drops with every firing, no run is longer than its initial value, and a bounded model check to that depth finds a counterexample or proves the property. It finds deep counterexamples the fixpoint query misses. A net without such a bound is reported with the transitions that can repeat:

```text
  Firing bound (VER-019):
    Status: no firing bound — the marking equation lets Agent/run_b5, Agent/done_req_b0, Agent/calls_out repeat; not attempted
```

Both phases run on the flat encoding, are on by default, and hand over to the fixpoint query unchanged when they cannot decide. A violating run either finds is replayed and reported with its firing sequence; the state-equation phase finds them on nets whose environment places inject tokens too.

- **New:** the toggles `stateEquationPhase` and `firingBound` — `SmtVerifier.stateEquationPhase(boolean)` / `.firingBound(boolean)` (TypeScript, Java), `SmtVerifier::state_equation_phase(bool)` / `::firing_bound(bool)` (Rust), `verify(..., state_equation_phase=True, firing_bound=True)` (Python). They are separate from `stateEquation`, which still adds firing counters inside the HORN query.
- **New:** verdict methods `'state-equation'` and `'bounded-model-check'`; the phase's first query in `encodeScripts().stateEquation` (Java: `stateEquation()`, Rust: `encode_scripts().state_equation`, Python: `encode_smt_scripts(...)["state_equation"]`).
- **Changed:** with `stateEquation(true)`, a place drained by `all()` / `atLeast()` or cleared by a reset arc carries an upper bound in the HORN encoding instead of nothing, so its scripts change.
- **Behaviour change:** a property Spacer used to decide may now come back from a phase, with a different method and report. Pin a test to the fixpoint path with `.stateEquationPhase(false).firingBound(false)` (Rust `.state_equation_phase(false).firing_bound(false)`, Python `state_equation_phase=False, firing_bound=False`).

Specified in spec/07-verification.md ([VER-016], [VER-018], [VER-019]).

### Verification: prove a subnet on its own, against a contract (all languages)

A net built from reusable subnets can now be proven one subnet at a time. `verifyOpenNet` closes the subnet with the environment its contract describes and checks every quiescent marking against the contract, so each proof costs what one subnet costs. Arguing that the composed net is correct remains the caller's job.

```ts
import { OpenNetContract, verifyOpenNet } from 'libpetri/verification';

const contract = OpenNetContract.builder()
  .initialMarking(m => m.tokens(idle, 1).tokens(budget, 1))
  .arrive(1, inData, inEmpty)          // exactly one arrival, onto one of these, at any point
  .arriveAtMost(1, halt)               // never or once
  .expect('e1', 1, e1Data, e1Empty)    // at quiescence: exactly one of data / empty on the edge
  .expect('budget', 1, budget)
  .terminal(halt, inData, inEmpty)     // a halted run may leave its arrival where it was delivered
  .build();

const result = await verifyOpenNet(gadget, contract);
// proven, or violated: result.violations names each broken clause with a firing sequence and port trace
```

- Places the contract does not name are internal and must be empty at quiescence; a token left on one is reported by place name.
- **A subnet that can skip needs conditional output clauses.** A node that skips comes to rest having written its edge zero times, which `expect('e1', 1, …)` reports. Declare the skip marker as a `terminal(skipped)`: lower bounds are waived while it is marked, upper bounds still hold.
- **A subnet that asks its neighbours something needs `environment(...transitions)`**, such as a tool answering a request or a loop body sending an item back within a bound. Without it the request is never answered and the node quiesces with it outstanding. Environment firings are marked in the port trace, and a place only they touch is never reported stranded.
- Every run must come to rest unless you call `requireTermination(false)`; a reachable cycle is reported as a lasso.
- Verdicts are untimed: a subnet with delayed transitions is judged as if every transition were immediate.
- The contract is decided on the closed net's state-class graph. A subnet with ν-joins skips the graph, which ignores name matching, and goes to the SMT pipeline; so does a graph that does not close within its class budget. There, each clause is one query and termination is decided by the firing bound.
- A `[0, ∞]` count clause holds on every marking, so no query runs for it and the report says so.
- `StateClassGraph.build` takes an options argument; `{ untimed: true }` explores the untimed reachable set (`StateClassGraphOptions`).
- **Cost** follows reachable combinations, not size: a compiled node shape stays at 30 classes from 11 places to 59, about a millisecond, while independently routed edges multiply (30 → 1554 classes from one edge to eight). A join grows with input arity (30, 42, 66, 210 classes at arities 2, 3, 4, 6). Report cost by input arity, and measure your own shapes with `typescript/scripts/bench-open-net.ts`.

The other languages have the same builder and entry point, and print the same report:

```rust
use libpetri::verification::open_net::{OpenNetContract, OpenNetOptions, verify_open_net};

let contract = OpenNetContract::builder()
    .initial_tokens("idle", 1)
    .arrive(1, ["in/data", "in/empty"])
    .expect_between("history", 0, None, ["done", "skipped"])  // None: no upper bound
    .terminal("halt", ["in/data", "in/empty"])
    .build();
let result = verify_open_net(&gadget, &contract, &OpenNetOptions::default());
```

```python
contract = (
    lp.OpenNetContract.builder()
    .initial_marking({idle: 1})
    .arrive(1, in_data, in_empty)
    .expect_between("history", 0, math.inf, done, skipped)
    .terminal(halt, in_data, in_empty)
    .build()
)
result = lp.verify_open_net(gadget, contract)  # result.violations[0].port_trace
```

```java
OpenNetContract contract = OpenNetContract.builder()
    .initialMarking(m -> m.tokens(idle, 1))
    .arrive(1, inData, inEmpty)
    .expectBetween("history", 0, OptionalInt.empty(), done, skipped)  // empty: no upper bound
    .terminal(halt, inData, inEmpty)
    .build();
OpenNetResult result = OpenNetVerifier.verifyOpenNet(gadget, contract);
```

- **Rust:** behind the `z3` feature. `OpenNetOptions::configure_smt` configures each verifier the SMT route builds; `StateClassGraph::build_with_options` takes `StateClassGraphOptions { untimed: true }`.
- **Python:** `verify_open_net` takes `max_classes`, `smt` and `termination_timeout_ms`; `timeout_ms`, `linear_bound`, `state_equation`, `state_equation_phase`, `firing_bound` and `semiflow_invariants` configure each SMT query as for `verify`. A malformed contract raises `ValueError`.
- **Java:** in `org.libpetri.smt.opennet`. Start from `OpenNetOptions.DEFAULT` and use `withMaxClasses`, `withSmt`, `withConfigureSmt`, `withTerminationTimeout`; `StateClassGraph.build` takes `StateClassGraph.Options.UNTIMED`. A malformed contract throws `IllegalArgumentException`. Contract places match the net's by name, although a Java `Place` also compares its token type.
- **Java:** `MarkingState.placesWithTokens()` now iterates in the order the marking builder first saw each place, not in hash order.

Specified in spec/07-verification.md ([VER-022]).

### Verification: a token count at quiescence (all languages)

`quiescentCount(places, min, max, waivedBy)` checks a token count at every quiescent marking, on every route. The lower bound is waived while a waiver place holds a token, so "the budget is back whenever the net comes to rest, unless it halted" is one property:

```ts
SmtVerifier.forNet(net).property(quiescentCount([budget], k, k, [halt])).verify();
```

```rust
SmtProperty::quiescent_count(vec!["budget".into()], k, Some(k), vec!["halt".into()])  // None: no upper bound
```

```python
lp.quiescent_count([budget], k, k, waived_by=[halt])  # math.inf: no upper bound
```

```java
SmtProperty.quiescentCount(List.of(budget), k, OptionalInt.of(k), List.of(halt));  // OptionalInt.empty(): no upper bound
```

A `max` below `min` is rejected where the property is built: a panic in Rust, `ValueError` in Python (also for a negative or fractional bound), `IllegalArgumentException` in Java (also for a negative `min`).

Specified in spec/07-verification.md ([VER-002]).

### Verification: the same report on every host and in every language

Reports, witness traces and flat indexes now order place and transition names by **Unicode code point**. Before, the same verification could print differently between machines and languages: TypeScript sorted markings by the host locale (`tr_TR` put `Ia` before `ia`), Java and TypeScript elsewhere compared UTF-16 code units, and Java's state-class graph iterated in per-run hash order, so its counterexample could change between runs.

```text
{Ia:1, Zeit:1, aa:1, apfel:1, ia:1, Ärger:1}   ← identical on every host and in every language
```

- **Changed (all):** mixed-case and non-ASCII names may print in a different order, e.g. `Zeit` now precedes `apfel`. SMT scripts are unchanged for ASCII names ([VER-013] AC7, [VER-022] AC10).
- **Changed (Rust, Python, Java):** property descriptions read as TypeScript's — `Deadlock-freedom`, `Mutual exclusion of a and b`, `Place p bounded by k`, `Unreachability of marking with tokens in {a, b}` — and so does Java's ignore-mode vacuity reason.
- **Fixed (Rust, Python):** a `MarkingState` from the builder lists places in the order the builder first saw them, so port traces follow the initial marking's order; Python `initial_marking` dicts keep their order.
- **Fixed (Java):** enumeration and open-net witnesses are the same on every run and match TypeScript's. `SmtProperty.Unreachable` keeps its places in the order given.

**Faster and smaller** on 59,000–66,000-class state-class graphs:

- **Rust:** `MarkingState` is a name-sorted vector of shared names, so cloning a marking copies no strings: graph construction about 30% faster, peak memory about 10% lower.
- **Java:** the graph holds each class once instead of a copy per edge: retained heap 73–88% lower, build time 28–40% lower, and a 20-place `MarkingState` takes 304 bytes instead of 488.

## Java 5.1.0 / TypeScript 5.1.0 / Rust 5.1.0 / Python 4.1.0 — 2026-09-09

### Verification — soundness

**Fixed — the structural deadlock-freedom shortcut could return `Proven` for a net that is dead at its initial marking.** Commoner's theorem governs *ordinary* nets, but the siphon and trap fixpoints read only the pre/post vectors — never a read arc, inhibitor arc, reset arc, consume-all input or arc weight — so on a net carrying one of those they answer about a strictly more permissive net. Three witnesses, each confirmed dead on both executors and each previously reported deadlock-free:

```
t1: one(a) read(g) -> g ;  t2: one(g) -> a     M0 = {a:1}
t:  exactly(2, a) -> a                          M0 = {a:1}
t:  one(a) inhibitor(b) -> a                    M0 = {a:1, b:1}
```

The shortcut now refuses those nets, as it already refused declared sinks and environment places ([VER-020] AC3).

**Fixed — a property naming a place the net does not declare could certify `Proven`.** The refusal that exists to stop that lived inside the flat-encoding branch, and three routes return before it. It now runs before every route ([VER-003] AC5).

**Fixed — a defect inside the verifier could read as a weaker verdict instead of failing.** Seven `catch` blocks turned any failure into `Unknown` or a degraded result, including bugs in the code they guarded; once both arrive as the same verdict they cannot be told apart. `TypeError` and `ReferenceError` now propagate. `RangeError` stays a verdict, because a deep net overflowing the stack is the capacity limit `Unknown` exists to report.

### Verification — new

**Bounded state-space enumeration** ([VER-017]), on by default. Before the solver runs, the state-class graph is built to a class budget; if it closes, the verdict is read off it and no solver runs. IC3 is built for wide, shallow state spaces and a pipeline is narrow and deep — its diameter forces a frame per stage — while enumeration is linear in the state space:

| compiled 40-node linear workflow | 370 places, 1 967 classes |
|---|---|
| fixpoint path | 410 s |
| enumeration | **0.11 s** |

The verdict is exact, so a `Violated` carries a real firing sequence. It applies to untimed nets with no ν-join and no environment places; past its budget it declines and the SMT pipeline runs unchanged, so it can only add verdicts. `enumerationMaxClasses(0)` disables it.

**Conditional sinks: `sinkPlacesWhen(marker, ...places)`** ([VER-014]). A token may rest in the named places while the marker holds one — a halt, a pause, a cancelled batch — so a designed terminal is no longer read as a stranding. Every route that decides `DeadlockFree` reads one shared rest set. `TerminatesAtSink` is unaffected.

**Linear state-equation bound** ([VER-015]), on by default. A reachability-safety property whose violating markings exceed some `y·M ≤ y·M0` with `y ≥ 0`, `y·C ≤ 0` is proven structurally from one linear query, re-checked in exact integer arithmetic. This is the ordering argument IC3 does not invent on pipeline-shaped nets: a 53-place net that was `unknown` after 300 s proves in under a second. `linearBound(false)` forces the fixpoint path.

**State equation with firing counters: `stateEquation(true)`** ([VER-016]), off by default. The flat encoding carries one counter per transition and conjoins `M' = M0 + C·n'`, so every linear consequence of the state equation is a fact rather than a lemma Spacer must invent. A `deadlockFree` on a 50-place agent net went from `unknown` at 120 s to `proven` in 1.6 s. It grows the state and slows the search for a genuine counterexample.

**`semiflowInvariants('auto')`** ([VER-007]). The union is decisive when the null-space basis lost a law to the H1 guard and pure cost otherwise, and the pipeline already knows which: `'auto'` reads that and decides in the same pass.

**`result.route`** ([VER-003]) names the deciding route. Only the `smt` route computes P-invariants, so an empty invariant list elsewhere means "not computed", never "none exist".

### Verification — performance

**Fixed — the P-semiflow enumeration ran on every verification, whether or not anything read it,** and exhausted the heap on branchy nets. It is exponential in branching (`k` diamonds in series have `2^k` minimal semiflows), the `pos × neg` candidate set was materialised before the minimality filter rather than bounded, and that filter compared support member lists pairwise. It is now computed only when the union is wanted or a coloured plan needs the slot bound, the candidates are bounded as they are built, and the filter is a bitset sweep. Output is identical — same rows, same order:

| | before | after |
|---|---|---|
| 24 diamonds in series | 25.3 s | 1.04 s |
| 49-node workflow, 526 places | **aborted the process** | 33.9 s |

Where the minimal set is exponential the survivors are an arbitrary truncation, so enabling the union means "try harder", never "this answer is now trustworthy".

**Fixed — the state-class graph counted one class once per enabling order** ([VER-010] AC1, [VER-011] AC4). Clocks are now in canonical order and the class key is the full difference-bound matrix rather than the per-clock projections, which can agree on two zones that differ in a difference constraint. Measured on a workflow net: 1.52× class inflation became 1.00×. Class counts in your own tests may drop; verdicts do not change.

### Other

**Added — a warning when an action out-produces its output spec** ([IO-016] AC4). A spec names places, not counts, so writing several tokens to one named place passes validation while every branch-enumerating analysis models one. Both executors now emit one `WARN` log-message per transition.

**Added — a report note when a quiescence property is vacuously true** ([VER-006]). Under modelled injection an environment-gated transition is enabled in every marking, so no marking is quiescent and `deadlockFree` is `proven` whatever the net does.

**Changed — the bundled diagram viewer now renders with Graphviz 16.0.0** (`@viz-js/viz` 3.30.0). Ships in the Java javadoc, Rust docgen and TypeScript doclet resources; no API or layout change.

Requirement count 210 → 214 ([VER-014], [VER-015], [VER-016], [VER-017]); [VER-003], [VER-006], [VER-007], [VER-010], [VER-011], [VER-020] and [IO-016] gained acceptance criteria.

---

## Java 5.0.0 / TypeScript 5.0.0 / Rust 5.0.0 / Python 4.0.0 — 2026-09-07

### Output validation

**Output validation ([IO-015]) is now an exact-explanation search, and `And` is genuinely unordered.**

- **Fixed — the same write set could pass or fail depending on declaration order.** `And` short-circuited on its first unsatisfied child while an inner `Xor` with no satisfied child threw immediately, so `And(a, Xor(d, e))` and `And(Xor(d, e), a)` disagreed on identical output, and an enclosing `Xor` could never take a sibling branch even when that sibling matched exactly. [IO-015] has always defined `And` as an unordered predicate, so this was a conformance bug.

  Validation now succeeds iff **exactly one assignment's claimed set equals the produced set** — an assignment picking one child per `Xor` it reaches, with unselected subtrees never evaluated. Order-independence follows by construction (new AC8), and an inner `Xor` can no longer pre-empt an outer one (new AC10).

- **Removed — the `Xor` subsumption tie-break.** It existed to rescue `Xor(And(A, B, C), And(A, B))` when A, B and C were all produced. Under equality that case has exactly one *exact* match — `And(A, B)` claims only `{A, B}` — so the rule is unnecessary. Behaviour for that shape is unchanged (AC5).

- **BREAKING — a write to a declared place outside the selected branch is now a violation.** It used to be deposited silently.

  ```ts
  // spec: xor(and(A, C), B) — the action writes B and C
  // before: accepted; C lands in the marking though no branch asked for it
  // now:    violation — no assignment claims exactly {B, C}
  ```

  A token in a place the spec never names is unaffected: that stays [CORE-072]'s business, retained and reported rather than rejected.

- **Changed — violation messages.** `'t': output does not match the declared spec - produced {a, b}, which no single branch of the spec claims exactly`, and `ambiguous output` when two branches explain the same write. The precompiled fast path no longer emits a second, shorter wording for the same violation. Rust additionally renders the declared spec, which it has always done.

- **Internal — the search is bounded on the hot path.** Validation runs on every firing, and a naive search is O(2^k) in the number of `Xor` children under an `And`. Claims are pruned to subsets of the produced set, and identical claims collapse at multiplicity two, since validation only needs zero / one / many. At 20 `Xor` children that is 1.9µs in Rust and 30µs in Java, against 4.7ms and 244ms uncapped. The common single-place case is unaffected (~40-100ns), and Rust runs the search in a buffer pooled on the executor so a conforming firing allocates nothing.

### Verification

**`DeadlockFree` now means what its own prose always said: nothing is left stranded.** The permissive predicate it used to carry becomes a separate property. Nets that verify clean today may start reporting violations — every one of them a token stranded outside your declared terminals.

- **Changed — `DeadlockFree` is now strict** ([VER-002] AC3/AC4). The error condition was *(all transitions disabled) ∧ (no sink place has a token)*, so a single token resting in any declared sink excused everything else in the marking. It is now *(all transitions disabled) ∧ (some marked place is not a declared sink)*.

  ```ts
  // net quiesces at { done: 1, stuck: 1 }, with `done` declared a sink
  const result = await SmtVerifier.forNet(net)
    .property(deadlockFree())
    .sinkPlaces(done)
    .verify();
  // before: proven  — the token in `done` excused the one stranded in `stuck`
  // now:    violated — `stuck` is stranded, which is the bug you wanted found
  ```

  With no sinks declared this degenerates to "any quiescent marking still holding a token", which is what most closed nets already assumed.

- **Added — `TerminatesAtSink`** ([VER-002] AC5/AC6), the old predicate under its own name: *every quiescent marking has at least one declared sink marked*. If you relied on the previous `DeadlockFree` behaviour, this is the drop-in.

  ```ts
  SmtVerifier.forNet(net).property(terminatesAtSink()).sinkPlaces(done)   // TypeScript
  ```
  ```java
  SmtVerifier.forNet(net).property(SmtProperty.terminatesAtSink())        // Java
  ```
  ```rust
  SmtProperty::terminates_at_sink()                                       // Rust
  ```
  ```python
  lp.terminates_at_sink()                                                 # Python
  ```

  **The two are not ordered by strength — they invert on the empty marking**, which is why both exist and why neither could be dropped:

  | quiescent marking | `DeadlockFree` | `TerminatesAtSink` |
  |---|---|---|
  | `{done:1, stuck:1}`, `done` a sink | violated | proven |
  | `{}` — fully drained | proven | violated |

  So a net that drains completely is no longer reported as deadlocked. That is the correct reading of "nothing stranded"; if you want the old alarm on a drained net, that is `TerminatesAtSink`.

- **Changed — `JoinedOrDeadLettered` no longer has a sink clause** ([NU-040] AC4). It silently inherited one from the deadlock predicate, so any marked sink excused a stranded correlation group — defeating the property's whole purpose. It is now exactly *quiescent ∧ `pending` ≥ 1*, as NU-040 always defined it.

- **Fixed — the two verification routes agree** ([VER-002] AC7). The SMT route and the ν state-class-graph route implemented different deadlock predicates and could return different verdicts for the same net. The disagreement was pinned in `spec/verification-fixtures/` and frozen pending this decision. Route B's reading won for `DeadlockFree`; the freeze is lifted, and a disagreement between routes is now a parity finding.

- **Fixed — counterexample replay checked a different predicate than the encoder.** In TypeScript and Java, the replayer's deadlock helper had no sink handling while only the `DeadlockFree` arm inlined one, so `JoinedOrDeadLettered` counterexamples were judged against a predicate z3 was never given (Rust applied sinks in both). Each replay arm now mirrors its own encoder arm.

- **Internal** — `encodeDeadlock` splits into a shared quiescence predicate plus a per-property clause across the flat encoder, the coloured encoder and the replayer in every language, so the three predicates can no longer drift into one another. The coloured quiescence arms, previously untested in every language, are now pinned.

Requirement count unchanged at 210 — VER-002 gained a property and five acceptance criteria, no new IDs.

### TypeScript runtime

**Every net with 32 or more places could silently stall on the production executor.** Every compiled net that crossed that size stopped firing.

- **Fixed — sparse enablement ignored places at the sign bit.** `PrecompiledNet.canEnableSparse` compared `(snapshot[w] & m)` — a *signed* int32, because JavaScript's `&` is — against `m` read unsigned from a `Uint32Array`. Any transition whose needs-mask included place id 31, 63, 95, … therefore never enabled on `PrecompiledNetExecutor`, while `BitmapNetExecutor` ran the same net to completion. If you hit this, the symptom was a net that went quiescent with tokens still sitting in front of a ready transition:

  ```ts
  // 40 places; `t` consumes from p31, the place that compiles to id 31
  const marking = await new PrecompiledNetExecutor(net, tokens).run(1000);
  marking.tokenCount(p31);  // 1 — never consumed. BitmapNetExecutor returns 0.
  ```

  `containsAll` received the identical `>>> 0` fix in be51666; the sparse path used by the production executor had not. **Rust, Java and Python are unaffected** (u64 / long arithmetic). Regression test: `tests/runtime/precompiled-net-bit31.test.ts`.

- **Internal — the differential property suites now reach word-boundary place ids.** Both the TypeScript and Rust harnesses generated 2–8 places, so place id 31 was unreachable and this entire class of bug was invisible to them. A second generator now builds 65–72 place nets with needs-mask draws pooled on ids 31 and 63, alongside the existing small-net generator. Compiled place ids are not generator indices, so the mapping is pinned explicitly — TypeScript assigns ids in first-reference order (pinned by a never-enabled anchor transition naming every place in ascending order), Rust by sorted name (pinned by zero-padded names).

**A timed-out `run()` no longer has to leave the net running behind you.**

- **Added — `run(timeoutMs, onTimeout)` takes a policy.** `Promise.race` abandons the losing promise; it does not cancel it. So a `run(timeoutMs)` that timed out rejected while the orchestrator loop kept firing transitions and mutating the marking after the caller had given up — actions and all. Java has let callers choose since `PetriNetExecutor.RunTimeoutPolicy`; TypeScript never got the port, and had no opt-out at all.

  ```ts
  // before: rejects, and the net keeps firing — HTTP calls after you gave up
  await exec.run(5_000);

  // now: rejects and shuts the executor down (in-flight actions still complete, [ENV-013])
  await exec.run(5_000, 'close');
  ```

  `'abandon'` remains the default, so **existing callers are unaffected**. It is the behaviour `run(timeoutMs)` has always had, and it is rarely the one you want — Java's own javadoc says as much. Both executors take the parameter, and the abandoned loop's outcome is now swallowed rather than surfacing as an unhandled rejection.

  Note that Rust and Python have no run-with-timeout at all; callers wrap `run_async` in `tokio::time::timeout`, which drops the future and so genuinely cancels the loop. Nothing in `spec/` covers run-timeout semantics for any implementation.

---

## Java 4.1.0 / TypeScript 4.1.0 / Rust 4.2.0 / Python 3.2.0 — 2026-09-04

**A subnet can be proven again, and [VER-006] now binds every route.** Both reported downstream against the 4.0.0 wave.

- **Fixed — `SubnetDef.verify()` can prove a subnet with an input port** ([MOD-051]). It allocates an environment place per input and in-out port but never chose an environment mode, so it inherited `ignore()` — under which [VER-006] refuses every proof. `verify` now takes the mode as a parameter: a Java overload, `verify_subnet_with_mode` in Rust, an optional parameter in TypeScript, `environment_mode=` in Python. `VerificationHarness` is unchanged in all four.
- **Fixed — [VER-006] binds Route B, not just the solver path.** The ν name-partition state-class graph returned its verdict without passing the vacuity guard, so an unbudgeted ν-net with an environment place under `ignore()` could report `Proven` for exactly the reason the guard exists to refuse. **Such a `Proven` from Java 4.0.0 / TypeScript 4.0.0 / Rust 4.1.0 / Python 3.1.0 was unsound.** Both routes now share one guard; new AC5.
- **Changed — one environment-mode default across the four.** Java, Rust and Python now default to `alwaysAvailable()`, matching TypeScript, which had defaulted that way alone. Verdicts change for nets with environment places: an `Unknown` becomes a real answer, and a query that returned a fast `Unknown` may now run to its timeout instead. Pass `ignore()` explicitly to keep the old treatment.
- **Changed — [VER-007] documents its reach and its trigger.** The strengthened invariant list has always reached the name-coloured encoder; only the flat path said so, and Java's javadoc said the opposite. New AC6, and all four API docs name the trigger: one `all()` / `atLeast(n)` or reset arc on a busy place drops every basis row whose support touches it, so draining an input queue is enough to leave IC3 without the net's conservation laws.
- **Internal** — `verify()` and `encodeScripts()` now reach the coloured encoder through one call site, and a shared fixture pins [VER-007] byte-for-byte across the four implementations.

Requirement count unchanged at 210.

---

## Java 4.0.0 / TypeScript 4.0.0 / Rust 4.1.0 / Python 3.1.0 — 2026-09-03

**One solver transport, verifier reach, ν-graph memory, and the proofs behind them.** Every verifier now runs the `z3` executable and sends it the same script, byte for byte; IC3 can be handed the net's minimal conservation laws, the ν state-class graph interns its two layers, and a zero colour budget is decided instead of declined. Each proof-backed change is proved in Lean before it is ported; Java, TypeScript and Rust carry the same tests, Python runs them through the binding.

---

### Executor

#### Fixed — an expired window no longer parks the executor (TypeScript)

`awaitWork()` read `millisUntilNextTimedTransition() === 0` as "no timer needed"
rather than "a boundary is already due", so it scheduled nothing. With no action
in flight the wait then held only the external wake-up promise, which a net with
no environment places has nobody to resolve: instead of reaping the expired
window on the next cycle, the executor slept until its run budget expired and
`run(ms)` rejected with `Execution timed out`. A `window()` whose deadline passed
while the event loop was blocked hit exactly this, so the symptom was
load-dependent. Both TypeScript executors were affected; Rust and Java already
returned immediately on a due boundary, and Python inherits the Rust behaviour.

---

### Verification

#### Changed — one solver transport: every verifier runs the `z3` executable (Rust, Python, Java, TypeScript)

The Java verifier no longer binds Z3 through JNI and the TypeScript verifier no longer loads the `z3-solver` WASM. Like Rust and Python they start one `z3` process per query, hands it the SMT-LIB2 script on stdin and reads the reply: no native library to put on `java.library.path`, no solver state shared between concurrent verifiers, a solver crash is an `Unknown`, and a wedged solver is killed by a watchdog. The `javasmt-solver-z3` dependency is gone; a `z3` executable (4.8.0 or newer, on `PATH` or named by `LIBPETRI_Z3`) is required at run time and `SmtVerifier.z3Available()` says whether one resolves. `LIBPETRI_SMT_DUMP` keeps every script and reply. **Breaking for Java** (4.0): `SpacerRunner`, `SmtEncoder`, `NameColouredEncoder`, `CertificateChecker` and `CounterexampleDecoder` now emit and read text; IC3 level invariants and the derivation-order counterexample listing are gone (the replay-ordered trace stays); the `Solver:` line is new in the report. **Breaking for TypeScript** (4.0): the 32 MB `z3-solver` dependency is gone and a `z3` executable is required at run time; `runZ3Spacer`, `encode`, `encodeColoured`, `checkCertificate` and `decode` are text-based and `createSpacerRunner` is removed; a solve no longer occupies the event loop or serialises behind a module mutex; with the replay disabled no proof is requested, so the violated result carries no trace. New requirement [VER-013].

The Rust transport, now the reference, gained what it lacked: a kill-on-drop guard, concurrent stdout/stderr drains, a wall-clock watchdog, a soft `-t:<ms>` budget with the `-T` backstop, the `timeout` reply classified, a version floor, and the two environment variables. Python gains `libpetri.z3_available()`; `HAS_Z3` only ever said the wheel was built with the SMT surface.

Scripts are byte-identical across the implementations, and the Java and TypeScript ports are checked against goldens the Rust verifier wrote. Making them identical surfaced three divergences in Java and the same three in TypeScript, all fixed: the name-coloured deadlock predicate excused a quiescent marking only when *every* marked place was a declared sink, where [VER-002] and the Rust encoder excuse it when *any* declared sink holds a token (one test had declared its dead-letter place a sink to compensate); the null-space basis dropped every mixed-sign conservation law, which the exact gate accepts and IC3 wants; and a property naming a place outside the net now refuses with `Unknown` on the flat path as it already did on the coloured one, instead of encoding a vacuous predicate.

#### Added — the scripts are a gate (Java, TypeScript, Rust, Python)

`encodeScripts()` (`encode_scripts` in Rust, `libpetri.encode_smt_scripts` in Python) returns the HORN and certificate scripts a verification would send to z3, without a solver. The scripts for every shared verdict-parity fixture are pinned under `spec/verification-fixtures/scripts/` (written by Rust, `scripts/smt-script-parity.py --update`) and every implementation diffs its own output against them byte for byte; a diff is a parity finding in whichever emitter drifted. A new fixture puts the name-coloured encoder under the same gate (`budgetPlaces` is a fixture field now).

#### Added — semiflow invariants for IC3, opt in (Java, TypeScript, Rust, Python)

The null-space basis is one basis of many: elimination folds a reset place into a chain's conservation law, the exact gate drops it, and on a reset-heavy net IC3 is left to rediscover every such law itself, which on a hundred-place net it does not do within any budget. `semiflowInvariants(true)` (`semiflow_invariants=True` in Python) unions the gate-validated P-semiflows, the net's minimal laws, into what the encoders and the certificate check receive; the report says how many with `  Semiflows encoded as invariants: N`. On the net that surfaced this, eight reachability queries that timed out at 120 s close in about a second. Off by default so reports stay byte-identical. Pure strengthening: a `Violated` can never become `Proven` (`semiflow_union_sound`), and the semiflows pass the same gate as the basis rows because semi-positivity alone is not enough (`semiflow_gate_is_necessary`). New requirement [VER-007].

#### Fixed — a zero colour budget is decided, not declined (Java, TypeScript, Rust, Python)

A ν-net marking with no budget token has a covering semiflow with initial sum 0, and the coloured encoder refused it, so quiescence fell back to the name-blind encoding and downgraded to `Unknown`. No coloured token can ever exist there, every mint, join and coloured consumer is dead, and the zero-slot plan is exact (`vacuous_colour_layer`), so it is now taken. The colour-slot bound also lets zero-constant semiflows cover their places before any positive law is summed, which tightens `k` on nets where a conserved counter happens to touch a coloured place. [NU-053] AC6.

#### Changed — the ν state-class graph interns its base class and name layer (Java, TypeScript, Rust, Python)

A Route B class cost about 4 KB, most of it a map of maps and a key string that millions of classes repeated; a medium ν-net exhausted 20 GB before it closed. Classes now share one base object per (marking, zone, earliest-ready times) and one name layer per canonical key. The reachable quotient and the verdict are unchanged (`interned_keys_eq`); class indices, and which of several violating classes a counterexample trace reports, may differ from a non-interned build. The intern key carries the earliest-ready times on purpose: `StateClass` equality ignores them but the conflict-priority prune reads them, and sharing across that difference would have changed prune decisions. Class identity is the pair of intern ids for the same reason, so two arrivals that agree on marking, zone and name layer but disagree on those times stay two classes. Two regression tests in each language pin it.

---

### Lean

`Semiflow.lean` and `Interning.lean` are new. The semiflow union is sound for any list of gate-validated laws; at `k = 0` every transition touching a covered place is dead, so dropping them reaches the same markings; exploring a worklist from key-preserving representatives reaches the same keys and edges provided the successor step is key-equivariant, with a witness that a step reading past the key loses a class, which is the exact shape of the earliest-ready hole above. Forty-six theorems are gated in CI; 24 of 210 requirements carry a proof fragment.

---

### Spec

[VER-007] Invariant Strengthening from P-Semiflows is new and is the first spec statement of the exact invariant gate; [NU-053] gains AC6; [VER-012] records the interning contract; [VER-013] Solver Transport is new: one `z3` process per query, the reply contract, and byte-identical scripts across implementations. 208 → 210 active requirements.

---

## Java 3.0.1 / TypeScript 3.0.1 / Rust 4.0.1 / Python 3.0.1 — 2026-08-20

**Three fix sets on top of 3.0.0.** A fifth executor divergence is closed and the rule behind it now covers token counts and consumption, not just presence. And the verifier stops taking the solver's word for it: every `Proven` discharges its own certificate, every `Violated` replays its own counterexample, and untrustworthy invariants are dropped before they reach the encoder. And the diagram pipeline stops drifting: the published TypeDoc plugin no longer embeds a viewer one build behind the one it ships beside, a failed mount says so instead of leaving an empty box, and every port now fails its build when its copy of the viewer bundle goes stale. Java, TypeScript and Rust are covered; Python inherits every Rust fix through the PyO3 bindings.

---

### Executor

#### Fixed — a transition's own output no longer revives its competitors mid-pass (Java, Rust, Python)

Within one firing pass, tokens produced by a synchronous action were visible to the enablement recheck of transitions still waiting to fire in that same pass. A higher-priority transition that drained a place and refilled it from its own output therefore let a lower-priority competitor through, where the reference executor kept it disabled until the next cycle. Outputs deposit in step 1 and firing is step 5, so the pass judges losers against consumption alone ([EXEC-001], [EXEC-003] AC3).

```java
// t_high (priority 1): consumes one(a), resets b, action produces one token to b
// t_low  (priority 0): consumes one(a), reads b
// marking: a = 3 tokens, b = 1 token

// before (compiled executors): t_high, t_low, t_high   ← t_low saw the refill
// now  (every executor):       t_high, t_high, t_high  ← t_low starves, as intended
```

Final markings were identical either way, so only firing order and starvation changed — which is why marking-based assertions never caught it. **In Java both compiled executors were affected, including `BitmapNetExecutor`**, the reference the other is checked against. TypeScript was already correct on both executors.

The rule governs token *counts*, not just presence ([EXEC-003] AC4): an `exactly(n)` or `atLeast(n)` gate re-evaluated during the pass no longer counts a same-pass deposit either, and a ν-correlated join whose input place received one waits for the next cycle. The first fix only hid the presence bit, so a place that already held a token still leaked its refill to a cardinality gate.

It also governs *consumption* ([EXEC-003] AC5). A draining arc — `all()`, `atLeast(n)`, or a reset — firing later in the same pass takes only the tokens the pass started with; a token deposited during the pass survives it and is there next cycle. Otherwise a gate that correctly refused to count a same-pass deposit would still swallow it. Deposits land at the tail of the FIFO queue, so the tokens taken are exactly the head prefix.

The visible case is a reset racing a producer in one pass:

```python
# emit: one(seed) -> data, action deposits three tokens
# reset_data: one(trigger), reset(data) -> cleared
# both are enabled at the start, so both fire in the first pass

# before (Java, Rust, Python): data == 0   ← the reset swallowed tokens it could not see
# now  (every implementation):  data == 3   ← they land next cycle, as TypeScript always did
```

TypeScript is unchanged here and always reported `3`: its outputs resolve on a promise, so they were never in the place when the reset ran. If you relied on a same-pass reset clearing a producer's output, put the reset in a later cycle.

If a net of yours depends on a competitor running in the same pass as the transition that refilled its place, it now waits one cycle.

---

### Verification

#### Fixed — invariants that cannot be trusted are no longer used (Java, TypeScript, Rust, Python)

**Re-run any proof you rely on.** The P-invariants the verifier computes are conjoined into the solver query to narrow its search, so a wrong one removes reachable states and manufactures a proof. Two ways that happened:

- The computation ran in floating point (TypeScript) or unchecked integers (Java, Rust). Every invariant is now re-derived in exact arithmetic and dropped if it does not check out. This caught a live Java defect where an unchecked `int` cast emitted corrupted weights once the true weight exceeded 32 bits.
- The incidence matrix linearises `all()` and `atLeast()` and omits reset drains entirely, so an invariant could be numerically perfect and still wrong about what firing does. Invariants carrying weight on a consume-all, at-least, or reset place are now rejected outright.

Dropped invariants are named in the report with the reason. Dropping only costs the solver a hint; it can never change a correct verdict.

#### Added — `Proven` is now a checked certificate, `Violated` a replayed trace (Java, TypeScript, Rust, Python)

The inductive invariant returned by IC3 used to be printed and otherwise ignored. It is now discharged against three conditions — initiation, consecution, and safety — before the verdict is returned, with the P-invariants re-proven as part of the candidate rather than assumed. Counterexamples are replayed against the net's own semantics, so a trace is reported in firing order instead of solver traversal order, and carries a confirmation flag.

Anything that fails downgrades to `Unknown` naming the condition, rather than reporting a verdict nobody checked:

```
=== RESULT ===
UNKNOWN: certificate check failed: consecution (VC2) was not UNSAT - solver returned
SATISFIABLE (witness: p0=2, p1=1); the IC3 certificate could not be independently
re-validated against the unstrengthened step relation, so PROVEN is withheld
```

The downgrade wording, the dropped-invariant reasons and the replay search are the same in all four implementations — literally the same text, so a disagreement between them is greppable rather than a matter of interpretation.

Both are on by default. `certificateCheck(false)` and `counterexampleReplay(false)` opt out per verifier (`certificate_check=False` / `counterexample_replay=False` on Python's `verify_net`); the cost is a few extra solver queries on an already-slow path.

**Source break (Rust, Python).** The replay is now the only source of a counterexample trace. The old decoder turned the solver's answer into an unordered pile of markings and labelled it a trace; it is gone, so with `counterexample_replay(false)` the trace comes back empty rather than arbitrarily ordered.

A shared fixture set (`spec/verification-fixtures/`) pins twelve net-and-property pairs to an expected verdict, so the four implementations cannot quietly disagree about an answer. Each language builds the nets from the same JSON contract and asserts the same verdict, Python included.

**Source break (Rust).** `VerificationResult` and `VerificationStatistics` gained fields and are now `#[non_exhaustive]`, so construct them from the verifier rather than by struct literal. `counterexample_confirmed` is `Option<bool>`: `None` when replay did not apply, `Some(false)` when it ran without confirming.

#### Fixed — `deadlock-free` with sink places follows the spec (Rust, Python)

[VER-002] defines the error condition as "(all transitions disabled) ∧ (no sink place has a token)". Java and TypeScript encoded exactly that. Rust encoded the opposite reading — a violation whenever some *non*-sink place still holds a token — in its SMT encoder, its ν-aware coloured encoder, and its counterexample replay. The two answers differ on a quiescent marking holding tokens in both a sink and a non-sink (Rust called it a violation; the spec does not) and on a net that drains completely (the spec calls it a violation; Rust did not). No fixture declared sink places, which is why nothing caught it. Two now do, in all four implementations.

---

### Lean

Since extended to the ν-match cache (`match_cache_lockstep`), the deadline-reap disagreement between the two backends, and the soundness of invariant strengthening — that last one is where the `all()` / `atLeast()` guard above came from: the proof would not close without a hypothesis the code never enforced. Thirty-seven theorems are gated in CI through `#print axioms`.

Two supporting artefacts ship with it. `lean/fidelity.toml` pins every shipped Rust function the proofs model, and CI fails when one changes until the model is re-checked, so a proof cannot quietly stop describing the code. `spec/coverage-matrix.md` is generated per requirement and states plainly what is proven, what is only mentioned, and what is merely tested — 21 of 208 requirements carry a machine-checked fragment today, each with a note saying what it does not claim.

---

### Diagrams

#### Fixed — the published TypeDoc plugin shipped a viewer one build behind (TypeScript)

`tsup`'s `onSuccess` copied the doclet's viewer resources into `dist/` before it built the IIFE bundle, so every published build paired a current viewer with a plugin embedding the previous one. `dist/` is what npm ships, so the lag was permanent rather than local. The copy now comes from the freshly built bundle.

#### Fixed — a failed diagram mount left an empty box (Java, TypeScript)

The init snippets wrapped an async `mount()` in a synchronous `try`/`catch`, so a rejection went unhandled and the page showed nothing at all. All three doc generators now paint a visible `.libpetri-diagram-error` message, bound their wait for the viewer bundle, and record which bundle drew the page in `data-libpetri-viewer` on the diagram container. Rust also stopped sharing one `var` binding across its mount loop, which sent every diagram's handle to the last container.

#### Changed — `libpetri/render-dom` renders through the canonical viewer (TypeScript)

`renderDotToContainer()` pinned Graphviz `engine: 'dot'` and drew diagonal spline edges while every first-party surface drew orthogonal ones. It now delegates to `mount()`, with the same signature and return shape. `dotToSvg()` from `libpetri/doclet` and a raw `dotExport()` piped to your own `dot` stay stock Graphviz by design; the README now states which path yields which.

The viewer's ELK stage is loaded on demand, so `mount(dot, el, { layout: 'graphviz' })` genuinely works without `elkjs` installed. Under the previous static import the whole module failed to load and the documented fallback was unreachable.

#### Added — drift gate on the mirrored viewer bundle (Java, TypeScript, Rust)

`scripts/build-viewer.sh` records the bundle digests in `spec/viewer-bundle.sha256`, and each port tests its own copy of `petrinet-diagrams.{js,css}` against them. A mirror left on an older bundle now fails that port's build instead of quietly rendering a stale viewer.

---

### Spec

`EXEC-003` gains AC3, AC4 and AC5: a loser is judged against the marking as consumed by earlier firings in the pass but before any tokens their synchronous actions produced; the rule governs token counts, not only presence; and a draining arc takes only the pass-start prefix. No requirement ID is added — the count stays 208.

---

## Java 3.0.0 / TypeScript 3.0.0 / Rust 4.0.0 / Python 3.0.0 — 2026-08-17

**A major version on every channel.** Three sets of changes land together. The production executor now behaves exactly like the reference executor: four divergences the differential suite never reached are closed. The verifier no longer returns `Proven` for nets it was analysing unsoundly. And two long-deprecated surfaces are gone: input guards in TypeScript and Rust, and Java's `NetExecutor`. Java, TypeScript and Rust are all covered; Python inherits every Rust fix through the PyO3 bindings.

Every channel carries at least one break, which is why all four take a major bump rather than the minor these waves usually get. If you only read one section, read *Verification* below: a `Proven` result from an earlier version may not hold.

---

### Executor — the production backend now matches the reference

The `PrecompiledNetExecutor` must be behaviorally identical to the `BitmapNetExecutor` reference. It wasn't, in four places. Each divergence is fixed, covered by new differential tests, pinned by new spec acceptance criteria, and retrodicted as a machine-checked counterexample in `lean/`.

#### Fixed — same-priority firing order now follows enablement time (Java, TypeScript*, Rust, Python)

When two transitions with equal priority were enabled in *different* cycles and became ready together, the precompiled executor fired them in declaration order instead of enablement order (EXEC-002: earliest enabled fires first). The per-priority ready queues now sort their occupied slice by `(enablement time, declaration order)` before draining. The fast path for all-immediate single-priority nets is untouched — it fires in declaration order on every backend, by design, and EXEC-002 AC4 now says so. The general path adds only an in-place sort of the few concurrently-ready transitions. *TypeScript already ordered correctly and is unchanged.

#### Fixed — a `read` arc sharing a place with a `reset` arc now sees the token (Java, TypeScript, Rust, Python)

The precompiled executor drained reset arcs before peeking read arcs, so a transition with both on one place found the place already empty and the firing failed. Reads now peek between input consumption and reset draining, matching the reference (EXEC-013 AC4):

```ts
Transition.builder('t')
  .input(one(trigger))
  .read(read(status))    // now observes the pre-reset front token
  .reset(reset(status))  // then drains
```

#### Breaking — two input arcs on one place are rejected at compile time (Java, TypeScript, Rust, Python)

`.input(one(p)).input(one(p))` never had coherent semantics: the reference executor silently under-consumed, and the precompiled executor corrupted its token rings (Rust panicked). Compilation now fails with a descriptive error (CORE-030). Use a single arc with `exactly(n)` / `atLeast(n)` instead.

Arcs that collide only because a fusion set merged their places or channel composition merged their transitions still merge, so nets that built before still build:

```
one        + one         →  exactly(2)
one        + exactly(n)  →  exactly(n + 1)
exactly(n) + exactly(m)  →  exactly(n + m)
all        + all         →  all
atLeast(n) + atLeast(m)  →  atLeast(max(n, m))
```

Anything else (`one` + `all`, `exactly` + `atLeast`) is rejected at build, naming the seam, both cardinalities and the place:

```
Fusion set 'limiter': input arcs one() and all() collide on place 'slots' and have no
additive merge (MOD-021 rule (c)). Use a single arc with exactly(n) / atLeast(n).
```

#### Breaking — channel composition rejects mismatched arc kinds on one place (Java, TypeScript, Rust, Python)

Merging a caller transition with an instance channel used to union the two arc sets blindly, so a caller `input(P)` meeting an instance `read(P)` — or worse, `reset(P)` — produced a transition with no coherent firing semantics. MOD-021 rule (d) has always called that a conflict; nothing enforced it. Now it throws:

```
Channel composition 'attempt': conflicting arc kinds on place 'slots' — caller-side
[input] vs instance-side [read]. Different arc types on one place cannot be merged
(MOD-021 rule (d)). Resolve explicitly.
```

Sides that declare the *same* set of kinds on a place are unaffected — those reconcile pairwise as before. If a composition of yours built before this release and now throws, one side is testing a place the other consumes; give them separate places.

#### Fixed — tokens on places the net doesn't declare are no longer lost (Java, TypeScript, Rust, Python)

Three seams can hand an executor a token for a place the compiled net doesn't know about, and all three behaved differently. An **initial marking** naming an undeclared place lost those tokens on the precompiled executor while the reference kept them; on the **produce** and **inject** seams the reference executor *threw* `Unknown place`. All three seams now retain the tokens in the observable marking on every backend (CORE-072): inert — no arc can touch them — but never dropped and never fatal.

The first token to reach a given undeclared place is reported once per executor, as a `WARN` log-message event on logger `libpetri.runtime`, so retention is not silent.

#### Lean — the engine hot loop is now formalized

`lean/` grew a second axis beyond verifier-abstraction soundness: the flat ring-buffer token pool at full fidelity. It proves `token_conservation` — every pre-fire token is delivered, reset-destroyed, or surviving, as an order-preserving list equality — plus dirty-set soundness (CONC-005), the Bitmap/Precompiled refinement on the immediate fragment, and the ready-ordering theorem behind the firing-order fix. All four pre-fix divergences ship as `decide`-checked witnesses. Every definition names the shipped Rust function it models. `lake build` stays dependency-free and CI-gated (`sorry` grep + `#print axioms`).

---

### Verification — no more false `Proven`

#### Fixed — false `Proven` on `all()` / `atLeast()` inputs (Java, TypeScript, Rust, Python)

If you use `lp.verify(...)` / `Verifier` / `verify()` on nets with `all()` or `atLeast()` inputs, re-run your proofs — a `Proven` result from an earlier version may not hold.

**The state-class graph consumed one token where the executor drains the place.** `all()` and `atLeast()` inputs take every matching token when they fire, but the state-class graph subtracted a single token from the successor marking. Every state reached *after* such a firing was therefore computed against a marking that still held tokens the executor had already consumed — so a downstream inhibitor arc looked permanently blocked, and states the executor really reaches were reported unreachable.

```java
// p holds 3 tokens; t drains it
Transition.builder("t").input(In.all(p)).output(Out.place(q)).build()
// after firing: executor leaves p empty, the SCG used to leave 2 tokens in p
// → any transition inhibited by p was pruned from the graph
```

This affected timed reachability (`StateClassGraph`, `VER-010`) and the ν-partition quotient (`VER-012`) in all three implementations. All three now route the successor computation through the single `consumptionCount` definition of `IO-007`.

#### Breaking — input guards removed (TypeScript, Rust, Python)

Input arcs no longer carry a per-token value predicate. `IO-006` removed guards from the specification in February; Java had already dropped them, while TypeScript and Rust kept shipping them — this release finishes that change.

The removed surface:

```rust
// Rust — gone
one_guarded(&p, |v: &Msg| v.ready)
exactly_guarded(2, &p, ...)
all_guarded(&p, ...)
at_least_guarded(2, &p, ...)
```

```ts
// TypeScript — the optional second/third guard argument is gone
one(p, (v) => v.ready)
exactly(2, p, (v) => v.ready)
all(p, (v) => v.ready)
atLeast(2, p, (v) => v.ready)
```

`In::has_guard()` / `In::guard()` and the `GuardFn` type are removed in Rust; the `guard` field is removed from every input-spec variant in both languages, and TypeScript's `GuardSpec` is renamed `PredicateSpec`.

**Why.** A guarded `all()` consumed only the matching tokens, but the SMT encoder never inspected guards and emitted "place emptied" for every consume-all input. The abstract successor was *smaller* than the concrete one — an under-approximation, which is exactly how a place-bound query returns a false `Proven`. Guards were unsound in combination with verification and had no encoder-side fix that preserved them.

**Migrating.** There is no drop-in replacement — this is deliberate ([NU-021]). Filter inside the action and re-emit, or model the distinction structurally:

```ts
// before
.input(one(inbox, (m) => m.priority === 'high'))

// after — route at the producer, so the net structure carries the distinction
.input(one(highPriorityInbox))
```

On correlated (ν) inputs, name equality remains the per-token filter and is unaffected.

#### Breaking — output specs are enforced at runtime (Rust, Python)

`IO-015` validation now runs on every firing. Java and TypeScript already did this; Rust (and therefore Python) treated the output spec as documentation.

```python
.output(lp.and_(lp.out(a), lp.out(b)))   # declares BOTH
# action writes only to `a`:
#   before → accepted, one token lands in a
#   now    → firing fails, NOTHING is deposited, inputs stay consumed
```

A violation emits `TransitionFailed` carrying the diagnostic — `[IO-015] 't': output does not satisfy declared spec (expected and('a', 'b'), produced ["a"])`. Under the default no-op event store it is silent, exactly as an action that raises is silent; pass an event store to observe it.

Validation is by *place*, not by token count: `out(P)` still permits an action to emit any number of tokens to `P`.

The most common way to trip this — declaring an output and never binding an action — is already a compile error as of [CORE-043] in the previous release. What this check adds is the case no static analysis can decide: a hand-written action that produces nothing, or produces on only some paths.

**`ctx.flush()` is an atomicity boundary** (Rust and Python only; Java and TypeScript have no equivalent). Places written by a published batch count towards satisfying the spec — a streaming action that flushes its `chunk` branch and writes `done` at completion satisfies `and(chunk, done)`. But published tokens are *not* withdrawn when validation later rejects the firing: flush one half of an `and` and return without the other, and the violation is reported while the flushed token stays in the marking. This was previously unspecified; [IO-015] now states it (AC7). An action needing all-or-nothing output must not flush.

To keep the previous behaviour:

```python
lp.run_sync(net, options=lp.ExecutorOptions(skip_output_validation=True))
```

which brings us to —

#### Fixed — `skip_output_validation` was inert (Rust, Python)

The builder accepted the flag and dropped it, so the documented escape hatch did nothing, in both `PrecompiledExecutorBuilder` and Python's `ExecutorOptions`. Java and TypeScript honoured it throughout. It now works everywhere.

#### Fixed — `Out.ForwardInput` forwarded one token (Java, TypeScript)

A batched input paired with `forwardInput` re-emitted a single token instead of one per token consumed, silently destroying the rest. Rust was already correct.

```java
.input(In.all(p))            // consumes 3 tokens
.output(Out.forwardInput(p, q))
// before: q receives 1 token   now: q receives 3, in consumption order
```

#### Fixed — XOR branch ambiguity resolved consistently (TypeScript)

When several `Out.Xor` branches match and one subsumes all the others — `and(a, b, c)` against `and(a, b)` — the most specific branch is selected rather than the firing being rejected. Java already did this and Rust gained it here; TypeScript was the outlier. Genuinely overlapping branches (`and(a, b)` vs `and(b, c)`) remain a violation.

#### Added — `lean/`, a machine-checked soundness development

A dependency-free Lean 4 development (`lake build`, no Mathlib) proving **Proposition 1** — `α(R(N)) ⊆ R(N̂)`, that the verifier's untimed abstraction really over-approximates the executor — with decidable counterexamples showing the side conditions cannot be dropped, and models retrodicting two historical false-`Proven` defects. CI builds it and rejects `sorry`/`admit`.

---

### Java — `NetExecutor` removed

`NetExecutor`, deprecated in 2.13.0 with `forRemoval = true`, is deleted. It walked the `PetriNet`
directly instead of compiling it, so it was the one Java executor whose firing path was not covered
by the bitmap/precompiled differential suite, the same suite that found the four divergences above.

Replace it with `PrecompiledNetExecutor` (production) or `BitmapNetExecutor` (reference). Both carry
the same `create(...)` / `builder(...)` surface, so the migration is a type rename:

```java
// before
try (var executor = NetExecutor.create(net, initial)) { ... }

// after
try (var executor = PrecompiledNetExecutor.create(net, initial)) { ... }
```

The JMH suite loses its `ref_*` benchmark arms and the report's `Reference` column with it.

---

### Spec

209 → 208 active requirements. `EXEC-011` (Guarded Token Consumption) tombstoned alongside `IO-006`. `NU-021` retitled *Match as the Sole Per-Token Filter*, fixing the composition order should a unary filter ever return. `IO-014`, `IO-015`, `VER-004`, `VER-010` and `VER-012` amended; `CONC-007` / `CONC-008` retargeted.

The executor fixes added acceptance criteria only — no new requirement IDs, so the count is unchanged. `EXEC-002` AC3/AC4 pin the cross-backend ready order and carve out the all-immediate fast path (mirrored in `CONC-023` AC4); `EXEC-013` AC4 pins read-before-reset; `CORE-030` AC3 pins duplicate-input rejection; `CORE-072` AC3/AC4 pin unknown-place retention and its `WARN` diagnostic. `MOD-021` now carries the canonical input-arc merge table, which `CORE-030` and `MOD-061` reference instead of restating.

## Java 2.14.0 / TypeScript 2.13.0 / Rust 3.7.0 / Python 2.16.0 — 2026-08-03

**A transition that declares an output but can never produce one now fails to compile ([CORE-043], new).**

Originally reported and prototyped by [@mpetris](https://github.com/mpetris) in #55.

The builder's default action is `passthrough()`, which produces nothing, so a transition declaring
`Arc.Out` that never binds an action consumes its input and produces nothing on every firing — and
verification never caught it, because the state-class graph and SMT encoding read production from
the `Arc.Out` spec, not from the bound action. Compiling *or verifying* such a net now fails,
naming the transition: bind an action that produces the output (`fork()` moves the input token
across), or drop the spec if the transition is a sink. The check is unconditional, so this is a
deliberate break for nets that ran under `skipOutputValidation`.

Also in this release:

- `TransitionAction.passthrough()` (Java) returns a singleton, and `isPassthrough(action)` is now
  public in Java, TypeScript and Rust (Python has no such predicate; the check runs Rust-side).
- Java's subnet channel merge collapses `passthrough()` instead of wrapping it, matching TypeScript
  and Rust, so a merged transition that produces nothing stays recognisable.
- **Fixed:** three Rust benchmarks (`single_passthrough`, `precompiled_single_passthrough`,
  `owned_single_passthrough`) declared an output while bound to `passthrough()`, so they measured
  the validation-failure path rather than the minimum-overhead path they name.

## TypeScript 2.12.1 — 2026-07-26

**Executor hardening: failure containment + timeout output isolation (ports the Java fixes).**

- **Failure containment.** A synchronous failure during a firing — a throwing `EventStore.append`, an action that throws before returning its promise, or one returning a non-thenable — now fails only that transition (emitting `transition-failed`) instead of unwinding the orchestrator loop and rejecting `run()`. Event emission is swallowed at a single guarded choke point so a throwing store cannot escape.
- **Timeout output isolation.** `Out.Timeout` now detaches the action's context and produces the timeout branch into a fresh collector, so output the action wrote before the budget expired is discarded rather than merged with the timeout branch (previously a spurious `Xor` "multiple branches" violation, or a doubled token under `And`). Applies to `BitmapNetExecutor` and `PrecompiledNetExecutor`.

Closes the [EXEC-030] / [IO-013] divergence tracked in `spec/00-index.md`; the lifecycle surface ([ENV-015]/[ENV-016]) remains a Java-only follow-up.

## Java 2.13.0 — 2026-07-26

**Executor hardening: failure containment, timeout isolation, observable lifecycle, safe cross-thread `marking()`.**

Three defects could kill or corrupt a running net, all reachable without concurrency. Actions are invoked inline on the orchestrator thread (the javadoc, `README.md` and `CLAUDE.md` had claimed a task pool); the fixes and doc corrections apply to `BitmapNetExecutor`, `PrecompiledNetExecutor` and `NetExecutor`. Spec updated: [IO-013], [EXEC-022], [CONC-002], [CORE-071] amended and [ENV-015]/[ENV-016] added; the TypeScript port of the containment and timeout fixes is tracked in `spec/00-index.md` as a follow-up.

Fixes:

- **Failure containment.** An unchecked throw from a firing (a synchronous action throw, a `null` return, a `CancellationException` that `join()` rethrows unwrapped, a throwing `EventStore.append`) now fails just that transition instead of unwinding the loop. Consumed tokens are lost per [EXEC-031], the transition is marked dirty, and both the presence bitmap and the ν fast-path match cache are reconciled so a throw mid-consume cannot leave a phantom token or a desynced correlation matcher (which would otherwise silently wedge a ν join into false quiescence). `Error` (OOM, `StackOverflowError`) is repaired and rethrown to terminate the run rather than being retried. Termination bookkeeping runs in a `finally` and completes even if the final event emit throws, so `awaitTermination` cannot hang.
- **Timeout isolation.** `Out.Timeout` detaches the action's `TransitionContext` and harvests a fresh collector the action cannot reach, so a late write from an abandoned action can no longer surface in the next firing (previously reachable on the pooled `PrecompiledNetExecutor` context). Timeout transitions get a fresh context per firing; everything else keeps the zero-allocation path. The budget branch is selected by provenance, so a `TimeoutException` the action itself raises is an ordinary failure, not the declared branch. The timer arms a `copy()` of the action's future, never the caller's, and no longer calls `cancel(true)` (which did nothing).
- **`marking()` cross-thread.** Reading `marking()` from a monitoring thread while the loop ran corrupted the live net (`PrecompiledNetExecutor` cleared and rebuilt the shared marking off-thread). The orchestrator now publishes an owned best-effort snapshot for foreign readers; on its own thread, or once stopped, `marking()` returns the exact live marking as before. `Marking.copy()` is orchestrator-only.
- **`inject()` / lifecycle.** `inject()` after termination completes `false` rather than hanging; the post-enqueue recovery no longer discards already-queued events under a concurrent `drain()` ([ENV-011]). `close()` shuts down the `ExecutorService` only when the executor created it.

New API (all `PetriNetExecutor` additions are `default`):

- `Builder.uncaughtActionHandler(ActionFailureHandler)` on every executor: an out-of-band sink for action failures, since the default `EventStore.noop()` makes the `TransitionFailed` event (and the token loss) silent. libpetri logs at WARNING only when no store actually recorded the failure; a configured handler is always invoked, and one that throws is swallowed.
- `run(Duration, RunTimeoutPolicy)` (`ABANDON` keeps the historical behaviour and is the default; `CLOSE` stops the loop), `awaitTermination(Duration)`, and `terminateNow()` (stop without waiting for in-flight actions; an explicit escape hatch from [ENV-013], never invoked by `close()`).

Deprecations:

- `Builder.executor(ExecutorService)` renamed to `orchestratorExecutor(ExecutorService)` on `BitmapNetExecutor`/`PrecompiledNetExecutor` (the old name delegates; `NetExecutor.Builder.executor` keeps its name with corrected docs). It hosts the loop, not action dispatch.
- `NetExecutor` (superseded by `PrecompiledNetExecutor` and `BitmapNetExecutor`), `TransitionAction.withTimeout` (cannot stop an action; use `Arc.Out.timeout`), and `BitmapNetExecutor.create(net, initial, eventStore, executor)` (use the builder), all `forRemoval` in 3.0. `TransitionContext.scopedValue()` is deprecated (it exposes `ScopedValue` in the signature) but not yet `forRemoval`, pending a libpetri-owned carrier.

Cleanups: removed the write-only `AtomicLongArray markedPlaces` and the per-poll `CompletableFuture.anyOf` (completion already signals via the lock-free queue plus semaphore); corrected three bogus `@SuppressWarnings("deprecation")`; added the first `Out.Timeout` JMH benchmarks.

## Java 2.12.0 / TypeScript 2.12.0 / Rust 3.6.0 / Python 2.15.0 — 2026-07-14

**Feature: scalable exact ν-net deadlock-freedom (NU-052 + NU-053), with full-precision soundness**

Two opt-in additions to ν-net verification, plus the soundness hardening that makes them exact. Rust is the source of truth; Java and TypeScript port it byte-faithfully and Python inherits it through the Rust runtime. Defaults are unchanged.

- **NU-052 — conflict-only priority for the name state-class graph (Route B).** An opt-in `PrioritySemantics{NONE,CONFLICT}` prunes the interleavings the eager, priority-ordered executor never produces, so Route B stops reporting spurious drain-steal stalls. `NONE` stays the default and reproduces prior behaviour byte-for-byte. Pruning is DBM-precise: it fires only when the higher-priority transition is ready no later than the lower in the class's zone (`readyEarliest[H] <= readyEarliest[L]`), and only under real token competition on a shared consumed input.
- **NU-053 — EXTENDED-coloured quiescence in the Route A SMT/IC3 encoder.** `DeadlockFree` / `JoinedOrDeadLettered` are decided by a colour-aware deadlock predicate over the EXTENDED fragment (coloured relays/drains and carrier places), with XOR output branches classified independently. The verifier defers to Route A when Route B truncates, and does not downgrade an exact coloured verdict.
- **Structural colour bound (soundness).** The colour-slot count is now a non-negative P-semiflow bound (`Σ coloured M ≤ y·M0`) rather than the raw initial budget, so a fork whose colour outlives its refunded budget can no longer under-approximate into a false `Proven`. A net with no covering semiflow (a genuinely unbounded colour leak) falls back to the sound over-approximation.
- **Fixes:** an unresolved property place now reports `Unknown` instead of a vacuous `Proven`; the conflict-priority guard no longer prunes a name-disabled join or a non-competing shared place.

## Java 2.11.0 / TypeScript 2.11.0 / Rust 3.5.0 / Python 2.14.0 — 2026-07-09

**Feature: opt-in EXTENDED ν-net fragment (drain/relay + fork-threaded co-mint) (NU-051)**

The Route B name-partition quotient ([NU-050] / [VER-012]) gains an opt-in EXTENDED mode that decides two further ν-net shapes exactly, without weakening its soundness. BASE stays the default and reproduces the shipped mint → matched-join behaviour. Rust is the source of truth; Java and TypeScript port it byte-faithfully and Python inherits it through the Rust runtime.

- **Coloured consumer (drain/relay):** a non-match transition may consume a coloured place, relaying the correlation name into its coloured outputs or draining it (dead-letter). It is admitted only when it consumes a single coloured input at count exactly one, and the role carries just the input place name.
- **Carrier places:** authors may declare intermediate places that thread a fork-minted name to a ν-join input (`carrierPlaces` / `carrier_place(s)`); the mint co-mints one fresh name into them. An unknown carrier name fails loudly (builder rejection or `Unknown` with a reason) instead of silently producing a spurious deadlock.
- **Sound by construction:** the relay emits exactly one symbol per coloured output, matching the base marking's one-token-per-output rule, so the name layer never over-counts or equates two distinct names into a false PROVEN. The consumer is admitted only at count exactly one, so no base-enabled firing is dropped.
- **Reset/read/inhibitor-on-coloured tightening now applied in BASE too:** a net with a reset, read, or inhibitor arc on a coloured place is rejected to the sound over-approximation in both modes, closing a pre-existing name-layer drift.
- When EXTENDED is requested but the net falls outside the fragment, the verifier surfaces a short "EXTENDED declined" note rather than falling back silently.

## Java 2.10.5 / TypeScript 2.10.5 / Rust 3.4.5 — 2026-07-08

**Viewer: orthogonal (right-angle) edge routing**

The canonical Petri-net viewer now draws its own orthogonal edge routes rather than letting Graphviz route them. It renders the pinned graph with engine `nop2` and supplies each edge's ELK route as a `pos=` spline clipped to the visual node boundary, so edges turn at right angles on a net of any size. This replaces the prior `nop1` mode (curved edges): Graphviz's own `splines=ortho` router is avoided because its maze allocator overruns the @viz-js/viz wasm heap and hard-crashes on large nets.

- Arcs sharing an endpoint bundle into a common trunk (`elk.layered.mergeEdges`) so dense fan-in/out reads as one labelled bus. Accepted trade-off (EXP-004): collinear arcs over-paint along the shared trunk, while arrowheads and labels keep each arc type distinct at the endpoints.
- The shared `petrinet-diagrams.js` bundle (Java taglet, Rust `libpetri-docgen`, TS doclet) is rebuilt from the pinned toolchain; no mapper-DOT or spec change.

## Java 2.10.4 / TypeScript 2.10.4 / Rust 3.4.4 / Python 2.13.2 — 2026-07-02

**Fix: ν-net join match dropped by `bindActions` (NU-030)**

Follow-up to 2.10.3, which fixed the composition drop sites (`mergeTransitions`, `rebuild_with_name`) but missed a third: binding actions rebuilds every transition (`rebuildWithAction` / `rebuild_with_action`) to attach its action, and the Java and TypeScript path never carried `matchSpec` forward. A net composed with an intact ν-net join lost its correlation the moment actions were bound, reverting a correlated join-by-id to a plain FIFO AND join at runtime (pairing tokens by arrival order across overlapping fork/join generations, a stale cross-group result). A bind renames no places, so the match is carried as-is, unlike the compose/rename rebuild.

- **Java / TypeScript:** the action-bind rebuild now carries the transition's `matchSpec`. Rust already carried it, so this locks the behaviour in with tests; Python inherits through the Rust runtime.
- Regression tests added across all four languages: a structural check that a bound transition keeps its match, and a behavioral check that a bound matched join pairs by name, not FIFO (both executor backends where applicable).

## Java 2.10.3 / TypeScript 2.10.3 / Rust 3.4.3 / Python 2.13.1 — 2026-07-01

**Fix: ν-net join match dropped during modular composition (NU-030 / NU-060)**

Composition could silently drop a ν-net join's correlation (`matchSpec` / `match_spec`), reverting a correlated join-by-id to a plain FIFO AND join. At runtime that pairs tokens by arrival order instead of by name, so an overlapping fork/join could serve a stale cross-group result.

- **Rust / Python:** the rename/substitute rebuild (`rebuild_with_name`) never carried `match_spec`, so any ν-net join inside a port-composed or instantiated subnet lost its match (a violation of the NU-030 MUST). The match now follows the same place rewrite the arcs do. Python inherits the fix through the Rust runtime.
- **Java / TypeScript / Rust:** the channel-merge path (`mergeTransitions` / `merge_transitions`) dropped the match on fusion. It now carries a surviving one-sided match forward, and rejects a merge where both sides carry a match rather than silently dropping one (NU-060). The MOD-031 declared-to-actual place map is carried through the merge too, so a merged transition's composed action still resolves its declared place constants.
- Regression tests added across Java, TypeScript, Rust, and Python, including a behavioral test that a composed matched join pairs by name, not FIFO.

## Java 2.10.2 / TypeScript 2.10.2 / Rust 3.4.2 — 2026-06-26

**Fix: bundled viewer WASM rendered blank in rustdoc-embedded diagrams**

The doc generators inline `petrinet-diagrams.js` as a `<script>` inside a Markdown doc comment. @viz-js/viz embeds the Graphviz WASM as a string whose bytes include raw newlines; when the doc comment isn't a clean leading HTML block (e.g. it has preceding `///` prose), rustdoc's Markdown renderer collapsed those newlines, dropping WASM bytes and producing `CompileError: signature index out of range` in every browser.

- The viewer bundle is now built with esbuild template-literal lowering + `lineLimit`, so no raw newline lands inside a string literal and lines stay short (rustdoc no longer scans multi-megabyte lines). The bundle is pure ASCII and survives Markdown inlining unchanged.
- `check-viewer-wasm.mjs` gains a Markdown-resilience gate: it re-validates the embedded WASM after a newline-collapse pass, so a regression that reintroduces raw newlines fails the build.
- Verified by regenerating the downstream consumer's rustdoc page with the rebuilt asset: the diagram renders in Chrome 145 with no errors.

## Java 2.10.1 / TypeScript 2.10.1 / Rust 3.4.1 — 2026-06-26

**Doc-generator viewer bundle: WASM validation + anti-drift CI gate**

The baked Graphviz-WASM in the shared `petrinet-diagrams.js` (Java taglet, Rust `libpetri-docgen`, TS doclet) is now validated before it can ship — closing the gap where a corrupt bake renders blank docs but passes all unit tests (which mock `@viz-js/viz`).

- **Build gate:** `npm run build:viewer` now runs `check-viewer-wasm.mjs`, which `WebAssembly.validate`s the WASM embedded in the built IIFE and renders a graph through `@viz-js/viz`. `scripts/build-viewer.sh` inherits it, so a bad bundle can't reach the resource dirs.
- **CI:** new `viewer` job builds the bundle, runs a headless-Chromium render smoke test (`smoke:viewer`, asserts an `<svg>` appears), and fails on viewer-asset drift (`git diff --exit-code`) — the committed assets must be the reproducible output of the locked toolchain.
- **Pinned + rebuilt:** `@viz-js/viz` (`3.28.0`) and `esbuild` (`0.27.3`) are exact-pinned so the bundle is reproducible; dependabot bumps are now gated by the checks above. The three resource bundles are rebuilt on the pinned toolchain, resolving prior 3.27/3.28 drift. No viewer behaviour change.

## Java 2.10.0 / TypeScript 2.10.0 / Rust 3.4.0 / Python 2.13.0 — 2026-06-11

**Amortised O(1) ν-join addition (monotonic FIFO fast-path)**

The `IncrementalMatcher` (ν-join correlation, both executors and all four bindings) now keeps ready names in a FIFO deque while they arrive in non-decreasing `(oldest-ts, name)` order, which is the canonical fork/join case and any time-ordered seed, making `add`/`consume` amortised **O(1)** (previously O(log n) on the heap insert). It migrates to the lazy-deletion min-heap on the first out-of-order push and re-enters the fast path once fully drained, so `best()` stays byte-identical to `selectMatchName` (NU-022) on arbitrary inputs. Semantics unchanged; Python inherits via the Rust runtime.

## Java 2.9.0 / TypeScript 2.9.0 / Rust 3.3.0 / Python 2.12.0 — 2026-06-10

**Incremental ν-join matcher: O(N²) → O(N log N) drain (NU-022)**

The correlated-join matcher no longer rebuilds a full name index over every token on each enablement check. For One/Exactly correlated inputs an `IncrementalMatcher` maintains, per input, a `MinQueue` (two-stack amortized-O(1)-min FIFO) of timestamps-per-name plus a lazy-deletion `(oldest_ts, name)` min-heap, so `add`/`consume` are O(log n) and `best()` is an O(1) read. Draining N ready correlation groups drops from O(N²) to O(N log N). Purely additive and semantics-preserving across all four bindings and both executors (bitmap + precompiled); AtLeast/All correlated inputs keep the reference `selectMatchName` path.

- **Determinism is now normative ([NU-022]):** the `(oldest-ts, then NameId)` tie-break is byte-identical across implementations, and the incremental `best()` returns byte-identical results to `selectMatchName`, verified by per-language 400-seed differential tests (`MatchEngineIncrementalTest`, `incremental_matches_select_byte_for_byte`, `incremental-matcher.test.ts`).
- **Benchmarks:** firing-check benchmarks (depth 10–500, arity 2–8, guarded, scatter-gather, budgeted, plus a plain-join baseline) added in Java (JMH), Rust (criterion), TypeScript (vitest), and Python (pytest-benchmark).
- Spec: new **NU-022** (Deterministic Match Selection) in `spec/12-nu-nets.md`, registered in the index.

## Java 2.8.0 / TypeScript 2.8.0 / Rust 3.2.0 / Python 2.11.0 — 2026-06-09

**ν-nets — correlated fork / join by identity (NU-001..060)**

A transition can mint an opaque correlation **name** (`ctx.freshName()` / `ctx.fresh_name()`) on a fork and **join by name equality**, re-merging exactly the sibling tokens of one forked unit of work — no correlation smuggled through mutable external state. Identity is a *projection of the token payload* (a `MatchSpec` declares a `value → NameId` key), so `Token`, the event log, and the v3 session-archive formats are unchanged — purely additive across all four bindings and both executors (bitmap + precompiled).

- **Model:** new `NameId` (opaque, equality-only) and `MatchSpec` (name correlation over a subset of a transition's input places). A transition with no match spec keeps the existing fast path, gated on a per-transition flag. The firing tie-break (`selectMatchName` / `select_match_name`) is byte-identical across languages.
- **Decidability ledger (NU-040):** a typed `Budget` place bounds live correlation groups — "≤ k live groups" is a structural `PlaceBound(Budget, k)` checkable with the existing LIA encoder. Safety/coverability is decidable; unbounded fresh names make reachability/liveness undecidable, stated honestly in-spec.
- **Verification (NU-050):** the SMT verifier is ν-aware. New `BranchPlaceBound` / `JoinedOrDeadLettered` properties; a budget-place declaration (`budgetPlaces(...)` / `budget_places=`) asserts the bounded fragment. The name-blind baseline over-approximates matched transitions (sound for `Proven` on reachability-safety bounds); on top of it all four bindings decide ν-join correlation **exactly** by two routes:
  - **Route A** (NU-050 #1): bounded name-colouring (`k` = budget) for budget-declared, untimed reachability-safety. Budget must be conserved across a mint→join pair; a budget-inflating net falls back to the over-approximation.
  - **Route B** (VER-012): a solver-free **name-aware state-class-graph name-partition quotient** for the cases Route A can't reach — quiescence, budget-less but structurally name-bounded nets, and name × time. Returns `Unknown` only on genuine unboundedness (graph truncation), never an unsound verdict. New `nuMaxClasses` / `nu_max_classes` knob.
- **Visualization (EXP-018):** correlated input edges render teal with a `⟨n⟩` name label alongside the cardinality label; identical across the three doc generators and debug-ui.
- **Python:** `verify(...)` gains an `initial_marking=` argument (the binding previously had no way to seed initial tokens).
- Spec: new `spec/12-nu-nets.md` (NU-001..060, with NU-050 Route A + Route B), new **VER-012** (name-aware state-class graph), plus index, I/O, verification, and export edits.

## Java 2.7.1 / TypeScript 2.7.1 / Rust 3.1.1 / Python 2.10.0 — 2026-06-05

**`bindActions` preserves the MOD-031 place correspondence (MOD-031 ∩ CORE-042)**

- Binding a transition's action *after* `instantiate` — the structure-only subnet + late-binding idiom (`instantiate(prefix).bindActions({…})`, then `compose(bindPort(…))`) — now keeps the declared→actual place correspondence established at instantiation. A hardcoded-constant action bound this way resolves its declared places and fires under composition, matching the baked-into-the-def path. The action-swap rebuild previously dropped the correspondence.
- **Java / TypeScript / Rust:** the action-rebind seam (`rebuildWithAction` / `rebuild_with_action`) now carries the correspondence (`placeAlias` / `local_name_map`) forward. No-op for hand-written / directly-composed transitions.
- **Python:** new `Instance.bind_actions(mapping)` (MOD-030) plus `NetBuilder.compose_instance(instance, bindings)` to compose a pre-bound instance — actions bound after `instantiate` resolve their author-local place names after the merge.
- Spec: **MOD-031** strengthened with an explicit binding-preservation requirement and acceptance criterion (`spec/11-modular-composition.md`).

## Java 2.7.0 / TypeScript 2.7.0 — 2026-06-05

**Action place resolution under composition (MOD-031)**

- A transition action MAY reference places by their **declared** (pre-instantiation, pre-port-binding) identity. After `instantiate(prefix)` and/or `compose(bindPort(...))`, the action-facing context (`input`/`inputs`/`read`/`output`) resolves a declared place to the actual composed place via a per-transition declared→actual correspondence. Hardcoded-constant actions — including `Out.xor` branch selection — now work unchanged under composition, where previously only port-agnostic (`ctx.inputPlaces()`) actions did. Place-set discovery (`inputPlaces`/`outputPlaces`) still returns the actual composed places.
- **Java / TypeScript:** new. `Transition` carries the correspondence (Java `placeAlias: Map<Place,Place>`; TS name-keyed), populated by the subnet rewriter — chaining correctly through nested instantiation ([MOD-013]) — and consulted by `TransitionContext`.
- **Rust / Python:** already shipped the mechanism (`Transition::local_name_map` + pyo3 adapter); MOD-031 formalises it in the spec and adds conformance tests.
- Spec: new requirement **MOD-031** in `spec/11-modular-composition.md` (Action Binding). Not consulted by enablement, firing, the verifier, the exporter, or events — [MOD-023] structural equivalence is unaffected.

## Java 2.6.1 / TypeScript 2.6.0 / Rust 3.1.0 / Python 2.9.0 — 2026-06-03

SMT verification is now sound on nets with environment places (VER-006), across all four bindings. TypeScript, Rust and Python additionally ship the `exact()` timing + deadline-tolerance fix here; Java shipped that in 2.6.0, so its 2.6.1 carries only the env-place fix.

**SMT verification — sound on environment places (VER-006)**

- **Environment injection in the SMT encoding.** Previously the CHC encoding never produced tokens into environment places, so env-gated transitions could never fire, the reachable set froze at the initial marking, and safety bounds (e.g. `placeBound`) were vacuously reported `proven`. The encoder now emits an injection rule per environment place — unbounded under `AlwaysAvailable`, capped under `Bounded(k)` — and P-invariant computation is made env-aware (injector columns added to the incidence matrix) so closed-net conservation laws are not misapplied to injectable places.
- **No silent vacuous proofs.** With environment places registered under `Ignore` (the Java/Rust default), a would-be `proven` is downgraded to `unknown` with guidance to use `AlwaysAvailable`/`Bounded(k)`. The structural siphon/trap deadlock shortcut is skipped when environment places are modeled, and the deadlock check treats injectable env inputs as satisfiable (a reactive net merely waiting for input is no longer reported as deadlocked).
- **TypeScript:** the SMT verifier's environment mode is unified with the spec's three modes — `alwaysAvailable()` / `bounded(k)` / `ignore()` (replacing the prior `unbounded()` / `bounded()`); the default is `alwaysAvailable()`. **Breaking** for code importing `unbounded` from the verification entrypoint.
- **Python:** `verify(...)` gains an `environment_mode=` argument with `always_available()` / `bounded(k)` / `ignore()` constructors (previously the mode could not be selected and silently defaulted to `Ignore`).
- **Rust:** the `z3`-feature SMT pipeline now produces correct verdicts (the SMT-LIB2 query and the sat/unsat→verdict mapping were corrected).
- Verdicts on env-place nets may legitimately change from `proven` to `violated` or `unknown` — this reflects the soundness fix, not a regression. Spec VER-006 amended.

**Timing — reliable `exact()` + configurable deadline tolerance** (TypeScript, Rust, Python; Java shipped this in 2.6.0)

- **`exact()` enforced softly (TIME-006).** A zero-width `exact(at)` window can't be hit exactly under wall-clock execution, so it was being force-disabled whenever the executor observed the clock a hair late (and systematically so since adaptive timer polling). It now fires at the first opportunity at/after `at` — like `delayed(at)` — and is never reaped. Hard `deadline()` / `window()` semantics are unchanged; `exact()` keeps its precise `[at, at]` interval for verification/simulation.
- **Configurable deadline tolerance (TIME-013).** New per-executor option — `deadlineTolerance(Duration)` (Java), `deadlineToleranceMs` (TS), `deadline_tolerance_ms` (Rust builder / Python `ExecutorOptions`) — widens the grace band before a hard deadline force-disables; default 5ms, `0` for strict. Java had no tolerance band at all before; the 5ms default is now matched across all four implementations.
- Spec TIME-006 / TIME-013 amended.

## 2.6.0 (Java) — 2026-06-02

Reliable `exact()` timing + configurable deadline tolerance (Java only — the TypeScript, Rust and Python counterparts ship in the release above). See TIME-006 / TIME-013.

## 2.8.0 (Python) — 2026-06-01

Six additive binding improvements; no API removed.

- **Subnet local-name remap.** `ctx.input("LOCAL")` / `ctx.output("LOCAL", v)`
  inside a subnet action resolve against author-local names after
  `compose(...)` rewrites the arcs to host places. Lookups try the
  literal name first, then fall back through the new
  `Transition::local_name_map` (populated by the rewriter; chained
  compose keeps only author-original keys, no intermediate-pass leak).
- **Async-action helpers.** `lp.action_gather(*coros)` and
  `lp.action_to_thread(fn, *args, **kw)` schedule on the asyncio loop
  captured at `run_async` / `start_async`, giving real `asyncio.gather`
  parallelism from inside an action on a tokio worker thread (three
  concurrent 300 ms sleeps finish in ~300 ms). `lp.captured_event_loop()`
  exposes the captured loop; the coroutine driver uses `coro.throw(exc)`
  for awaited-future errors; `await asyncio.sleep(0)` yields
  cooperatively to the executor. Concurrent `run_async` on two
  different asyncio loops in one process is detected and rejected
  with `RuntimeError` instead of silently routing helpers to the
  wrong loop.
- **`ctx.flush()` for mid-action streaming.** Buffered outputs publish
  immediately through a per-firing flush channel; downstream
  transitions can fire on the deposited tokens while the upstream
  action is still running. Already-flushed tokens stay even if the
  action later raises. Raises `RuntimeError` under sync execution.
- **Streaming subscribe.** `store.subscribe_stream(...)` yields a single
  `NetEvent` per `__anext__` (no `PyList[1]` wrapper). Unary delivery
  ~30 k events/sec; `subscribe(batch_size=256)` reaches ~950 k
  events/sec. See [`python/docs/perf-subscribe.md`](python/docs/perf-subscribe.md).
- **Batched env-place injection.** `handle.inject_many(place, iterable)`
  crosses the FFI once for any number of tokens via a new
  `ExecutorSignal::EventBatch` variant; the executor processes one
  batch atomically. ~8–9% end-to-end throughput improvement at
  N ≥ 1000.
- **Output-spec validation pinned.** The runtime enforces only the
  declared-place rule today; cardinality, AND-completeness,
  XOR-exclusivity, and `skip_output_validation` are documentation-only.
  See [`python/docs/output-spec.md`](python/docs/output-spec.md) and
  `python/tests/test_output_validation.py`.

**Known limitations (planned for 2.9.0 / next Rust major).**

- `ctx.flush()` deposits emit `TokenAdded` events identical to those
  from action completion; subscribers cannot currently distinguish
  flushed tokens from completion-deposited ones. A dedicated
  `ActionFlushed` event variant is planned for the next Rust major
  (adding it now requires `#[non_exhaustive]` on `NetEvent`, itself a
  breaking change).
- Cancelling the asyncio task that awaits `run_async` aborts the
  surrounding future but does not currently throw `CancelledError`
  into in-flight Python coroutines, so `try/except CancelledError:
  cleanup()` inside an action will not run. The proper fix (Drop guard
  that synchronously injects `CancelledError`) lands in 2.9.0.

## 3.0.0 (Rust) / 2.7.0 (Python) — 2026-06-01

**Executor backend seam (Rust).** The two Rust executors now share one
6-phase CTPN loop. `BitmapNetExecutor` and `PrecompiledNetExecutor` are type
aliases over a single generic `Executor<S, E>` that drives an internal
`ExecutorBackend` trait (bitmap vs. precompiled storage). Fully monomorphised —
the precompiled hot path stays within ±2% of the pre-refactor benchmarks (most
`precompiled_*` cases improved 1–9%); firing order, event semantics, and net
structure are unchanged.

- **Breaking (Rust)**: `marking()` returns `Cow<'_, Marking>` on both executors
  (was `&Marking` / owned `Marking`); `run_sync` / `run_async` likewise. Use
  `.into_owned()` for an owned copy.
- **`Out::Timeout` in the async path**: an async action that exceeds its budget
  now produces the timeout branch's outputs, emits an `ActionTimedOut` event, and
  forwards consumed inputs under a `ForwardInput` child — full `IO-013`/`EXEC-022`
  conformance matching Java/TS, closing two previously-ignored tests.
- Sync executor tests unified behind a `for_each_backend!` suite, so every CTPN
  semantic runs against both backends from a single source.

**Python bindings: cross-language parity.** Closes four gaps versus
Java/TypeScript/Rust — implementations stay on the Rust side per the
`feedback_pyo3_gil_cold` rule (no per-event Python callbacks; filtered,
batched GIL crossings via the existing `action.rs` coroutine pattern).

- **Marking snapshot/restore preserves `Token.created_at`.** `MarkingView.snapshot()` /
  `MarkingView.from_snapshot()` round-trips per-token timestamps; passing a
  view as `initial=` to `run_sync` / `run_async` resumes a timed net without
  clock loss. Mid-execution snapshot via `ExecutorHandle.snapshot()` (powered
  by a new `ExecutorSignal::Snapshot` upstream); `Marking` now derives `Clone`.
- **EventStore + NetEvent surface (Tier A/B/C, Rust-side).** `InMemoryEventStore`
  handle attaches via `event_store=` on `run_sync` / `start_async`. Tier A:
  filtered `store.events(types=..., transitions=..., places=..., limit=..., offset=...)`.
  Tier B: `async for batch in store.subscribe(...)` — bounded `tokio::mpsc`
  channel, Rust-evaluable filters, configurable batching with a `batch_size=1,
  batch_timeout_ms=0` unary mode for low-latency streaming. Tier C: `counters()`,
  `failures()` Rust aggregates. `NetEvent` is a frozen pyclass with lazy
  attribute getters.
- **Session Archive v3 (EVT-025).** `SessionArchiveWriter.write_from_store(...)` /
  `SessionArchiveReader.read(...)` — gzip-compressed, wire-compatible with the
  TypeScript / Rust readers. Writer consumes the `EventStore` handle directly;
  events never round-trip through Python. New `archive` Cargo feature flag and
  `HAS_ARCHIVE` runtime constant.
- **MarkingCache.** `MarkingCache(...).compute_at(store, event_index)` returns
  a `ComputedState` (marking, enabled transitions, in-flight transitions) by
  replaying from the nearest cached snapshot — backs debug-protocol seek/step
  from Python. No Python public API removed; the bindings changes are additive.

## 2.6.0

**Python bindings.** New `libpetri` PyPI package via PyO3 + maturin. Full surface
parity with Java/TS/Rust (runtime, verification, composition, debug, export),
ships with `.pyi` stubs + `py.typed` and 45 tests covering the same arc /
timing / cardinality / output semantics as the Java and Rust suites. Tokens are
untyped `Py<PyAny>` across the FFI — net structure is type-checked, runtime
token types are not (intentional cross-language divergence; validate at your
boundary if needed).

- `OwnedPrecompiledNet`: owned, `'static`-safe entry to the precompiled runtime;
  borrowed `PrecompiledNetExecutor<'p>` path preserved with no hot-path regression.
- `TransitionContext::{input_tokens_raw, read_tokens_raw}` accessors for FFI bridges.
- Built-in `lp.fork` / `lp.passthrough` actions for callback-free pass-throughs.
- `python` CI job + `scripts/release-python.sh` (mirrors the Rust release flow,
  including the documented Cargo.lock-resync gotcha).
- Async-callback perf: manual coroutine driver; `bench_chain_async_callback[100]`
  3536 µs → 750 µs (−78.8%). Sync chain −12% (LTO, `Arc<str>` keys).

## 2.5.0

**Subnet clustering for direct composition.** `compose(SubnetDef)` now records
which subnet each place/transition came from, and the DOT exporter renders
`subgraph cluster_<subnetName>` blocks from that metadata — so a directly-composed
net (no `prefix/` names) still groups each subnet visually. Strictly additive: a
net not built via direct composition exports byte-identically to before.

- **API**: `PetriNet.subnetMembership()` — `node-name → subnet-name` map
  (`subnet_membership()` in Rust). New `ExportConfig.ClusterSource`
  (`AUTO` | `METADATA` | `PREFIX` | `NONE`); `AUTO` (default) uses metadata when
  present and falls back to instance-prefix detection.
- **Viewer**: cluster discovery recovers membership by geometric containment, so
  directly-composed clusters report correct member counts in javadoc, rustdoc and
  the debug UI.
- New requirement **MOD-026** (SHOULD); **MOD-040** / **EXP-016** amended. No API removed.

## 2.4.0

**Direct subnet composition.** A new mode composes a `SubnetDef` into a host
net *without* instantiation/prefix-renaming — body places and transitions keep
their original names and merge by name. Unlike the auto-compose body-inference
fallback (MOD-024) it is order-independent. `instantiate(prefix)` + instance
composition is unchanged, and remains the path for independent copies.

- **API**: `compose(SubnetDef)` overload (Java/TS); `compose_direct(&SubnetDef)`
  in Rust (no overloading).
- A body transition name that collides with the host, or a subnet declaring a
  channel, is rejected at compose time.
- New requirement **MOD-025** (MUST). Strictly additive — no API removed, no
  core type changed.

## 2.3.2

*Released 2026-05-20*

**Configurable ELK layout for the canonical viewer, with side-effect-leaf
packing on by default.** The viewer's ELK placement stage gains an
`ElkLayoutConfig` — a per-subnet algorithm (`clusterLayout`) and side-effect-leaf
packing (`leafPacking`). A subnet dominated by "side-effect leaf" places (places
whose only intra-cluster arcs are reset/read) now packs those leaves into a
compact grid sub-block instead of stringing them into one wide row, so a
transition with many reset arcs lays out far more readably. Packing is enabled
by default, so every doc-generated diagram — Java javadoc, Rust `libpetri-docgen`,
and the TypeScript doclet — inherits the improvement through the regenerated
`petrinet-diagrams.js` bundle. Cross-generator parity is unchanged: all three
embed the same bundle and mount it with the same defaults.

### Added

- **TypeScript viewer**: `ElkLayoutConfig` (`clusterLayout: 'layered' |
  'rectpacking'`, `leafPacking: boolean | LeafPackingOptions`), surfaced through
  `MountOptions` and the `renderDotToSvgWithElkLayout` render entry. The render
  cache key now incorporates the layout config.
- **debug-ui**: the "Flat View" control is wired to the viewer's subnet
  visibility toggle; a Playwright layout-regression suite (`debug-ui/e2e/`) is
  added as a local dev tool — it is not run in CI.

### Compatibility

`build-viewer.sh` still installs byte-identical `petrinet-diagrams.{js,css}` to
all three doc-generator resource dirs. The Java jar's bundled debug-ui is
refreshed. No API is removed; `ElkLayoutConfig` is additive and every field is
optional.

## 2.3.1

*Released 2026-05-19*

**Doc generators consolidate on the client-side viewer.** The Java taglet, the
Rust `libpetri-docgen` crate, and the TypeScript doclet plugin all stop trying
to render DOT → SVG at build time and instead embed the DOT source in a
`data-dot` attribute. The bundled `LibpetriViewer` IIFE (Graphviz WASM baked
in) renders client-side on first view. Doc-generation hosts no longer need
`dot` or Node installed, and the per-tag subprocess overhead is gone.

### Removed

- **Java taglet**: subprocess machinery (`tryDotRender`, `tryC0Prerender`,
  `runSubprocessRenderer`, the per-DOT SVG caches, the `dotAvailable`
  cache-poison flag, and the `LIBPETRI_PRERENDER_SCRIPT` /
  `-Dlibpetri.prerender.script` env-var integration). `DiagramRenderer`
  loses its `renderSvg` / `renderSubnetSvg` paths and the `Body` switching
  record.
- **Rust `libpetri-docgen`**: the `dot` CLI fallback (`dot_to_svg`,
  `try_dot_command`, `find_attr`) and the `strip_dimensions` builder option.
- **TypeScript viewer**: `viewer-static.iife.js` (the slim ~26 KB bundle that
  stubbed Graphviz WASM), `index-static.ts`, and `render-stub.ts`. The
  remaining `mount(dotSource, …)` signature drops its `null` overload — the
  static-adopt branch is gone.
- **Build artifacts**: `scripts/prerender-c0.mjs` (Node prerender CLI) and the
  slim-bundle copy step in `scripts/build-viewer.sh`.

### Breaking — TypeScript `libpetri` npm package

- The `libpetri/viewer/layout` subpath export is **removed**. It existed only
  to serve the prerender CLI and the Java taglet's hybrid path, both of which
  are gone. The underlying `preprocess` / `elk-place` modules are still
  available internally and via direct dist imports if needed.

### Spec

- `spec/09-export.md` EXP-011 and EXP-015 reworded: implementation notes now
  describe DOT-in-`data-dot` embedding for all three generators; EXP-015
  acceptance criteria assert DOT content (extracted from `data-dot`) instead
  of rendered SVG shape.

### Compatibility

`build-viewer.sh` still installs byte-identical `petrinet-diagrams.{js,css}`
to all three doc-generator resource dirs; the invariant is unchanged. The
viewer's ESM entry (`libpetri/viewer`) and IIFE entry (`libpetri/viewer/iife`)
keep their public shape. Only consumers reaching into `libpetri/viewer/layout`
need to migrate.

## 2.3.0

*Released 2026-05-19*

**libpetri 2.3 adds identity-default auto-composition (MOD-024) to the
modular-composition layer across all three languages.** A single-argument
`compose(instance)` overload auto-binds every declared interface port to
the host place carried on its declaration, eliminating the boilerplate of
`compose(instance, b -> b.bindPort("name", host))` when the subnet's
interface already states the host wiring.

Released across Java, Rust, and TypeScript at 2.3.0. Rust and TypeScript
skip the 2.2.0 number — that section's content (the viewer subnet-visibility
toggle) shipped only in Java 2.2.0 to Maven Central; the same toggle code
is present in this Rust/TypeScript 2.3.0 release alongside MOD-024.

### `PetriNet.Builder.compose(Instance)` — auto-compose (MOD-024)

```java
// Before — explicit per-port wiring repeated at every call site:
host.compose(producer.instantiate("p1"),
             b -> b.bindPort("output", sharedQueue));

// After — port.place() carries the host wiring; auto-compose trusts it:
host.compose(producer.instantiate("p1"));
```

- Every declared port auto-binds to its own `port.place()` (the `Place` the
  `SubnetDef` builder declared via `.inputPort(name, hostPlace)` /
  `outputPort` / `inoutPort`).
- When the subnet declares **no** interface ports, body places are matched
  against the host builder's place set by `Place` record equality
  (`(name, tokenType)` in Java); matches merge, the rest stay private under
  their prefixed names per MOD-010 / MOD-012.
- Channels are **not** auto-bound. A subnet that declares any channel makes
  `compose(instance)` throw `IllegalStateException` naming the channels and
  pointing at the `compose(Instance, Consumer)` overload — transition
  identity is too delicate for inference.
- The auto-compose path shares the rewrite pipeline (`applyComposition`)
  with the explicit overloads, so the resulting flat net is structurally
  identical to a hand-written `compose(instance, bindings)` call per
  MOD-023.

### Spec

- New requirement **MOD-024** (`spec/11-modular-composition.md`) —
  Identity-Default Port Inference (auto-compose), SHOULD-level.
- `spec/00-index.md` summary updated: SHOULD count 43 → 44.

### Cross-language `Place` equality — divergence note

`compose(instance)` uses the implementation's existing `Place` equality:

- **Java** (this release): `Place` is a record `(name, tokenType)` — dedupes
  by both fields. Two same-named different-typed places do **not** merge.
- **TypeScript / Rust** (unreleased; equivalent overload present): `Place`
  equality is **name-only**, so same-named different-typed places would
  merge. This is the spec's "permissive matching" carve-out (MOD-024 last
  paragraph).

A future TS/Rust 3.0 release will close this gap by adding a token-type tag
to `Place` and tightening equality.

### Compatibility

`libpetri 2.3.0` is a strict additive extension of the prior published
versions (Java 2.2.0, Rust 2.1.0, TypeScript 2.1.0). No public API was
removed; behaviour for callers that don't invoke the new overload is
unchanged. The new method is one overload on `PetriNet.Builder` /
`PetriNetBuilder`; pre-existing overloads keep their signatures.

For TypeScript and Rust, this release also brings to npm/crates.io the
**viewer subnet-visibility toggle** documented in the `## 2.2.0` section
below (already in `main` since 2026-05-19 but never published to those
registries). Java had that release on its own; this release reunifies the
three languages on the same version number.

## 2.2.0

*Released 2026-05-19*

**libpetri 2.2 adds a runtime subnet-visibility toggle to the canonical viewer.**
Every diagram surface — debug-ui, dev-preview, Javadoc, Rustdoc, TypeDoc — now
exposes a chrome button that flips between the clustered (post-2.1) view and
the flat pre-subnets view without leaving the page.

### Viewer — clustered ↔ flat toggle

The viewer's chrome strip grows a **Flat view / Subnets view** button next to
**Reset** and **Fullscreen**. Clicking it re-mounts the diagram with the
alternate variant: in flat mode the `subgraph cluster_*` wrappers and their
`ltail`/`lhead` cross-cluster references are stripped, so Graphviz lays the
graph out without visual groupings. Same nodes, same edges, no clusters.

New on the public viewer API (`typescript/src/viewer/`):

- `MountOptions.subnets?: 'show' | 'hide'` — initial mode. Defaults to
  `'show'`; inherits from `previousHandle` when omitted so live re-renders
  preserve the user's choice.
- `ViewerHandle.subnets` — current mode (read-only).
- `ViewerHandle.setSubnets(mode)` / `toggleSubnets()` — programmatic switch.
  Returns the new handle (the toggle triggers an internal re-mount because
  Graphviz lays out cluster boundaries during layout).
- `libpetri-viewer:remount` CustomEvent dispatched on the host container
  whenever an internal re-mount happens. Consumers that cache the handle
  (e.g. debug-ui) can listen and update their reference.
- `flattenClusters(dot)` exported from `libpetri/viewer` — pure function
  for callers who want to derive flat DOT directly.

### Distribution

The new viewer bundle is synced byte-identically to all three doclet
destinations (`java/src/main/resources/javadoc/`, `rust/libpetri-docgen/resources/`,
`typescript/src/doclet/resources/`). No changes to `DotExporter` / export
APIs in any language — the toggle is purely a viewer-layer concern.

### Compatibility

`libpetri 2.2.0` is a strict superset of `2.1.0`: no public API was removed,
no behaviour changed for callers that don't opt into the new options.
Diagrams mount in clustered mode by default. The toggle button is rendered
but disabled on the pre-rendered-SVG mount path (`mount(null, …)`) because
no DOT is available for the alternate render.

## 2.1.0

*Released 2026-05-19*

**libpetri 2.1 is about visual coherence at scale.** Composed nets with many
subnets now lay out cleanly in DOT/Graphviz, and the canonical viewer gains a
production-grade C0 layout pipeline shared across debug-ui, the Javadoc taglet,
Rustdoc, and TypeDoc.

### Spec — EXP-017: compound cluster layout hints

The DOT export sets `compound="true"` unconditionally on the digraph and emits
*invisible ghost edges* connecting clusters bridged by single-hop orphan paths.
Graphviz uses the `ltail`/`lhead` hints on those ghost edges to keep
cluster-to-cluster flow direction stable while the visible edges still pass
through the real orphan transitions.

The synthesis is deterministic across Java, Rust, and TypeScript exporters:
ghost-edge anchors are the first-witness `(a → o, o → b)` pair encountered in
input iteration order, ordered cluster pairs `(X, Y)` collapse to one ghost edge
each, and `X == X` or single-neighbour orphans produce nothing. Eight
acceptance criteria are codified in `spec/09-export.md` and mirrored in
`ClusterBuilderTest` in all three languages.

### Viewer — canonical C0 layout pipeline

`typescript/src/viewer/layout/` is now the single source of truth for the
multi-cluster layout flow used by every documentation surface:

1. `parseLibpetriDot(dot)` — typed graph model from libpetri-exported DOT
2. `foldOrphans(graph, 0.7)` — adopt orphan nodes into their dominant cluster
   when ≥70 % of their edges point there
3. `replicateShared(graph)` — clone shared places into every foreign cluster
   they touch, redirect edges to local copies (`p_${id}__rep__${cluster}`
   naming is load-bearing — downstream overlays key off it)
4. `elkLayout(graph)` — ELK placement; orphans are wrapped in a synthetic
   `cluster_orchestrator` so they pack alongside real subnets
5. `writeBack(graph, layout)` — re-emit DOT with `pos="x,y!"` pins and
   cluster `bb="…"` so Graphviz `neato -n` produces the final SVG

Around the rendered SVG the viewer ships four idempotent overlays:

- **`c0-annotations.ts`** — `data-id` / `data-src` / `data-dst` / `data-instance`
  injection plus `intra-cluster` / `cross-cluster` edge classes
- **`replica-tagging.ts`** — `.petri-replica` + `data-replica-of` on every clone
  of a shared place, plus the ⇄ glyph for visual identification
- **`highlight.ts`** — click-to-highlight that walks through junctions and
  surfaces every real neighbour; highlighting a shared place highlights every
  copy together
- **`visibility.ts`** — directed-reachability orphan visibility that hides
  unrelated orphan chains when only a subset of clusters is shown

The new `chrome/sidebar.ts` replaces the legacy legend + filter strip with a
cluster-chip sidebar: plain-click toggles, shift-click isolates, ctrl/cmd-click
multi-selects, plus show-all / hide-all and a highlight-mode toggle.

`mount()` returns two new C0-only methods: `handle.highlight(nodeId)` and
`handle.setVisibility(state)`. Both are gated on `layout: 'elk'` (the new
default); pass `layout: 'graphviz'` for the plain pre-2.1 rendering.

A 16-entry LRU cache in `render.ts` (keyed on FNV-1a of the DOT source) makes
re-mounts on identical DOT skip the entire pipeline.

### Doclet — opt-in Node-CLI pre-render for Javadoc

`PetriNetTaglet` now tries a Node-CLI pre-render path before falling back to
`dot -Tsvg`. Set `LIBPETRI_PRERENDER_SCRIPT` (or `-Dlibpetri.prerender.script=…`
to survive the Gradle daemon's env capture) to the path of
`typescript/scripts/prerender-c0.mjs` and the taglet pipes DOT to Node, runs the
full C0 pipeline, and embeds the resulting SVG inline. ~1 second per 14-subnet
diagram; cached per-DOT-source for the lifetime of the doc build.

Both render paths share a single `runSubprocessRenderer` driver with a typed
`SubprocessRendererConfig` record — concurrent stdout/stderr drain to avoid the
OS pipe-fill deadlock, per-renderer timeout, cache-poison hook on missing or
wedged binaries. ~120 LOC of duplication is gone.

### Distribution

The canonical viewer bundle (`viewer.iife.js`, `viewer.css`) is built once from
`typescript/src/viewer/` and synced byte-identically to all three doclet
destinations (`java/src/main/resources/javadoc/`, `rust/libpetri-docgen/resources/`,
`typescript/src/doclet/resources/`). The viewer's public ESM surface gains
`libpetri/viewer/layout` so the Node prerender script and any external tooling
can drive the C0 pipeline directly.

### Performance

- Cluster building is O(N + E + O·I·G) with no hidden O(n²); ghost-edge dedup
  is O(1) per ordered pair.
- The C0 overlays batch DOM mutations after computing target state — no
  interleaved getBBox / setAttribute, no layout thrash.
- ELK runs once per unique DOT input; downstream overlays are O(N + E) walks
  with map-backed lookups.

### Compatibility

`libpetri 2.1.0` is a strict superset of `2.0.0`: no public API was removed,
no behaviour changed for nets that don't compose subnets. Consumers that
explicitly want the pre-2.1 viewer behaviour can pass `layout: 'graphviz'`
to `mount()`. The Javadoc taglet's legacy `dot -Tsvg` path still runs when
the C0 env var / sysprop is unset.

## 2.0.0

*Released 2026-05-18*

**libpetri 2.0 is about modular composition.** You can now build large
Petri nets the way you build large programs — by writing small reusable
pieces and snapping them together. Producer, buffer, consumer, rate
limiter: each becomes a self-contained subnet with a typed interface,
and the composition machinery wires them up.

Everything from 1.x still works. The 2.0 surface is additive — your
existing builders, runtime, events, exports, and verification code
compile unchanged.

### Subnets and instances

Define a reusable fragment as a `SubnetDef`. It looks like a normal net,
but its boundary is declared as an `Interface` with two kinds of names:

- **Ports** — boundary places that a host net can wire into its own
  places. Typed by token type.
- **Channels** — boundary transitions that fuse with host transitions
  when composed, giving you synchronous coupling between subnets.

A `SubnetDef` is a template. Call `def.instantiate("p1", params)` to get
an `Instance`, which is the same net with everything renamed to
`p1/<originalName>`. Instantiate it twice and you get two independent
copies that won't collide. Instances also inherit shared default
actions from the def, and you can override per-instance with
`bindActions(...)` — the rest of the instance keeps the shared
reference, so changing the def's action propagates to every instance
that didn't override it.

You can retrofit an existing 1.x `PetriNet` as a subnet via
`SubnetDef.fromNet(net, iface)` without rewriting it.

### Composing with the builder

The new `PetriNet.builder().compose(instance, bindings)` method weaves
an instance into the enclosing net:

```java
var producer = SubnetDef.<Void>builder("Producer")…build();
var buffer   = SubnetDef.<Integer>builder("Buffer")…build();

var system = PetriNet.builder("Pipeline")
    .compose(producer.instantiate("p"), b ->
        b.bindPort("output", hostInput))
    .compose(buffer.instantiate("b", 4), b ->
        b.bindPort("in", hostInput).bindChannel("backpressure", limiter))
    .build();
```

What this does:

- **Port bindings** rewrite every arc on the instance so the port place
  becomes the host place. After `build()` the two places are the same
  place.
- **Channel bindings** merge the instance's boundary transition with a
  host transition: arc union, timing intersection, caller-wins
  priority, sequential action composition.

`build()` returns a flat `PetriNet`. The executor, exporter, verifier,
and event store see no difference from a hand-written net.

### FusionSet — shared places across instances

When two instances need to share state — a single rate limiter across
three workers, one bounded buffer feeding two consumers — declare a
`FusionSet` of equivalent places:

```java
.fuse(FusionSet.of("limiter",
    workerA.port("slots", Integer.class),
    workerB.port("slots", Integer.class),
    workerC.port("slots", Integer.class)))
```

At `build()`, the non-canonical members are substituted away. Fusion is
orthogonal to composition: declare it before or after your `compose(...)`
calls — same result.

### Better visualization for composed nets

DOT exports now emit one `subgraph cluster_*` per instance prefix, with
nested instances producing nested clusters. Output is byte-identical to
1.x for any net that doesn't use composition. The Java doclet picks up
the same data: a new `@SubnetStructure` annotation and the
`{@subnet Name}` inline tag let you point at subnet defs from doc
comments, and `SubnetDotExport` renders compact interface-only diagrams
(ports and channels, no internals) for API reference pages.

### Debug protocol speaks subnets

The debug-ui has a new subnet panel. The wire protocol's `Subscribed`,
`PlaceInfo`, and `TransitionInfo` responses now carry instance
descriptors so the UI can walk composed nets by prefix and let you
drill in.

### Verifying a subnet on its own

You can now prove properties about a subnet in isolation, before you
compose it into anything:

```java
var result = bufferDef.verify(
    VerificationHarness.<Integer>builder(4)
        .input("in", () -> Token.of(...))
        .property(new PlaceBound("items", 4))
        .build());
```

The harness wraps the subnet in a synthetic enclosing net, feeds the
declared input ports from environment generators, and runs the standard
Z3/SMT verifier. You get back a `VerificationResult` with per-property
outcomes plus `allHold()` / `firstFailure()` shortcuts. Verifying an
already-composed flat net works exactly like 1.x — no API change there.

### Faster doc pages: pre-rendered SVG

The Java javadoc taglet now pre-renders each diagram at doc-generation
time when `dot` is on `PATH`, embedding the resulting SVG directly and
shipping a slim `viewer-static.iife.js` bundle (~26KB) that drops the
inlined Graphviz WASM. Page-load latency drops dramatically on doc
pages with many `{@petrinet ...}` references. When `dot` isn't
available the taglet transparently falls back to client-side rendering
with the full bundle — no configuration needed.

The viewer's `mount()` now accepts `null` as the DOT source (adopts an
existing `<svg>` child), and gains a `fit()` method plus built-in
Reset and Fullscreen chrome buttons when `chrome:true`.

### Migration from 1.x

No code changes needed. Update your dependency to `2.0.0` and existing
code keeps working. The new modular-composition APIs are available
under:

- **Java** — `org.libpetri.core.{SubnetDef, Instance, Interface, FusionSet, ComposeBindings, Subnet}` plus `org.libpetri.verification.VerificationHarness`.
- **TypeScript** — re-exported from `libpetri`: `SubnetDef`, `Instance`, `Interface`, `FusionSet`, `ComposeBindings`, `VerificationHarness`.
- **Rust** — new modules in `libpetri-core` (`subnet`, `compose`, `fusion`, `interface`, `instance`); `libpetri-verification` gains the harness; `libpetri-export` gains cluster output.

For a complete worked example see the **Modular Composition** section
in the top-level README. The full formal contract lives in
`spec/11-modular-composition.md` (22 new requirements, MOD-001..061);
spec totals are now 183 across 11 documents.

## 1.8.5

### Fix: doc-viewer zoom cap raised from 5x to 1000x

`petrinet-diagrams.js` (the small pan/zoom/fullscreen helper inlined into
Javadoc and TypeDoc HTML) clamped wheel zoom to `Math.min(5, ...)`, hitting
a hard ceiling at 500%. Bumped to `Math.min(1000, ...)` and floor lowered
from `0.1` to `0.02`, matching the bounds the live debug-ui and dev-preview
viewers already use via `libpetri/render-dom` (panzoom defaults). Java and
TypeScript ship parallel copies of this asset; both are updated and now
carry a sync-reminder comment to keep them byte-identical.

No Rust change — `libpetri-docgen` does not ship this JS asset.

## 1.8.4

### Feat: XOR/AND junction nodes + combined reset+output edges

New visualization rules in `spec/09-export.md` (EXP-012, EXP-013, EXP-014,
EXP-015), implemented identically in Java/TypeScript/Rust mappers:

- **EXP-012** — Every `Out.Xor` / `Out.And` group with two or more children
  now becomes a synthetic *diamond junction node* between the transition and
  its children. The discriminator is an inline heavy glyph: `✕` (U+2715) for
  XOR, `✚` (U+271A) for AND. Single-child groups still collapse to a direct
  edge — no orphan junctions. New style categories `xor-junction` and
  `and-junction` (shape `diamond`, fill `#FFFFFF`, stroke `#333333`,
  width/height `0.3`, fontsize `14`, `fixedsize="true"`).
- **EXP-013** — When a transition outputs to place `P` and resets `P`, the
  separate output and reset edges collapse into one edge labelled `"reset+out"`,
  styled as the new `reset-output` category (color `#fd7e14`, style `bold`,
  penwidth `2.0`). The rule applies whether the output leaf is direct from the
  transition or nested under a junction.
- **EXP-014** — Junction IDs follow `j_<sanitizedTransition>__<kind>_<idx>`,
  where `<idx>` is a flat depth-first pre-order counter starting at 0. Same
  numbering scheme in all three languages, so DOT output is byte-identical
  across implementations for the same input net. New round-trip stability
  tests in each language assert that two consecutive exports produce
  byte-equal DOT.
- **EXP-015** — Compile-time doc generators (Javadoc taglet, `cargo doc`
  build script, TypeDoc plugin) all delegate to their language's mapper, so
  the new junction nodes and combined edges show up in generated SVGs without
  any doc-generator-specific code.

### Refactor: `EmitCtx` threaded through Out-tree emission

Java `JunctionCtx`, Rust `EmitCtx<'_>`, and TypeScript `EmitCtx` bundle the
mutable per-transition state (counter, reset-place set, combined accumulator,
node + edge sinks) into a single value passed by the recursive emitter. The
public mapper API is unchanged; internal helpers drop from nine arguments
each to four (`out`, `parentId`, `branchLabel`, `ctx`). On the Java side this
also retires the `int[] counter = { 0 }` mutable-array idiom; on the Rust
side it lets `#[allow(clippy::too_many_arguments)]` go away.

### New: `libpetri/render-dom` browser package entry

A new TypeScript package entry exports `renderDotToContainer(dot, container,
opts)` — a small wrapper around `@viz-js/viz` (Graphviz WASM) and `panzoom`
that pins the `dot` engine for layout stability and disposes prior panzoom
instances on re-render. The debug-ui (`debug-ui/src/net/actions/diagram.ts`)
now imports this entry instead of bootstrapping viz.js + panzoom inline,
deleting ~140 lines of duplicated setup. A new Vite-based `dev-preview/`
sandbox uses the same module against the new `sample.dot` golden file for
local visual iteration. The script `npm run regenerate-sample` reproduces
that file deterministically from the TS mapper; it exercises every rule above.

## 1.8.3

### Fix: archive header `eventCount` matches body length

The session archive writer (Java/TS/Rust) populated header `eventCount` from
`DebugEventStore.eventCount()` — the **lifetime cumulative append counter** that
never decrements on eviction — while iterating the body from the live event queue.
After any eviction, the header overstated the body by exactly the eviction count,
breaking the `archive.eventCount() == archive.events().size()` round-trip
invariant.

A second, Java-only failure mode: header `eventCount`,
`SessionMetadata.computeFrom(...)`, and the body loop were three separate reads of
the concurrent `ConcurrentLinkedQueue`. A producer thread appending between any
two reads desynchronised them.

Fix: every writer entry-point now takes a single immutable snapshot of the event
store and derives header `eventCount`, V2/V3 metadata, and the body iteration from
that one list. Identical pattern across all three languages. Wire format is
unchanged — old archives remain readable, new archives remain readable by older
1.8.x readers (the field is canonical content, not wire layout).

Codified as new acceptance criterion **EVT-025 #8**. Regression tests added in
all three implementations: eviction round-trip in Java/TS/Rust, plus a virtual-thread
concurrent-producer stress test on Java where `ConcurrentLinkedQueue` makes the race
observable.

## 1.8.2

### Revert `splines=curved`

`splines=curved` from 1.8.1 produced overly wavy edge routing on dense nets — in
practice noticeably worse than Graphviz's default B-spline routing. Removed.

`outputorder=edgesfirst` is kept — that one is still the right fix for the
label-under-edge overlap problem from 1.8.0.

## 1.8.1

### Debug-UI diagram readability

Two graph attributes added to the DOT output produced by `PetriNetGraphMapper`
(all three languages) so the rendered debug-ui diagram is easier to read on dense
nets:

- **`outputorder=edgesfirst`** — Graphviz draws edges first and nodes (including
  `xlabel` place names) on top. Edge lines no longer slice through place labels.
- **`splines=curved`** — softer curved edge routing instead of the default
  spline style. Noticeably cleaner on graphs with many crossings.

The spec file `spec/petri-net-styles.json` is the single source of truth; the
Java/TS/Rust style constants are regenerated by `scripts/generate-styles.sh`.

The debug-ui (`debug-ui/src/net/actions/diagram.ts`) now pins the viz.js layout
engine to `dot` explicitly. libpetri servers emit byte-stable DOT (Java uses
`LinkedHashMap` in `PlaceAnalysis`; TS/Rust iterate ordered collections), and the
`dot` engine produces identical layout for identical input — so diagrams are
deterministic across debug-ui reloads. Pinning guards against future viz.js
default changes to force-directed engines.

## 1.8.0

### Archive format v3 (all three languages)

`SessionArchive` gains a third variant (`V3`). The v3 header is structurally identical to
v2 — same `endTime`, `tags`, pre-computed `metadata` — but the version bump signals that
the event body format now carries **structured token payloads** alongside the legacy
display string. See [EVT-025](spec/08-events-observability.md) for the full contract.

Default writer output is now v3:

- **Java**: `SessionArchiveWriter.write` emits v3. Tokens serialize as
  `{valueType: <FQN>, v: <structured JSON>, createdAt}` with `{valueType, text}` fallback
  for values Jackson cannot structure and `{valueType: "void"}` for unit tokens. The
  reader resolves `valueType` via `Class.forName` — classes on the current classpath
  hydrate with their original type; missing classes degrade to `Token<JsonNode>`
  preserving the payload tree.
- **TypeScript**: `SessionArchiveWriter.write` emits v3. `TokenInfo.structured` carries
  the JSON projection (`JSON.parse(JSON.stringify(v))` with empty-object / symbol /
  function filtering). `Token<T>` gains an optional `structured?` field that
  `SessionArchiveReader.readFull` populates on replay — live tokens leave it undefined
  and the runtime ignores it.
- **Rust**: `SessionArchiveWriter::write_with_registry` emits v3 via a user-supplied
  [`TokenProjectorRegistry`](rust/libpetri-debug/src/token_projector_registry.rs).
  Replay hydrates each `TokenAdded` / `TokenRemoved` event with a `ReplayedTokenPayload
  { type_name_str, value_json }` implementing the same `TokenPayload` trait as live
  `ErasedToken`, so consumers treat live and replayed tokens uniformly. Executors only
  attach the payload when `EventStore::CAPTURES_TOKENS = true`, so `NoopEventStore`
  builds monomorphize the capture branch to dead code — zero overhead in production.

### Backward compatibility

- Readers in all three languages still accept v1 and v2 archives. Unknown versions are
  rejected with an error naming the observed version and the supported range.
- `writeV1` / `writeV2` (`write_v1` / `write_v2` in Rust) still exist, but note: the
  writer no longer produces byte-for-byte 1.7.x event bodies — it always emits v3 token
  shapes regardless of the header version. Consumers pinned to a 1.7.x reader may choke
  on the extra `structured` field; either upgrade the reader or consume archives
  produced by a 1.7.x writer.

### Breaking changes

- **Rust**: `NetEvent::TokenAdded` and `NetEvent::TokenRemoved` gain a third struct field
  (`token: Option<Arc<dyn TokenPayload>>`). Both variants are now `#[non_exhaustive]`;
  downstream pattern matches must use `{ place_name, timestamp, .. }` or explicitly
  destructure `token`. Use the new `NetEvent::token_added(...)` /
  `token_added_with(...)` constructors to build events (they keep the variant fields
  private-by-convention and survive future field additions).
- **Rust**: `libpetri-core` now depends on `libpetri-event` so that `ErasedToken` can
  implement `TokenPayload`. This is a workspace-internal change; downstream crates pick
  it up automatically via `libpetri` umbrella.
- **TypeScript**: `Token<T>` gains an optional `structured?: unknown` field. Additive —
  existing `{ value, createdAt }` literals remain valid. Consumers destructuring via
  `{ value, createdAt, ...rest }` will pick up the extra field.
- **Java**: No source-breaking changes. The serialized `NetEvent` JSON now emits tokens
  in the new v3 shape — any hand-rolled Jackson deserializer for `Token` must understand
  the v3 format (or use `NetEventSerializer` which does).

### Security

Archive deserialization is a trust boundary in all three languages — Java because
`Class.forName` on an archive-supplied FQN triggers static initializers, TypeScript
because a hostile `toJSON()` override could return misleading data, Rust because a
hostile `type_name` string could misattribute a payload. Do not deserialize archives
from untrusted network sources without a guard. See EVT-025 security note.

## 1.7.0

### Archive format v2 (all three languages)

`SessionArchive` is now a sealed hierarchy (`V1` / `V2`) — Java sealed interface + records,
TypeScript discriminated union keyed on `version: 1 | 2`, Rust enum. The v2 header adds:

- `endTime` — the `complete()` timestamp, preserving session duration across archival.
- `tags` — the user-defined tag snapshot at write time.
- `metadata` (new `SessionMetadata`) — single-pass aggregates: event-type histogram
  (PascalCase keys, alphabetical, identical wire format across languages), first/last event
  times, and `hasErrors` (true for any `TransitionFailed`, `TransitionTimedOut`,
  `ActionTimedOut`, or `LogMessage` at level `ERROR`, case-insensitive).

v2 lets listing/sampling tools answer "which sessions had errors" or "how many events of
type X" without decompressing the body. Per-event wire format is identical to v1.

### Backward compatibility

- Readers peek `version` via a probe DTO and deserialize into the matching variant. v1
  archives from libpetri ≤ 1.6.1 remain fully readable; mixed v1/v2 buckets coexist.
- v2-only accessors (`tags()`, `endTime()`, `metadata()`) return safe defaults on v1 archives.
- `writeV1()` / `write_v1()` escape hatch for producing archives consumable by older readers.
  Default `write()` emits v2.
- Shared metadata helpers usable on live sessions or v1 reads:
  Java `SessionMetadata.fromEvents`, TypeScript `computeMetadata`, Rust `compute_metadata`.
- Rust adds `NetEvent::has_error_signal()` — superset of `is_failure()` that also catches
  `LogMessage` at `ERROR`. `is_failure()` is unchanged.

### Performance

- v2 overhead vs v1: **+0.8%** on a 1000-event session (20,872 vs 20,703 bytes LZ4).
  LZ4/gzip frame dedup absorbs the repeated header strings; v2's value is at read time, not
  on disk.

### Compatibility

- **Java** binary-incompatible for code pattern-matching on the old `SessionArchive` record —
  recompile against 1.7.0.
- **Rust** `imported.metadata.session_id` (field) → `session_id()` (method). No in-workspace
  consumers affected.
- **TypeScript** source-compatible; the discriminated union narrows existing
  `version === CURRENT_VERSION` checks.
- Archive envelopes still differ by language (Java LZ4, TS/Rust gzip; Java/TS ISO-8601,
  Rust u64-ms). Cross-language read is future work.
- No spec changes for the archive format — it is implementation-defined.

### Bulk token output on `TransitionContext` (all three languages)

Transition actions can now push multiple tokens to the same output place in one call,
avoiding the `for v in values { ctx.output(...) }` loop that previously incurred per-element
place-declaration validation:

- **Java**: `@SafeVarargs public final <T> TransitionContext output(Place<T>, T...)` and
  `<T> TransitionContext output(Place<T>, Iterable<? extends T>)`. Strict-match overload
  resolution (JLS §15.12.2.5) keeps the existing single-value `output(Place<T>, T)` call
  path unchanged.
- **TypeScript**: `ctx.output<T>(place, ...values: T[])` and
  `ctx.outputToken<T>(place, ...tokens)` now accept rest parameters. Single-arg call sites
  continue to type-check.
- **Rust**: new `ctx.output_many<T>(place_name, impl IntoIterator<Item = T>)`. Accepts
  arrays, `Vec`, slice iterators, and iterator adaptors. The existing single-value
  `output()` is untouched.

All three implementations validate the output place **once** before iterating, share a
single timestamp across the produced tokens (matching "fired at time T" semantics), and
fail fast on undeclared places without leaving partial output. See [CORE-062].

### Spec Changes

- **CORE-062 updated.** Extended the acceptance criteria to cover the bulk-form API, the
  validate-once-fail-fast contract, and the empty-bulk-is-a-no-op degenerate case.

## 1.6.1

### Session tags (all three languages)

`DebugSessionRegistry` sessions now carry arbitrary `Map<String,String>` tags
(e.g. `{channel: "voice", env: "staging"}`). Storage lives on the `DebugSession` itself —
no shadow map, no cleanup coordination. Java uses `ConcurrentHashMap` for lock-free updates;
TS/Rust mutate in place. New APIs across languages: `register(id, net, tags)`,
`tag(id, key, value)`, `tagsFor(id)`, and an optional `tagFilter` on `listSessions` /
`listActiveSessions`.

### Session endTime

`complete(sessionId)` stamps an `endTime` once (first-completion semantics). `duration()`
returns `Optional<Duration>` / `undefined | number` / `Option<u64>` ms.

### Wire protocol

- `DebugResponse.SessionSummary` adds optional `tags`, `endTime`, `durationMs`. Older clients
  tolerate the new fields.
- `registerImported` overload accepts `endTime` + `tags` for archive round-trips.

### Breaking changes (Rust internal wire format)

- `DebugCommand` / `DebugResponse` inline enum-variant fields now serialize in **camelCase**
  to match Java/TypeScript (`sessionId`, `activeOnly`, `tagFilter`, `netName`, `dotDiagram`,
  `eventCount`, `startIndex`, `hasMore`, `currentMarking`, `enabledTransitions`,
  `inFlightTransitions`, `currentIndex`, `breakpointId`, `eventIndex`, `fromIndex`, `fileName`,
  `storageAvailable`). Previously snake_case, which prevented the TypeScript debug-ui from
  connecting to a Rust backend. Inner struct types were already correct. Update any Rust-only
  client code that hardcoded JSON keys.

### Compatibility

Otherwise additive and source-compatible. Archive v1 format untouched; v2 with tags +
histograms ships in 1.7.0. No spec changes.

## 1.5.3

### Dependency Updates

- **lz4-java**: changed groupId from `org.lz4` to `at.yawk.lz4` (upstream artifact relocation).

## 1.5.2

### Bug Fixes

- **Fixed CPU spin in `drain()` with enabled timed transitions (Java, Rust).** Calling `drain()`
  on an executor with environment places while timed transitions were enabled but not yet ready
  (nothing in-flight) caused the orchestrator to spin at 100% CPU. In Java, `awaitWork()` fell
  through without blocking because `hasEnvironmentPlaces && !draining.get()` was false and no
  other branch applied. In Rust, the same condition caused premature termination (dropping
  enabled timed transitions). With 20 concurrent nets on 4 cores, total CPU burned was ~5,600ms
  for a 400ms wall-clock window. Affects `BitmapNetExecutor` and `NetExecutor` (Java),
  `BitmapNetExecutor` and `PrecompiledNetExecutor` (Rust async). Java `PrecompiledNetExecutor`
  and TypeScript were already correct. Regression introduced in 1.5.0.

## 1.5.1

### Bug Fixes

- **Fixed CPU spin in `close()` with in-flight async actions (Java).** Calling `close()` while
  async transition actions were running caused the orchestrator thread to spin at 100% CPU until
  those actions completed. The `awaitCompletionOrEvent()` poll loop now blocks with 50ms polling
  intervals instead of exiting immediately when `closed` is set. Affects all three Java executors:
  `BitmapNetExecutor`, `NetExecutor`, `PrecompiledNetExecutor`. TypeScript and Rust were not
  affected (event-driven architectures). Regression introduced in 1.5.0.

## 1.5.0

### Breaking Changes

- **Removed `longRunning` flag.** Long-running behavior is now implicit when environment places
  are registered — no explicit flag needed. Remove `.longRunning(true)` / `long_running: true`
  from all executor builders/options.

- **`close()` is now immediate shutdown (ENV-013).** Queued events are discarded; in-flight
  actions complete; executor terminates. Use the new `drain()` for graceful behavior.

- **Rust: channel type `ExternalEvent` → `ExecutorSignal`.** The async channel now carries
  lifecycle signals (`Drain`, `Close`) alongside events. Wrap events:
  `tx.send(ExecutorSignal::Event(event))`.

### New Features

- **`drain()` — graceful shutdown (ENV-011).** Rejects new `inject()` calls, processes
  queued events, completes in-flight actions, terminates at quiescence.

- **`close()` — immediate shutdown (ENV-013).** Discards queued events, completes in-flight,
  terminates. `close()` after `drain()` escalates from graceful to immediate.

- **Rust: `ExecutorHandle`** — RAII lifecycle wrapper with typed `inject()`/`drain()`/`close()`
  and auto-drain on drop. Re-exported from umbrella crate under `tokio` feature.

### Spec Changes

| Requirement | Change |
|---|---|
| ENV-006 | Reject `inject()` on closed **or draining** executor |
| ENV-010 | Rewritten: implicit long-running from environment places |
| ENV-011 | Rewritten: graceful `drain()` (was "explicit close") |
| ENV-013 | **New**: immediate `close()` |
| Total | 155 → 156 requirements |
