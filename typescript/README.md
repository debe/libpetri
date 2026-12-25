# libpetri for TypeScript

[![npm](https://img.shields.io/npm/v/libpetri)](https://www.npmjs.com/package/libpetri)
[![TypeScript](https://img.shields.io/badge/TypeScript-6-blue)](https://www.typescriptlang.org/)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue)](https://github.com/debe/libpetri/blob/main/LICENSE)

The TypeScript 6 implementation of libpetri: typed Coloured Time Petri Nets for Promise-based applications, with modular composition, two execution backends, observability, DOT export, and formal verification.

See the [project README](https://github.com/debe/libpetri#readme) for the motivation, and [Every arc kind in one workflow](#every-arc-kind-in-one-workflow) below for an order workflow that uses each arc kind, concurrent actions and a timeout.

## Install

```bash
npm install libpetri
```

libpetri is ESM-only. The core runtime has no browser-only assumption; optional viewer and documentation entry points declare their own peer dependencies.

## Quick start

```typescript
import {
  BitmapNetExecutor, PetriNet, Transition,
  one, outPlace, place, tokenOf,
} from 'libpetri';

const input = place<string>('input');
const output = place<string>('output');

const uppercase = Transition.builder('uppercase')
  .inputs(one(input))
  .outputs(outPlace(output))
  .action(async (ctx) => {
    ctx.output(output, ctx.input(input).toUpperCase());
  })
  .build();

const net = PetriNet.builder('example').transition(uppercase).build();
const executor = new BitmapNetExecutor(
  net,
  new Map([[input, [tokenOf('hello')]]]),
);

const result = await executor.run();
console.log(result.peekFirst(output)?.value); // HELLO
```

## Every arc kind in one workflow

This order workflow uses each arc kind once. `dispatch` consumes an order, reads the current policy without
removing it, is blocked while `paused` holds a token, clears `lastError`, and forks the order to two jobs.
`fraud-check` either succeeds or, after 50 ms, gives up and forwards its original input to `retry`.

```typescript
import {
  BitmapNetExecutor, PetriNet, Transition, and, forwardInput,
  one, outPlace, place, timeout, tokenOf, xor,
} from 'libpetri';

const orders = place<string>('orders');
const policy = place<string>('policy');
const paused = place<void>('paused');
const lastError = place<string>('lastError');
const fraudJob = place<string>('fraudJob');
const stockJob = place<string>('stockJob');
const fraudOk = place<string>('fraudOk');
const stockOk = place<string>('stockOk');
const retry = place<string>('retry');

const dispatch = Transition.builder('dispatch')
  .inputs(one(orders))                    // consume one order
  .read(policy)                            // observe policy; keep its token
  .inhibitor(paused)                       // block while paused has a token
  .reset(lastError)                        // clear stale failure state
  .outputs(and(outPlace(fraudJob), outPlace(stockJob))) // fork
  .action(async (ctx) => {
    const order = ctx.input(orders);
    ctx.read(policy);
    ctx.output(fraudJob, order);
    ctx.output(stockJob, order);
  })
  .build();

const fraud = Transition.builder('fraud-check')
  .inputs(one(fraudJob))
  .outputs(xor(
    outPlace(fraudOk),
    timeout(50, forwardInput(fraudJob, retry)), // keep the order on timeout
  ))
  .action(async (ctx) => {
    await new Promise(resolve => setTimeout(resolve, 200)); // slow service
    ctx.output(fraudOk, ctx.input(fraudJob));
  })
  .build();

const stock = Transition.builder('reserve-stock')
  .inputs(one(stockJob))
  .outputs(outPlace(stockOk))
  .action(async (ctx) => {
    await new Promise(resolve => setTimeout(resolve, 20));
    ctx.output(stockOk, ctx.input(stockJob));
  })
  .build();

const net = PetriNet.builder('orders')
  .transitions(dispatch, fraud, stock)
  .build();

const executor = new BitmapNetExecutor(
  net,
  new Map([
    [orders, [tokenOf('order-42')]],
    [policy, [tokenOf('standard')]],
    [lastError, [tokenOf('previous attempt failed')]],
  ]),
);

const result = await executor.run();
console.log(result.peekFirst(stockOk)?.value); // order-42
console.log(result.peekFirst(retry)?.value);   // order-42
```

After `dispatch` fires, `fraud-check` and `reserve-stock` are both enabled and their promises run at the same
time. Stock completes after 20 ms. The fraud action takes 200 ms, so the 50 ms timeout fires first, the order
goes to `retry`, and the late fraud result is discarded.

## Execution and concurrency

`BitmapNetExecutor` is the reference implementation. `PrecompiledNetExecutor` compiles the same net into flat arrays, opcode streams, and priority-partitioned ready queues for production hot paths.

The orchestrator owns the marking and invokes ready actions without awaiting earlier actions first. Promise continuations therefore overlap naturally, while marking updates remain serialized. CPU-heavy synchronous code still blocks the JavaScript event loop; move it to a worker or external service.

Use places and transitions for coordination rather than hiding concurrency inside `Promise.all`: the net can then visualize, trace, replay, and verify the fan-out and join.

## Ending a run

A run ends at quiescence: nothing is enabled and nothing is in flight. A net that never quiesces, such as one waiting on environment places, can say "done" with a terminal place:

```typescript
const net = PetriNet.builder('workflow')
  .transitions(start, work, finish)
  .terminal(result)              // the run is over once `result` holds a token
  .build();

const marking = await executor.run();
executor.terminationReason();                // 'terminal'
isComplete(executor.terminationReason());    // true
```

The executor stops at the deposit that marks the terminal place. Nothing fires after it, actions still in flight are abandoned and their late results discarded (outputs are deposited in the completion phase, so a transition started earlier in the same pass is among them), and queued external events are refused (`inject` resolves `false`). A terminal place may be an environment place: injecting into it ends the run. It must not be an input or read-arc place of any transition, and a subnet body may not declare one. The SMT verifier applies terminal places by itself: each one inhibits every transition and excuses every token while it is marked, so no sink options are needed. It also models the abandoned actions: a `quiescentCount` with a lower bound counts only the tokens a run deposits before the terminal stop, unless the terminal place is in its `waivedBy`.

`terminationReason()` returns `'quiescent'`, `'terminal'`, `'closed'` (after `close()`) or `'stopped'` (an expired `run(timeoutMs)` budget, which still rejects, until the loop left running finishes and reports its own cause), and `'running'` before the run ends. `isComplete(reason)` is true only for `'quiescent'` and `'terminal'`: the other two are truncations.

## Checkpoint and resume

```typescript
const result = executor.snapshot();                        // does not stop the net
if (isRestorePoint(result)) await save(JSON.stringify([...result.marking]));

const restore: MarkingSnapshotForm = new Map(JSON.parse(stored));
const resumed = new BitmapNetExecutor(net, new Map(), { restore });
```

A snapshot maps place names to tokens, in a canonical order, and carries `createdAt` through untouched. Persist one only when `isRestorePoint(result)` — that is, when `actionInFlight` is false: the flag is true while an action is running or an injected event has not reached its place yet, and either way a token is in no place. Timing clocks restart on resume, so a `deadline` gets a fresh full budget. Minted ν-names are `<transition>#<scope>:<n>` with a random scope per executor; pin `executionScope` when a replay must reproduce them, fresh per run segment. The default scope is `crypto.randomUUID()` without dashes; an empty scope or one containing `:` or `#` throws an `Error`. `Marking.snapshot()` and `Marking.fromSnapshot()` convert between a marking and the snapshot form; places are equal by name, so a restore needs no list of the net's places.

## Clocks

Pass `clock` in the executor options to drive a run from a host clock (`Clock`: `now`, `epochNow`, `sleep`). `systemClock()` is the real clock and `seedToken(clock, value)` stamps a token from the clock's epoch. Without a clock the executor reads the real clocks directly. Each `sleep` gets its own `AbortSignal`, aborted when the wait is no longer needed and on `close()`. The contract is settled, but the names and signatures of this API may still change.

## Events

- `TransitionCompleted` carries `producedTokens` and `durationMs`. It is also emitted for a firing that ended with its timeout outcome, after `ActionTimedOut`, once the timeout branch is deposited.
- `TransitionFailed` carries `errorMessage`, `exceptionType` (the error's name) and, when available, `stack`.
- `TransitionTimedOut` carries `deadlineMs` and `actualDurationMs`, the time elapsed since enablement.
- `ActionTimedOut` carries `timeoutMs` and is emitted from the action's timer when the budget runs out.

## Package entry points

| Import | Purpose |
|---|---|
| `libpetri` | Core model, runtime, events, and composition |
| `libpetri/export` | DOT mapping and rendering |
| `libpetri/verification` | Structural analysis, state classes, and SMT verification through the `z3` executable |
| `libpetri/debug` | Debug protocol and session archives |
| `libpetri/viewer` | Interactive DOT/SVG viewer, the canonical renderer |
| `libpetri/render-dom` | Thin compatibility wrapper over `libpetri/viewer` |
| `libpetri/doclet` | TypeDoc integration |

The model supports input, output, read, inhibitor, and reset arcs; immediate, deadline, delayed, window, and exact timing; AND/XOR/timeout routing; environment places; reusable subnets; place fusion; and ν-net identity correlation.

## Visualization

`libpetri/viewer` is the canonical renderer. It lays nodes out with ELK, routes edges orthogonally, and draws the result through Graphviz `nop2`, then adds pan/zoom, cluster collapse, subnet toggling, and filtering. Every first-party surface uses it: the debug UI, the TypeDoc plugin here, the Java javadoc taglet, and the Rust docgen all embed the same bundle, so a net looks the same whichever port documented it.

```typescript
import { dotExport } from 'libpetri/export';
import { mount } from 'libpetri/viewer';

const handle = await mount(dotExport(net), document.getElementById('diagram')!, {
  chrome: true,
});
handle.fit();
```

The viewer is browser-only and declares `@viz-js/viz`, `panzoom`, and `elkjs` as optional peer dependencies, so a headless runtime install does not pull in a rendering stack. Install all three wherever you mount it:

```bash
npm install @viz-js/viz panzoom elkjs
```

Without `elkjs` the default layout throws and names the missing peer; `mount(dot, el, { layout: 'graphviz' })` falls back to stock Graphviz layout, which is the one supported way to render without it.

Not every path through the package produces the same picture:

| Path | Layout | Edges |
|---|---|---|
| `mount()` from `libpetri/viewer` | ELK placement, ELK routes via `nop2` | orthogonal |
| `renderDotToContainer()` from `libpetri/render-dom` | delegates to `mount()` | orthogonal |
| the TypeDoc plugin | embeds the viewer, mounts client-side | orthogonal |
| `dotToSvg()` from `libpetri/doclet` | stock Graphviz `dot` | diagonal splines |
| `dotExport()` piped to your own `dot -Tsvg` | stock Graphviz `dot` | diagonal splines |

If a diagram renders with diagonal edges where you expected right angles, it went through one of the bottom two rows, or through a viewer bundle older than 2.10.5. Generated doc pages record which one drew them in `data-libpetri-viewer` on the diagram container.

### TypeDoc plugin

Register the plugin and declare the block tag it reads:

```json
{
  "plugin": ["libpetri/doclet"],
  "blockTags": ["@petrinet"]
}
```

An `@petrinet` tag on a symbol that builds or exposes a net renders that net as a diagram in the generated page, with the DOT source in a collapsible block underneath. The viewer bundle is inlined into the HTML, so the output is self-contained and works offline with no `dot` binary and no network access.

## Build and test

```bash
npm install
npm run build
npm run check
npm test
```

## SMT verification needs a `z3` executable

The package does not bundle a solver. `SmtVerifier` runs the `z3` executable found on `PATH` (or named by `LIBPETRI_Z3`), version 4.8.0 or newer, one process per query, so the event loop stays free while it solves; `z3Available()` from `libpetri/verification` tells you whether one resolves, and without it every verification returns `unknown` with a reason naming the command. Set `LIBPETRI_SMT_DUMP` to a directory to keep every SMT-LIB2 script and solver reply. The timeout is per solver invocation; `.totalBudget(ms)` caps the whole `verify()` call and `.signal(abortSignal)` cancels it, either way ending in `unknown`. By default a verdict also covers an executor that falls behind and reaps a `deadline` or `window` transition, and actions still in flight while other transitions fire; `.assumeNoReaping(true)` and `.assumeAtomicFiring(true)` drop those runs, and the report then names the assumption. `.restTransitions('next')` names transitions that model a step of the host, such as the next turn of a session: they fire only where no unlisted transition is enabled, so a session that never ends can be proven as a whole, for a host that waits for rest (VER-026). List every step the host can take at rest. The verification entry is Node-only.

## Project links

- [Language-agnostic specification](https://github.com/debe/libpetri/blob/main/spec/00-index.md)
- [Lean soundness and backend-refinement proofs](https://github.com/debe/libpetri/blob/main/lean/README.md)
- [Changelog](https://github.com/debe/libpetri/blob/main/CHANGELOG.md)
- [Apache License 2.0](https://github.com/debe/libpetri/blob/main/LICENSE)
