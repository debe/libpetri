# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

libpetri is a multi-language **Coloured Time Petri Net** (CTPN) engine with formal verification. Four implementations conform to one language-agnostic specification (`spec/`; `spec/00-index.md` is the canonical registry and count):

| Implementation | Language | Runtime | Status |
|---|---|---|---|
| `java/` | Java 25 | `CompletionStage` (actions invoked inline; see note) | Production |
| `typescript/` | TypeScript 6.0 | Promises / event loop | Production |
| `rust/` | Rust 2024 | Tokio async tasks | Production |
| `python/` | Python ≥3.11 | Tokio async via PyO3 | Production |

Java, TypeScript, and Rust are verified independently against the spec; **Python is PyO3 bindings on the Rust runtime** (it rides on Rust, not a separate implementation).

## Build & Test Commands

### Java (`java/`)

```bash
cd java
./mvnw verify                                  # Full build + tests
./mvnw test                                    # Run all tests
./mvnw test -Dtest="org.libpetri.core.PetriNetTest"       # Single test class
./mvnw test -Dtest="*BitmapNetExecutor*"                   # Wildcard match
./mvnw test-compile exec:exec -Pjmh           # Run JMH benchmarks
./mvnw javadoc:javadoc                         # Generate documentation (uses custom PetriNetTaglet)
```

Java 25 (no preview features — all used features are finalized). Uses Maven 3.9.x via wrapper.

### TypeScript (`typescript/`)

```bash
cd typescript
npm install                    # Install dependencies
npm run build                  # Build with tsup
npm run check                  # Type-check (tsc --noEmit)
npm test                       # Run vitest
npm run test:watch             # Watch mode
npm test -- core               # Run tests matching "core"
```

TypeScript 6.0, ESM-only, strict mode. Built with tsup (multi-entry: `index`, `export`, `verification`, `debug`, `doclet`, `render-dom`, `viewer`), tested with vitest. JaCoCo code coverage auto-generated in Java (`target/site/jacoco/`).

### Rust (`rust/`)

```bash
cd rust
cargo build --workspace --exclude libpetri-py --all-features   # build (libpetri-py needs Python-extension linkage)
cargo test  --workspace --exclude libpetri-py --all-features   # THE real CI gate
cargo check --workspace --exclude libpetri-py                   # default features — the `z3`
    # feature gates whole modules, so the gate above never compiles the fallback arms a consumer
    # taking the crate with default features gets. Run both, or that arm breaks silently.
cargo test -p libpetri-runtime                                  # single crate
cargo test -p libpetri-runtime precompiled                      # filter tests by name
cargo bench                                                     # Criterion benchmarks
```

**Neither cargo gate subsumes the other, and "check is clean" is weaker than it reads.**
`cargo check` does **not** build test targets, so a compile error confined to a `#[cfg(test)]`
block is invisible to it — only `cargo test` catches that. Conversely `cargo test --all-features`
never compiles the default-feature fallback arms, which is why the `check` line exists at all. So
the two gates cover disjoint gaps and quoting both is not independent confirmation of the same
thing. Adding `--all-targets` to the check closes the test-target half:

```bash
cargo check --workspace --exclude libpetri-py --all-targets --all-features
```

As of 2026-09-20 that reports 0 errors and 43 warnings, all of them pre-existing
`criterion::black_box` deprecations under `benches/`.

**`python3 scripts/lean-fidelity-check.py` is a CI gate** (`.github/workflows/ci.yml`) and is easy
to miss because it is not a cargo command. The Lean development pins specific Rust items by
**content hash** (`lean/fidelity.toml`, hashes in `lean/fidelity.lock`), so editing a pinned item (`run_sync`,
`Token`, or any other pin) fails the check even when every cargo gate is green. The failure is the
point: it forces you to re-read the named Lean model and confirm it still describes the changed
Rust before re-pinning. Run `--update` only *after* that re-verification, never as the fix itself.
The same CI step first runs the checker's own tests: `python3 -m unittest scripts/test_lean_fidelity_check.py`.

**The `conformance` CI job is another non-cargo gate.** It builds the verified Lean reference
(`lake build reference`), re-derives the expected verdicts of the net corpus in
`spec/verification-fixtures/conformance/` (`python3 scripts/conformance-corpus.py --check`), then
replays the corpus in every language (`python3 scripts/conformance-replay.py --lang rust|java|ts|py`).
Expected verdicts are written by the Lean binary, never by hand. A verifier change that makes any
language answer `Proven` where the reference says `Violated`, or report a trace the reference
cannot replay, fails it.

Rust 2024 edition, rustc ≥1.88. Cargo workspace of 10 crates (`libpetri-core`, `-event`, `-runtime`, `-export`, `-verification`, `-debug`, `-docgen`, `libpetri` umbrella, `libpetri-py`, `benches`). **NOT fmt/clippy-gated** — match the existing hand-style; CI runs neither. Verification shells out to the **`z3` executable** via SMT-LIB2 text, as every implementation does (VER-013; the `z3` cargo feature is an empty compile-gate, *not* the z3/z3-sys crate).

### Python (`python/`)

```bash
cd python
pip install -e '.[dev]'        # maturin, pytest, pytest-asyncio, pytest-benchmark
maturin develop                # build the Rust extension (libpetri._libpetri) into the venv
maturin develop --release      # optimized (LTO) build — slower compile
pytest                         # run tests (asyncio_mode=auto)
pytest tests/test_executor.py  # single file
pytest -k precompiled          # filter by name
```

Python ≥3.11. The wheel is built by maturin from `rust/libpetri-py` (PyO3); version is decoupled from the Rust workspace version. Actions run on Tokio threads with **no running asyncio loop** — use async-first entry points (`start_async`/`ainvoke`/`astream`); `asyncio.gather`/`create_task` raise at construction. Subscriptions are batched/filtered Rust-side (no per-event Python callbacks).

**Do not build libpetri-py with `--cfg=pyo3_disable_reference_pool`.** It looks like free
performance and is not. The executor legitimately releases Python handles from threads that are
not attached — consumed tokens inside `py.detach` (`run_sync`), and `py_ctx` / `coroutine` /
`TaskLocals` on tokio workers (`action.rs` `run_async`, `EventLoopGuard::drop`). pyo3's
reference pool queues those decrefs and drains them on the next attach; the cfg turns each one
into an immediate `abort()`. It was set in `rust/.cargo/config.toml` until 2026-08, where it
reached local builds only — never CI, never a released wheel — so it bought nothing and cost 33
aborting tests on macOS. Making the handles attach-on-drop instead is worse than the pool: that
runs per token, so it converts each drop into a GIL acquisition on a detached thread, which on
the multi-threaded async path serialises the executor against every other worker.

## Architecture

All four implementations share the same architecture, mirrored across languages (Python via the Rust runtime).

### Core Model (`src/core/`)

- **Place\<T\>** — Typed, named token container. Identity by name. `EnvironmentPlace<T>` is a subtype for external event injection.
- **Token\<T\>** — Immutable value + timestamp.
- **Transition** — Consumes/produces tokens via arcs. Has optional timing constraints and priority. Actions are async (`CompletableFuture<Void>` in Java, `Promise<void>` in TypeScript).
- **Arc types** — Input (consume), Output (produce), Inhibitor (block when present), Read (test without consuming), Reset (clear all).
- **Timing** — `immediate`, `deadline(ms)`, `delayed(ms)`, `window(early, late)`, `exact(ms)`. Urgent semantics: transitions forced-disabled past deadline.
- **PetriNet** — Immutable net definition built via builder pattern. Transitions implicitly declare places through their arcs.

### Runtime (`src/runtime/`)

- **BitmapNetExecutor** — The **reference executor**: clear, canonical firing semantics. Single-threaded orchestrator with concurrent async actions.
  - Bitmap-based enablement: O(W) checks where W = ceil(places/wordsize)
  - Dirty-set optimization: only re-evaluates transitions whose input places changed
  - Priority scheduling, then FIFO by enablement time
- **PrecompiledNetExecutor** — The **production executor** (1.5–4× faster on sync chains). Flat-array/opcode representation, ring-buffer token storage, priority-partitioned ready queues. Must stay behaviorally identical to the Bitmap reference. In Rust it borrows `&PrecompiledNet`; `OwnedPrecompiledNet` caches the program. In Java the analogue is `PrecompiledNet` + `PrecompiledNetExecutor` (renamed from NetProgram/CompiledNetExecutor — not a VM).
- **CompiledNet** — Precomputed bitmap masks and reverse indexes (place → affected transitions)
- **Marking** — Current token distribution across places

**Java action dispatch (easy to get wrong):** `t.action().execute(ctx)` is called **inline on the
orchestrator thread**. No executor dispatches actions. The `ExecutorService` passed to
`Builder.executor(...)` hosts exactly one task — the orchestrator loop — and only under
`run(Duration)`. Concurrency comes from whatever drives the `CompletionStage` the action returns,
which libpetri does not own; a blocking action blocks the whole net. Consequently
`CompletableFuture.cancel(true)` on `Out.Timeout` cannot interrupt anything.

### Execution loop phases (per cycle):

1. Process completed transitions → collect outputs
2. Process external events → inject tokens from environment places
3. Update dirty transitions → re-evaluate enablement via bitmap
4. Fire ready transitions → sorted by priority, then FIFO
5. Await work → sleep until action completes, timer fires, or event arrives

### Event System (`src/event/`)

13 event types as a discriminated union (e.g., `transition-started`, `token-added`, `marking-snapshot`). `InMemoryEventStore` for debugging/testing; `noopEventStore()` for production.

### Verification (`src/verification/` in TS, `src/smt/` in Java)

Z3-based SMT verification using IC3/PDR. Supports: deadlock freedom, mutual exclusion, place bounds, unreachability. Uses Farkas method for P-invariants and structural siphon/trap pre-checks. State-class graph (Berthomieu-Diaz) for timed reachability.

**One solver transport everywhere (VER-013)**: all four implementations start one `z3` process per query and speak SMT-LIB2 text (`z3` on `PATH` or `LIBPETRI_Z3`, version 4.8.0 or newer; no JNI, no WASM). The scripts are byte-identical across languages: `encodeScripts()` / `encode_scripts()` / `encode_smt_scripts()` return them without a solver, the goldens under `spec/verification-fixtures/scripts/` are written by Rust (`scripts/smt-script-parity.py --update`, never by hand) and diffed by every language's script-parity test. `LIBPETRI_SMT_DUMP=<dir>` keeps every script and reply of a run. Verification is sound but incomplete for the Turing-complete fragment (inhibitor arcs) — proofs target the decidable safety properties above on bounded nets.

### Export (`src/export/`)

4-layer pipeline: `spec/petri-net-styles.json` (shared style definitions) → typed graph model (`export/graph`) → Petri net mapper (`PetriNetGraphMapper`) → DOT renderer (`DotRenderer`). Convenience functions (`dotExport()` / `DotExporter.export()`) chain mapper+renderer. ID conventions: `p_` prefix for places, `t_` prefix for transitions.

### Debug Infrastructure (`src/debug/`)

WebSocket-based debug protocol for live net inspection. `DebugSessionRegistry` manages sessions. Protocol provides `Subscribed` (with DOT diagram + net structure including `graphId` mappings), `PlaceInfo`, `TransitionInfo`. The debug-ui (`debug-ui/`) is a standalone Vite + Tailwind app using `@viz-js/viz` (Graphviz WASM) for client-side DOT→SVG rendering.

```bash
# Build debug-ui and copy to Java resources + TypeScript dist
scripts/build-debug-ui.sh
# Or manually:
cd debug-ui && npm ci && npm run build
```

The debug-ui has a Playwright layout-regression suite in `debug-ui/e2e/` (a
real browser is needed because the vitest `happy-dom` env does not compute CSS
layout). It is a local dev tool — not run in CI:

```bash
cd debug-ui
npx playwright install chromium   # one-time
npm run test:e2e
```

### Viewer (`typescript/src/viewer/`)

Canonical Petri-net diagram viewer — **one source of truth** for DOT→SVG
rendering plus the cluster overlay (collapse/expand, isolate filter,
deterministic per-prefix HSL palette, legend, filter chips). Used by:

- `debug-ui` (live debug sessions)
- `dev-preview` (Vite iteration loop)
- Java javadoc taglet (`DiagramRenderer.java`)
- Rust docgen (`libpetri-docgen`)
- TypeScript doclet plugin

Two build outputs feed those consumers:

- **ESM**: `typescript/dist/viewer/index.{js,d.ts}` — imported as `libpetri/viewer`
  by bundled consumers (debug-ui, dev-preview, TS doclet at build time).
- **IIFE**: `typescript/dist/viewer/viewer.iife.js` — self-contained, inlines
  `@viz-js/viz` (Graphviz WASM is shipped as a base64 blob inside viz.js, so
  no sidecar `.wasm` file is needed) + `panzoom`. Exposes
  `window.LibpetriViewer = { mount, discoverClusters, colorForPrefix, … }`.
  This is what Java javadoc and Rust docgen embed for offline doc pages.
- **CSS**: `typescript/dist/viewer/viewer.css` — single canonical stylesheet
  using `--lpv-*` CSS custom properties for theming.

```bash
# Build the viewer + distribute to all three doc-generator resource dirs.
# Replaces petrinet-diagrams.{js,css} in each. Diff-verified byte-identical.
scripts/build-viewer.sh
```

**Hard rule**: edits to viewer behaviour **must** happen in
`typescript/src/viewer/`. The three resource directories below are
**build outputs** and must not be hand-edited; the build script overwrites
them:

- `java/src/main/resources/javadoc/petrinet-diagrams.{js,css}`
- `rust/libpetri-docgen/resources/petrinet-diagrams.{js,css}`
- `typescript/src/doclet/resources/petrinet-diagrams.{js,css}`

Each consumer loads the file as before (no path change) — only the file
contents change, and they're identical across the three destinations.

## Specification

`spec/` contains the spec files `00-index.md` … `12-nu-nets.md`. Prefixes: CORE, IO, TIME, EXEC, CONC, ENV, VER, EVT, EXP, PERF, plus **MOD** (modular composition, `11-`) and **NU** (ν-nets / correlated fork-join by ID, `12-`). Requirements use MUST/SHOULD/MAY priority with testable acceptance criteria; cross-references use `[PREFIX-NNN]`. `spec/00-index.md` is the canonical registry — it tracks active vs removed/tombstoned IDs (e.g. IO-006), so trust the index count over any prose figure elsewhere.

**All of `spec/*.md` except `coverage-matrix.md` (written by `scripts/spec-coverage-matrix.py`) is
generated from Lean; never edit it by hand.** Each requirement's text lives in
`lean/Libpetri/Spec/Text/<ID>.lean` (`requirement_text`, its normative sentences marked
`⟦s1|…⟧`), each chapter's order and prose in `lean/Libpetri/Spec/Text/Chapter/ChNN.lean`. The
index (`Ch00.lean`) computes every table and count from the texts; the glossary is
`Chapter/Glossary.lean` (`term` entries, which Lean docstrings reference as
`Glossary: *Place* (spec/glossary.md)` instead of copying); the runtime ledger is typed
declarations under `lean/Libpetri/Spec/Ledger/` (`runtime_defect`, `unbuilt_requirement`,
`ledger_divergence`). Edit there, then run `lake env lean spec-tools/Render.lean` from `lean/`;
CI renders and fails on any difference. A requirement block names the sentences it formalises
with `covers ID.sN` (a verbatim block may not `quote`). Its statement hash covers the block and
the whole requirement text (title, priority, kind, status, body), so editing any sentence of a
requirement resets the sign-off of every block of that requirement.

No tool outside Lean parses the generated markdown. `lean/Libpetri/Spec/Markdown.lean` reads it
back once, and `spec-tools/Report.lean` writes the result as `lean/report/spec.json`
(requirements with their paragraphs, acceptance criteria, depends-on and test derivation; the
glossary; the ledger), which the spec site and `scripts/spec-coverage-matrix.py` read. The gates
on the spec text: Render's whole-program checks (every text in one chapter, Depends-on IDs,
ledger and glossary references) and its freshness diff; the report freshness diff, `spec.json`
included; and `#audit_spec` in `spec-tools/Audit.lean`, whose `SPEC <rule>` findings cover what
the blocks owe the text (every *shall* sentence and numbered acceptance criterion of an ID with
a block is covered or assumed, covered spans are visible whole sentences, kinds agree, evidence
exists, no citation names a removed ID). `scripts/test_spec_lean_gates.sh` plants one fault per
gate and checks that its gate catches it.

## Release

Each language has its own release script and versioning. Tags are prefixed by language (e.g. `rust/v1.3.2`, `java/v1.3.1`).

- **Homepage**: https://libpetri.org (redirects to GitHub via GitHub Pages from `docs/`)
- **Maven Central**: `org.libpetri:libpetri` — `scripts/release-java.sh <version>` (GPG key, `~/.m2/settings.xml`)
- **npm**: `libpetri` — `scripts/release-typescript.sh <version>` (npm auth)
- **crates.io**: `libpetri` — `scripts/release-rust.sh <version>` (cargo login)
- All scripts support `--dry-run` to verify without publishing
- **Python publishes CI's wheels, not a local build.** `release-python.sh` pushes the version commit, waits for that commit's `Wheels` run (`.github/workflows/wheels.yml`: one `cp311-abi3` wheel each for manylinux x86_64/aarch64, musllinux x86_64, macOS x86_64/arm64, Windows x86_64, plus the sdist), downloads the set, checks it is complete, smoke-tests this machine's wheel and twine-uploads from here. The PyPI token never enters CI. A red run stops the release; fix it and rerun the script with the same version.
- Prerequisites per script: `gh` CLI with push and release rights on the repository (each script proves both before it publishes), plus language-specific auth (see script `--help`)

### Cross-language Place equality — divergence note (MOD-024)

- **Java** `Place` is a `record (name, tokenType)` — equality is **structural on both fields**.
- **TypeScript** `Place<T>` is an `interface { name }` with a phantom `_phantom?: T` — equality is **name-based at runtime** (no `tokenType` field exists).
- **Rust** `Place<T>` has **hand-written** (not derived) name-only `PartialEq`/`Hash` impls comparing `self.name` alone — `place.rs:50-62`; the `PhantomData<fn() -> T>` does not participate. `PlaceRef` is a newtype over the name, so its derived impls are name-only too.

`compose(instance)` / `compose_auto` (per `spec/11-modular-composition.md` MOD-024) uses
the implementation's existing `Place` equality:

- Java: dedupes by `(name, tokenType)` — two same-named different-typed places do NOT merge.
- TS / Rust: dedupes by name only — two same-named different-typed places WOULD merge.

This divergence is documented in MOD-024 (last paragraph of the body, the
SHOULD note on "implementations whose Place equality is name-only"). A future
breaking change that adds `tokenType` to TS Place and `TypeId` to Rust Place
would close this gap and warrant a coordinated major release. The additive
MOD-024 overload has shipped in all three since 2.3.x.

The same structural equality is why Java restores a snapshot with
`Marking.fromSnapshot(snapshot, places)` — a place synthesised from a name has no
token type, so it would not equal the net's own place — and why Java rejects
snapshot/restore on a net holding two same-named places. TS and Rust restore from
names alone (CORE-073).

## Key Conventions

- Immutable data everywhere — Place, Token, PetriNet, and CompiledNet are all immutable after construction.
- Builder pattern for Transition and PetriNet construction.
- Both implementations use the same test structure: `core/`, `runtime/`, `event/`, `export/`, and verification tests.
- Java uses records extensively (sealed interfaces, pattern matching, unnamed patterns, ScopedValue — all finalized in Java 25, no `--enable-preview` needed).
- TypeScript uses readonly properties and discriminated unions.
- `PaperNetworks` fixture class provides canonical reference nets used across test suites.

<!-- code-graph-mcp:begin v2 -->
## Code Graph (repo-wide AST index)

AST + FTS + vector index of the whole repo — prefer over multi-round Grep/Read for
structural queries (LSP only sees open files; this sees everything). Fastest path = Bash CLI:

| Intent | Command |
|--------|---------|
| Who calls X / what X calls | `code-graph-mcp callgraph X` |
| Impact before editing a fn | `code-graph-mcp impact X` |
| Unfamiliar dir / module | `code-graph-mcp overview <dir>` |
| Symbol source / signature | `code-graph-mcp show X` |
| Concept search (no exact name) | `code-graph-mcp search "…"` (vector: MCP `semantic_code_search`) |
| grep + AST context | `code-graph-mcp grep "pat" [paths] [-t lang] [-g glob] [-c]` |

Not on PATH? A plugin-only install keeps its own copy — same commands, run
`~/.cache/code-graph/bin/code-graph-mcp` (or `npm i -g @sdsrs/code-graph` once).

Still use Grep for literal strings/regex in non-code files; still Read files you'll edit.
Full command + MCP-tool table: `.claude/plugin_code_graph_mcp.md`
<!-- code-graph-mcp:end -->
