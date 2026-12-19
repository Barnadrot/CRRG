# CRRG — Certified Research Reduction Graph

**Proof-carrying research-state transitions for long-horizon automated mathematics.**

CRRG is a Lean 4 library and orchestration layer for maintaining a faithful certified research state while untrusted agents explore, refine, split, close, refute, retire, and revisit mathematical obligations.

The core rule is simple:

> **Propose → verify → commit or reject.**

Agents may maintain arbitrary speculative working state, but the certified research state changes only when a machine-checkable witness establishes the transition-specific admissibility condition.

CRRG is **not** a scalar reward function. A green integrity check is not mathematical progress. The project’s existing terminal gate remains authoritative for terminal-objective reward; CRRG governs which intermediate research-state mutations may be admitted.

## Status

Current version: **v0.12.0**. It proves in Lean several results that v0.11 left as arguments on paper, and adds a designed model of the gate (see `CHANGELOG.md`, CHG-47); the new results are 1,454 lines of Lean, additions only. v0.11.1 corrected v0.11.0 after an independent audit (CHG-46). v0.11.0 added the closed core (`crrg-core/`) and the classical library (`crrg-classical/`): 4,684 lines of Lean and 1,072 of Python. The persistence layer of v0.10 (`CRRG/`) is unchanged. `Spec.md` covers all three parts, the root library, `crrg-core` and `crrg-classical` (§37).

Changes after v0.12.0 are not yet released (`CHANGELOG.md`, CHG-48). They fix the runner's lexer and guard-fields rule, separate cost labels from theorem-backed order (Spec §10.2), bring the docs up to date, and add a worked example on textbook mathematics. No existing declaration changed.

The persistence layer is implemented and has been exercised in a live Reed–Solomon autoresearch deployment in `Barnadrot/proximity-research`. That deployment has produced certified refinements and closures, caught live semantic drift, deduplicated identical obligations, separated `NO_TRANSITION` from admitted graph movement, and exercised first- and second-order stall handling.

These observations validate the mechanism’s operation. They do **not** yet establish improved theorem-discovery efficiency; that remains an empirical research question.

See [`Spec.md`](Spec.md) for the normative design and [`CHANGELOG.md`](CHANGELOG.md) for the audit trail and implementation history.


## v0.11 and v0.12: the closed core and the classical library

Two Lean packages that re-build CRRG's certified research state from the ground up, closing the gaps of v0.10
(the root of this repository). CRRG's rule stays the same: an agent **proposes** a typed transition, a verifier
**checks** its witness, and the certified state **commits** it or stays unchanged.

| Package | What it is | Trust base |
|---|---|---|
| [`crrg-core/`](crrg-core/) | The certified core: state, typed transitions and their commit, frontier invariant, guarded composition, the "certified easier" ladder with record-low credit, sealing, and a runner that admits submissions. Since v0.12.0 also: learned conflicts persist along runs, uncredited self-moves can repeat forever, n-ary guarded chains, reflection for closed integer arithmetic, and a designed gate model (not the deployed gate) | Lean core only; no Mathlib; no declaration of the certified library depends on `Classical.choice` (all of them checked by `CRRGExamples/CoreAxiomAudit.lean`) |
| [`crrg-classical/`](crrg-classical/) | The same machinery on Mathlib objects: the Dershowitz–Manna bridge, "no run earns infinitely many credits", the stall rule, the evidence ledger, crux families, and the list-bound/class-cap converse. Since v0.12.0 also: a computed Dershowitz–Manna checker with proof-producing record certificates, bounds on credited labels, the stall dichotomy for faithfully recorded lane logs, and a finite region model | Mathlib (pinned `c5ea00351c`) and Lean's standard axioms |

**What was verified.** On the current tree (v0.12.0 plus CHG-48), both packages were built from clean with
`leanprover/lean4:v4.30.0`, with these results (logs in each package):
- `crrg-core`: 64 headline declarations, none depending on `Classical.choice`: 44 use `[propext, Quot.sound]`, 7 use
  `[propext]`, and 13 use no axioms. A whole-library audit checks all 1011 constants of the certified library
  (`CRRGCore`, 7 modules, private and generated ones included): each uses only `propext` and `Quot.sound`. There is
  no `sorry`. The runner suite passes all <!-- crrg:runs -->59<!-- /crrg --> runs (<!-- crrg:cases -->57<!-- /crrg --> cases), the runner unit tests pass, the worked example passes
  (<!-- crrg:example-steps -->3<!-- /crrg --> steps), and both seal probes produce different seals. The log is `crrg-core/BUILD.log`.
- `crrg-classical`: 1019 build jobs. All 64 printed declarations use only `propext`, `Classical.choice` and
  `Quot.sound` (53 use all three, 8 use `[propext, Quot.sound]`, 3 use `[propext]`), and there is no `sorry`. The log
  is `crrg-classical/BUILD.log`.

**Examples.** The crux-family, lane and guard examples are synthetic. They exercise the mechanism and model no
particular problem. One worked example uses textbook mathematics: Gauss's sum by induction, as a three-step
reduction chain through the runner (`crrg-core/examples/gauss_induction/`). Start there if you are new.

**Not included.** Applications of CRRG to specific research problems, such as adapters that re-express a result of
a seat-written proof tree as a CRRG route. Such adapters sit at "gate-level trust until gate v2": their terms are
kernel-checked, but the tree they import is not independently certified. They stay with their projects.

**Status.** This is a prototype, not yet fully closed. The open items are listed in `crrg-core/STATUS.md`:
- a refinement proof of the runner's commit loop;
- a production seal (sha256 over `lean4export`);
- detectors for propositional restatements.

v0.12.0 proves refinement, finite credit, a sound attempt journal and fair extension for a *designed* model of the
gate (`crrg-core/CRRGCore/Gate.lean`). That model is not the gate: it proves nothing about the deployed gate, the
integrity of its checkpoints, or the binding of seals to exact types. An LRAT route to certified negatives was
attempted for v0.12.0 and not obtained; no LRAT code is included.

The runner's lint is a source filter, not a sandbox. `crrg-core/RUNNER.md` ("Scope of the lint") says what it
covers and what it does not. The guard-fields issue reported for v0.12.0 (a `NameError` on an undefined name) is
fixed after v0.12.0 (CHG-48).

## Why CRRG

Long-horizon formal research has a sparse terminal reward: the final theorem either checks or it does not. Between terminal advances, an agent may still:

- prove a substantive structural theorem;
- eliminate a route;
- expose a missing premise;
- replace one hard obligation by a certified sufficient refinement;
- decompose an obligation into an exhaustive split;
- accumulate useful research evidence without moving the certified graph.

Without an explicit state discipline, those intermediate steps are easy to confuse with progress, weaken accidentally, duplicate, or lose as context grows.

CRRG keeps three things separate:

```text
PROJECT REWARD
  the project’s external/canonical terminal gate

CERTIFIED RESEARCH-STATE MOVEMENT
  proof-carrying mutations of the faithful research state

RESEARCH EVIDENCE
  helper theorems, experiments, constructions, counterexamples, failed routes
```

Only the second category is CRRG graph movement.

## Core semantics

The mathematical core depends on **Lean core only** — no Mathlib — so consuming CRRG does not constrain a downstream project’s Mathlib version resolution.

| Type | Purpose |
|---|---|
| `Goal` | Proposition-level research obligation |
| `Edge parent child` | Kernel theorem `child.claim → parent.claim` |
| `Split parent` | Exhaustive decomposition whose children jointly discharge the parent |
| `BadNode` | Witness/counterexample node |
| `WitnessMap` | Maps parent witnesses into a child witness space |
| `WitnessSplit` | Exhaustively classifies parent witnesses into child branches |
| `GuardedMap` | Guarded transform retaining both pass and fail branches |
| `EscapeMap` | Normal/exceptional split with neither branch silently dropped |
| `Frontier root` | Current live obligations together implying the unchanged root |
| `Frontier.Transition source target` | First-class proof that closing `target` closes `source` |
| `DraftCandidate` | Editable candidate proposition before sealing |
| `SealedCandidate P` | Immutable exact proposition `P` awaiting resolution |
| `Outcome P` / `ResolvedCandidate P` | Certified, refuted, invalid, etc., with proof-carrying terminal states |
| `MonotoneFamily` / `Progress` | Exact quantitative movement inside one formally monotone family |
| `TerminalOutcome` | Separates admitted movement, valid `NO_TRANSITION`, rejection, and tooling failure |
| `StallState` | First-order repeated-`NO_TRANSITION` orchestration state |
| `CycleState` | Second-order `NOVELTY_REQUIRED` state after repeated completed stall cycles |

A frontier has the invariant:

```lean
(∀ t, (frontier.leaf t).claim) → root.claim
```

Accepted frontier mutations additionally expose a composable `Frontier.Transition`, so a chain

```text
F0 --T1--> F1 --T2--> ... --Tn--> Fn
```

has a kernel-produced composite showing that closure of `Fn` entails closure of the original root.

## Certified research-state channels

CRRG recognizes only the following certified channels:

1. actual project reward movement produced by the project’s existing terminal gate;
2. exact `OPEN → CLOSED` closure of an assigned leaf;
3. a certified refinement or exhaustive split preserving root closure;
4. exact quantitative improvement inside one formally monotone family;
5. promotion of a sealed candidate into certified state — formalization movement, not terminal reward.

Research evidence does not become a certified channel by accumulation, theorem count, graph depth, or prose confidence.

## Candidate and seal discipline

A sealed proposition is immutable per candidate ID. Changing the proposition requires a new ID.

CRRG’s semantic seal covers the target’s meaning plus its transitive in-scope semantic dependencies. Proof bodies of theorems are excluded; theorem types carry their meaning. External dependencies are pinned by manifests.

A claimed refutation must carry a proof of `¬ P` for the exact sealed proposition `P`.

## Persistence and orchestration

The v0.10 layer adds persistent research-state tooling without turning orchestration metadata into mathematical truth:

- canonical live-obligation identity derived from semantic seals;
- deduplication of multiple frontier positions carrying one proposition;
- append-only research episodes and mechanism records;
- checkpoints and research-evidence records;
- `NO_TRANSITION` as a valid research no-op, mechanically distinct from admitted movement;
- `STALLED` after repeated no-transition attempts on one obligation;
- `NOVELTY_REQUIRED` after repeated completed stall cycles, changing research mode rather than authorizing the agent to stop;
- auditable launch refusal / policy enforcement downstream.

The stall and novelty states are orchestration facts only. They assert nothing about theorem truth, difficulty, literature novelty, or whether another obligation is easier.

## Repository layout

```text
CRRG/
  CRRG/            generic Lean semantics — Lean core only
  CRRGTest/        shipped test support such as #expect_failure
  Test/Synthetic/  synthetic positive/negative regression tests
  scripts/         audit, seal, promotion, persistence and orchestration tooling
  Spec.md          sole normative design / execution document
  AGENTS.md        generic agent interaction contract
  CHANGELOG.md     implementation history and audit findings
```

Application mathematics does not belong in CRRG. Downstream projects own their graph declarations, research programmes, model adapters, and terminal reward gates.

## Building

Primary toolchain: Lean 4 v4.30.0. The portability gate also tests supported downstream toolchains listed in `scripts/portability-toolchains.txt`.

```bash
lake build CRRG
lake build CRRGTest Test
scripts/crrg-check
```

For the two packages:

```bash
crrg-core/build.sh        # Lean core only; writes crrg-core/BUILD.log
crrg-classical/build.sh   # needs network access for the Mathlib cache; writes crrg-classical/BUILD.log
```

Both packages are pinned to v4.30.0. `crrg-classical/lake-manifest.json` is committed and pins Mathlib and its
dependencies. The root package and `crrg-core` have no dependencies, so their manifests are not tracked.

`scripts/crrg-check` is the full eight-step CRRG gate: script hygiene, core build, test build, cross-toolchain portability, declaration checks, transitive axiom audit, gate self-tests, and banned-construct scan.

A bare `lake build` does not execute the full acceptance gate.

## Integration

Consume CRRG as an exact pinned Lake dependency:

```text
downstream-project → CRRG @ <exact commit SHA>
```

CRRG never imports downstream theorem vocabulary.

For downstream semantic seals, set `CRRG_SEAL_SCOPE` to every editable application namespace that can affect the target meaning. An accidentally narrow scope is not a trustworthy seal.

Typical downstream configuration:

```bash
CRRG_WORKDIR=/path/to/project \
CRRG_IMPORTS=MyProject.ResearchGraph \
CRRG_AUDIT_NAMESPACES=MyProject \
scripts/crrg-promote-check MyProject.deliveredTheorem MyProject.SealedTarget
```

## Selected tooling

### Verification

- `scripts/crrg-check` — full CRRG acceptance gate
- `scripts/crrg-audit` — transitive axiom audit
- `scripts/crrg-banned` — banned-construct scan
- `scripts/crrg-forbid` — proof/type dependency exclusion audit
- `scripts/crrg-portability` — supported-toolchain build gate
- `scripts/crrg-selftest` — positive/negative controls for the gate tools

### Certified state

- `scripts/crrg-seal` — create or verify semantic seals
- `scripts/crrg-register-candidate` — append a fresh immutable candidate seal
- `scripts/crrg-promote-check` — exact type-link + axiom validation for a delivered proof
- `scripts/crrg-depth-check` — reduction-depth record validation

### Research orchestration

- `scripts/crrg-obligations` — canonical unique-obligation view
- `scripts/crrg-episode` — append-only episode / checkpoint / terminal log
- `scripts/crrg-mechanism` — append-only mechanism registry
- `scripts/crrg-evidence` — research-evidence substrate; no novelty score
- `scripts/crrg-live-run` — generic downstream launch contract

## Trust model

- Every certified edge is a Lean theorem; there are no prose-only certified arrows.
- Every exhaustive split carries a coverage proof.
- Guards and exceptional cases retain the branches required for sound composition.
- No certified theorem or promotion may depend on banned proof holes.
- A sealed target cannot be silently weakened in place.
- A broken seal is not repaired by re-baselining the same candidate ID.
- A refutation must carry an exact disproof.
- Frontier transitions compose rootward in Lean.
- Numerical movement is local to one formally monotone family; unrelated quantities have no exchange rate.
- `NO_TRANSITION`, stall counts, mechanism counts, novelty metadata, graph depth, and theorem counts are never scalar research reward.
- Tooling failures are reported as tooling failures, not mathematical findings.

## Scope and research status

CRRG is currently a research prototype, not a claim of solved long-horizon autoresearch.

The implemented mechanism addresses **admissibility, persistence, and auditability** of intermediate research state. It does not yet solve true mathematical novelty recognition, semantic equivalence of research mechanisms, strategic theorem selection, or automatic invention of the missing theorem. Those remain explicit research problems built on top of the certified substrate.

## License

MIT
