# crrg-core: status

What the package proves, what the runner tests, and what stays open. The review items (1–7) are those of
the design review of the first build; the gaps (G1–G14) are those of CRRG v0.10.

**After v0.12.0 (unreleased, CHG-48).** Fixes after an outside reader's review. No existing declaration changed.
- The runner's lexer follows Lean's for char literals (`'"'`), nested comments, raw strings, interpolated strings and
  `«quoted»` names. A lexical error rejects (`LEX_ERROR`). Every import form is read. `RUNNER.md` states the lint's
  scope: it is a source filter, not a sandbox.
- The guard-fields rule never raises. A check that cannot be evaluated fails its field with a structured diagnostic.
- `Family.size` is documented as an owner-defined cost label. `Family.Ordered`, `Family.SizeMonotone` and
  `Family.size_order_not_implication` are new (Spec §10.2).
- A worked example on textbook mathematics: Gauss's sum by induction (`examples/gauss_induction/`).
- Every suite count in the docs comes from one inventory (`runner/inventory.py`), and `build.sh` checks it.

**v0.12.0 (2026-09-30).** Proofs in Lean of results that v0.11 left as arguments on paper, and a designed model of
the gate. Every change is an addition: no existing definition or theorem statement changed, and the v0.11.1 headline
axiom report prints as before. The work was specified by a GPT-6.1 Sol research seat and proved by a GPT-6 Astra seat;
a Claude (Opus 5.5) review checked every new statement for faithfulness and every hypothesis for satisfiability.
- Learned conflicts persist along runs, steps where nothing changes included (`State.Clean`, `run_clean`,
  `run_conflicts_mono`, `run_no_readmission`, `run_conflict_refuted`).
- A self-move is accepted without credit and can repeat forever (`selfMove_commit`, `infinite_uncredited`; acceptance by
  `commit` only).
- The n-ary guarded chain, and irredundancy of guarded composition (`guardedChain`, `guardedChain_irredundant`,
  `guardedComp_irredundant`).
- Reflection for closed integer arithmetic (`Arith.lean`).
- A **designed** gate model (`Gate.lean`): refinement to runs of the certified state, finite credit, a sound attempt
  journal and fair extension. It is a model, not the gate.
- Example 16 (`ClosureRecord`): closure against a lagging record.
- A whole-library axiom audit (`CRRGExamples/CoreAxiomAudit.lean`): all 984 constants of the `CRRGCore` modules use only
  `propext` and `Quot.sound`.

**v0.11.1 (2026-09-29).** Corrections after an independent audit (Codex GPT-6 Astra, read-only). It found the core's
mathematics sound: no false derivation, no hidden axiom, no `sorry`. It found overstated claims and two defects:
- R1's agreement check discarded a lemma's hypotheses and accepted one-instance lemmas. It is now tightened, with four
  new runner cases.
- The runner's guard-fields rule let each field override the shared instance. It now refuses that with
  `GUARD_INCONSISTENT`, with one new case.
- The gap table now says which gaps are closed in Lean and which by runner code or tooling.
- The runner's tag is compiled evaluation, not kernel-computed.
- D1 rejects a reuse; it does not rewrite it.
- The production seal is planned, not built.

## State

`./build.sh`, with Lean v4.30.0, from clean:
- `CRRGCore`, `CRRGTools` and `CRRGExamples` all build (exit 0);
- 64 headline declarations have no `Classical.choice`: 44 use `propext` and `Quot.sound`, 7 use `propext` only,
  and 13 use no axioms at all;
- the whole-library axiom audit passes: all 1011 constants of the `CRRGCore` modules (7 modules, private and generated
  constants included) use only `propext` and `Quot.sound`;
- there is no `sorry` in the core;
- the core does not import `Lean`;
- both seal probe pairs differ;
- the runner suite gives <!-- crrg:runs -->59<!-- /crrg --> of <!-- crrg:runs -->59<!-- /crrg --> runs as expected. It has <!-- crrg:cases -->57<!-- /crrg --> cases, including
  <!-- crrg:guard-cases -->11<!-- /crrg --> guard-fields cases on a synthetic family, <!-- crrg:r1-cases -->8<!-- /crrg --> R1 cases and <!-- crrg:lex-cases -->11<!-- /crrg --> lexer and import cases.
  The <!-- crrg:bypass-runs -->2<!-- /crrg --> forgeries are rerun with the lint bypassed. The runner calls `lean` from a temporary directory, so
  `build.sh` sets `ELAN_TOOLCHAIN` from `lean-toolchain` (since v0.12.0);
- the runner unit tests pass (`runner/test_lexer.py`, `runner/test_guard_fields.py`);
- the worked example passes (<!-- crrg:example-steps -->3<!-- /crrg --> steps, `examples/gauss_induction/`);
- the inventory check passes: every suite count in the docs matches the tree.
  (Current tree, v0.12.0 plus CHG-48, rebuilt from clean, 2026-12-19.)

See `BUILD.log` and `runner/TESTS.log`.

## The runner (Phase 1a)

The runner checks are **executable and tested**, not just argued (`RUNNER.md`).
- `runner/crrg_runner.py` performs these checks, in order: the guard fields (when the manifest has a
  `guard_claim`), the lint, a separate compile, the axioms, lineage, D1 admission, the kernel commit, and R1
  derived from the move's fresh claims.
- It emits one JSON verdict with reason codes.
- The suite (`runner/tests/`, regenerated by `runner/make_tests.py`):
  - every forgery and restatement probe from the review, including Probe2 and Probe4, is rejected with the
    right code;
  - every legitimate example is accepted with the right tag;
  - there is one lint false-positive control;
  - there is one documented limit (a propositional restatement is admitted);
  - the guard-fields rule is tested on a synthetic crux family (`families/demo.json`).

## Review items and the record-low rule

| # | Item | Fix | Probe (all checked by the build) |
|---|---|---|---|
| 1 | rung-3 credit: `top → sized` was counted as a decrease; growth could be credited after a restatement | `Label.lt` holds only within one family at a strictly smaller size, and nothing is below `top`. Measured roots are born measured (`initial … rootLabel hLabel`). **Record-low rule**: credit only if the new frontier labels are `DMLt`-below `S.record`. `no_infinite_credits` holds for mixed runs | `Negatives` 6b: `growMove` and `restateRootMove` not credited; grow-then-shrink (`shrinkG1g`: `localEasier = true`, but **not credited**) |
| 2 | G1 lineage through metaprogramming: the kernel does not enforce `private` | the meta framework moved out of the core (`CRRGTools`); the `#crrg_check_lineage` audit; runner obligation 1 (meta-free submissions) | `Lineage.lean`: the Probe2 forgery type-checks, and the audit **rejects** it, also when the forgery is named `_private.CRRGCore.State.0.hiddenBump` (Probe4: exemption is by module only). `NoMeta.lean`: the core cannot reach `addDecl`. `Audit` 11: legitimate examples pass |
| 3 | seal completeness: inductive constructors not hashed; rename sensitivity undocumented | `declHash` hashes complete declarations, including the inductive block and its constructors, and `meaningRefs` follows constructors. Name sensitivity is **stated policy**: a fingerprint, not a meaning test | `probes/seal/`: `Claim 7` vs `Claim 8` differ; the rename pair differs (as the policy says) |
| 4 | restatements: D1 was after the fact; a refuted root still admitted moves | `#crrg_admit` runs D1 **at admission**, against learned conflicts (reject) and live keys (reuse). `commit` rejects every move once the root is refuted (`commit_rootRefuted`) | `Audit` 11b: `OneEqTwo` rejected, reuse keys `[0, 2]` reported. `Negatives` 5b: `deadMove` rejected with `rootRefuted` |
| 5 | rung 2 vacuous in the kernel (`Nonempty (MechCert g)`) | the `mech` label is removed. Rung 2 settles in the kernel: `Move.closeByComputation c i h` with `h : c.decide () = true`, typically `rfl`, so the kernel runs the program. A classical certificate does not reduce | `Basic` 3: `evenMove2b` credited by `rfl`; `(evenCert 3).refute rfl` |
| 6 | R1: co-occurrence let a conjunction of tautologies pass | agreement lemmas must be **typed and directed**: after the binders, `D … ↔ S …`, `S … ↔ D …` or `D … → S …` | `Audit` 10: `→ True` refused; the review's `(D → D) ∧ (S → S)` refused; a real `↔` passes |
| 7 | examples: the Weil chain was a reflexivity; the class-cap pair was trivial | example 3 is now a parametric arithmetic chain (true at 8, false at 3). Example 4b is the review's swapped conjunction: D1 misses it, and `learn` with `direct_iff_swapped` propagates the refutation | `Basic` 3; `Negatives` 4b (`Q4.conflicts = [3, 1]`) |

## Gap by gap (G1–G14)

| Gap | Now | How | What still leaks, if anything |
|---|---|---|---|
| G1 commit step | **closed as a runner obligation (tested), not by a Lean theorem** | private `State` constructor; `commit` is the only producer from a move; `commit_transition`; `#crrg_check_lineage`; submissions must be meta-free | the kernel does not enforce `private`, so lineage in the presence of metaprogramming rests on the audit and on the meta-free rule, both run by the gate. The runner's own loop has no Abadi–Lamport refinement proof; a designed gate model has one (`Gate.refines`, v0.12.0), which says nothing about the code |
| G2 seal by kernel term | **partly closed** | `#crrg_seal` fingerprints complete declarations over the non-core closure, including constructors | a 64-bit hash, not cryptographic; name-sensitive by policy. Production: sha256 over `lean4export` in the signed runner |
| G3 seal record | **closed for soundness** | registry keys are indices assigned by `commit`; no hash occurs in any theorem | seals remain an out-of-kernel identity for deduplication across routes |
| G4 seal coverage | **closed by tooling** | the closure (a `CRRGTools` metaprogram, not a kernel theorem) follows every non-core constant, including constructors and the inductive block | `Init`/`Lean`/`Std` are pinned by the toolchain, not hashed |
| G5 negatives and backtracking | **closed** | `refute`, `learn`, `backtrackTarget_ok`, `commit_no_conflict`, `commit_rootRefuted`; along runs (v0.12.0): `run_conflicts_mono`, `run_clean`, `run_no_readmission`, `run_conflict_refuted` | a propositional restatement under a new key is blocked once a detector supplies the implication (`learn`). D1 runs at admission (`#crrg_admit`) |
| G6 guard composition | **closed** | `guardedComp`, `guardedComp_escapes`; n-ary `guardedChain` with coverage and irredundancy (v0.12.0), `guardedComp` being its two-edge case | — |
| G7 True-valued links | **closed** | `CertRoute` makes the root `Capstone d` by type | `CertRoute` takes the caller's `Capstone`; no seal comparison with the frozen statement is implemented yet (G2) |
| G8 outcome classification | **closed** | `commit : … → Except Reject (State × Tag)`, computed | the runner reads the result by `#eval` (compiled evaluation, trusted) |
| G9 unchecked metadata | **closed** | outcomes carry proofs; no free-text hash fields | — |
| G10 accounting | **closed** | rung 1 by proof; rung 2 by a proof of the evaluator's result (`closeByComputation`: the kernel checks the proof, not that it came from evaluation); rung 3 by owner-pinned families with in-family strict decrease; credit by the record-low rule; `no_infinite_credits` | measures are only as meaningful as the owner's families |
| G11 unbounded types | **closed** | finite lists of leaves and children | — |
| G12 identity / dedup | **partly closed** | keys, `Child.old` reuse, D1 at admission with key reuse, conflict propagation | equivalence beyond definitional equality is undecidable. It needs detectors (two-way kernel arrows, a referee) feeding `learn`. Example 4b shows the gap and the remedy |
| G13 governance | out of scope | — | owner signatures and the pinning of `fams` live outside Lean |
| G14 orchestration layer | **dropped** | no stall or novelty state in the core | — |

## Scope items

| Item | Status |
|---|---|
| Frontier invariant; exhaustive split with kernel coverage | done (`Frontier`, `Split`) |
| Refutation as a learned conflict; pruning; no re-admission by restatement | done (`refute`, `learn`, `commit_no_conflict`, `#crrg_admit`), with the G12 caveat on propositional restatements |
| Partition moves | done (`rangeSplit`, `caseSplit`; example 6) |
| Transition and Chain back to the sealed root | done (`commit_transition`, `Chain.closeRoot`, `CertRoute`) |
| Sealed root definitions; agreement proofs for touched definitions (R1) | done as a runner check with typed, directed agreement lemmas. Not a kernel theorem: "which definitions a statement uses" is visible only at the meta level |
| Terminal claim refines the capstone | done (`CertRoute`) |
| GuardedMap and EscapeMap; guardedComp keeping both escapes; conditional results only as explicit splits | done |
| Rung 1 (closed) | done (`Move.close`) |
| Rung 2 (decidable or computed, with a certificate) | done **in the kernel** (`MechCert.settle`, `Move.closeByComputation`) |
| Rung 3 with owner-pinned measure; Label order WF | done (`LabelOK`, `Label.lt_wf`) |
| The production lemma: local decrease gives a frontier multiset decrease | done, without Mathlib (`Step.wf`, `PermStep.wf`, `DMLt.wf`, `creditOf_sound`, `commit_credit_record`) |
| Otherwise tagged "not certified easier" | done (`creditOf` is computed) |
| Examples | done (examples 1–12 plus 4b, 5b, 6b, 11b, the synthetic examples 13–15, example 16 (v0.12.0), and the seal probes) |

## Crux families and guarded lanes (synthetic examples)

A crux family is one shared guarded edge consumed by several routes' crux nodes. Every instance below is
**synthetic**: the guard, the members, the regions and the evidence are made up to exercise the mechanism.

| Item | What | Label |
|---|---|---|
| A member cannot claim the shared edge without the guard | `no_claim_without_guard` | proved |
| One admission updates every member by the same rule; non-dischargers and exclusion nodes are untouched; named leaves only close | `admit_pointwise`, `admit_nondischarging`, `admit_exclusion`, `admit_named_monotone` | proved |
| Who discharges the guard and who can use the edge, on the four synthetic members | `discharge_status`, `usable_status`, `failing_bLow`, `failing_cEven` | computed |
| Four admitted results, forwards and in reverse, give the same states | `after_all4`, `after_all4_reversed`, `admit_order_irrelevant` | computed; the general theorem is crrg-classical's `admitAll_perm` |
| The guard-fields rule rejects a missing field, a data field without evidence, a failing field, a split joint guard and an unknown edge | runner suite (9 cases) | tested |
| `families/demo.json` agrees with `CruxFamily.guard` | `families/gen_lean.py` generates `FamilyDemoJson.lean`; `FamilyAgreement.lean` checks fields, kinds, constants and 17 sample verdicts; `build.sh` fails on a stale generated file | computed (`decide`), mechanical |
| A guard the join needs is false on an instance: no unguarded edge exists, and the join is stuck on the escape leaf | `Lane`: `no_unguarded_edge`, `join_stuck`, `separate_witnesses_not_joint`, with the sign-guard instance | proved; the instance is computed |

## crrg-classical

`crrg-classical/` is a parallel package on Mathlib (trusted, `c5ea00351c`). crrg-core does not depend on it.
All of it is **proved**, with axioms within `[propext, Classical.choice, Quot.sound]`; see its README.
- **The ladder on Mathlib objects:** `PartialOrder`/`WellFoundedLT` labels, `Relation.CutExpand` steps,
  `Multiset.IsDershowitzMannaLT` frontiers, the record-low rule and `no_infinite_credits`.
- **The bridge, in both directions:** `dmlt_iff_isDM : DMLt l' l ↔ IsDershowitzMannaLT ↑l' ↑l`. The core's
  credit rule and its `no_infinite_credits` are re-derived through it.
- **State's credit machinery over multisets:** `runner_credit_sound`, `easierSucc_wf_classical`,
  `no_infinite_credits_state`.
- **Crux families on `Finset`s:** `admit_comm`, and `admitAll_perm` (any permutation of the evidence gives
  the same family), in general.
- **The classical route certificate** `CRRGClassical.CertRoute.closes`.
- **A stall and exit rule per crux** (`Stall.lean`), compatible with `no_infinite_credits`
  (`unparked_needs_conflicts`).
- **An evidence ledger** (`Ledger.lean`): recording never changes the frontier or the credit, with a
  new-ingredient gate.
- **The class-cap converse** (`Converse.lean`): `classCap_iff_listBound` for any linear code given by a
  surjective syndrome map.
- **A computed Dershowitz–Manna checker** (`DMCheck.lean`, v0.12.0): `dmCheck_sound_complete : dmCheck new record =
  true ↔ DMLt new record`, and `withComputedCert`, a proof-producing record certificate.
- **Credited labels stay at or below the root's label** (`State.lean`, v0.12.0): `record_le_root`, `credited_le_root`;
  with an unmeasured root, the first credit closes the root and is the last (`top_root_credit`, `creditOf_top_iff`).
- **Stalls with faithful lane logs** (`Stall.lean`, v0.12.0): `no_infinite_credits_stutter`, and `dichotomy`: a lane
  whose outcomes are recorded faithfully either parks or keeps learning genuinely new conflicts (content for `k ≥ 1`).
  In the gate model, each lane's entries form such a log (`gate_lane_dichotomy`, for the model only).
- **A finite region model** (`RegionProgress.lean`, v0.12.0): the root holds iff every open region holds; at most
  2|R₀| − 1 splits and closes; a separate model, not connected to the certified state.

## Honest limits

1. **Credit is conservative.** The record-low rule counts a move only against the last credited
   frontier.
   - A route that backtracks keeps its record, so it must get below it again before earning more
     credit.
   - A proposer may supply a `recordCert` (a kernel proof of the DM decrease) when the computed
     local check does not apply.
2. **Unmeasured routes earn credit only by closing leaves.** Nothing is below `top`, so refinements of
   `top` leaves are never credited, by design (review item 1).
3. **Measures are only as meaningful as the owner's families.** The core checks that a `sized` label is
   an instance of a pinned family, not that its size tracks difficulty.
4. **Runner checks are tested, not proved.**
   - The lint, lineage audit, D1 admission and R1 are executable (`runner/`), and a negative-control suite
     runs in `build.sh`.
   - They are not kernel theorems: the lint is a text check over Lean v4.30.0's meta surface, and its
     completeness is argued in `RUNNER.md`.
5. **Faithfulness and strategic value stay judgement** (CRRG Spec §10).
6. **The examples are toy stand-ins.** Instantiating `Capstone` with a real frozen target statement needs a
   downstream adapter (Mathlib side).
7. **The gate model is a design** (v0.12.0). Its steps build in that the stored state changes only by `commit`,
   `refute` or `learn`, never rolls back, and starts at `initial`. The stall dichotomy is proved for any lane of the
   model given its chronological enumeration; that a deployed log is faithfully recorded is not checked.
8. **Admission by the runner is not mechanized for self-moves.** `infinite_uncredited` covers acceptance by `commit`
   only; that the runner would also admit such moves stays an argument about tested code.

## Next steps (not done)

- An adapter package instantiating `CertRoute` with a real frozen target statement (Mathlib side).
- The seal as sha256 over `lean4export`, in the signed gate runner.
- A refinement proof for the running gate and runner loop, for its code or checked per run by journal replay. The
  designed model is done (`Gate.lean`, v0.12.0); the runner itself is done (`RUNNER.md`).
- An LRAT route to certified negatives: tried for v0.12.0 and not obtained (checking even a two-clause certificate by
  kernel reduction hit Lean's recursion limit; the default `bv_decide` path needs a native axiom). Lean's LRAT soundness
  theorem uses `Classical.choice`, so such a route would belong in crrg-classical.
- A proof-cost interface for "essential progress": not started.
- Detectors for propositional restatements that feed `State.learn` (outside the runner).
- Open design items, none implemented:
  1. the stall rule needs a `narrowed` outcome, counted as progress;
  2. unmeasured cruxes need owner-pinned measures;
  3. typings with numerical hypotheses need a non-vacuity witness;
  4. admitting a terminal should check every numerical side claim.
