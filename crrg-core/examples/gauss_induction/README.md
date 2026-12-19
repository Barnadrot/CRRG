# Worked example: Gauss's sum by induction

This example is a small, real reduction chain from textbook mathematics. It is meant for newcomers.
All other examples in this package are synthetic.

## The mathematics

Let `sumTo n = 0 + 1 + ⋯ + n`. Gauss's identity says `2 * sumTo n = n * (n + 1)` for every `n`.
The textbook proof is by induction:
1. The base case: `2 * sumTo 0 = 0 * (0 + 1)`.
2. The inductive step: if the identity holds at `n`, it holds at `n + 1`.

## The chain in CRRG

The module `CRRGExamples/Textbook.lean` holds the root goal, the definitions and the committed
states `T0` to `T3`. The runner reads states as Lean terms, so the states live in that module. Each
step below is one submission to the runner, against one state.

| Step | Directory | State | Move | Expected verdict |
|---|---|---|---|---|
| 1 | `step1_split` | `T0` (the root alone) | `Move.ofSplit`: the induction principle splits the root into `BaseCase` and `StepCase`. The split's cover is `Nat.rec`. | `accept`, tag `notCertifiedEasier` |
| 2 | `step2_base` | `T1` (two open leaves) | `Move.closeByComputation`: a `MechCert` decides the base case, and `rfl` makes the kernel run it. | `accept`, tag `notCertifiedEasier` |
| 3 | `step3_step` | `T2` (one open leaf) | `Move.close`: a proof of the inductive step. | `accept`, tag `certifiedEasier` |

Why the tags differ:
1. Step 1 splits an unmeasured leaf into unmeasured leaves. The split is sound, but it is not easier.
2. Step 2 closes a leaf, but one `top` leaf stays open. Credit needs the new frontier to lie below the
   record, which is still `[top]`. So the move is accepted without credit.
3. Step 3 empties the frontier. The empty frontier lies below `[top]`, so the move is credited.

After step 3 the frontier is empty. `gauss_from_state` in `Textbook.lean` then derives the root
from the state's own invariant (`State.closeRoot`). Its axioms are `propext` and `Quot.sound`.

## Files

Each step directory holds:
- `Submission.lean`: the submitted move, in namespace `Sub`;
- `manifest.json`: the runner manifest (submission, allowed imports, state, move);
- `expect.json`: the expected verdict, reasons and tag;
- `expected_output.json`: the full JSON verdict of a reference run.

## Run it

From `crrg-core/`, after `lake build CRRGExamples` with Lean v4.30.0:

```bash
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
python3 runner/crrg_runner.py examples/gauss_induction/step1_split/manifest.json
python3 examples/gauss_induction/check_examples.py
```

The second command checks all three steps. It prints `3/3 example steps as expected`. `build.sh`
runs it too.

## Try a failing step

1. Replace the proof in `step3_step/Submission.lean` by `sorry`. The runner rejects it with `AXIOM`.
2. Add `#eval 0` to any submission. The lint rejects it with `META_COMMAND`, and nothing is compiled.
