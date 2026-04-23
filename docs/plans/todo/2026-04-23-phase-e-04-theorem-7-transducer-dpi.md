# 2026-04-23 Phase E · Plan 04: Theorem 7 (transducer data-processing inequality)

Date: 2026-04-23
Status: Planned. Implements Phase E Task 4 from `docs/plans/todo/2026-04-22-phase-e-finite-state-sources-and-entropy-rate.md`. Execution order: 04 of 04. Run after Plans 01-03.

## Context

Master plan Task 4 covers deterministic finite-state transducers and Theorem 7 (data-processing inequality for transducers). This discrete plan delivers both the transducer infrastructure and the two direction lemmas: the universal ≤ direction and the equality case for non-singular transducers.

Dependencies:

- Plan 02 (entropy rate infrastructure) — load-bearing. Uses `G`, `entropyRate`, `G_tendsto_entropyRate`.
- Plans 01 and 03 — not referenced directly.

## Design decisions

- **Transducer state is deterministic.** The `step : T → A → (T × B)` function carries no kernel; the only randomness in the composed source comes from `M`. Allowing an independent random transducer state would let the transducer *inject* entropy, violating the intended ≤ inequality.
- **Block map via `Fin.foldl`.** Running the transducer across a length-`N` input word threads the transducer state through and emits an output word. Use `Fin.foldl` from Mathlib for the trajectory; `blockMap` projects to the emission component.
- **`IsNonSingular` as block-map injectivity on the input-block support.** Shannon defines non-singularity loosely as "different input sequences yield different output sequences." Formal predicate: `blockMap tr N` is injective on `{w | 0 < outputDist M N w}` for every `N`. If dependent-type gymnastics make this awkward during proof, fall back to a supportwise structural condition on the transducer state update plus output function. Record the resolution in the commit message.

## Goal

Deliver two commits on top of Plans 01-03:

### Commit A (master commit 9): transducer infrastructure

- `structure FiniteStateTransducer T A B` with fields `init : T` and `step : T → A → (T × B)`
- `def blockMap (tr : FiniteStateTransducer T A B) (N : ℕ+) : (Fin N → A) → (Fin N → B)` — apply `step` trajectory-wise from `tr.init`, record emissions
- `def compose (M : FiniteStateSource S A) (tr : FiniteStateTransducer T A B) : FiniteStateSource (S × T) B` — product-state source
- `def IsNonSingular (tr : FiniteStateTransducer T A B) : Prop` — block-map injectivity at every `N`

### Commit B (master commit 10): Theorem 7

- `theorem G_compose_le` — `G (compose M tr) N ≤ G M N` for every `N`
- `theorem entropyRate_compose_le` — limit form of `G_compose_le`
- `theorem entropyRate_compose_eq_of_nonSingular` — equality case

Tests in a new `ShannonTest/Entropy/Transducer.lean` — per-symbol mirrors plus the merging-transducer strict-inequality example.

## Proof strategy

### `G_compose_le`

Fix `N : ℕ+`. The composed output-block law is the deterministic pushforward of the input-block law under `blockMap tr N`:

```
(outputDist (compose M tr) N) w' = ∑ w : (Fin N → A), if blockMap tr N w = w' then (outputDist M N) w else 0
```

This identity is proved by induction on `N` using `outputBlockProb_succ` on both the composed source and the original source, together with the determinism of `tr.step` collapsing the transducer state component.

Entropy is non-increasing under deterministic pushforward: Jensen's inequality on `-p log p`, or equivalently a direct argument using `Finset.card_image_le` on the support cardinality combined with the pointwise entropy bound. Formalize as `entropyBits_pushforward_le` (private helper in `Shannon/Entropy/Transducer.lean` or hoisted into `Shannon/Entropy/Bits.lean` if the argument generalizes cleanly).

Divide by `N` to conclude `G (compose M tr) N ≤ G M N`.

### `entropyRate_compose_le`

Plan 02's `G_tendsto_entropyRate` applied to both sides of the pointwise `G_compose_le` bound, combined with `tendsto_of_le_of_tendsto` (or a direct squeeze on the `iInf` definition of `entropyRate`), concludes `entropyRate (compose M tr) hcompose ≤ entropyRate M hM`.

The theorem takes `IsStationarySource (compose M tr)` as an explicit hypothesis. Stationarity of the composed source is not automatic (it depends on whether the induced joint chain on `S × T` admits its own stationary distribution). Providing it as a hypothesis keeps the theorem clean and punts the existence question to each caller.

### `entropyRate_compose_eq_of_nonSingular`

Non-singularity implies `blockMap tr N` is injective on the input-block support. Injective deterministic pushforward preserves entropy blockwise (Phase A's `entropyNat_relabelInvariant` specialization plus support-indicator manipulation), so `entropyBits (outputDist (compose M tr) N) = entropyBits (outputDist M N)` for every `N`. Divide by `N` to get `G (compose M tr) N = G M N`, then take Plan 02's limit to conclude entropy rates agree.

Budget: Commit A ≈ 120 lines; Commit B ≈ 180 lines. Total ≈ 300 lines.

## Mathlib lemma inventory

- `Fin.foldl`, `Fin.snoc`, `Fin.init` — `Mathlib/Data/Fin/Tuple/Basic.lean` (block-map trajectory)
- `Finset.card_image_le`, `Finset.card_image_iff`, `Finset.sum_image` — `Mathlib/Data/Finset/Image.lean` (deterministic-pushforward entropy bound and support identification)
- Phase B's `entropyNat_relabelInvariant`, Phase C `entropyBits` bridge — for the injective-pushforward preservation
- Phase D / Phase E's `entropyBits_le_log_card` or its `Properties.lean` analog — deterministic-pushforward block bound
- Plan 02's `G`, `G_tendsto_entropyRate`, `entropyRate`

## Critical files

- `Shannon/Entropy/Transducer.lean` — new module (imports `Shannon.Entropy.EntropyRate`)
- `ShannonTest/Entropy/Transducer.lean` — new test file (per-symbol mirrors + merging-transducer fixture)
- `Shannon/Entropy.lean` — facade picks up the new import
- `ShannonTest/Entropy.lean` — test aggregator picks up the new test file

## Commit strategy

Two commits:

1. `feat(entropy): deterministic finite-state transducers and composition`
2. `feat(entropy): Theorem 7 transducer data-processing inequality`

## Verification

- Commit A:
  - `compose (ofIID (uniformPNat 4)) testMergingTransducer` elaborates; the composed source's `init` and `step` kernels check by `decide` on the concrete `Fin 4 → Fin 2` setting.
  - `blockMap testMergingTransducer 3 ![0, 2, 1]` reduces to a concrete word by `decide`.
  - `¬ IsNonSingular testMergingTransducer` closes (two distinct inputs map to the same output).

- Commit B:
  - `G_compose_le (ofIID (uniformPNat 4)) testMergingTransducer N` closes for concrete `N = 1, 2, 3`.
  - `entropyRate_compose_le` elaborates under a test-level stationarity hypothesis on the composed source (the hypothesis closes for i.i.d.-driven transducers with a trivial transducer state).
  - Merging-transducer strict-inequality example passes: input entropy rate = 2 bits/symbol, output entropy rate = 1 bit/symbol.

## Open questions

- **`IsNonSingular` definition.** Block-map injectivity on the input support vs. structural predicate on the transducer. Pick during execution; default to block-map injectivity.
- **Stationarity of the composed source.** The theorems take `IsStationarySource (compose M tr)` as a hypothesis. For the merging-transducer test fixture (i.i.d. uniform source + trivial transducer state), the composed source is stationary and this closes by direct pointwise check. For other fixtures the hypothesis may need separate derivation.
- **`entropyBits_pushforward_le` placement.** If the deterministic-pushforward entropy bound is genuinely general, hoist into `Shannon/Entropy/Properties.lean`. If transducer-specific, keep private to `Shannon/Entropy/Transducer.lean`. Default private; hoist only on a second Phase E reviewer request.

## Hand-off

This is the final discrete Phase E proof plan. After landing Commits A and B, the master plan's remaining tasks (Verso book chapters, facade/transcription/roadmap sync) are mechanical and stay in the master plan.
