# 2026-04-23 Phase E · Plan 03: Theorems 3 and 4 (finite-state AEP upgrade)

Date: 2026-04-23
Status: Planned. Implements Phase E Tasks 3c and 3d from `docs/plans/todo/2026-04-22-phase-e-finite-state-sources-and-entropy-rate.md`. Execution order: 03 of 04 (after completed Plan 02c `docs/plans/done/2026-04-24-phase-e-02c-visible-markov-bridge.md`, which carries the visible-Markov entropy-rate bridge originally scoped to Plan 02).

## Context

Master plan Tasks 3c (finite-state AEP) and 3d (typical-set cardinality + `minCoverFS` rate) upgrade Phase D's i.i.d. Theorems 3 and 4 to the finite-state setting, scoped to the visible-state Markov subclass under positive transitions. Fully hidden-state output-process versions of Theorems 3 and 4 are Phase F and explicitly out of scope.

Dependencies:

- Plan 01 (stationary existence) — non-load-bearing for this plan; just provides a witness of the stationarity hypothesis.
- Plan 02 (Theorems 5 and 6) — load-bearing. This plan uses `entropyRate`, `G_tendsto_entropyRate`, `F_tendsto_entropyRate`, and the public `G_nonneg` helper (upgraded from private during Plan 02 because it is load-bearing for the `iInf`-based `entropyRate` definition).
- Plan 02c (visible-Markov entropy-rate bridge) — load-bearing and complete. Supplies `entropyRate_eq_stepAverage_of_visibleMarkov`, originally scoped to Plan 02's Commit C but spun out because the plan's `F_1`-based derivation was incorrect. See `docs/plans/done/2026-04-24-phase-e-02c-visible-markov-bridge.md`.

## Scope decisions (inherited from the master plan)

- **Visible-state Markov subclass.** Phase E narrows to sources satisfying `IsVisibleMarkov M`, where an output word determines the hidden-state path. Under visibility, block probability factors as `log M.init(x_0) + ∑_{k=0}^{N-2} log M.step(x_k)(x_{k+1}, x_{k+1})`.
- **Positive transitions.** `HasPositiveTransitions M := ∀ s s', 0 < M.step s (s', s')` keeps the variance bound clean and eliminates the need for a mixing-time argument. The strictly stronger `HasUniformlyMixingOneStep M := ∃ m, ∀ s s', m ≤ M.step s (s', s')` is the fallback narrowing if the primary bound stalls.
- **Support restriction on the typical set.** `typicalSetFS` carries `0 < (outputDist M N) x`, matching the Phase D review's simpler single-mass predicate rather than a per-coordinate condition.

## Goal

Deliver two commits:

### Commit A (master commit 7): finite-state AEP

- `def HasPositiveTransitions` — visible Markov source with everywhere-positive diagonal step mass
- `def typicalSetFS` — base-2 ε-shell around `entropyRate`
- `theorem aep_finiteState` — Theorem 3, visible-state form under positive transitions

### Commit B (master commit 8): typical-set cardinality + `minCoverFS`

- `theorem typicalSet_finiteState_card_le`
- `theorem typicalSet_finiteState_card_ge`
- `def minCoverFS`
- `theorem tendsto_logb_minCover_finiteState`

Tests in `ShannonTest/Entropy/EntropyRate.lean` extended per-theorem.

## Primary proof route for Theorem 3: Cesàro-in-probability

Under visibility, an output block `x_0, …, x_{N-1}` determines the state path. The sample-mean self-information `Y_N := (−log₂ p(B_N)) / N` is a normalized sum of one-step visible-transition logs. Under positive transitions, each summand is uniformly bounded by `|log₂ c|` where `c := min_{s,s'} M.step s (s', s') > 0`, so tightness is automatic and the Markov/tightness step is a deterministic bound.

Step-by-step:

1. **Pointwise identity.** `log₂ (outputDist M N w) = log₂ (π(w 0)) + ∑_{k=0}^{N-2} log₂ M.step(w k)(w (k+1), w (k+1))`. State as private helper `outputDist_logb_eq_sum_visibleMarkov`; prove by induction on `N` using `outputBlockProb_succ`, the visible-Markov step collapse, and the stationary initial.
2. **Mean identity.** `∑ w, (outputDist M N w) · Y_N(w) = G M N`. Closed by Step 1 combined with `entropyBits_eq_sum_negMulLog` (Phase C `Bits.lean`) and `logProbBits` definitions.
3. **Uniform boundedness.** `Y_N ∈ [0, |log₂ c|]` deterministically on the support; bound on each summand by `|log₂ c|` combined with the `N` normalization. One-line argument via `abs_sub_le_of_le_of_le`.
4. **Cesàro-in-probability via F_tendsto_entropyRate.** `Y_N = (1/N) · ∑_k Z_k` where `Z_k` are the centered one-step log terms, whose conditional means under the chain are the `F_{k+1}` sequence. Plan 02's `F_tendsto_entropyRate` combined with the bounded-convergence lemma (`MeasureTheory.integral_tendsto_of_tendsto_of_bounded`) lifts Cesàro convergence in mean to convergence in probability.
5. **Conclude.** `P(|Y_N − entropyRate M hπ| < ε) → 1` — the typical-set mass under `outputDist M N` tends to 1, so for every δ > 0 there is N₀ with mass ≥ 1 − δ for N ≥ N₀.

Budget: ≈ 150-180 lines. Step 5 is the core; the likely obstruction is Step 4's Cesàro-in-probability step.

## Fallback route: variance-Chebyshev

Keep positive transitions. Bound the centered summands by `|log₂ c|`. Use a Doeblin-style contraction under positive transitions to get `Var(Y_N) = O(1/N)`. Close via Chebyshev using Phase D's `chebyshev_finite` (`Shannon/Entropy/AEP.lean`). Budget ≈ 250 lines; likely extracts a `Shannon/Entropy/MixingBounds.lean` auxiliary module for the contraction lemmas.

Pick the in-probability route first; fall back to variance-Chebyshev only if Step 4 runs into an obstruction no simpler than the variance-scaling argument it was meant to replace. Record resolution in Commit A's message.

## Theorem 4 upgrade (Commit B)

Direct port of Phase D's proofs inside the visible-state subclass.

- `typicalSet_finiteState_card_le` — pointwise upper mass bound + total-mass ≤ 1 gives `card ≤ 2^(N·(H + ε))`.
- `typicalSet_finiteState_card_ge` — pointwise lower mass bound + AEP mass ≥ 1 − δ gives `card ≥ (1 − δ) · 2^(N·(H − ε))`.
- `minCoverFS` — mirror of Phase D's `minCover` via an `IsCoverCardFS` predicate + `Nat.find`.
- `tendsto_logb_minCover_finiteState` — AEP + cardinality bounds combine via the same ε/δ management as Phase D's `tendsto_logb_minCover_iid`.

Budget: ≈ 150 lines. Structurally identical to Phase D once the visible-state block-probability identity is in place.

## Mathlib lemma inventory

- `MeasureTheory.integral_tendsto_of_tendsto_of_bounded` — `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean` (bounded-convergence theorem for the in-probability lift)
- Phase D's `chebyshev_finite` — `Shannon/Entropy/AEP.lean` (retained for the fallback)
- `ProbDistMeasure` bridges (`probDist_integral_eq_sum`, `probDist_variance_eq_sum`, `probDist_variance_eq_sum_kernel`)
- `Real.logb_mul`, `Real.logb_rpow`, `Real.rpow_add` — log-arithmetic for cardinality bounds
- `Nat.find`, `Nat.find_spec`, `Nat.find_min'` — `minCoverFS` construction
- Plan 02's `G`, `F`, `entropyRate`, `G_tendsto_entropyRate`, `F_tendsto_entropyRate`, `G_nonneg`
- Plan 02c's `entropyRate_eq_stepAverage_of_visibleMarkov` (with its helpers `F_two_eq_stepAverage_of_visibleMarkov` and `F_eq_F_two_of_visibleMarkov`)

### Plan 02c private helpers to hoist in Commit A

Plan 02c introduced several visible-Markov block-probability helpers as `private` in `Shannon/Entropy/EntropyRate.lean`. Step 1's pointwise log identity (`outputDist_logb_eq_sum_visibleMarkov`) reproves exactly the expansion these helpers already deliver, so Commit A should start by dropping the `private` marker on (or hoisting) the following so Plan 03 can reuse them:

- `outputBlockProb_succ_of_visibleMarkov` — one-step diagonal collapse (core of the pointwise log identity)
- `outputBlockProb_snoc_of_visibleMarkov` — append form (induction on prefix length)
- `marginalSnd_step_eq_diag_of_visibleMarkov`, `marginalFst_step_eq_diag_of_visibleMarkov` — single-symbol marginals collapse to diagonal mass
- `outputDist_one_of_visibleMarkov_stationary` — `outputDist M 1 (fun _ => a) = M.init a`
- `marginalSnd_outputDistSnoc_of_visibleMarkov_stationary` — the last-symbol marginal equals `M.init` at every block length
- `sum_outputDist_last_of_visibleMarkov_stationary` — the sum-over-last-symbol identity

Default resolution (updated 2026-04-24): spin out a `Shannon/Entropy/VisibleMarkov.lean` auxiliary module and hoist the listed helpers there as public API. `EntropyRate.lean` is already 979 lines after Plan 02 + Plan 02c shipped (well past the 900-line threshold that the old "alternative" cited), and Plan 03's Commit A budget of ≈150-180 lines would push it past 1100 before Commit B even starts. The extraction is a pure code move: `VisibleMarkov.lean` imports `EntropyRate.lean`, gets the seven helpers, and is imported back into `EntropyRate.lean` only if some generic (non-visible-Markov) consumer in `EntropyRate.lean` needs them — which it does not, since all current uses are inside the `F_*_visibleMarkov` cluster. Alternative (only if the extraction turns up unexpected cross-dependencies): drop the `private` marker in place and accept the larger file; but the file will then need splitting in Plan 04's review.

Plan 02c's `condEntropyBits_eq_sum_entropyBits_of_factorized` and `sigmaConstProdEquiv` are generic but less obviously needed here (Plan 03 operates on pointwise log identities, not joint-entropy factorization); leave them private unless Theorem 4's cardinality argument ends up needing them.

## Critical files

- `Shannon/Entropy/VisibleMarkov.lean` — **new module** carved out of `EntropyRate.lean` at the start of Commit A (see the "Plan 02c private helpers to hoist in Commit A" subsection above). Holds the seven visible-Markov block-probability helpers as public API, imported by both `EntropyRate.lean` (for `F_two_eq_stepAverage_of_visibleMarkov`, `F_eq_F_two_of_visibleMarkov`, `entropyRate_eq_stepAverage_of_visibleMarkov`) and the new AEP module.
- `Shannon/Entropy/EntropyRateAEP.lean` — **new module** housing the Plan 03 additions: `HasPositiveTransitions`, `typicalSetFS`, `aep_finiteState`, cardinality theorems, `minCoverFS`, `tendsto_logb_minCover_finiteState`. Imports `Shannon.Entropy.EntropyRate` and `Shannon.Entropy.VisibleMarkov`. Split from `EntropyRate.lean` up front because Plan 02 + Plan 02c already pushed `EntropyRate.lean` to 979 lines.
- `Shannon/Entropy/EntropyRate.lean` — stays put, but loses the visible-Markov helpers to `VisibleMarkov.lean`. After the extraction, ≈780 lines.
- `Shannon/Entropy/MixingBounds.lean` — conditional; only introduced if the variance-Chebyshev fallback is taken.
- `Shannon/Entropy.lean` — facade picks up both new imports.
- `ShannonTest/Entropy/EntropyRate.lean` — tests extended per-theorem. Split into `ShannonTest/Entropy/VisibleMarkov.lean` and `ShannonTest/Entropy/EntropyRateAEP.lean` to mirror the source split; the test aggregator in `ShannonTest/Entropy.lean` picks them up.

## Commit strategy

Two commits:

1. `feat(entropy): visible-state AEP under positive transitions`
2. `feat(entropy): finite-state typical-set cardinality bounds and minCoverFS rate`

## Verification

- Commit A: `aep_finiteState stationaryTestChain hπ hvis hpos (hε := by norm_num) (hδ := by norm_num)` on ε = 0.1, δ = 0.01 elaborates and produces a concrete `N₀`.
- Commit B:
  - `typicalSet_finiteState_card_le stationaryTestChain hπ hvis hpos 4 0.1` numerically passes.
  - `typicalSet_finiteState_card_ge stationaryTestChain hπ hvis hpos (hε := by norm_num) (hδ := by norm_num)` elaborates.
  - `tendsto_logb_minCover_finiteState stationaryTestChain hπ hvis hpos (hq₀ := by norm_num) (hq₁ := by norm_num)` elaborates.

## Open questions

- Whether the Cesàro-in-probability route's bounded-convergence step works as-stated, or needs a direct ε-chase on the range-`N` partial sums.
- Whether a single-step Doeblin contraction under `HasPositiveTransitions` is usable as-stated, or whether tightening to `HasUniformlyMixingOneStep` is needed. Default: stay with `HasPositiveTransitions`; tighten only if the proof forces it.
- Whether to extract `Shannon/Entropy/MixingBounds.lean`. Decide during execution; extract only if the fallback route is taken *and* the contraction lemmas crowd the main file.

## Hand-off to Plan 04

Plan 04 (Theorem 7, transducer DPI) does not depend on finite-state AEP. The hand-off is only that `entropyRate` is well-defined and that `G_tendsto_entropyRate` (Plan 02) remains available — Plan 04 uses both directly.
