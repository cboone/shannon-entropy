# 2026-04-23 Phase E · Plan 02: Theorems 5 and 6 (block-entropy convergence)

Date: 2026-04-23
Status: Partially shipped (commits `ab560af`, `d9f527c`, `e06b063`). Commits A and B are complete; Commit C ships the four identities plus `F_tendsto_entropyRate`. The visible-Markov bridge `entropyRate_eq_stepAverage_of_visibleMarkov` is deferred to the follow-up plan `docs/plans/todo/2026-04-24-phase-e-02c-visible-markov-bridge.md`. The proof sketch below under Step 3 has been corrected (the original "`F_1 = ∑ s π(s) · entropyBits (marginalSnd (M.step s))`" claim was wrong: `F_1 = H(X_1)` is the Shannon entropy of the mixture `X_1`, not the convex combination of component entropies). Implements Phase E Tasks 3, 3a, 3b from `docs/plans/todo/2026-04-22-phase-e-finite-state-sources-and-entropy-rate.md`. Execution order: 02 of 04. Run after Plan 01 (`2026-04-23-phase-e-01-stationary-existence-cesaro.md`).

## Context

Master plan Task 3 (with sub-tasks 3a and 3b) covers the two per-symbol block-entropy theorems. Theorem 5 (G_N convergence) and Theorem 6 (F_N identities and convergence) are generic output-process statements — they do not require the visible-Markov scope that Plans 03 and 04 invoke.

This discrete plan delivers the definitional scaffolding (`G`, `F`, `outputDistSnoc`, `entropyRate`) together with all the associated theorems. Bundled because `F_tendsto_entropyRate`'s Cesàro-squeeze proof depends on `G_tendsto_entropyRate` (Theorem 5) and `F_monotone_decreasing` (Theorem 6), so splitting the convergence results across plans would duplicate the squeeze infrastructure.

## Design decisions (changes from master Task 3)

- **Define `entropyRate := ⨅ N, G M N`** (conditionally-complete infimum over `ℕ+`) rather than the master plan's `Classical.choose (G_converges M hπ)`. The infimum is well-defined because `G M N ≥ 0` (entropy nonnegativity, divided by a positive `N`), so `BddBelow (Set.range (G M))` holds unconditionally. The Plan-02 convergence theorem then reads `Tendsto G atTop (𝓝 entropyRate)` directly, stated as a consequence rather than as definition-unfolding. Avoids the `Classical.choose` / `choose_spec` dance.
- Keep the stationarity hypothesis `hπ : IsStationarySource M` explicit on every convergence theorem. Non-stationary `G_N` need not converge.
- `F` defined as `condEntropyBits` on the factorized output joint from `outputDistSnoc`, not as the algebraic rearrangement `N·G_N − (N−1)·G_{N−1}`. This makes `F_le_G` a direct "conditioning reduces entropy" application and keeps the file faithful to Shannon's text. The algebraic identity `F_eq_NG_sub_prev` becomes a theorem derived from the block chain rule.

## Goal

Deliver three commits on top of Plan 01's commit:

### Commit A (master commit 4): definitions

- `def G (M : FiniteStateSource S A) (N : ℕ+) : ℝ := entropyBits (outputDist M N) / N`
- `def outputDistSnoc (M : FiniteStateSource S A) (N : ℕ) : ProbDist ((Fin N → A) × A)` via `Fin.snocEquiv` reindex of `outputDist M (N + 1)`
- `def F (M : FiniteStateSource S A) (N : ℕ+) : ℝ := condEntropyBits (outputDistSnoc M (N - 1))`
- `def entropyRate (M : FiniteStateSource S A) (_hπ : IsStationarySource M) : ℝ := ⨅ N : ℕ+, G M N`

### Commit B (master commit 5): Theorem 5

- `theorem G_monotone_decreasing` — `G_{N+1} ≤ G_N` under stationarity, via block chain rule
- `theorem G_tendsto_entropyRate` — monotone decreasing bounded below tends to infimum

### Commit C (master commit 6): Theorem 6 (five theorems; visible-state bridge spun out)

- `theorem F_eq_NG_sub_prev` — `F_N = N·G_N − (N−1)·G_{N−1}`
- `theorem G_eq_avg_F` — `G_N = (1/N) · ∑_{k=1}^{N} F_k`
- `theorem F_le_G` — `F_N ≤ G_N` under stationarity
- `theorem F_monotone_decreasing` — `F_{N+1} ≤ F_N` under stationarity (proved in Commit B as a Theorem 5 prerequisite)
- `theorem F_tendsto_entropyRate` — `Tendsto F atTop (𝓝 (entropyRate M hπ))`
- `theorem entropyRate_eq_stepAverage_of_visibleMarkov` — **moved to Plan 02c** (`docs/plans/todo/2026-04-24-phase-e-02c-visible-markov-bridge.md`). The original sketch here depended on an incorrect `F_1` identity; see the Status note above and Step 3's corrected discussion.

Tests roll into `ShannonTest/Entropy/EntropyRate.lean`: per-symbol mirrors, plus numerical values `G stationaryTestChain N` and `F stationaryTestChain N` for `N = 1, 2, 3, 4` against hand-computed targets, plus `F_eq_NG_sub_prev` at `N = 2, 3` checked numerically.

## Task breakdown

### Step 1 (Commit A): plumbing

- `outputDistSnoc M N` rewrites `outputDist M (N + 1)` as a `(prefix, last)` joint via `Fin.snocEquiv`. In Mathlib 4.29 the equivalence has signature `α (last n) × (∀ i, α (castSucc i)) ≃ ∀ i, α i`; specialize to the constant family `α _ := A` for `A × (Fin N → A) ≃ (Fin (N + 1) → A)`. Swap components with `Prod.swap` or the product-symmetry equivalence so the result has type `ProbDist ((Fin N → A) × A)` matching Phase C's `condEntropyBits` convention.
- `F M N` uses `Fin.pred` / `N - 1` conversion for `N : ℕ+`; guard the `N = 1` edge case so the prefix type `Fin 0 → A` (a singleton) works uniformly.
- `entropyRate` uses `iInf` on `ℕ+`. Provide `BddBelow` via `G M N ≥ 0`; record this as a named lemma `G_nonneg` for reuse in Plan 03.

### Step 2 (Commit B): Theorem 5 (monotone decrease + limit)

Chain rule on output blocks: Phase C's `chain_rule` applied to `outputDistSnoc M N` gives `entropyBits (outputDist M (N + 1)) = entropyBits (outputDist M N) + F_{N+1}`. Divide both sides by `N + 1`. Combine with `F_le_G` (Commit C, but `F_le_G` does not depend on Commit B so state and prove it as a helper in Commit A or use a forward-reference via private helper inside Commit B) to conclude `G_{N+1} ≤ G_N`.

Commit B's proof order: prove a lightweight `F_le_G_aux` locally (just the conditioning-reduces-entropy step, without waiting for Commit C's stationarity-shift machinery), then derive `G_monotone_decreasing` from the chain rule.

`G_tendsto_entropyRate`: apply `tendsto_atTop_ciInf` (monotone bounded below → tendsto infimum) to the `G`-sequence, with `BddBelow` from `G_nonneg`.

### Step 3 (Commit C): Theorem 6

- `F_eq_NG_sub_prev` — direct algebraic rearrangement of `entropyBits (outputDist M N) = entropyBits (outputDist M (N − 1)) + F_N` (block chain rule).
- `G_eq_avg_F` — telescoping sum of `F_eq_NG_sub_prev` for `k = 1, …, N`.
- `F_le_G` — full version with stationarity. Conditioning on more past symbols cannot increase entropy (Phase C `condEntropy_le_entropyNat` lifted to bits), combined with stationarity to align the conditioning window.
- `F_monotone_decreasing` — under stationarity, the conditional entropy `H(X_{N+1} | X_1, …, X_N)` is bounded above by `H(X_N | X_1, …, X_{N-1})` because extending the conditioning window by one step under a stationary process preserves the distribution of `(X_1, …, X_N)` and adds information to the conditioning σ-algebra, which cannot increase conditional entropy.
- `F_tendsto_entropyRate` — from `G_eq_avg_F` and `G_tendsto_entropyRate`, the Cesàro average of `F_k` tends to `entropyRate`. Since `F_k` is monotone decreasing and bounded below by `0`, Cesàro-squeeze on a monotone bounded sequence gives `F_N → entropyRate` directly: `F_N ≤ (1/N) ∑_{k=1}^{N} F_k = G_N → entropyRate` from above, and `F_N ≥ F_{N+k}` for all `k ≥ 0` with `(1/M) ∑_{j=1}^{M} F_{N+j} → entropyRate`, so `F_N ≥ entropyRate`. Combine for the squeeze.
- `entropyRate_eq_stepAverage_of_visibleMarkov` — **superseded by the follow-up Plan 02c (`docs/plans/todo/2026-04-24-phase-e-02c-visible-markov-bridge.md`)**. The original sketch here is retained as reference but its `F_1 = ∑ s, π(s) · entropyBits (marginalSnd (M.step s))` step is not valid: `F_1 = H(X_1)` is the entropy of the mixture distribution of `X_1`, which in general strictly exceeds the convex combination `∑ s, π(s) · entropyBits (marginalSnd (M.step s))` (the gap is the mutual information between the initial state and the first symbol; it vanishes only in degenerate cases). The correct route goes through `F_2`, not `F_1`: under stationarity + visibility, compute `F_2 = condEntropyBits (outputDistSnoc M 1) = ∑ s, M.init s · entropyBits (marginalSnd (M.step s))` directly from the (state-equals-symbol) decomposition of the joint. The `F_N` for `N ≥ 2` are then constant equal to `F_2` because, under the Markov property, conditioning on symbols past the immediately preceding one is redundant. `F_tendsto_entropyRate` then yields `entropyRate = F_2 = ∑ s, M.init s · entropyBits (marginalSnd (M.step s))`. See Plan 02c for the helper-lemma decomposition and commit plan.

Budget: Commit A ≈ 80 lines; Commit B ≈ 120 lines; Commit C ≈ 220 lines. Total ≈ 420 lines.

## Mathlib lemma inventory

- `Fin.snocEquiv`, `Fin.snoc`, `Fin.init`, `Fin.castSucc`, `Fin.last` — `Mathlib/Data/Fin/Tuple/Basic.lean`
- `tendsto_atTop_ciInf` — `Mathlib/Topology/Order/MonotoneConvergence.lean` (monotone bounded → tendsto iInf)
- `tendsto_atTop_of_antitone` — alternative formulation with explicit `BddBelow`
- `ciInf_le`, `le_ciInf`, `ciInf_nonneg` — infimum manipulation
- Phase C's `chain_rule`, `condEntropyBits`, `condEntropy_le_entropyNat` — `Shannon/Entropy/{Joint, MutualInfo, Bits}.lean`
- `Finset.sum_range_succ`, `Finset.sum_Ico_consecutive` — telescoping tools

## Critical files

- `Shannon/Entropy/EntropyRate.lean` — new module (imports `Shannon.Entropy.FiniteStateSource`). Expected size ≈ 420 lines; split into `EntropyRate/Defs.lean` + `EntropyRate/Theorems.lean` only if the file exceeds ≈ 600 lines.
- `ShannonTest/Entropy/EntropyRate.lean` — new test file mirroring each exported definition and theorem
- `Shannon/Entropy.lean` — facade picks up the new import
- `ShannonTest/Entropy.lean` — test aggregator picks up the new test file

## Commit strategy

Three commits:

1. `feat(entropy): entropy rate, G_N, F_N definitions`
2. `feat(entropy): Theorem 5 G_N monotone decrease and limit`
3. `feat(entropy): Theorem 6 F_N identities and limit`

## Verification

- Each commit `lake build Shannon.Entropy.EntropyRate` clean.
- Each commit `lake test` green.
- Commit A: `G stationaryTestChain 1` and `F stationaryTestChain 1` elaborate; `entropyRate stationaryTestChain hπ` type-checks.
- Commit B: `G_monotone_decreasing stationaryTestChain hπ N` closes for `N = 1, 2, 3`; `G_tendsto_entropyRate` elaborates.
- Commit C: all identities except the deferred visible-Markov bridge land; `F_eq_NG_sub_prev stationaryTestChain 2` and `N = 3` close numerically. The `entropyRate_eq_stepAverage_of_visibleMarkov stationaryTestChain` witness is a Plan 02c deliverable.

## Open questions

- Whether Mathlib 4.29 has a clean Cesàro-mean inversion lemma for monotone sequences, or we write the ε-chase manually in `F_tendsto_entropyRate`. The ε-chase is estimated at ≈ 40 lines; record which route the commit takes.
- Whether `iInf` over `ℕ+` elaborates cleanly or needs conversion to `iInf : ℕ → ℝ` restricted to positives via `Fin.castSucc`-style indexing. Decide during execution; if painful, switch to `Classical.choose` of the master-plan `G_converges` and add a characterization lemma `Classical.choose_eq_iInf` bridging the two.

## Hand-off to Plans 02c and 03

Plan 03's finite-state AEP uses `entropyRate M hπ`, `G_tendsto_entropyRate`, `F_tendsto_entropyRate`, and `entropyRate_eq_stepAverage_of_visibleMarkov`. The first three are delivered by this plan's Commits B and C (shipped). The fourth has been spun out to Plan 02c (`docs/plans/todo/2026-04-24-phase-e-02c-visible-markov-bridge.md`), which must land before Plan 03 or Plan 03's Commit A must absorb the bridge. Plan 03 also expects a private helper `G_nonneg` to be available (introduced in Commit A of this plan).
