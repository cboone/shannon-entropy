# 2026-04-24 Phase E · Plan 02c: Visible-Markov entropy-rate bridge

Date: 2026-04-24
Status: Done. Implemented in this worktree with targeted verification via `lake build Shannon.Entropy.EntropyRate`, `lake build ShannonTest.Entropy.EntropyRate`, and `lake test`; full verification via `make check`. Spun out of Plan 02 (`docs/plans/todo/2026-04-23-phase-e-02-theorems-5-6-block-entropy-convergence.md`), whose Commit C partially shipped in `e06b063` on 2026-04-23 without the visible-Markov bridge. Execution order: between Plan 02 (shipped) and Plan 03 (`docs/plans/todo/2026-04-23-phase-e-03-theorems-3-4-finite-state-aep.md`).

## Context

Plan 02's Commit C originally scoped the theorem

```lean
theorem entropyRate_eq_stepAverage_of_visibleMarkov
    {A : Type} [Fintype A] [DecidableEq A] (M : FiniteStateSource A A)
    (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    entropyRate M hπ = ∑ s, M.init s * entropyBits (marginalSnd (M.step s))
```

alongside the F-identities and `F_tendsto_entropyRate`. The original derivation was flawed: it claimed `F_1 = ∑ s, M.init s · entropyBits (marginalSnd (M.step s))` under stationarity + visibility, but `F_1 = H(X_1)` is the entropy of the _mixture_ distribution of `X_1`, which strictly exceeds the convex combination `∑ s, M.init s · entropyBits (marginalSnd (M.step s))` in general (the gap equals the mutual information between the initial state and the first symbol). The identity at `F_1` therefore does not hold.

The correct route runs through `F_2` plus Markov constancy. Under stationarity + visible Markov:

- `F_2 = condEntropyBits (outputDistSnoc M 1) = H(X_2 | X_1) = ∑ s, P(X_1 = s) · H(marginalSnd (M.step s))`.
- Under visibility, `P(X_1 = s) = M.init s` (because the state-marginal and symbol-marginal of a one-step block coincide).
- Under the Markov property (which follows from visibility), the conditional distribution of `X_k` given `(X_1, …, X_{k-1})` depends only on `X_{k-1}`, so `F_N = F_2` for all `N ≥ 2`.
- `F_tendsto_entropyRate` then yields `entropyRate = limit F = F_2 = ∑ s, M.init s · entropyBits (marginalSnd (M.step s))`.

Plan 02's four F-identities (`F_eq_NG_sub_prev`, `G_eq_avg_F`, `F_le_G`, `F_tendsto_entropyRate`) are all already shipped and suffice as the upstream support; this plan only needs the visible-Markov-specific lemmas.

## Goal

Deliver one theorem in one commit on top of Plan 02's shipped commits:

```lean
theorem entropyRate_eq_stepAverage_of_visibleMarkov
    {A : Type} [Fintype A] [DecidableEq A]
    (M : FiniteStateSource A A) (hπ : IsStationarySource M)
    (hvis : IsVisibleMarkov M) :
    entropyRate M hπ = ∑ s, M.init s * entropyBits (marginalSnd (M.step s))
```

The commit should also expose two helper lemmas that Plan 03 (and downstream proofs) can reuse:

- `F_two_eq_stepAverage_of_visibleMarkov` — the closed-form for `F_2`.
- `F_eq_F_two_of_visibleMarkov` — Markov constancy `F_N = F_2` for `N ≥ 2`.

Tests roll into `ShannonTest/Entropy/EntropyRate.lean`: per-symbol mirror of the theorem plus a numerical check that `entropyRate stationaryTestChain hπ` equals `2/3 · binEntropyBits (1/5) + 1/3 · binEntropyBits (2/5)` (hand computation for the `[[0.8, 0.2], [0.4, 0.6]]` fixture).

## Task breakdown

### Step 1: `outputBlockProb` closed form under visible Markov

Under `IsVisibleMarkov M`, prove a helper

```lean
private lemma outputBlockProb_of_visibleMarkov {A : Type} [Fintype A] [DecidableEq A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M)
    (s : A) : ∀ (N : ℕ) (w : Fin N → A),
      outputBlockProb M s N w =
        match N with
        | 0 => 1
        | N + 1 => (M.step s) (w 0, w 0) * outputBlockProb M (w 0) N (Fin.tail w)
```

The `IsVisibleMarkov` predicate forces `M.step s (s', a) = 0` off the diagonal `s' = a`, so the sum in the recursive definition collapses to the single diagonal term. Induction on `N`; one rewrite per step with `IsVisibleMarkov.step_ne_eq_zero`.

Derive from this a fully-expanded product form for `N ≥ 1`:

```lean
private lemma outputBlockProb_of_visibleMarkov_eq_prod
    ... : outputBlockProb M s (N + 1) w
        = (M.step s) (w 0, w 0)
            * ∏ i ∈ Finset.range N, (M.step (w i)) (w (i + 1), w (i + 1))
```

(indices reshaped through `Fin.cons`/`Fin.tail` or `Fin.succ`).

### Step 2: `marginalFst (outputDistSnoc M 1)` under stationarity + visibility

Under stationarity + visibility, `outputDist M 1` is carried on the diagonal and its marginal coincides with `M.init`:

```lean
private lemma marginalFst_outputDistSnoc_one_of_visibleMarkov_stationary
    ... : marginalFst (outputDistSnoc M 1) = ?singletonReshape M.init
```

where `?singletonReshape` is the relabeling `ProbDist A ≃ ProbDist (Fin 1 → A)` via `Equiv.funUnique` (or the `Fin.consEquiv`-based singleton relabeling used in Commit A). The proof reuses `marginalFst_outputDistSnoc` from Commit A (to reduce to `outputDist M 1`) and then identifies `outputDist M 1` pointwise with `M.init` under visibility + stationarity (`sum_first_outputDist_of_stationary` at `N = 0` plus the visibility collapse).

### Step 3: `F_two_eq_stepAverage_of_visibleMarkov`

From the closed form for `outputBlockProb M s 2` under visibility, `outputDistSnoc M 1 (⟨fun _ => s⟩, a) = M.init s · (M.step s) (a, a) = M.init s · marginalSnd (M.step s) a` (visibility collapses `marginalSnd`).

Then `condEntropyBits (outputDistSnoc M 1) = ∑ s, M.init s · entropyBits (marginalSnd (M.step s))` by the chain-rule decomposition: for each fixed `s`, the conditional distribution `P(X_2 = · | X_1 = s) = marginalSnd (M.step s)`, and weighting by `P(X_1 = s) = M.init s` (Step 2) gives the stated sum. Formal proof goes through Phase C's `condEntropy_swapJoint_eq_sum_marginalSnd_entropyNat_condDistFstGivenSnd` (from `FanoHelpers.lean`) or directly via `entropyNat_grouping` applied to the `composeProb (M.init) (fun s => marginalSnd (M.step s))` factorization.

### Step 4: Markov constancy `F_N = F_2` for `N ≥ 2`

This is the hardest step. Under visibility, `(X_1, …, X_N)` is a Markov chain with kernel `M.step`. The standard "conditioning on more past Markov variables is redundant" fact, specialized to the visible-state setting, gives

```lean
theorem F_eq_F_two_of_visibleMarkov
    ... : ∀ N : ℕ+, 2 ≤ N → F M N = F M 2
```

Proof strategy: expand `outputBlockProb M s N` via the Step 1 product form, compute `entropyBits (outputDist M N)` via `entropyNat_composeProb` (or the equivalent `entropyNat_grouping` chain), specialized to visible Markov, obtaining

```lean
entropyBits (outputDist M N) = entropyBits (outputDist M 1) + (N - 1) · F_2
```

under stationarity + visibility. (The `N - 1` factor collects the `N - 1` identical one-step conditional-entropy contributions.) Then `F_N = entropyBits (outputDist M N) - entropyBits (outputDist M (N-1)) = F_2`.

The block-entropy-as-affine-in-`N` identity can also be stated directly:

```lean
private lemma entropyBits_outputDist_of_visibleMarkov_stationary
    ... (N : ℕ) :
    entropyBits (outputDist M (N + 1))
      = entropyBits (outputDist M 1) + N · F_2
```

Commit C's `entropyBits_outputDist_eq_sum_F` already expresses the block entropy as `∑_{k < N} F ⟨k+1, _⟩`; combined with `F_eq_F_two_of_visibleMarkov` the sum collapses.

### Step 5: main theorem

```lean
theorem entropyRate_eq_stepAverage_of_visibleMarkov ... := by
  have h2 : F M 2 = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) :=
    F_two_eq_stepAverage_of_visibleMarkov hπ hvis
  -- F_N is eventually constant at F_2, so `F_tendsto_entropyRate` delivers F_2.
  have hlim : Tendsto (fun N : ℕ+ => F M N) atTop (𝓝 (F M 2)) := by
    refine (tendsto_const_nhds (x := F M 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ+)] with N hN
    exact (F_eq_F_two_of_visibleMarkov hπ hvis N hN).symm
  have hunique : entropyRate M hπ = F M 2 :=
    tendsto_nhds_unique (F_tendsto_entropyRate hπ) hlim
  rw [hunique, h2]
```

Budget: Step 1 ≈ 25 lines; Step 2 ≈ 30 lines; Step 3 ≈ 40 lines; Step 4 ≈ 80 lines; Step 5 ≈ 15 lines. Total ≈ 190 lines. If Step 4's block-entropy expansion exceeds 100 lines, split into two commits at the Step 4 boundary (fallback commit strategy below).

## Mathlib lemma inventory

- `Finset.prod_range_succ` — product telescoping for Step 1's expanded form.
- `entropyNat_composeProb`, `entropyNat_grouping` — Phase A/B compositional entropy identities.
- `condEntropy_swapJoint_eq_sum_marginalSnd_entropyNat_condDistFstGivenSnd` — Phase C fiberwise conditional-entropy decomposition (`Shannon/Entropy/FanoHelpers.lean`).
- `Filter.eventually_ge_atTop`, `tendsto_nhds_unique`, `tendsto_const_nhds`, `Tendsto.congr'` — limit manipulation.

## In-library support already present

Plan 02 ships:

- `entropyBits_outputDist_eq_sum_F` — telescoping block entropy as `∑ F`.
- `F_tendsto_entropyRate`, `F_antitone`, `F_monotone_decreasing` — F limit machinery.
- `sum_first_outputDist_of_stationary` — stationarity-shift identity for the first symbol.
- `marginalFst_outputDistSnoc` — last-symbol marginalization.

Plan 02c reuses these without duplicating.

## Critical files

- `Shannon/Entropy/EntropyRate.lean` — append the five new lemmas + theorem below `F_tendsto_entropyRate`. Expected size increment ≈ 190 lines; the module already sits around 700 lines so the total stays well under the 900-line split threshold.
- `ShannonTest/Entropy/EntropyRate.lean` — add per-symbol mirrors and the `stationaryTestChain` numerical check.

## Commit strategy

Single commit:

1. `feat(entropy): Theorem 6 visible-Markov entropy-rate bridge`

Fallback (if Step 4 balloons past budget): split into two commits, at the Step 4 boundary:

1. `feat(entropy): visible-Markov F_2 closed form`
2. `feat(entropy): Markov constancy and Theorem 6 bridge`

## Verification

- `lake build Shannon.Entropy.EntropyRate` clean.
- `lake test` green, with new per-symbol mirrors compiling.
- Numerical: `entropyRate_eq_stepAverage_of_visibleMarkov stationaryTestChain hπ hvis` closes by `norm_num` on the `[[0.8, 0.2], [0.4, 0.6]]` fixture, yielding the hand-computed value `2/3 · binEntropyBits (1/5) + 1/3 · binEntropyBits (2/5)`.
- `make check` passes (markdown + spelling + lint + build + test).

## Open questions

- Whether to phrase `F_eq_F_two_of_visibleMarkov` with a lower bound `2 ≤ N` as an explicit hypothesis or as a pointwise statement on `⟨N + 2, _⟩ : ℕ+`. The latter avoids the `ℕ+` subtraction bookkeeping but loses a readable statement at call sites. Decide during execution.
- Whether the closed-form `entropyBits_outputDist_of_visibleMarkov_stationary` is cleaner via direct induction on `N` or via the `entropyBits_outputDist_eq_sum_F`-plus-`F_eq_F_two` reduction. The second is shorter if `F_eq_F_two` lands first; the first is more self-contained. Default to the second.

## Hand-off to Plan 03

Plan 03 imports `entropyRate_eq_stepAverage_of_visibleMarkov` as a black box for the finite-state AEP proof. Plan 03's verification tripwires that reference the bridge (currently pending) become live once this plan ships.
