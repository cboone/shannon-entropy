# 2026-04-23 Phase E · Plan 01: Stationary distribution existence via Cesàro averaging

Date: 2026-04-23
Status: Planned. Implements Phase E Task 2c from `docs/plans/todo/2026-04-22-phase-e-finite-state-sources-and-entropy-rate.md` on branch `formalize/phase-e-finite-state-statistical-sources-and-entropy-rate` (continues from commits `d8bf48c` and `de0a5ce`). Execution order: 01 of 04 discrete Phase E hard-proof plans. Run before Plan 02.

## Context

The master Phase E plan defers the "stationary distribution exists" theorem to this discrete plan. The theorem is non-load-bearing for the rest of Phase E: every downstream theorem (`G`, `F`, Theorems 5 through 7, finite-state AEP) takes `IsStationarySource M : Prop` as a hypothesis rather than constructing π internally. `exists_stationary` is the sanity-check theorem confirming that the hypothesis is inhabited for every finite-state source.

Mathlib 4.29.0 lacks Brouwer's fixed-point theorem (`grep brouwer` returns only Heyting-algebra hits); `Mathlib.LinearAlgebra.Matrix.Stochastic` provides only row- and column-stochastic definitions, no Perron-Frobenius content. The Cesàro-averaging construction is the direct finite-dimensional route and avoids pulling in missing Mathlib machinery.

## Goal

Deliver one theorem in one commit on top of the existing `Shannon/Entropy/FiniteStateSource.lean`:

```lean
theorem exists_stationary {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) :
    ∃ π : ProbDist S, IsStationary π M.step
```

Supporting definition:

```lean
def cesaroAverage {S A : Type} [Fintype S] [Fintype A]
    (step : S → ProbDist (S × A)) (π₀ : ProbDist S) (N : ℕ+) : ProbDist S
```

Test fixture: `ShannonTest/Entropy/FiniteStateSource.lean` gains an existential smoke test that `exists_stationary exploratoryTestChain` pattern-matches to a witness.

## Task breakdown

### Step 1: simplex compactness

The probability simplex `Δ := {p : S → ℝ | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}` sits inside `S → ℝ` topologized via `Pi.topologicalSpace`. Prove `IsCompact Δ`:

- Closedness via intersection of `isClosed_setOf_forall_nonneg` and `isClosed_setOf_sum_eq_one` (build the second from `Continuous.finset_sum` and `isClosed_singleton`).
- Boundedness via `Bornology.isBounded_pi` with bound `1`.
- Compactness via `Metric.isCompact_iff_isClosed_bounded`; `[Fintype S]` makes `S → ℝ` finite-dimensional so `ProperSpace` is automatic.

Expose as `isCompact_simplex` (private to the module).

### Step 2: `T` (next-state marginal) is continuous on Δ

Package the one-step state-marginal transition as `T : (S → ℝ) → (S → ℝ)`, defined so that `T π s' = ∑_s π s · marginalFst (step s) s'`. Prove continuity via:

- `continuous_pi` for coordinate-wise assembly.
- Each coordinate `T · s'` is a finite sum `∑_s π s · c(s, s')`, continuous in `π` via `Continuous.finset_sum` and `Continuous.mul` together with `continuous_apply`.

A lifting lemma connects `T` on the ambient `S → ℝ` to the `ProbDist S → ProbDist S` map on the subtype: whenever `π ∈ Δ`, `T π ∈ Δ`.

### Step 3: Cesàro-average construction

```lean
def cesaroAverage (step : S → ProbDist (S × A)) (π₀ : ProbDist S) (N : ℕ+) : ProbDist S :=
  ⟨fun s => (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N : ℕ),
              ((fun π => nextState step π)^[k] π₀) s,
   by ...⟩
```

Simplex closure follows from convexity: each iterate `T^k π₀` lies in Δ (induction on `k` with `T`-invariance), and Cesàro averaging is a convex combination.

### Step 4: subsequence extraction

Apply `IsCompact.tendsto_subseq` (`Mathlib/Topology/Sequences.lean:268`) to the sequence `π_N := cesaroAverage step π₀ N : S → ℝ` (all in Δ) to obtain a strictly monotone `φ : ℕ → ℕ` and a limit `π̄ ∈ Δ` such that `Tendsto (π_{φ ·}) atTop (𝓝 π̄)`.

### Step 5: the limit is stationary

Telescoping gives `T π_N - π_N = (1/N) · (T^N π₀ - π₀)`. Both `T^N π₀` and `π₀` lie in Δ, so each coordinate of the difference is bounded by `2`. Divide by `N` and use `tendsto_const_div_atTop_nhds_zero_nat` coordinate-wise to conclude `Tendsto (fun N => T (π_N) - π_N) atTop (𝓝 0)`.

Combine Step 2's continuity of `T` with the Step 4 subseq limit via `Tendsto.comp` to get `Tendsto (T ∘ (π_{φ ·})) atTop (𝓝 (T π̄))`. Subtracting the two limit statements gives `T π̄ = π̄`, which is exactly `IsStationary π̄ M.step`.

Budget: simplex compactness ≈ 25 lines; Cesàro iterate well-definedness ≈ 15 lines; subsequence extraction + continuity wire-up ≈ 20 lines; Cesàro-difference telescoping ≈ 20 lines. Total ≈ 80 lines.

## Fallback route

If `IsCompact.tendsto_subseq` on `S → ℝ` stalls on `ProperSpace`/`SeqCompactSpace` instance search, use the coordinate-diagonal extraction. For each `s : S`, `π_N s ∈ [0, 1]` is a bounded real sequence, so `tendsto_subseq_of_bounded` (`Mathlib/Topology/Instances/Real.lean`) extracts a convergent subsequence. Diagonalize over the finite `S` via nested extractions. Budget ≈ 60 lines; avoids any Pi-type instance search at the cost of a manual diagonalization.

Pick the 80-line path first; fall back only on concrete elaborator friction. Record resolution in the commit message.

## Mathlib lemma inventory

- `IsCompact.tendsto_subseq` — `Mathlib/Topology/Sequences.lean:268` (primary)
- `tendsto_subseq_of_bounded` — `Mathlib/Topology/Instances/Real.lean` (fallback)
- `Bornology.isBounded_pi`, `Metric.isCompact_iff_isClosed_bounded` — bounded + closed → compact
- `Continuous.finset_sum`, `continuous_pi`, `Continuous.mul`, `continuous_apply` — continuity of T
- `tendsto_const_div_atTop_nhds_zero_nat` — O(1/N) step vanishing
- `Function.iterate_succ`, `Finset.sum_range_succ` — telescoping `T^N π₀ − π₀`

## Critical files

- `Shannon/Entropy/FiniteStateSource.lean` — add `cesaroAverage`, `isCompact_simplex` (private), `exists_stationary` alongside existing structure and predicates. If the file grows past ≈ 350 lines, split the topology helpers into `Shannon/Entropy/FiniteStateSource/Stationary.lean`.
- `ShannonTest/Entropy/FiniteStateSource.lean` — add an existential smoke test on `exploratoryTestChain` (pattern-match the witness and check the stationarity hypothesis closes).

## Commit strategy

One commit:

```
feat(entropy): stationary distribution existence via Cesàro averaging
```

## Verification

- `lake build Shannon.Entropy.FiniteStateSource` compiles clean.
- `lake test` stays green.
- `exists_stationary exploratoryTestChain` elaborates and the pattern-matched `⟨π, hπ⟩` satisfies `IsStationary π exploratoryTestChain.step`.
- Chosen proof route (primary Cesàro or fallback coordinate-diagonal) named in the commit message.

## Open questions

- Whether Mathlib 4.29's `IsCompact.tendsto_subseq` elaborates on the `S → ℝ` pi-type cleanly, or the coordinate-diagonal fallback is needed. Resolved during execution.

## Hand-off to Plan 02

Plan 02 (Theorems 5 & 6) does not directly invoke `exists_stationary`. The only hand-off is that `ShannonTest` now has a proven-stationary witness on `exploratoryTestChain` for later existential checks. `stationaryTestChain` already has hand-verified stationarity via pointwise matching.
