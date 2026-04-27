/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.EntropyRate
import ShannonTest.Entropy.FiniteStateSource

/-!
# Shannon Entropy: EntropyRate Tests

Regression tests for the block-entropy quantities `G`, `F`, and `entropyRate`.
-/

open Shannon

noncomputable section

/-! ## Per-symbol mirrors of the public surface -/

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ) :
    ProbDist ((Fin N → A) × A) := outputDistSnoc M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A)
    (N : ℕ) (w : Fin N → A) (a : A) :
    (outputDistSnoc M N) (w, a) = outputDist M (N + 1) (Fin.snoc w a) :=
  outputDistSnoc_apply M N w a

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ) :
    marginalFst (outputDistSnoc M N) = outputDist M N :=
  marginalFst_outputDistSnoc M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ) :
    entropyBits (outputDistSnoc M N) = entropyBits (outputDist M (N + 1)) :=
  entropyBits_outputDistSnoc M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    ℝ := G M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    0 ≤ G M N := G_nonneg M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    ℝ := F M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ) :
    entropyBits (outputDist M (N + 1))
      = entropyBits (outputDist M N) + F M ⟨N + 1, Nat.succ_pos N⟩ :=
  entropyBits_outputDist_succ M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A)
    (hπ : IsStationarySource M) : ℝ := entropyRate M hπ

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) :
    BddBelow (Set.range (G M)) := bddBelow_range_G M

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A)
    (hπ : IsStationarySource M) : 0 ≤ entropyRate M hπ :=
  entropyRate_nonneg M hπ

/-! ## Stationarity-shift + Theorem 5 public surface -/

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ) (u : Fin N → A) :
    ∑ a, outputDist M (N + 1) (Fin.cons a u : Fin (N + 1) → A) = outputDist M N u :=
  sum_first_outputDist_of_stationary hπ N u

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ+) :
    F M (N + 1) ≤ F M N := F_monotone_decreasing hπ N

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ+) :
    G M (N + 1) ≤ G M N := G_monotone_decreasing hπ N

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) :
    Filter.Tendsto (fun N : ℕ+ => G M N) Filter.atTop (nhds (entropyRate M hπ)) :=
  G_tendsto_entropyRate hπ

/-! ## Theorem 6 public surface -/

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    F M (N + 1) = ((N + 1 : ℕ+) : ℝ) * G M (N + 1) - (N : ℝ) * G M N :=
  F_eq_NG_sub_prev M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    G M N = (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range (N : ℕ), F M ⟨k + 1, Nat.succ_pos k⟩ :=
  G_eq_avg_F M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ+) :
    0 ≤ F M N := F_nonneg M N

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ+) :
    F M N ≤ G M N := F_le_G hπ N

example {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) :
    Filter.Tendsto (fun N : ℕ+ => F M N) Filter.atTop (nhds (entropyRate M hπ)) :=
  F_tendsto_entropyRate hπ

end
