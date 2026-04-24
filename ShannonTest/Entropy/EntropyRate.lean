/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.BinaryEntropy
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

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    F M 2 = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) :=
  F_two_eq_stepAverage_of_visibleMarkov hπ hvis

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (N : ℕ+) (hN : (2 : ℕ+) ≤ N) :
    F M N = F M 2 :=
  F_eq_F_two_of_visibleMarkov hπ hvis N hN

example {A : Type} [Fintype A]
    (M : FiniteStateSource A A) (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    entropyRate M hπ = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) :=
  entropyRate_eq_stepAverage_of_visibleMarkov M hπ hvis

/-! ## Concrete visible-Markov entropy-rate check -/

private theorem stationaryTestChain_stationary : IsStationarySource stationaryTestChain := by
  intro s'
  fin_cases s' <;>
    rw [Fin.sum_univ_two] <;>
    norm_num [stationaryTestChain, stationaryTestDist, testChainStep, ofVisibleMarkov, marginalFst]

private theorem entropyBits_fin_two_eq_binEntropyBits_apply_one (p : ProbDist (Fin 2)) :
    entropyBits p = binEntropyBits (p 1) := by
  have hsum : p 0 + p 1 = 1 := by
    simpa [Fin.sum_univ_two] using prob_sum_eq_one p
  have hzero : p 0 = 1 - p 1 := by linarith
  rw [entropyBits_eq_entropyNat_div_log_two, entropyNat_eq_sum_negMulLog, Fin.sum_univ_two, hzero]
  unfold binEntropyBits
  congr 1
  simpa [add_comm] using (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (p 1)).symm

example :
    entropyRate stationaryTestChain stationaryTestChain_stationary =
      (2 / 3 : ℝ) * binEntropyBits (1 / 5 : ℝ) +
        (1 / 3 : ℝ) * binEntropyBits (2 / 5 : ℝ) := by
  have hbridge := entropyRate_eq_stepAverage_of_visibleMarkov stationaryTestChain
    stationaryTestChain_stationary (isVisibleMarkov_ofVisibleMarkov _ _)
  rw [hbridge, Fin.sum_univ_two]
  have hrow0 : entropyBits (marginalSnd (stationaryTestChain.step 0)) = binEntropyBits (1 / 5 : ℝ) := by
    rw [entropyBits_fin_two_eq_binEntropyBits_apply_one]
    norm_num [stationaryTestChain, ofVisibleMarkov, testChainStep, marginalSnd]
  have hrow1 : entropyBits (marginalSnd (stationaryTestChain.step 1)) = binEntropyBits (2 / 5 : ℝ) := by
    rw [entropyBits_fin_two_eq_binEntropyBits_apply_one]
    have hprob : (marginalSnd (stationaryTestChain.step 1)) 1 = (3 / 5 : ℝ) := by
      norm_num [stationaryTestChain, ofVisibleMarkov, testChainStep, marginalSnd]
    rw [hprob]
    have hthree_fifths : (3 / 5 : ℝ) = 1 - 2 / 5 := by norm_num
    rw [hthree_fifths, binEntropyBits_one_sub]
  rw [hrow0, hrow1]
  norm_num [stationaryTestChain, stationaryTestDist, ofVisibleMarkov]

end
