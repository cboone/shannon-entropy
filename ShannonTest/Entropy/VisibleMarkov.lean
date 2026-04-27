/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.BinaryEntropy
import Shannon.Entropy.VisibleMarkov
import ShannonTest.Entropy.FiniteStateSource

/-!
# Shannon Entropy: VisibleMarkov Tests

Regression tests for visible-state Markov helper lemmas and the entropy-rate bridge.
-/

open Shannon

noncomputable section

/-! ## Public surface mirrors -/

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M) (s : A) (N : ℕ)
    (w : Fin (N + 1) → A) :
    outputBlockProb M s (N + 1) w =
      M.step s (w 0, w 0) * outputBlockProb M (w 0) N (Fin.tail w) :=
  outputBlockProb_succ_of_visibleMarkov hvis s N w

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M) (s a : A) :
    marginalSnd (M.step s) a = M.step s (a, a) :=
  marginalSnd_step_eq_diag_of_visibleMarkov hvis s a

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M) (s a : A) :
    marginalFst (M.step s) a = M.step s (a, a) :=
  marginalFst_step_eq_diag_of_visibleMarkov hvis s a

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M) (n : ℕ)
    (s : A) (w : Fin (n + 1) → A) (a : A) :
    outputBlockProb M s (n + 2) (Fin.snoc w a)
      = outputBlockProb M s (n + 1) w * marginalSnd (M.step (w (Fin.last n))) a :=
  outputBlockProb_snoc_of_visibleMarkov hvis n s w a

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (a : A) :
    outputDist M 1 (fun _ : Fin 1 => a) = M.init a :=
  outputDist_one_of_visibleMarkov_stationary hπ hvis a

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (N : ℕ) :
    marginalSnd (outputDistSnoc M N) = M.init :=
  marginalSnd_outputDistSnoc_of_visibleMarkov_stationary hπ hvis N

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (n : ℕ) (f : A → ℝ) :
    ∑ w : Fin (n + 1) → A, outputDist M (n + 1) w * f (w (Fin.last n))
      = ∑ s, M.init s * f s :=
  sum_outputDist_last_of_visibleMarkov_stationary hπ hvis n f

example {A : Type} [Fintype A]
    {M : FiniteStateSource A A} (hvis : IsVisibleMarkov M) (n : ℕ)
    (w : Fin (n + 1) → A) (a : A) :
    outputDistSnoc M (n + 1) (w, a)
      = outputDist M (n + 1) w * marginalSnd (M.step (w (Fin.last n))) a :=
  outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov hvis n w a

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
