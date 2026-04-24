/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.EntropyRate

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

end
