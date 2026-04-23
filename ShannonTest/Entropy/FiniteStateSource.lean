/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.FiniteStateSource

/-!
# Shannon Entropy: FiniteStateSource Tests

Regression tests for the finite-state source structure, its block-probability
construction, stationarity predicates, and the i.i.d. / visible-Markov
constructors.
-/

open Shannon

noncomputable section

/-! ## Per-symbol mirrors of the public surface -/

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (s : S) :
    ProbDist S := nextStateKernel M s

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A)
    (s : S) (w : Fin 3 → A) : ℝ := outputBlockProb M s 3 w

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) (N : ℕ) :
    ProbDist (Fin N → A) := outputDist M N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) :
    Prop := IsStationarySource M

example {A : Type} [Fintype A] (M : FiniteStateSource A A) :
    Prop := IsVisibleMarkov M

example {α : Type} [Fintype α] (p : ProbDist α) :
    FiniteStateSource Unit α := ofIID p

example {B : Type} [Fintype B] [DecidableEq B]
    (init : ProbDist B) (K : B → ProbDist B) :
    FiniteStateSource B B := ofVisibleMarkov init K

example {α : Type} [Fintype α] (p : ProbDist α) (N : ℕ) :
    outputDist (ofIID p) N = iidDist p N := outputDist_ofIID p N

example {α : Type} [Fintype α] (p : ProbDist α) :
    IsStationarySource (ofIID p) := isStationarySource_ofIID p

example {B : Type} [Fintype B] [DecidableEq B]
    (init : ProbDist B) (K : B → ProbDist B) :
    IsVisibleMarkov (ofVisibleMarkov init K) :=
  isVisibleMarkov_ofVisibleMarkov init K

/-! ## Concrete two-state visible Markov fixture

Transition matrix `[[0.8, 0.2], [0.4, 0.6]]`. Stationary distribution `π = (2/3, 1/3)`. -/

def testChainStep : Fin 2 → ProbDist (Fin 2) := fun s =>
  ⟨fun s' => match s, s' with
    | 0, 0 => 4 / 5
    | 0, 1 => 1 / 5
    | 1, 0 => 2 / 5
    | 1, 1 => 3 / 5,
  by
    refine ⟨?_, ?_⟩
    · intro s'; match s, s' with
      | 0, 0 => norm_num
      | 0, 1 => norm_num
      | 1, 0 => norm_num
      | 1, 1 => norm_num
    · match s with
      | 0 => rw [Fin.sum_univ_two]; norm_num
      | 1 => rw [Fin.sum_univ_two]; norm_num⟩

def stationaryTestDist : ProbDist (Fin 2) :=
  ⟨fun s => match s with | 0 => 2 / 3 | 1 => 1 / 3, by
    refine ⟨?_, ?_⟩
    · intro s; match s with | 0 => norm_num | 1 => norm_num
    · rw [Fin.sum_univ_two]; norm_num⟩

def stationaryTestChain : FiniteStateSource (Fin 2) (Fin 2) :=
  ofVisibleMarkov (init := stationaryTestDist) (K := testChainStep)

example : IsVisibleMarkov stationaryTestChain :=
  isVisibleMarkov_ofVisibleMarkov _ _

def exploratoryTestChain : FiniteStateSource (Fin 2) (Fin 2) :=
  ofVisibleMarkov (init := uniformPNat 2) (K := testChainStep)

example : IsVisibleMarkov exploratoryTestChain :=
  isVisibleMarkov_ofVisibleMarkov _ _

/-! ## Stationary existence smoke tests -/

example {S A : Type} [Fintype S] [Fintype A]
    (step : S → ProbDist (S × A)) (π₀ : ProbDist S) (N : ℕ+) :
    ProbDist S := cesaroAverage step π₀ N

example {S A : Type} [Fintype S] [Fintype A] (M : FiniteStateSource S A) :
    ∃ π : ProbDist S, IsStationary π M.step := exists_stationary M

example : ∃ π : ProbDist (Fin 2), IsStationary π exploratoryTestChain.step :=
  exists_stationary exploratoryTestChain

end
