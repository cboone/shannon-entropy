/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.EntropyRateAEP
import ShannonTest.Entropy.FiniteStateSource

/-!
# Shannon Entropy: EntropyRateAEP Tests

Regression tests for finite-state typical-set definitions and AEP reduction lemmas.
-/

open Shannon

noncomputable section

/-! ## Public surface mirrors -/

example {A : Type} [Fintype A] (M : FiniteStateSource A A) :
    Prop := HasPositiveTransitions M

example {A : Type} [Fintype A] (M : FiniteStateSource A A) (N : ℕ) (w : Fin N → A) :
    ℝ := finiteStateSelfInfo M N w

example {A : Type} [Fintype A] [DecidableEq A]
    (M : FiniteStateSource A A) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    Finset (Fin N → A) := typicalSetFS M hπ N ε

example {A : Type} [Fintype A] [Nonempty A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) (a : A) :
    0 < M.init a :=
  init_pos_of_stationary_visibleMarkov_pos hπ hvis hpos a

example {A : Type} [Fintype A] [Nonempty A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {N : ℕ} (w : Fin N → A) :
    0 < outputDist M N w :=
  outputDist_pos_of_visibleMarkov_stationary_pos hπ hvis hpos w

example {A : Type} [Fintype A] [DecidableEq A]
    {M : FiniteStateSource A A} {hπ : IsStationarySource M} {N : ℕ} {ε : ℝ}
    {w : Fin N → A} (hw : w ∈ typicalSetFS M hπ N ε) :
    outputDist M N w ≤ (2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ - ε)) :=
  outputDist_le_of_mem_typicalSetFS hw

example {A : Type} [Fintype A] [DecidableEq A]
    {M : FiniteStateSource A A} {hπ : IsStationarySource M} {N : ℕ} {ε : ℝ}
    {w : Fin N → A} (hw : w ∈ typicalSetFS M hπ N ε) :
    (2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ + ε)) ≤ outputDist M N w :=
  outputDist_ge_of_mem_typicalSetFS hw

example {A : Type} [Fintype A] [DecidableEq A]
    (M : FiniteStateSource A A) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    (typicalSetFS M hπ N ε).card ≤ (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) :=
  typicalSet_finiteState_card_le M hπ N ε

example {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {V ε δ : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ n : ℕ,
      ∑ w : Fin (n + 1) → A,
        outputDist M (n + 1) w *
          (finiteStateSelfInfo M (n + 1) w - entropyRate M hπ) ^ 2 ≤ V / ((n + 1 : ℕ) : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - δ : ℝ) ≤ ∑ w ∈ typicalSetFS M hπ N ε, outputDist M N w :=
  aep_finiteState_of_secondMoment_bound hπ hvis hpos hV hvar hε hδ

example {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {V ε δ : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ n : ℕ,
      ∑ w : Fin (n + 1) → A,
        outputDist M (n + 1) w *
          (finiteStateSelfInfo M (n + 1) w - entropyRate M hπ) ^ 2 ≤ V / ((n + 1 : ℕ) : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - δ) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε)) ≤
        (typicalSetFS M hπ N ε).card :=
  typicalSet_finiteState_card_ge_of_secondMoment_bound hπ hvis hpos hV hvar hε hδ

example {A : Type} [Fintype A]
    (M : FiniteStateSource A A) (N : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ℕ := minCoverFS M N q hq₀ hq₁

example {A : Type} [Fintype A] [Nonempty A]
    {M : FiniteStateSource A A} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {V q : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ n : ℕ,
      ∑ w : Fin (n + 1) → A,
        outputDist M (n + 1) w *
          (finiteStateSelfInfo M (n + 1) w - entropyRate M hπ) ^ 2 ≤ V / ((n + 1 : ℕ) : ℝ))
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    Filter.Tendsto (fun N : ℕ => Real.logb 2 ((minCoverFS M N q hq₀ hq₁ : ℝ)) / (N : ℝ))
      Filter.atTop (nhds (entropyRate M hπ)) :=
  tendsto_logb_minCover_finiteState_of_secondMoment_bound hπ hvis hpos hV hvar hq₀ hq₁

/-! ## Concrete positive-transition fixture -/

private theorem stationaryTestChain_stationary : IsStationarySource stationaryTestChain := by
  intro s'
  fin_cases s' <;>
    rw [Fin.sum_univ_two] <;>
    norm_num [stationaryTestChain, stationaryTestDist, testChainStep, ofVisibleMarkov, marginalFst]

private theorem stationaryTestChain_positive : HasPositiveTransitions stationaryTestChain := by
  intro s s'
  fin_cases s <;> fin_cases s' <;>
    norm_num [stationaryTestChain, ofVisibleMarkov, testChainStep]

example (a : Fin 2) : 0 < stationaryTestChain.init a :=
  init_pos_of_stationary_visibleMarkov_pos stationaryTestChain_stationary
    (isVisibleMarkov_ofVisibleMarkov _ _) stationaryTestChain_positive a

example (w : Fin 4 → Fin 2) : 0 < outputDist stationaryTestChain 4 w :=
  outputDist_pos_of_visibleMarkov_stationary_pos stationaryTestChain_stationary
    (isVisibleMarkov_ofVisibleMarkov _ _) stationaryTestChain_positive w

example :
    (typicalSetFS stationaryTestChain stationaryTestChain_stationary 4 (1 / 10 : ℝ)).card ≤
      (2 : ℝ) ^ ((4 : ℝ) * (entropyRate stationaryTestChain stationaryTestChain_stationary + 1 / 10)) :=
  typicalSet_finiteState_card_le stationaryTestChain stationaryTestChain_stationary 4 (1 / 10 : ℝ)

end
