/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.AEP
import Shannon.Entropy.VisibleMarkov

/-!
# Shannon.Entropy.EntropyRateAEP

Finite-state typical sets and AEP-facing helpers for stationary visible-state Markov sources.
-/

namespace Shannon

noncomputable section
open Filter
open Finset Real MeasureTheory
open scoped ProbabilityTheory Topology

section Discrete

variable {B : Type} [Fintype B]

/-- Positive visible transitions: every diagonal next-state/emitted-symbol mass is strictly positive. -/
def HasPositiveTransitions (M : FiniteStateSource B B) : Prop :=
  ∀ s s' : B, 0 < M.step s (s', s')

/-- Per-symbol self-information of a finite-state output block, in bits. -/
def finiteStateSelfInfo (M : FiniteStateSource B B) (N : ℕ) (w : Fin N → B) : ℝ :=
  (1 / (N : ℝ)) * logProbBits (outputDist M N) w

/-- Finite-state base-2 typical set: support-restricted `ε`-shell around the entropy rate. -/
def typicalSetFS
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    Finset (Fin N → B) := by
  classical
  exact Finset.univ.filter fun w =>
    0 < outputDist M N w ∧ |finiteStateSelfInfo M N w - entropyRate M hπ| < ε

private lemma outputDist_zero_apply (M : FiniteStateSource B B) (w : Fin 0 → B) :
    outputDist M 0 w = 1 := by
  have hsum : ∑ v : Fin 0 → B, (outputDist M 0) v = 1 := prob_sum_eq_one _
  have hunique : ∀ v : Fin 0 → B, v = w := fun v => funext (fun i => absurd i.2 (by omega))
  rw [← hsum, Finset.sum_eq_single w]
  · intro v _ hv
    exact absurd (hunique v) hv
  · intro h
    exact absurd (Finset.mem_univ w) h

private lemma exists_init_pos [Nonempty B] (M : FiniteStateSource B B) : ∃ s, 0 < M.init s := by
  by_contra h
  have hzero : ∀ s, M.init s = 0 := by
    intro s
    exact le_antisymm (not_lt.mp (not_exists.mp h s)) (prob_nonneg M.init s)
  have hsum_zero : ∑ s, M.init s = 0 := by simp [hzero]
  linarith [hsum_zero, prob_sum_eq_one M.init]

/-- A stationary visible source with positive transitions has full-support initial law. -/
theorem init_pos_of_stationary_visibleMarkov_pos [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) (a : B) :
    0 < M.init a := by
  rw [hπ a]
  obtain ⟨s₀, hs₀⟩ := exists_init_pos M
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  · exact mul_nonneg (prob_nonneg M.init s) (prob_nonneg (marginalFst (M.step s)) a)
  · rw [marginalFst_step_eq_diag_of_visibleMarkov hvis]
    exact mul_pos hs₀ (hpos s₀ a)

/-- Under stationarity, visibility, and positive transitions, every nonempty output block has positive mass. -/
theorem outputDist_pos_of_visibleMarkov_stationary_pos [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) :
    ∀ {N : ℕ} (w : Fin N → B), 0 < outputDist M N w
  | 0, w => by rw [outputDist_zero_apply]; norm_num
  | 1, w => by
      have hw : w = fun _ : Fin 1 => w 0 := by
        funext i
        fin_cases i
        rfl
      rw [hw, outputDist_one_of_visibleMarkov_stationary hπ hvis (w 0)]
      exact init_pos_of_stationary_visibleMarkov_pos hπ hvis hpos (w 0)
  | n + 2, w => by
      have hsnoc : (Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) : Fin (n + 2) → B) = w :=
        Fin.snoc_init_self w
      have hfactor := outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov (M := M) hvis n (Fin.init w) (w (Fin.last (n + 1)))
      have happly : outputDistSnoc M (n + 1) (Fin.init w, w (Fin.last (n + 1))) = outputDist M (n + 2) w := by
        rw [outputDistSnoc_apply, hsnoc]
      rw [← happly, hfactor]
      refine mul_pos (outputDist_pos_of_visibleMarkov_stationary_pos hπ hvis hpos (Fin.init w)) ?_
      rw [marginalSnd_step_eq_diag_of_visibleMarkov hvis]
      exact hpos ((Fin.init w) (Fin.last n)) (w (Fin.last (n + 1)))

/-- Membership in `typicalSetFS` gives the usual upper bound on an individual block mass. -/
theorem outputDist_le_of_mem_typicalSetFS
    {M : FiniteStateSource B B} {hπ : IsStationarySource M} {N : ℕ} {ε : ℝ}
    {w : Fin N → B} (hw : w ∈ typicalSetFS M hπ N ε) :
    outputDist M N w ≤ (2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ - ε)) := by
  rcases N with _ | n
  · rw [outputDist_zero_apply]
    simp
  · rcases Finset.mem_filter.mp hw with ⟨_, hshell⟩
    have hm_pos : 0 < outputDist M (n + 1) w := hshell.1
    let s : ℝ := logProbBits (outputDist M (n + 1)) w
    have hshell' : |(1 / ((n + 1 : ℕ) : ℝ)) * s - entropyRate M hπ| < ε := by
      simpa [finiteStateSelfInfo, s] using hshell.2
    have havg_lower : entropyRate M hπ - ε < (1 / ((n + 1 : ℕ) : ℝ)) * s := by
      have := abs_lt.mp hshell'
      linarith
    have hs_lower : (((n + 1 : ℕ) : ℝ) * (entropyRate M hπ - ε)) < s := by
      have hn_pos : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
      have hn_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hs_lower' := mul_lt_mul_of_pos_left havg_lower hn_pos
      have hmul_inv : (((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)))) = 1 := by
        field_simp [hn_ne]
      calc
        (((n + 1 : ℕ) : ℝ) * (entropyRate M hπ - ε))
            < ((((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)))) * s) := by
                simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hs_lower'
        _ = s := by rw [hmul_inv, one_mul]
    have hlog : Real.logb 2 (outputDist M (n + 1) w) ≤ -((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ - ε))) := by
      have hs_def : s = -Real.logb 2 (outputDist M (n + 1) w) := rfl
      rw [hs_def] at hs_lower
      linarith
    have hbound : outputDist M (n + 1) w ≤ (2 : ℝ) ^ (-((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ - ε)))) :=
      (Real.logb_le_iff_le_rpow (b := 2) (x := outputDist M (n + 1) w)
        (y := -((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ - ε)))) (by norm_num) hm_pos).mp hlog
    convert hbound using 1
    ring_nf

/-- Membership in `typicalSetFS` gives the usual lower bound on an individual block mass. -/
theorem outputDist_ge_of_mem_typicalSetFS
    {M : FiniteStateSource B B} {hπ : IsStationarySource M} {N : ℕ} {ε : ℝ}
    {w : Fin N → B} (hw : w ∈ typicalSetFS M hπ N ε) :
    ((2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ + ε))) ≤ outputDist M N w := by
  rcases N with _ | n
  · rw [outputDist_zero_apply]
    simp
  · rcases Finset.mem_filter.mp hw with ⟨_, hshell⟩
    have hm_pos : 0 < outputDist M (n + 1) w := hshell.1
    let s : ℝ := logProbBits (outputDist M (n + 1)) w
    have hshell' : |(1 / ((n + 1 : ℕ) : ℝ)) * s - entropyRate M hπ| < ε := by
      simpa [finiteStateSelfInfo, s] using hshell.2
    have havg_upper : (1 / ((n + 1 : ℕ) : ℝ)) * s < entropyRate M hπ + ε := by
      have := abs_lt.mp hshell'
      linarith
    have hs_upper : s < (((n + 1 : ℕ) : ℝ) * (entropyRate M hπ + ε)) := by
      have hn_pos : 0 < (((n + 1 : ℕ) : ℝ)) := by positivity
      have hn_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hs_upper' := mul_lt_mul_of_pos_left havg_upper hn_pos
      have hmul_inv : (((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)))) = 1 := by
        field_simp [hn_ne]
      calc
        s = ((((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)))) * s) := by rw [hmul_inv, one_mul]
        _ < (((n + 1 : ℕ) : ℝ) * (entropyRate M hπ + ε)) := by
              simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hs_upper'
    have hlog : -((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ + ε))) ≤ Real.logb 2 (outputDist M (n + 1) w) := by
      have hs_def : s = -Real.logb 2 (outputDist M (n + 1) w) := rfl
      rw [hs_def] at hs_upper
      linarith
    have hbound : (2 : ℝ) ^ (-((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ + ε)))) ≤ outputDist M (n + 1) w :=
      (Real.le_logb_iff_rpow_le (b := 2)
        (x := -((((n + 1 : ℕ) : ℝ) * (entropyRate M hπ + ε))))
        (y := outputDist M (n + 1) w) (by norm_num) hm_pos).mp hlog
    convert hbound using 1
    ring_nf

/-- Typical-set upper cardinality bound for finite-state blocks. -/
theorem typicalSet_finiteState_card_le
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    (typicalSetFS M hπ N ε).card ≤ (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) := by
  let T := typicalSetFS M hπ N ε
  let c : ℝ := (2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ + ε))
  have hsum_ge : ∑ w ∈ T, c ≤ ∑ w ∈ T, outputDist M N w := by
    apply Finset.sum_le_sum
    intro w hw
    simpa [c] using outputDist_ge_of_mem_typicalSetFS (M := M) (hπ := hπ) (N := N) (ε := ε) hw
  have hmass_le_one : ∑ w ∈ T, outputDist M N w ≤ 1 := by
    calc
      ∑ w ∈ T, outputDist M N w ≤ ∑ w, outputDist M N w :=
        Finset.sum_le_univ_sum_of_nonneg fun w => prob_nonneg (outputDist M N) w
      _ = 1 := prob_sum_eq_one (outputDist M N)
  have hcard_mul : (T.card : ℝ) * c ≤ 1 := by
    simpa [T, c, nsmul_eq_mul] using (le_trans hsum_ge hmass_le_one)
  have hpow_cancel : c * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) = 1 := by
    unfold c
    rw [← Real.rpow_add (by positivity : 0 < (2 : ℝ))]
    ring_nf
    rw [Real.rpow_zero]
  calc
    (T.card : ℝ) = (T.card : ℝ) * 1 := by ring
    _ = (T.card : ℝ) * (c * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε))) := by rw [hpow_cancel]
    _ = ((T.card : ℝ) * c) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) := by ring
    _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) := by gcongr
    _ = (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) := by ring

private def goodShellFS
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    Finset (Fin N → B) := by
  classical
  exact Finset.univ.filter fun w => |finiteStateSelfInfo M N w - entropyRate M hπ| < ε

private def badShellFS
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    Finset (Fin N → B) := by
  classical
  exact Finset.univ.filter fun w => ε ≤ |finiteStateSelfInfo M N w - entropyRate M hπ|

private lemma typicalSetFS_eq_goodShellFS [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) (N : ℕ) (ε : ℝ) :
    typicalSetFS M hπ N ε = goodShellFS M hπ N ε := by
  ext w
  simp only [typicalSetFS, goodShellFS, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨outputDist_pos_of_visibleMarkov_stationary_pos hπ hvis hpos w, h⟩

private lemma sum_typicalSetFS_eq_sum_goodShellFS [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) (N : ℕ) (ε : ℝ) :
    ∑ w ∈ typicalSetFS M hπ N ε, outputDist M N w =
      ∑ w ∈ goodShellFS M hπ N ε, outputDist M N w := by
  rw [typicalSetFS_eq_goodShellFS hπ hvis hpos N ε]

private lemma sum_goodShellFS_add_sum_badShellFS
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) (ε : ℝ) :
    (∑ w ∈ goodShellFS M hπ N ε, outputDist M N w) +
      (∑ w ∈ badShellFS M hπ N ε, outputDist M N w) = 1 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun w : Fin N → B => |finiteStateSelfInfo M N w - entropyRate M hπ| < ε)
    (f := fun w => outputDist M N w)
  calc
    (∑ w ∈ goodShellFS M hπ N ε, outputDist M N w) +
        (∑ w ∈ badShellFS M hπ N ε, outputDist M N w)
        = ∑ w : Fin N → B, outputDist M N w := by
            simpa [goodShellFS, badShellFS, not_lt] using hsplit
    _ = 1 := prob_sum_eq_one (outputDist M N)

private lemma badShellFS_mass_le_secondMoment_div
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ w ∈ badShellFS M hπ N ε, outputDist M N w ≤
      (∑ w : Fin N → B,
        outputDist M N w * (finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2) / ε ^ 2 := by
  classical
  have hεsq_pos : 0 < ε ^ 2 := by positivity
  calc
    ∑ w ∈ badShellFS M hπ N ε, outputDist M N w
        ≤ ∑ w ∈ badShellFS M hπ N ε,
            outputDist M N w * ((finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2 / ε ^ 2) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwbad : ε ≤ |finiteStateSelfInfo M N w - entropyRate M hπ| := by
            simpa [badShellFS] using (Finset.mem_filter.mp hw).2
          have hsq : ε ^ 2 ≤ (finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2 := by
            rw [sq_le_sq, abs_of_pos hε]
            exact hwbad
          have hratio : 1 ≤ (finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2 / ε ^ 2 := by
            exact (le_div_iff₀ hεsq_pos).mpr (by simpa using hsq)
          calc
            outputDist M N w = outputDist M N w * 1 := by ring
            _ ≤ outputDist M N w * ((finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hratio (prob_nonneg (outputDist M N) w)
    _ = (∑ w ∈ badShellFS M hπ N ε,
            outputDist M N w * (finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2) / ε ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
    _ ≤ (∑ w : Fin N → B,
            outputDist M N w * (finiteStateSelfInfo M N w - entropyRate M hπ) ^ 2) / ε ^ 2 := by
          exact div_le_div_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (prob_nonneg (outputDist M N) w) (sq_nonneg _))
            (sq_nonneg ε)

/-- Finite-state AEP from a second-moment bound around the entropy rate. -/
theorem aep_finiteState_of_secondMoment_bound [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {V : ℝ} (hV_nonneg : 0 ≤ V)
    (hvar : ∀ n : ℕ,
      ∑ w : Fin (n + 1) → B,
        outputDist M (n + 1) w *
          (finiteStateSelfInfo M (n + 1) w - entropyRate M hπ) ^ 2 ≤ V / ((n + 1 : ℕ) : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - δ : ℝ) ≤ ∑ w ∈ typicalSetFS M hπ N ε, outputDist M N w := by
  classical
  have _ := hV_nonneg
  let N₀ : ℕ := Nat.ceil (V / (δ * ε ^ 2)) + 1
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN_pos : 0 < N := by
    have hN₀_pos : 0 < N₀ := by simp [N₀]
    exact lt_of_lt_of_le hN₀_pos hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos)
  have hbad₁ := badShellFS_mass_le_secondMoment_div (M := M) (hπ := hπ) (N := n + 1) hε
  have hbad₂ :
      ∑ w ∈ badShellFS M hπ (n + 1) ε, outputDist M (n + 1) w ≤
        (V / (((n + 1 : ℕ) : ℝ))) / ε ^ 2 := by
    exact le_trans hbad₁ (div_le_div_of_nonneg_right (hvar n) (sq_nonneg ε))
  have hbad₃ :
      ∑ w ∈ badShellFS M hπ (n + 1) ε, outputDist M (n + 1) w ≤
        V / (((n + 1 : ℕ) : ℝ) * ε ^ 2) := by
    calc
      ∑ w ∈ badShellFS M hπ (n + 1) ε, outputDist M (n + 1) w
          ≤ (V / (((n + 1 : ℕ) : ℝ))) / ε ^ 2 := hbad₂
      _ = V / (((n + 1 : ℕ) : ℝ) * ε ^ 2) := by
          have hn_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          have hεsq_ne : ε ^ 2 ≠ 0 := by positivity
          field_simp [div_eq_mul_inv, hn_ne, hεsq_ne]
  have hN_real : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have ht_lt : V / (δ * ε ^ 2) < ((n + 1 : ℕ) : ℝ) := by
    calc
      V / (δ * ε ^ 2) ≤ Nat.ceil (V / (δ * ε ^ 2)) := Nat.le_ceil _
      _ < Nat.ceil (V / (δ * ε ^ 2)) + 1 := by exact_mod_cast Nat.lt_succ_self _
      _ = N₀ := by simp [N₀]
      _ ≤ ((n + 1 : ℕ) : ℝ) := hN_real
  have hsmall : V / (((n + 1 : ℕ) : ℝ) * ε ^ 2) ≤ δ := by
    have hden_pos : 0 < δ * ε ^ 2 := by positivity
    have hnum_lt : V < ((n + 1 : ℕ) : ℝ) * (δ * ε ^ 2) := by
      exact (div_lt_iff₀ hden_pos).mp ht_lt
    have hblock_pos : 0 < (((n + 1 : ℕ) : ℝ) * ε ^ 2) := by positivity
    apply (div_le_iff₀ hblock_pos).mpr
    exact le_of_lt <| by
      calc
        V < ((n + 1 : ℕ) : ℝ) * (δ * ε ^ 2) := hnum_lt
        _ = δ * ((((n + 1 : ℕ) : ℝ) * ε ^ 2) : ℝ) := by ring
  have hbadmass : ∑ w ∈ badShellFS M hπ (n + 1) ε, outputDist M (n + 1) w ≤ δ :=
    le_trans hbad₃ hsmall
  have hsplit := sum_goodShellFS_add_sum_badShellFS (M := M) (hπ := hπ) (N := n + 1) (ε := ε)
  have hgood : (1 - δ : ℝ) ≤ ∑ w ∈ goodShellFS M hπ (n + 1) ε, outputDist M (n + 1) w := by
    linarith
  rw [sum_typicalSetFS_eq_sum_goodShellFS hπ hvis hpos (n + 1) ε]
  exact hgood

/-- Typical-set lower cardinality bound for finite-state blocks, conditional on the finite-state AEP second-moment estimate. -/
theorem typicalSet_finiteState_card_ge_of_secondMoment_bound [Nonempty B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (hpos : HasPositiveTransitions M) {V : ℝ} (hV_nonneg : 0 ≤ V)
    (hvar : ∀ n : ℕ,
      ∑ w : Fin (n + 1) → B,
        outputDist M (n + 1) w *
          (finiteStateSelfInfo M (n + 1) w - entropyRate M hπ) ^ 2 ≤ V / ((n + 1 : ℕ) : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - δ) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε)) ≤
        (typicalSetFS M hπ N ε).card := by
  obtain ⟨N₀, hAEP⟩ := aep_finiteState_of_secondMoment_bound hπ hvis hpos hV_nonneg hvar hε hδ
  refine ⟨N₀, ?_⟩
  intro N hN
  let T := typicalSetFS M hπ N ε
  let c : ℝ := (2 : ℝ) ^ (-(N : ℝ) * (entropyRate M hπ - ε))
  have hmass_ge : (1 - δ : ℝ) ≤ ∑ w ∈ T, outputDist M N w := hAEP N hN
  have hsum_le : ∑ w ∈ T, outputDist M N w ≤ (T.card : ℝ) * c := by
    calc
      ∑ w ∈ T, outputDist M N w ≤ ∑ w ∈ T, c := by
        apply Finset.sum_le_sum
        intro w hw
        simpa [c, T] using outputDist_le_of_mem_typicalSetFS (M := M) (hπ := hπ) (N := N) (ε := ε) hw
      _ = (T.card : ℝ) * c := by simp [T, c, nsmul_eq_mul]
  have hcard_mul : (1 - δ : ℝ) ≤ (T.card : ℝ) * c := le_trans hmass_ge hsum_le
  have hpow_cancel : c * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε)) = 1 := by
    unfold c
    rw [← Real.rpow_add (by positivity : 0 < (2 : ℝ))]
    ring_nf
    rw [Real.rpow_zero]
  calc
    (1 - δ) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε))
        ≤ ((T.card : ℝ) * c) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε)) := by gcongr
    _ = (T.card : ℝ) * (c * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε))) := by ring
    _ = (T.card : ℝ) := by rw [hpow_cancel]; ring

end Discrete

end

end Shannon
