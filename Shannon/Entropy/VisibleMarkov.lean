/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.EntropyRate

/-!
# Shannon.Entropy.VisibleMarkov

Visible-state Markov helpers and the entropy-rate bridge for stationary finite-state sources whose emitted symbol determines the next state.

## Main results

- `outputBlockProb_succ_of_visibleMarkov`, `outputBlockProb_snoc_of_visibleMarkov`: visible-state block-probability factorizations
- `marginalSnd_step_eq_diag_of_visibleMarkov`, `marginalFst_step_eq_diag_of_visibleMarkov`: step marginals collapse to the diagonal
- `outputDist_one_of_visibleMarkov_stationary`, `marginalSnd_outputDistSnoc_of_visibleMarkov_stationary`, `sum_outputDist_last_of_visibleMarkov_stationary`: stationary visible block marginals
- `outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov`: visible blocks factor through their prefix and last state
- `entropyRate_eq_stepAverage_of_visibleMarkov`: entropy rate is the stationary average of one-step output entropies
-/

namespace Shannon

noncomputable section
open Filter
open Finset Real
open scoped Topology

private def visibleSnocProdEquiv (A : Type) (N : ℕ) :
    (Fin N → A) × A ≃ (Fin (N + 1) → A) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (N + 1) => A))

@[simp] private lemma visibleSnocProdEquiv_apply {A : Type} {N : ℕ} (w : Fin N → A) (a : A) :
    visibleSnocProdEquiv A N (w, a) = Fin.snoc w a := rfl

private lemma tail_snoc_eq_snoc_tail {A : Type} {N : ℕ} (w : Fin (N + 1) → A) (a : A) :
    Fin.tail (Fin.snoc w a : Fin (N + 2) → A)
      = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.snoc w a : Fin (N + 2) → A) (Fin.last N).succ
          = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) (Fin.last N)
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · change (Fin.snoc w a : Fin (N + 2) → A) (Fin.castSucc j).succ
          = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) (Fin.castSucc j)
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-! ## Visible block-probability helpers -/

/-- Collapse one visible step of `outputBlockProb`: the next state must equal the emitted symbol. -/
lemma outputBlockProb_succ_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) (s : B) (N : ℕ)
    (w : Fin (N + 1) → B) :
    outputBlockProb M s (N + 1) w =
      (M.step s) (w 0, w 0) * outputBlockProb M (w 0) N (Fin.tail w) := by
  rw [outputBlockProb_succ]
  refine Finset.sum_eq_single (w 0) ?_ ?_
  · intro s' _ hs'
    have hne : w 0 ≠ s' := fun h => hs' h.symm
    rw [hvis s s' (w 0) hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (w 0)) h

/-- One emitted symbol has the second marginal of the step kernel as its law. -/
private lemma outputBlockProb_one_eq_marginalSnd {B : Type} [Fintype B]
    (M : FiniteStateSource B B) (s a : B) :
    outputBlockProb M s 1 (fun _ : Fin 1 => a) = marginalSnd (M.step s) a := by
  change (∑ s', (M.step s) (s', a) * outputBlockProb M s' 0 (fun i => (fun _ : Fin 1 => a) i.succ)) = ∑ s', (M.step s) (s', a)
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [outputBlockProb_zero]
  ring

/-- Under visibility, the second marginal of a step kernel is its diagonal mass. -/
lemma marginalSnd_step_eq_diag_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) (s a : B) :
    marginalSnd (M.step s) a = (M.step s) (a, a) := by
  change (∑ s', (M.step s) (s', a)) = (M.step s) (a, a)
  refine Finset.sum_eq_single a ?_ ?_
  · intro s' _ hs'
    have hne : a ≠ s' := fun h => hs' h.symm
    exact hvis s s' a hne
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Under visibility, the first marginal of a step kernel is its diagonal mass. -/
lemma marginalFst_step_eq_diag_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) (s a : B) :
    marginalFst (M.step s) a = (M.step s) (a, a) := by
  change (∑ b, (M.step s) (a, b)) = (M.step s) (a, a)
  refine Finset.sum_eq_single a ?_ ?_
  · intro b _ hb
    exact hvis s a b hb
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Appending a symbol to a visible block factors through the last emitted state. -/
lemma outputBlockProb_snoc_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) :
    ∀ (n : ℕ) (s : B) (w : Fin (n + 1) → B) (a : B),
      outputBlockProb M s (n + 2) (Fin.snoc w a)
        = outputBlockProb M s (n + 1) w * marginalSnd (M.step (w (Fin.last n))) a
  | 0, s, w, a => by
      have hhead : (Fin.snoc w a : Fin 2 → B) 0 = w 0 := by
        change (Fin.snoc w a : Fin 2 → B) (Fin.castSucc (0 : Fin 1)) = w 0
        rw [Fin.snoc_castSucc]
      have htail : Fin.tail (Fin.snoc w a : Fin 2 → B) = fun _ : Fin 1 => a := by
        funext i
        fin_cases i
        change (Fin.snoc w a : Fin 2 → B) (Fin.last 1) = a
        rw [Fin.snoc_last]
      rw [outputBlockProb_succ_of_visibleMarkov hvis s 1 (Fin.snoc w a), hhead, htail,
        outputBlockProb_succ_of_visibleMarkov hvis s 0 w, outputBlockProb_zero,
        outputBlockProb_one_eq_marginalSnd]
      rw [show (0 : Fin 1) = Fin.last 0 by rfl]
      ring
  | n + 1, s, w, a => by
      have hhead : (Fin.snoc w a : Fin (n + 3) → B) 0 = w 0 := by
        change (Fin.snoc w a : Fin (n + 3) → B) (Fin.castSucc (0 : Fin (n + 2))) = w 0
        rw [Fin.snoc_castSucc]
      have htail : Fin.tail (Fin.snoc w a : Fin (n + 3) → B)
          = (Fin.snoc (Fin.tail w) a : Fin (n + 2) → B) :=
        tail_snoc_eq_snoc_tail w a
      have hlast : (Fin.tail w) (Fin.last n) = w (Fin.last (n + 1)) := by
        change w (Fin.succ (Fin.last n)) = w (Fin.last (n + 1))
        rw [Fin.succ_last]
      rw [outputBlockProb_succ_of_visibleMarkov hvis s (n + 2) (Fin.snoc w a), hhead, htail,
        outputBlockProb_snoc_of_visibleMarkov hvis n (w 0) (Fin.tail w) a, hlast,
        outputBlockProb_succ_of_visibleMarkov hvis s (n + 1) w]
      ring

/-! ## Stationary visible marginals -/

/-- The one-symbol output law of a stationary visible Markov source is the stationary state law. -/
lemma outputDist_one_of_visibleMarkov_stationary {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (a : B) :
    outputDist M 1 (fun _ : Fin 1 => a) = M.init a := by
  calc outputDist M 1 (fun _ : Fin 1 => a)
      = ∑ s, M.init s * marginalSnd (M.step s) a := by
          rw [outputDist_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [outputBlockProb_one_eq_marginalSnd]
    _ = ∑ s, M.init s * marginalFst (M.step s) a := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [marginalSnd_step_eq_diag_of_visibleMarkov hvis, marginalFst_step_eq_diag_of_visibleMarkov hvis]
    _ = M.init a := (hπ a).symm

/-- Under stationarity, successive snoc-joints share the same last-symbol distribution. -/
private theorem marginalSnd_outputDistSnoc_succ_of_stationary
    {S A : Type} [Fintype S] [Fintype A]
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ) :
    marginalSnd (outputDistSnoc M (N + 1)) = marginalSnd (outputDistSnoc M N) := by
  ext a
  change (∑ w : Fin (N + 1) → A, outputDistSnoc M (N + 1) (w, a)) =
    ∑ w : Fin N → A, outputDistSnoc M N (w, a)
  simp only [outputDistSnoc_apply]
  have hsnoc_cons : ∀ (a_head : A) (y : Fin N → A),
      (Fin.snoc (Fin.cons a_head y) a : Fin (N + 2) → A)
        = Fin.cons a_head (Fin.snoc y a : Fin (N + 1) → A) := by
    intro a_head y
    exact (Fin.cons_snoc_eq_snoc_cons a_head y a).symm
  calc (∑ w : Fin (N + 1) → A, outputDist M (N + 2) (Fin.snoc w a))
      = ∑ x : A × (Fin N → A), outputDist M (N + 2) (Fin.snoc (Fin.cons x.1 x.2) a) := by
          rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => A)).sum_comp]
          rfl
    _ = ∑ a_head : A, ∑ y : Fin N → A,
          outputDist M ((N + 1) + 1) (Fin.cons a_head (Fin.snoc y a : Fin (N + 1) → A)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a_head _ => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hsnoc_cons]
    _ = ∑ y : Fin N → A, ∑ a_head : A,
          outputDist M ((N + 1) + 1) (Fin.cons a_head (Fin.snoc y a : Fin (N + 1) → A)) :=
          Finset.sum_comm
    _ = ∑ y : Fin N → A, outputDist M (N + 1) (Fin.snoc y a : Fin (N + 1) → A) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact sum_first_outputDist_of_stationary hπ (N + 1) (Fin.snoc y a)

/-- The last-symbol marginal of every stationary visible block is `M.init`. -/
lemma marginalSnd_outputDistSnoc_of_visibleMarkov_stationary {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    ∀ N : ℕ, marginalSnd (outputDistSnoc M N) = M.init
  | 0 => by
      ext a
      change (∑ w : Fin 0 → B, outputDistSnoc M 0 (w, a)) = M.init a
      rw [Fintype.sum_unique]
      simpa [outputDistSnoc_apply, Fin.snoc_zero] using
        outputDist_one_of_visibleMarkov_stationary hπ hvis a
  | N + 1 => by
      rw [marginalSnd_outputDistSnoc_succ_of_stationary hπ N,
        marginalSnd_outputDistSnoc_of_visibleMarkov_stationary hπ hvis N]

/-- Summing a function of the last emitted symbol in a stationary visible block uses `M.init`. -/
lemma sum_outputDist_last_of_visibleMarkov_stationary {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (n : ℕ) (f : B → ℝ) :
    ∑ w : Fin (n + 1) → B, outputDist M (n + 1) w * f (w (Fin.last n))
      = ∑ s, M.init s * f s := by
  calc ∑ w : Fin (n + 1) → B, outputDist M (n + 1) w * f (w (Fin.last n))
      = ∑ x : (Fin n → B) × B,
          outputDist M (n + 1) ((visibleSnocProdEquiv B n) x)
            * f (((visibleSnocProdEquiv B n) x) (Fin.last n)) := by
          rw [← (visibleSnocProdEquiv B n).sum_comp]
    _ = ∑ x : (Fin n → B) × B, outputDistSnoc M n x * f x.2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases x with ⟨w, a⟩
          simp [visibleSnocProdEquiv_apply, outputDistSnoc_apply]
    _ = ∑ s, (∑ w : Fin n → B, outputDistSnoc M n (w, s)) * f s := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ s, marginalSnd (outputDistSnoc M n) s * f s := rfl
    _ = ∑ s, M.init s * f s := by
          rw [marginalSnd_outputDistSnoc_of_visibleMarkov_stationary hπ hvis n]

/-- Visible blocks factor into their prefix law and the one-step law from the last prefix state. -/
lemma outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) (n : ℕ)
    (w : Fin (n + 1) → B) (a : B) :
    outputDistSnoc M (n + 1) (w, a)
      = outputDist M (n + 1) w * marginalSnd (M.step (w (Fin.last n))) a := by
  rw [outputDistSnoc_apply, outputDist_apply, outputDist_apply]
  calc ∑ s, M.init s * outputBlockProb M s (n + 2) (Fin.snoc w a)
      = ∑ s, (M.init s * outputBlockProb M s (n + 1) w)
          * marginalSnd (M.step (w (Fin.last n))) a := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [outputBlockProb_snoc_of_visibleMarkov hvis n s w a]
          ring
    _ = (∑ s, M.init s * outputBlockProb M s (n + 1) w)
          * marginalSnd (M.step (w (Fin.last n))) a := by
          rw [Finset.sum_mul]

/-! ## Conditional-entropy factorization -/

private def sigmaConstProdEquiv (α β : Type) : Sigma (fun _ : α => β) ≃ α × β where
  toFun z := (z.1, z.2)
  invFun ab := ⟨ab.1, ab.2⟩
  left_inv z := by cases z; rfl
  right_inv ab := by cases ab; rfl

private lemma condEntropyBits_eq_sum_entropyBits_of_factorized
    {α β : Type} [Fintype α] [Fintype β]
    (p : ProbDist (α × β)) (q : α → ProbDist β)
    (hfactor : ∀ a b, p (a, b) = marginalFst p a * q a b) :
    condEntropyBits p = ∑ a, marginalFst p a * entropyBits (q a) := by
  let composed := composeProb (marginalFst p) q
  have hrel : relabelProb (sigmaConstProdEquiv α β) composed = p := by
    ext ab
    rcases ab with ⟨a, b⟩
    change marginalFst p a * q a b = p (a, b)
    rw [hfactor]
  have hgroup := entropyNat_grouping (p := marginalFst p) (q := q)
  have hnat : entropyNat p = entropyNat (marginalFst p) + ∑ a, marginalFst p a * entropyNat (q a) := by
    have hrel_entropy : entropyNat p = entropyNat composed := by
      rw [← hrel, entropyNat_relabelInvariant]
    exact hrel_entropy.trans hgroup
  have hchain := chain_rule p
  have hcond : condEntropy p = ∑ a, marginalFst p a * entropyNat (q a) := by
    linarith
  unfold condEntropyBits
  rw [hcond]
  calc (∑ a, marginalFst p a * entropyNat (q a)) / Real.log 2
      = ∑ a, (marginalFst p a * entropyNat (q a)) / Real.log 2 := by
          rw [Finset.sum_div]
    _ = ∑ a, marginalFst p a * entropyBits (q a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [entropyBits_eq_entropyNat_div_log_two]
          ring

/-! ## Visible-Markov entropy-rate bridge -/

/-- Closed form for `F_2` of a stationary visible Markov source. -/
theorem F_two_eq_stepAverage_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    F M 2 = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) := by
  unfold F
  change condEntropyBits (outputDistSnoc M 1) = ∑ s, M.init s * entropyBits (marginalSnd (M.step s))
  have hfactor := condEntropyBits_eq_sum_entropyBits_of_factorized
    (p := outputDistSnoc M 1)
    (q := fun w : Fin 1 → B => marginalSnd (M.step (w (Fin.last 0))))
    (by
      intro w a
      rw [outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov hvis 0 w a,
        marginalFst_outputDistSnoc])
  rw [hfactor, marginalFst_outputDistSnoc]
  exact sum_outputDist_last_of_visibleMarkov_stationary hπ hvis 0
    (fun s => entropyBits (marginalSnd (M.step s)))

/-- Every `F_N` with `N ≥ 2` equals `F_2` for a stationary visible Markov source. -/
theorem F_eq_F_two_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (N : ℕ+) (hN : (2 : ℕ+) ≤ N) :
    F M N = F M 2 := by
  have hN_nat : (2 : ℕ) ≤ (N : ℕ) := by exact_mod_cast hN
  have hsub : (N : ℕ) - 1 = ((N : ℕ) - 2) + 1 := by omega
  have hleft := condEntropyBits_eq_sum_entropyBits_of_factorized
    (p := outputDistSnoc M (((N : ℕ) - 2) + 1))
    (q := fun w : Fin (((N : ℕ) - 2) + 1) → B => marginalSnd (M.step (w (Fin.last ((N : ℕ) - 2)))))
    (by
      intro w a
      rw [outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov hvis ((N : ℕ) - 2) w a,
        marginalFst_outputDistSnoc])
  have hleft' : condEntropyBits (outputDistSnoc M (((N : ℕ) - 2) + 1)) =
      ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) := by
    rw [hleft, marginalFst_outputDistSnoc]
    exact sum_outputDist_last_of_visibleMarkov_stationary hπ hvis ((N : ℕ) - 2)
      (fun s => entropyBits (marginalSnd (M.step s)))
  have hNformula : F M N = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) := by
    unfold F
    rw [hsub]
    exact hleft'
  have htwo := F_two_eq_stepAverage_of_visibleMarkov (M := M) hπ hvis
  exact hNformula.trans htwo.symm

/-- Entropy rate of a stationary visible Markov source is the stationary average of one-step output entropy. -/
theorem entropyRate_eq_stepAverage_of_visibleMarkov
    {B : Type} [Fintype B]
    (M : FiniteStateSource B B) (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    entropyRate M hπ = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) := by
  have h2 : F M 2 = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) :=
    F_two_eq_stepAverage_of_visibleMarkov (M := M) hπ hvis
  have hlim : Tendsto (fun N : ℕ+ => F M N) atTop (𝓝 (F M 2)) := by
    refine (tendsto_const_nhds (x := F M 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ+)] with N hN
    exact (F_eq_F_two_of_visibleMarkov (M := M) hπ hvis N hN).symm
  have hunique : entropyRate M hπ = F M 2 :=
    tendsto_nhds_unique (F_tendsto_entropyRate hπ) hlim
  rw [hunique, h2]

end

end Shannon
