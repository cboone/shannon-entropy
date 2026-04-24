/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.FiniteStateSource
import Shannon.Entropy.MutualInfo

/-!
# Shannon.Entropy.EntropyRate

Per-symbol block entropy and entropy rate for a finite-state statistical
source, following Shannon (1948, Section 7).

## Main definitions

- `outputDistSnoc M N` — joint distribution of (length-`N` prefix, last
  symbol), i.e., the output block of length `N + 1` reindexed as
  `(Fin N → A) × A` so Phase C's `condEntropyBits` applies directly.
- `G M N` — per-symbol block entropy `entropyBits (outputDist M N) / N`.
- `F M N` — per-symbol conditional block entropy
  `condEntropyBits (outputDistSnoc M (N - 1))`, i.e.,
  `H(X_N | X_1, …, X_{N-1})` in Shannon's notation.
- `entropyRate M _hπ` — `⨅ N : ℕ+, G M N`.

## Main results (this file)

- `G_nonneg` — `0 ≤ G M N`.
- `entropyBits_outputDistSnoc` — relabel invariance:
  `entropyBits (outputDistSnoc M N) = entropyBits (outputDist M (N + 1))`.
- `marginalFst_outputDistSnoc` — first marginal is the shorter output block:
  `marginalFst (outputDistSnoc M N) = outputDist M N`.
- `entropyBits_outputDist_succ` — block chain rule identity in bits:
  `entropyBits (outputDist M (N + 1)) = entropyBits (outputDist M N) + F M (N + 1)`.

## References

- [Shannon1948]: Claude E. Shannon, *A Mathematical Theory of Communication*,
  *Bell System Technical Journal* 27 (1948), Section 7.
- [CoverThomas2006]: Thomas M. Cover and Joy A. Thomas, *Elements of
  Information Theory*, 2nd ed., Wiley, 2006, Chapter 4.
-/

namespace Shannon

noncomputable section
open Finset Real

variable {S A : Type} [Fintype S] [Fintype A]

/-! ## `snocProdEquiv`: the `(prefix, last)` reindex -/

/-- Equivalence `(Fin N → A) × A ≃ (Fin (N + 1) → A)` sending `(w, a)` to
`Fin.snoc w a`. -/
private def snocProdEquiv (A : Type) (N : ℕ) :
    (Fin N → A) × A ≃ (Fin (N + 1) → A) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (N + 1) => A))

@[simp] private lemma snocProdEquiv_apply {A : Type} {N : ℕ} (w : Fin N → A) (a : A) :
    snocProdEquiv A N (w, a) = Fin.snoc w a := rfl

/-- `Fin.tail` of a `snoc` is `snoc` of the tail. -/
private lemma tail_snoc_eq_snoc_tail {A : Type} {N : ℕ} (w : Fin (N + 1) → A) (a : A) :
    Fin.tail (Fin.snoc w a : Fin (N + 2) → A)
      = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · -- i = Fin.last N: both sides are `a`.
    change (Fin.snoc w a : Fin (N + 2) → A) (Fin.last N).succ
          = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) (Fin.last N)
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · -- i = Fin.castSucc j, j : Fin N: both sides are `w j.succ`.
    change (Fin.snoc w a : Fin (N + 2) → A) (Fin.castSucc j).succ
          = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) (Fin.castSucc j)
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-- Marginalization of `outputBlockProb` over the last emitted symbol. -/
private lemma outputBlockProb_sum_snoc_last (M : FiniteStateSource S A) :
    ∀ (N : ℕ) (s : S) (w : Fin N → A),
      ∑ a, outputBlockProb M s (N + 1) (Fin.snoc w a) = outputBlockProb M s N w
  | 0, s, w => by
      -- Fin.snoc w a for w : Fin 0 → A is definitionally the constant function at a.
      have hsnoc : ∀ a : A, (Fin.snoc w a : Fin 1 → A) = fun _ => a :=
        fun a => Fin.snoc_zero w a
      -- outputBlockProb M s 1 (fun _ => a) = ∑_{s'} M.step s (s', a) * 1.
      have hstep : ∀ a : A, outputBlockProb M s 1 (fun _ : Fin 1 => a)
          = ∑ s', (M.step s) (s', a) := by
        intro a
        change (∑ s', (M.step s) (s', a) *
          outputBlockProb M s' 0 (fun i => (fun _ : Fin 1 => a) i.succ))
            = ∑ s', (M.step s) (s', a)
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [outputBlockProb_zero]; ring
      simp only [hsnoc, hstep]
      -- outputBlockProb M s 0 w = 1; sum reduces to total step mass.
      calc (∑ a, ∑ s', (M.step s) (s', a))
          = ∑ s', ∑ a, (M.step s) (s', a) := Finset.sum_comm
        _ = ∑ x : S × A, (M.step s) x := by rw [Fintype.sum_prod_type]
        _ = 1 := prob_sum_eq_one (M.step s)
        _ = outputBlockProb M s 0 w := (outputBlockProb_zero M s w).symm
  | N + 1, s, w => by
      -- Unfold the head step, swap the sums, and apply the IH on the tail.
      have hhead : ∀ a : A, (Fin.snoc w a : Fin (N + 2) → A) 0 = w 0 := by
        intro a
        have h0 : (0 : Fin (N + 2)) = Fin.castSucc (0 : Fin (N + 1)) := rfl
        rw [h0, Fin.snoc_castSucc]
      have htail : ∀ a : A,
          (fun i : Fin (N + 1) => (Fin.snoc w a : Fin (N + 2) → A) i.succ)
            = (Fin.snoc (Fin.tail w) a : Fin (N + 1) → A) := by
        intro a
        exact tail_snoc_eq_snoc_tail w a
      have hexpand : ∀ a : A,
          outputBlockProb M s (N + 2) (Fin.snoc w a)
            = ∑ s', (M.step s) (s', w 0)
                * outputBlockProb M s' (N + 1) (Fin.snoc (Fin.tail w) a) := by
        intro a
        rw [outputBlockProb_succ M s (N + 1) (Fin.snoc w a : Fin (N + 2) → A), hhead a]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [htail a]
      calc ∑ a, outputBlockProb M s (N + 2) (Fin.snoc w a)
          = ∑ a, ∑ s', (M.step s) (s', w 0)
              * outputBlockProb M s' (N + 1) (Fin.snoc (Fin.tail w) a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                exact hexpand a
        _ = ∑ s', ∑ a, (M.step s) (s', w 0)
              * outputBlockProb M s' (N + 1) (Fin.snoc (Fin.tail w) a) :=
                Finset.sum_comm
        _ = ∑ s', (M.step s) (s', w 0)
              * ∑ a, outputBlockProb M s' (N + 1) (Fin.snoc (Fin.tail w) a) := by
                refine Finset.sum_congr rfl fun s' _ => ?_
                rw [← Finset.mul_sum]
        _ = ∑ s', (M.step s) (s', w 0)
              * outputBlockProb M s' N (Fin.tail w) := by
                refine Finset.sum_congr rfl fun s' _ => ?_
                rw [outputBlockProb_sum_snoc_last M N s' (Fin.tail w)]
        _ = outputBlockProb M s (N + 1) w := by
                change (∑ s', (M.step s) (s', w 0)
                  * outputBlockProb M s' N (fun i => w i.succ)) = _
                rw [← outputBlockProb_succ M s N w]

/-! ## `outputDistSnoc`: joint of prefix and last symbol -/

/-- Joint distribution of a length-`N` prefix together with the next emitted
symbol, i.e., `(X_1, …, X_N, X_{N+1})` reindexed as `((X_1, …, X_N), X_{N+1})`. -/
def outputDistSnoc (M : FiniteStateSource S A) (N : ℕ) :
    ProbDist ((Fin N → A) × A) :=
  relabelProb (snocProdEquiv A N).symm (outputDist M (N + 1))

@[simp] lemma outputDistSnoc_apply (M : FiniteStateSource S A) (N : ℕ)
    (w : Fin N → A) (a : A) :
    outputDistSnoc M N (w, a) = outputDist M (N + 1) (Fin.snoc w a) := by
  unfold outputDistSnoc relabelProb
  change outputDist M (N + 1) ((snocProdEquiv A N).symm.symm (w, a)) = _
  rw [Equiv.symm_symm, snocProdEquiv_apply]

/-- The first marginal of `outputDistSnoc M N` is the shorter block
distribution `outputDist M N`. -/
theorem marginalFst_outputDistSnoc (M : FiniteStateSource S A) (N : ℕ) :
    marginalFst (outputDistSnoc M N) = outputDist M N := by
  ext w
  change (∑ a, (outputDistSnoc M N) (w, a)) = outputDist M N w
  simp only [outputDistSnoc_apply, outputDist_apply]
  calc (∑ a, ∑ s, M.init s * outputBlockProb M s (N + 1) (Fin.snoc w a))
      = ∑ s, ∑ a, M.init s * outputBlockProb M s (N + 1) (Fin.snoc w a) :=
        Finset.sum_comm
    _ = ∑ s, M.init s *
            ∑ a, outputBlockProb M s (N + 1) (Fin.snoc w a) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ s, M.init s * outputBlockProb M s N w := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [outputBlockProb_sum_snoc_last M N s w]

/-- Relabeling preserves entropy, so `entropyBits (outputDistSnoc M N)` equals
`entropyBits (outputDist M (N + 1))`. -/
theorem entropyBits_outputDistSnoc (M : FiniteStateSource S A) (N : ℕ) :
    entropyBits (outputDistSnoc M N) = entropyBits (outputDist M (N + 1)) :=
  entropyBits_relabelInvariant _ _

/-! ## Per-symbol block entropy `G` -/

/-- Per-symbol block entropy `G_N = H(X_1, …, X_N) / N` in bits. -/
def G (M : FiniteStateSource S A) (N : ℕ+) : ℝ :=
  entropyBits (outputDist M (N : ℕ)) / (N : ℝ)

/-- `G_N` is nonnegative. Entropy of the block is nonneg, `N > 0`. -/
theorem G_nonneg (M : FiniteStateSource S A) (N : ℕ+) : 0 ≤ G M N := by
  unfold G
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.2
  exact div_nonneg (entropyBits_nonneg _) hN.le

/-! ## Per-symbol conditional block entropy `F` -/

/-- Per-symbol conditional block entropy
`F_N = H(X_N | X_1, …, X_{N-1})` in bits. For `N = 1` this reduces to
`H(X_1)` since the conditioning block has length zero. -/
def F (M : FiniteStateSource S A) (N : ℕ+) : ℝ :=
  condEntropyBits (outputDistSnoc M ((N : ℕ) - 1))

/-- Block chain rule in bits: `H(X_1, …, X_{N+1}) = H(X_1, …, X_N) + F_{N+1}`. -/
theorem entropyBits_outputDist_succ (M : FiniteStateSource S A) (N : ℕ) :
    entropyBits (outputDist M (N + 1))
      = entropyBits (outputDist M N) + F M ⟨N + 1, Nat.succ_pos N⟩ := by
  -- Chain rule applied to `outputDistSnoc M N`, using `marginalFst = outputDist M N`
  -- and `entropyBits (outputDistSnoc M N) = entropyBits (outputDist M (N+1))`.
  have hchain : entropyNat (outputDistSnoc M N)
      = entropyNat (marginalFst (outputDistSnoc M N))
          + condEntropy (outputDistSnoc M N) := chain_rule _
  have hmarg : marginalFst (outputDistSnoc M N) = outputDist M N :=
    marginalFst_outputDistSnoc M N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  -- Translate nat-log identity into bits by dividing by `log 2`.
  have hbits : entropyBits (outputDistSnoc M N)
      = entropyBits (outputDist M N) + condEntropyBits (outputDistSnoc M N) := by
    rw [entropyBits_eq_entropyNat_div_log_two, hchain, hmarg,
        entropyBits_eq_entropyNat_div_log_two, add_div]
    rfl
  -- Replace the LHS via relabel invariance.
  rw [← entropyBits_outputDistSnoc, hbits]
  -- `F M ⟨N+1, _⟩ = condEntropyBits (outputDistSnoc M N)` by definitional unfolding.
  rfl

/-! ## Entropy rate -/

/-- Entropy rate `H(M) = ⨅_N G_N`. The argument `_hπ` carries the stationarity
hypothesis Plan 02's convergence theorems use; the definition itself is
well-defined unconditionally because `G_N ≥ 0`. -/
def entropyRate (M : FiniteStateSource S A) (_hπ : IsStationarySource M) : ℝ :=
  ⨅ N : ℕ+, G M N

/-- `G_N` is bounded below by `0`, so the infimum used in `entropyRate` is
well-defined. -/
theorem bddBelow_range_G (M : FiniteStateSource S A) :
    BddBelow (Set.range (G M)) :=
  ⟨0, by rintro x ⟨N, rfl⟩; exact G_nonneg M N⟩

/-- The entropy rate is nonnegative. -/
theorem entropyRate_nonneg (M : FiniteStateSource S A) (hπ : IsStationarySource M) :
    0 ≤ entropyRate M hπ := by
  unfold entropyRate
  exact le_ciInf fun N => G_nonneg M N

end

end Shannon
