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
@[nolint unusedArguments]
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

/-! ## Stationarity-shift marginalization and `F_N` monotonicity -/

section Stationarity

open Filter
open scoped Topology

/-- Expanding one step of the recursion: for any `u : Fin N → A`, summing
`outputDist M (N + 1)` over the first symbol gives a state-weighted sum, with
the weight being the one-step pushforward of `M.init` under the next-state
chain. This is a pure algebraic identity (no stationarity). -/
private lemma sum_first_outputDist_eq_oneStep (M : FiniteStateSource S A)
    (N : ℕ) (u : Fin N → A) :
    (∑ a, outputDist M (N + 1) (Fin.cons a u : Fin (N + 1) → A))
      = ∑ s', (∑ s, M.init s * marginalFst (M.step s) s')
          * outputBlockProb M s' N u := by
  -- Unfold outputDist and the one-step recursion of outputBlockProb.
  have hblock : ∀ (s : S) (a : A),
      outputBlockProb M s (N + 1) (Fin.cons a u : Fin (N + 1) → A)
        = ∑ s', (M.step s) (s', a) * outputBlockProb M s' N u := by
    intro s a
    have hhead : (Fin.cons a u : Fin (N + 1) → A) 0 = a := Fin.cons_zero _ _
    have htail : (fun i : Fin N => (Fin.cons a u : Fin (N + 1) → A) i.succ) = u :=
      funext fun i => Fin.cons_succ _ _ _
    rw [outputBlockProb_succ, hhead, htail]
  -- Step 1: rewrite the sum into a triple sum with the factor structure.
  have h1 : (∑ a, outputDist M (N + 1) (Fin.cons a u : Fin (N + 1) → A))
      = ∑ a, ∑ s, ∑ s',
          M.init s * (M.step s) (s', a) * outputBlockProb M s' N u := by
    refine Finset.sum_congr rfl fun a _ => ?_
    change (∑ s, M.init s * outputBlockProb M s (N + 1)
              (Fin.cons a u : Fin (N + 1) → A)) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hblock s a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  rw [h1]
  -- Step 2: reorder the sums so `s'` is the outermost index. We do this in
  -- three swaps of nested `Finset.sum_comm`.
  -- (a) ∑_a ∑_s → ∑_s ∑_a at the outer level.
  rw [show (∑ a : A, ∑ s : S, ∑ s' : S,
              M.init s * (M.step s) (s', a) * outputBlockProb M s' N u)
          = ∑ s : S, ∑ a : A, ∑ s' : S,
              M.init s * (M.step s) (s', a) * outputBlockProb M s' N u from
        Finset.sum_comm]
  -- (b) ∑_a ∑_{s'} → ∑_{s'} ∑_a inside the outer ∑_s.
  have hinner : ∀ s : S,
      (∑ a : A, ∑ s' : S,
          M.init s * (M.step s) (s', a) * outputBlockProb M s' N u)
        = ∑ s' : S, ∑ a : A,
            M.init s * (M.step s) (s', a) * outputBlockProb M s' N u :=
    fun _ => Finset.sum_comm
  rw [show (∑ s : S, ∑ a : A, ∑ s' : S,
              M.init s * (M.step s) (s', a) * outputBlockProb M s' N u)
          = ∑ s : S, ∑ s' : S, ∑ a : A,
              M.init s * (M.step s) (s', a) * outputBlockProb M s' N u by
        refine Finset.sum_congr rfl fun s _ => ?_
        exact hinner s]
  -- (c) ∑_s ∑_{s'} → ∑_{s'} ∑_s at the outer level.
  rw [Finset.sum_comm]
  -- Step 3: factor out `outputBlockProb M s' N u` and the `marginalFst`.
  refine Finset.sum_congr rfl fun s' _ => ?_
  calc (∑ s, ∑ a, M.init s * (M.step s) (s', a) * outputBlockProb M s' N u)
      = ∑ s, (∑ a, M.init s * (M.step s) (s', a)) * outputBlockProb M s' N u := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul]
    _ = ∑ s, M.init s * (∑ a, (M.step s) (s', a)) * outputBlockProb M s' N u := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
    _ = (∑ s, M.init s * marginalFst (M.step s) s')
          * outputBlockProb M s' N u := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rfl

/-- Under stationarity, summing `outputDist M (N + 1)` over the first emitted
symbol returns `outputDist M N`. The state-marginal chain is fixed by `M.init`,
so the shifted block has the same law as the original. -/
theorem sum_first_outputDist_of_stationary {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) (N : ℕ) (u : Fin N → A) :
    ∑ a, outputDist M (N + 1) (Fin.cons a u : Fin (N + 1) → A) = outputDist M N u := by
  rw [sum_first_outputDist_eq_oneStep M N u]
  change (∑ s', (∑ s, M.init s * marginalFst (M.step s) s')
            * outputBlockProb M s' N u)
      = ∑ s', M.init s' * outputBlockProb M s' N u
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← hπ s']

/-- Dirac kernel `x ↦ pointDist (Fin.tail x)` that forgets the first coordinate
of an `(N + 1)`-tuple. -/
private noncomputable def tailKernel {A : Type} [Fintype A] (N : ℕ) :
    (Fin (N + 1) → A) → ProbDist (Fin N → A) := fun x => by
  classical
  refine ⟨fun y => if y = Fin.tail x then 1 else 0, ?_, ?_⟩
  · intro y
    change (0 : ℝ) ≤ (if y = Fin.tail x then 1 else 0)
    by_cases h : y = Fin.tail x
    · rw [if_pos h]; norm_num
    · rw [if_neg h]
  · change (∑ y, (if y = Fin.tail x then (1 : ℝ) else 0)) = 1
    rw [Finset.sum_ite_eq']
    simp

/-- Rewriting the `kernelPushforward` with `tailKernel` in terms of
marginalization over the first coordinate of the `(N + 1)`-tuple. -/
private lemma kernelPushforward_tailKernel_apply
    {N : ℕ} (p : ProbDist (A × (Fin (N + 1) → A)))
    (a : A) (y : Fin N → A) :
    (kernelPushforward p (tailKernel N)) (a, y)
      = ∑ a_head, p (a, (Fin.cons a_head y : Fin (N + 1) → A)) := by
  classical
  change (∑ x : Fin (N + 1) → A, p (a, x)
            * (if y = Fin.tail x then (1 : ℝ) else 0))
      = ∑ a_head, p (a, (Fin.cons a_head y : Fin (N + 1) → A))
  -- Reindex the sum over `x` via `consEquiv`.
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => A).sum_comp
        (fun x => p (a, x) * (if y = Fin.tail x then (1 : ℝ) else 0))]
  rw [Fintype.sum_prod_type]
  -- After reindexing, the summand is `p(a, cons x_head x_tail) * [y = x_tail]`;
  -- each inner sum collapses to `p(a, cons x_head y)`.
  refine Finset.sum_congr rfl fun x_head _ => ?_
  change (∑ x_tail : Fin N → A,
      p (a, Fin.cons x_head x_tail)
        * (if y = Fin.tail (Fin.cons x_head x_tail : Fin (N + 1) → A)
           then (1 : ℝ) else 0))
        = p (a, Fin.cons x_head y)
  have htail : ∀ x_tail : Fin N → A,
      (Fin.tail (Fin.cons x_head x_tail : Fin (N + 1) → A)) = x_tail := by
    intro x_tail
    exact Fin.tail_cons _ _
  simp_rw [htail]
  rw [Finset.sum_eq_single (a := y)
      (fun x_tail _ hx => by rw [if_neg (Ne.symm hx), mul_zero])
      (fun h => absurd (Finset.mem_univ y) h)]
  rw [if_pos rfl, mul_one]

/-- Under stationarity, the DPI kernel pushforward via `tailKernel` applied to
`swapJoint (outputDistSnoc M (N + 1))` equals `swapJoint (outputDistSnoc M N)`.
This is the "shift-invariance" identity that lets DPI compare `F`-values. -/
private theorem kernelPushforward_swapJoint_outputDistSnoc_of_stationary
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ) :
    kernelPushforward (swapJoint (outputDistSnoc M (N + 1))) (tailKernel N)
      = swapJoint (outputDistSnoc M N) := by
  ext ⟨a, y⟩
  rw [kernelPushforward_tailKernel_apply]
  -- Both sides: swap moves the last-symbol out front.
  change (∑ a_head, (outputDistSnoc M (N + 1))
            ((Fin.cons a_head y : Fin (N + 1) → A), a))
      = (outputDistSnoc M N) (y, a)
  simp only [outputDistSnoc_apply]
  -- ∑_{a_head} outputDist M (N+2) (Fin.snoc (cons a_head y) a)
  --   = outputDist M (N+1) (Fin.snoc y a)  via cons/snoc commute + stationarity.
  have hsnoc_cons : ∀ a_head,
      (Fin.snoc (Fin.cons a_head y) a : Fin (N + 2) → A)
        = Fin.cons a_head (Fin.snoc y a : Fin (N + 1) → A) := by
    intro a_head
    exact (Fin.cons_snoc_eq_snoc_cons a_head y a).symm
  calc (∑ a_head,
          outputDist M (N + 2) (Fin.snoc (Fin.cons a_head y) a : Fin (N + 2) → A))
      = ∑ a_head,
          outputDist M ((N + 1) + 1)
            (Fin.cons a_head (Fin.snoc y a : Fin (N + 1) → A)) := by
        refine Finset.sum_congr rfl fun a_head _ => ?_
        rw [hsnoc_cons a_head]
    _ = outputDist M (N + 1) (Fin.snoc y a : Fin (N + 1) → A) :=
        sum_first_outputDist_of_stationary hπ (N + 1) (Fin.snoc y a)

/-- `mutualInfo` is non-decreasing in the conditioning block: under stationarity,
`mutualInfo (outputDistSnoc M N) ≤ mutualInfo (outputDistSnoc M (N + 1))`. -/
private theorem mutualInfo_outputDistSnoc_le_of_stationary
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ) :
    mutualInfo (outputDistSnoc M N) ≤ mutualInfo (outputDistSnoc M (N + 1)) := by
  have hkp := kernelPushforward_swapJoint_outputDistSnoc_of_stationary hπ N
  have hdpi := mutualInfo_kernelPushforward_le
    (swapJoint (outputDistSnoc M (N + 1))) (tailKernel N)
  rw [hkp] at hdpi
  rw [show mutualInfo (outputDistSnoc M N) = mutualInfo (swapJoint (outputDistSnoc M N)) from
        mutualInfo_symm _,
      show mutualInfo (outputDistSnoc M (N + 1))
          = mutualInfo (swapJoint (outputDistSnoc M (N + 1))) from
        mutualInfo_symm _]
  exact hdpi

/-- Under stationarity, successive snoc-joints share the same last-symbol
distribution. Derived from the DPI kernel-pushforward identity, which has
`marginalSnd` preserved. -/
private theorem marginalSnd_outputDistSnoc_succ_of_stationary
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ) :
    marginalSnd (outputDistSnoc M (N + 1)) = marginalSnd (outputDistSnoc M N) := by
  -- `marginalSnd p = marginalFst (swapJoint p)`; kernelPushforward preserves
  -- `marginalFst`, so the fixed-point identity propagates.
  have hkp := kernelPushforward_swapJoint_outputDistSnoc_of_stationary hπ N
  have hleft := marginalFst_kernelPushforward
    (swapJoint (outputDistSnoc M (N + 1))) (tailKernel N)
  rw [hkp] at hleft
  -- `marginalFst (swapJoint p) = marginalSnd p` by `marginalFst_swapJoint`.
  rw [marginalFst_swapJoint, marginalFst_swapJoint] at hleft
  exact hleft.symm

/-- Core form of monotonicity at the `condEntropyBits` / block-length level:
for any `n : ℕ`, under stationarity,
`condEntropyBits (outputDistSnoc M (n + 1)) ≤ condEntropyBits (outputDistSnoc M n)`.
This is the conditioning-on-more-reduces-entropy step that underlies
`F_monotone_decreasing`. -/
private theorem condEntropyBits_outputDistSnoc_succ_le_of_stationary
    {M : FiniteStateSource S A} (hπ : IsStationarySource M) (n : ℕ) :
    condEntropyBits (outputDistSnoc M (n + 1)) ≤ condEntropyBits (outputDistSnoc M n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold condEntropyBits
  rw [div_le_div_iff_of_pos_right hlog2_pos]
  have hMI := mutualInfo_outputDistSnoc_le_of_stationary hπ n
  have hSnd := marginalSnd_outputDistSnoc_succ_of_stationary hπ n
  have hEq1 : mutualInfo (outputDistSnoc M n)
      = entropyNat (marginalSnd (outputDistSnoc M n)) - condEntropy (outputDistSnoc M n) :=
    mutualInfo_eq_entropySnd_sub_condEntropy _
  have hEq2 : mutualInfo (outputDistSnoc M (n + 1))
      = entropyNat (marginalSnd (outputDistSnoc M (n + 1)))
          - condEntropy (outputDistSnoc M (n + 1)) :=
    mutualInfo_eq_entropySnd_sub_condEntropy _
  have hHsame : entropyNat (marginalSnd (outputDistSnoc M (n + 1)))
      = entropyNat (marginalSnd (outputDistSnoc M n)) := by rw [hSnd]
  linarith

/-- **F is monotonically decreasing**: under stationarity, `F_{N+1} ≤ F_N`. -/
theorem F_monotone_decreasing {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) (N : ℕ+) :
    F M (N + 1) ≤ F M N := by
  unfold F
  have h1 : ((N + 1 : ℕ+) : ℕ) - 1 = (N : ℕ) := by
    have : ((N + 1 : ℕ+) : ℕ) = (N : ℕ) + 1 := rfl
    omega
  have h2 : ((N : ℕ+) : ℕ) - 1 + 1 = (N : ℕ) := by
    have : ((N : ℕ+) : ℕ) ≥ 1 := N.2
    omega
  rw [h1, ← h2]
  exact condEntropyBits_outputDistSnoc_succ_le_of_stationary hπ ((N : ℕ) - 1)

/-- `F` restricted to `ℕ` (indexed starting at 1) is antitone under stationarity. -/
private lemma F_antitone {M : FiniteStateSource S A} (hπ : IsStationarySource M) :
    Antitone (fun n : ℕ => F M ⟨n + 1, Nat.succ_pos n⟩) := by
  refine antitone_nat_of_succ_le fun n => ?_
  -- `F ⟨n+2, _⟩ ≤ F ⟨n+1, _⟩` is `F_monotone_decreasing` at `⟨n+1, _⟩`.
  exact F_monotone_decreasing hπ ⟨n + 1, Nat.succ_pos n⟩

/-- The block entropy decomposes as a sum of `F`-values (repeated chain rule). -/
private lemma entropyBits_outputDist_eq_sum_F (M : FiniteStateSource S A) (n : ℕ) :
    entropyBits (outputDist M n)
      = ∑ k ∈ Finset.range n, F M ⟨k + 1, Nat.succ_pos k⟩ := by
  induction n with
  | zero =>
      rw [Finset.sum_range_zero]
      -- `entropyBits (outputDist M 0) = 0`: the domain `Fin 0 → A` is a singleton.
      have hpt : ∀ u : Fin 0 → A, (outputDist M 0) u = 1 := by
        intro u
        have hsum : ∑ v : Fin 0 → A, (outputDist M 0) v = 1 := prob_sum_eq_one _
        have hunique : ∀ v : Fin 0 → A, v = u := fun v => funext (fun i => absurd i.2 (by omega))
        rw [← hsum, Finset.sum_eq_single u]
        · intro v _ hv
          exact absurd (hunique v) hv
        · intro h
          exact absurd (Finset.mem_univ u) h
      rw [entropyBits_def, Finset.sum_eq_zero]
      · simp
      · intro u _
        rw [hpt u]; simp
  | succ k ih =>
      rw [entropyBits_outputDist_succ, ih, Finset.sum_range_succ]

/-- **G is monotonically decreasing**: under stationarity, `G_{N+1} ≤ G_N`.

Follows from `F_monotone_decreasing`: since `F_k ≥ F_{N+1}` for each
`k ∈ {1, …, N}`, the block entropy `entropyBits (outputDist M N) = ∑ F_k`
dominates `N · F_{N+1}`, and the block chain rule `entropyBits_outputDist_succ`
lets us divide out. -/
theorem G_monotone_decreasing {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) (N : ℕ+) :
    G M (N + 1) ≤ G M N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.2
  have hN1_real : ((N + 1 : ℕ+) : ℝ) = (N : ℝ) + 1 := by
    show ((((N + 1 : ℕ+) : ℕ) : ℝ)) = _
    rw [show (((N + 1 : ℕ+) : ℕ)) = (N : ℕ) + 1 from rfl]
    push_cast; ring
  -- Key arithmetic: `N · F_{N+1} ≤ entropyBits (outputDist M N)`.
  have hFsum := entropyBits_outputDist_eq_sum_F M (N : ℕ)
  have hF_avg : (N : ℝ) * F M (N + 1) ≤ entropyBits (outputDist M (N : ℕ)) := by
    rw [hFsum]
    have hbound : ∀ k ∈ Finset.range (N : ℕ),
        F M (N + 1) ≤ F M ⟨k + 1, Nat.succ_pos k⟩ := by
      intro k hk
      rw [Finset.mem_range] at hk
      -- `F M (N + 1) = F M ⟨N + 1, _⟩ ≤ F M ⟨k + 1, _⟩` since `k + 1 ≤ N`.
      have hN1eq : F M (N + 1)
          = (fun n : ℕ => F M ⟨n + 1, Nat.succ_pos n⟩) (N : ℕ) := rfl
      rw [hN1eq]
      exact F_antitone hπ (by omega : k ≤ (N : ℕ))
    calc (N : ℝ) * F M (N + 1)
        = ∑ _k ∈ Finset.range (N : ℕ), F M (N + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (N : ℕ), F M ⟨k + 1, Nat.succ_pos k⟩ :=
          Finset.sum_le_sum hbound
  -- Combine with `entropyBits_outputDist_succ` and divide.
  unfold G
  rw [hN1_real]
  rw [div_le_div_iff₀ (by linarith) hN_pos]
  have hchain : entropyBits (outputDist M ((N + 1 : ℕ+) : ℕ))
      = entropyBits (outputDist M (N : ℕ)) + F M ⟨(N : ℕ) + 1, Nat.succ_pos _⟩ :=
    entropyBits_outputDist_succ M (N : ℕ)
  have hN1_eq : F M ⟨(N : ℕ) + 1, Nat.succ_pos _⟩ = F M (N + 1) := rfl
  rw [hchain, hN1_eq]
  nlinarith

/-- Antitone version of `G_monotone_decreasing` for arbitrary `N₁ ≤ N₂`
in `ℕ+`. -/
private lemma G_antitone {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) : Antitone (fun N : ℕ+ => G M N) := by
  intro N₁ N₂ hle
  -- Induct on the gap d = N₂ - N₁ at the `ℕ` level; lift back to `ℕ+` at each step.
  have : ∀ d : ℕ, ∀ (M' : ℕ+), (M' : ℕ) = (N₁ : ℕ) + d → G M M' ≤ G M N₁ := by
    intro d
    induction d with
    | zero =>
        intro M' hM'
        have : M' = N₁ := PNat.coe_injective (by omega)
        rw [this]
    | succ d ih =>
        intro M' hM'
        have hM'_pos : (M' : ℕ) ≥ (N₁ : ℕ) + 1 := by omega
        have hN₁_pos : (1 : ℕ) ≤ (N₁ : ℕ) := N₁.2
        have hpred_pos : 1 ≤ (M' : ℕ) - 1 := by omega
        let m : ℕ+ := ⟨(M' : ℕ) - 1, by omega⟩
        have hm_succ : M' = m + 1 := by
          apply PNat.coe_injective
          change (M' : ℕ) = (m : ℕ) + 1
          change (M' : ℕ) = ((M' : ℕ) - 1) + 1
          omega
        have hmcast : (m : ℕ) = (N₁ : ℕ) + d := by
          change (M' : ℕ) - 1 = (N₁ : ℕ) + d
          omega
        have hih : G M m ≤ G M N₁ := ih m hmcast
        have hstep : G M M' ≤ G M m := by
          rw [hm_succ]
          exact G_monotone_decreasing hπ m
        exact hstep.trans hih
  exact this ((N₂ : ℕ) - (N₁ : ℕ)) N₂ (by
    have : (N₁ : ℕ) ≤ (N₂ : ℕ) := hle
    omega)

/-- **`G_N` tends to the entropy rate** as `N → ∞` (under stationarity). The
sequence is antitone and bounded below (by `0`), so it converges to its
infimum, which is `entropyRate M hπ` by definition. -/
theorem G_tendsto_entropyRate {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) :
    Tendsto (fun N : ℕ+ => G M N) atTop (𝓝 (entropyRate M hπ)) := by
  unfold entropyRate
  exact tendsto_atTop_ciInf (G_antitone hπ) (bddBelow_range_G M)

/-! ## Theorem 6: `F_N` identities and limit -/

/-- **F–G algebraic identity** (block chain rule rearranged): for `N : ℕ+`,
`F_{N+1} = (N + 1) · G_{N+1} − N · G_N`. Equivalent to the plan's
`F_N = N · G_N − (N−1) · G_{N−1}` on `N ≥ 2`. -/
theorem F_eq_NG_sub_prev (M : FiniteStateSource S A) (N : ℕ+) :
    F M (N + 1) = ((N + 1 : ℕ+) : ℝ) * G M (N + 1) - (N : ℝ) * G M N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.2
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ+) : ℝ) := by exact_mod_cast (N + 1 : ℕ+).2
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1_ne : ((N + 1 : ℕ+) : ℝ) ≠ 0 := ne_of_gt hN1_pos
  have hchain : entropyBits (outputDist M ((N + 1 : ℕ+) : ℕ))
      = entropyBits (outputDist M (N : ℕ)) + F M ⟨(N : ℕ) + 1, Nat.succ_pos _⟩ :=
    entropyBits_outputDist_succ M (N : ℕ)
  have hN1_eq : F M ⟨(N : ℕ) + 1, Nat.succ_pos _⟩ = F M (N + 1) := rfl
  rw [hN1_eq] at hchain
  unfold G
  field_simp
  linarith

/-- **G as Cesàro average of F**: `G_N = (1/N) · ∑_{k=1}^{N} F_k`. -/
theorem G_eq_avg_F (M : FiniteStateSource S A) (N : ℕ+) :
    G M N = (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range (N : ℕ), F M ⟨k + 1, Nat.succ_pos k⟩ := by
  unfold G
  rw [entropyBits_outputDist_eq_sum_F]
  field_simp

/-! Continuing the `Stationarity` section for the stationarity-dependent
statements of Theorem 6. -/

/-- F is nonnegative: `0 ≤ F M N` (conditional entropy is nonneg). -/
theorem F_nonneg (M : FiniteStateSource S A) (N : ℕ+) : 0 ≤ F M N := by
  unfold F condEntropyBits
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg (condEntropy_nonneg _) hlog2_pos.le

/-- **F is bounded by G**: under stationarity, `F_N ≤ G_N`. Follows from
`F_antitone` and `G_eq_avg_F`: the average of a sequence dominated below
by `F_N` is at least `F_N`. -/
theorem F_le_G {M : FiniteStateSource S A} (hπ : IsStationarySource M) (N : ℕ+) :
    F M N ≤ G M N := by
  rw [G_eq_avg_F]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.2
  have hN_pos_nat : 0 < (N : ℕ) := N.2
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  -- `F M N = F M ⟨N_nat, _⟩`; rewrite and then compare to the sum of antitone F's.
  have hbound : ∀ k ∈ Finset.range (N : ℕ),
      F M N ≤ F M ⟨k + 1, Nat.succ_pos k⟩ := by
    intro k hk
    rw [Finset.mem_range] at hk
    -- `F M N = (fun n => F M ⟨n + 1, _⟩) ((N : ℕ) - 1)`.
    have hN_eq : F M N = (fun n : ℕ => F M ⟨n + 1, Nat.succ_pos n⟩) ((N : ℕ) - 1) := by
      change F M N = F M ⟨((N : ℕ) - 1) + 1, Nat.succ_pos _⟩
      congr 1
      apply PNat.coe_injective
      change (N : ℕ) = ((N : ℕ) - 1) + 1
      omega
    rw [hN_eq]
    exact F_antitone hπ (by omega : k ≤ (N : ℕ) - 1)
  calc F M N
      = (1 / (N : ℝ)) * ((N : ℝ) * F M N) := by field_simp
    _ = (1 / (N : ℝ)) * ∑ _k ∈ Finset.range (N : ℕ), F M N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 / (N : ℝ)) *
          ∑ k ∈ Finset.range (N : ℕ), F M ⟨k + 1, Nat.succ_pos k⟩ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)

/-- **`F_N` tends to the entropy rate** as `N → ∞` (under stationarity).

The antitone, bounded-below sequence `F M ⟨·, _⟩` converges to its infimum `L`.
By `G_eq_avg_F`, `G_N` equals the Cesàro average of the `F`-sequence, which
converges to the same limit `L` (Mathlib's `Filter.Tendsto.cesaro`). Since
`G_N → entropyRate` by Theorem 5, uniqueness of limits gives
`L = entropyRate M hπ`. -/
theorem F_tendsto_entropyRate {M : FiniteStateSource S A}
    (hπ : IsStationarySource M) :
    Tendsto (fun N : ℕ+ => F M N) atTop (𝓝 (entropyRate M hπ)) := by
  -- Work with the ℕ-indexed sequence `fseq n := F M ⟨n + 1, _⟩`.
  set fseq : ℕ → ℝ := fun n => F M ⟨n + 1, Nat.succ_pos n⟩ with hfseq
  -- `fseq` is antitone and bounded below, hence tends to its infimum.
  have hfseq_anti : Antitone fseq := F_antitone hπ
  have hfseq_bdd : BddBelow (Set.range fseq) :=
    ⟨0, by rintro x ⟨n, rfl⟩; exact F_nonneg M _⟩
  set L : ℝ := ⨅ n, fseq n with hL
  have hfseq_tendsto : Tendsto fseq atTop (𝓝 L) :=
    tendsto_atTop_ciInf hfseq_anti hfseq_bdd
  -- Cesàro: `(1/N) · ∑_{k < N} fseq k → L`.
  have hcesaro : Tendsto (fun N : ℕ => (N⁻¹ : ℝ) * ∑ k ∈ Finset.range N, fseq k)
      atTop (𝓝 L) := hfseq_tendsto.cesaro
  -- Translate into ℕ+ indexing: for `N : ℕ+`, the Cesàro term equals `G M N`.
  have hcesaro_eq_G : ∀ N : ℕ+,
      (((N : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (N : ℕ), fseq k = G M N := by
    intro N
    rw [G_eq_avg_F, one_div]
  -- The Cesàro averages, indexed over `ℕ+`, also tend to `L`.
  have hG_tendsto_L : Tendsto (fun N : ℕ+ => G M N) atTop (𝓝 L) := by
    have hcomp :
        Tendsto ((fun N : ℕ => (N⁻¹ : ℝ) * ∑ k ∈ Finset.range N, fseq k) ∘
                  (PNat.val : ℕ+ → ℕ)) atTop (𝓝 L) :=
      hcesaro.comp tendsto_PNat_val_atTop_atTop
    refine hcomp.congr ?_
    intro N
    exact hcesaro_eq_G N
  -- By uniqueness of limits, `L = entropyRate M hπ`.
  have hL_eq : L = entropyRate M hπ :=
    tendsto_nhds_unique hG_tendsto_L (G_tendsto_entropyRate hπ)
  -- Finally lift `fseq → L` back to `F M N → L = entropyRate`.
  rw [← hL_eq]
  have hcomp :
      Tendsto (fseq ∘ (fun N : ℕ+ => (N : ℕ) - 1)) atTop (𝓝 L) := by
    refine hfseq_tendsto.comp ?_
    -- `fun N : ℕ+ => (N : ℕ) - 1` tends to `atTop`.
    rw [Filter.tendsto_atTop]
    intro M'
    refine Filter.eventually_atTop.mpr ⟨⟨M' + 1, Nat.succ_pos _⟩, ?_⟩
    intro N hN
    have : (⟨M' + 1, Nat.succ_pos _⟩ : ℕ+) ≤ N := hN
    have : M' + 1 ≤ (N : ℕ) := this
    omega
  refine hcomp.congr ?_
  intro N
  change F M ⟨((N : ℕ) - 1) + 1, Nat.succ_pos _⟩ = F M N
  have : ((N : ℕ) - 1) + 1 = (N : ℕ) := Nat.sub_add_cancel N.2
  congr 1
  exact PNat.coe_injective this

/-! ## Visible-Markov entropy-rate bridge -/

/-- Collapse one visible step of `outputBlockProb`: the next state must equal the emitted symbol. -/
private lemma outputBlockProb_succ_of_visibleMarkov {B : Type} [Fintype B]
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
private lemma marginalSnd_step_eq_diag_of_visibleMarkov {B : Type} [Fintype B]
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
private lemma marginalFst_step_eq_diag_of_visibleMarkov {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hvis : IsVisibleMarkov M) (s a : B) :
    marginalFst (M.step s) a = (M.step s) (a, a) := by
  change (∑ b, (M.step s) (a, b)) = (M.step s) (a, a)
  refine Finset.sum_eq_single a ?_ ?_
  · intro b _ hb
    exact hvis s a b hb
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Appending a symbol to a visible block factors through the last emitted state. -/
private lemma outputBlockProb_snoc_of_visibleMarkov {B : Type} [Fintype B]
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

/-- The one-symbol output law of a stationary visible Markov source is the stationary state law. -/
private lemma outputDist_one_of_visibleMarkov_stationary {B : Type} [Fintype B]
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

/-- The last-symbol marginal of every stationary visible block is `M.init`. -/
private lemma marginalSnd_outputDistSnoc_of_visibleMarkov_stationary {B : Type} [Fintype B]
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
private lemma sum_outputDist_last_of_visibleMarkov_stationary {B : Type} [Fintype B]
    {M : FiniteStateSource B B} (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M)
    (n : ℕ) (f : B → ℝ) :
    ∑ w : Fin (n + 1) → B, outputDist M (n + 1) w * f (w (Fin.last n))
      = ∑ s, M.init s * f s := by
  calc ∑ w : Fin (n + 1) → B, outputDist M (n + 1) w * f (w (Fin.last n))
      = ∑ x : (Fin n → B) × B,
          outputDist M (n + 1) ((snocProdEquiv B n) x)
            * f (((snocProdEquiv B n) x) (Fin.last n)) := by
          rw [← (snocProdEquiv B n).sum_comp]
    _ = ∑ x : (Fin n → B) × B, outputDistSnoc M n x * f x.2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases x with ⟨w, a⟩
          simp [snocProdEquiv_apply, outputDistSnoc_apply]
    _ = ∑ s, (∑ w : Fin n → B, outputDistSnoc M n (w, s)) * f s := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ s, marginalSnd (outputDistSnoc M n) s * f s := rfl
    _ = ∑ s, M.init s * f s := by
          rw [marginalSnd_outputDistSnoc_of_visibleMarkov_stationary hπ hvis n]

/-- Visible blocks factor into their prefix law and the one-step law from the last prefix state. -/
private lemma outputDistSnoc_eq_prefix_mul_step_of_visibleMarkov {B : Type} [Fintype B]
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

/-- Equivalence between a constant-fiber sigma type and a product. -/
private def sigmaConstProdEquiv (α β : Type) : Sigma (fun _ : α => β) ≃ α × β where
  toFun z := (z.1, z.2)
  invFun ab := ⟨ab.1, ab.2⟩
  left_inv z := by cases z; rfl
  right_inv ab := by cases ab; rfl

/-- Conditional entropy of a joint law that factors over its first marginal. -/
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

end Stationarity

end

end Shannon
