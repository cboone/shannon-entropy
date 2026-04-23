/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.ProbDistMeasure
import Shannon.Entropy.Joint

/-!
# Shannon.Entropy.FiniteStateSource

Shannon's finite-state statistical source (Shannon 1948, Section 5): a hidden
state space `S`, an initial state distribution, and a joint transition-and-
emission kernel `step : S → ProbDist (S × A)`.

## Main definitions

- `FiniteStateSource S A`: the bundled data (init + step)
- `nextStateKernel`: marginal state transition extracted from the joint kernel
- `outputBlockProb`, `outputDist`: length-`N` emission-block distribution
- `IsStationary`, `IsStationarySource`, `IsVisibleMarkov`: the three predicates
  Phase E's theorems take as hypotheses
- `ofIID`, `ofVisibleMarkov`: structural constructors recovering Phase D and
  the classical visible-state Markov chain as special cases

## Main results

- `outputBlockProb_sum_eq_one`: the emission-block mass sums to one
- `outputDist_ofIID`: the i.i.d. i.i.d. source recovers Phase D's `iidDist`
- `isStationarySource_ofIID`: the i.i.d. source is stationary
- `isVisibleMarkov_ofVisibleMarkov`: the visible-state constructor produces
  a visible Markov source

## References

- [Shannon1948]: Claude E. Shannon, *A Mathematical Theory of Communication*,
  *Bell System Technical Journal* 27 (1948), Section 5.
-/

namespace Shannon

noncomputable section
open Finset

/-- A finite-state statistical source: an initial hidden-state distribution
and a joint transition-and-emission kernel. -/
structure FiniteStateSource (S A : Type) [Fintype S] [Fintype A] where
  init : ProbDist S
  step : S → ProbDist (S × A)

variable {S A : Type} [Fintype S] [Fintype A]

/-- Next-state kernel: marginalize the joint step kernel over emissions. -/
def nextStateKernel (M : FiniteStateSource S A) (s : S) : ProbDist S :=
  marginalFst (M.step s)

/-- Probability mass of an output block `w : Fin N → A` starting from state `s`.
Defined by direct recursion: step once from `s` to get `(s', a)`, demand
`a = w 0`, and recurse on the tail block with new state `s'`. -/
def outputBlockProb (M : FiniteStateSource S A) (s : S) :
    ∀ (N : ℕ), (Fin N → A) → ℝ
  | 0, _ => 1
  | N + 1, w => ∑ s', (M.step s) (s', w 0) * outputBlockProb M s' N (fun i => w i.succ)

lemma outputBlockProb_nonneg (M : FiniteStateSource S A) (s : S) :
    ∀ (N : ℕ) (w : Fin N → A), 0 ≤ outputBlockProb M s N w
  | 0, _ => by simp [outputBlockProb]
  | N + 1, w => by
      unfold outputBlockProb
      exact Finset.sum_nonneg fun s' _ =>
        mul_nonneg (prob_nonneg (M.step s) _)
          (outputBlockProb_nonneg M s' N _)

lemma outputBlockProb_sum_eq_one (M : FiniteStateSource S A) (s : S) :
    ∀ (N : ℕ), ∑ w : Fin N → A, outputBlockProb M s N w = 1
  | 0 => by
      simp [outputBlockProb]
  | N + 1 => by
      classical
      unfold outputBlockProb
      -- ∑_w ∑_{s'} (step s)(s', w 0) * outputBlockProb s' N (tail w)
      -- Split the outer sum over `w : Fin (N+1) → A` into the head `w 0 : A` and tail
      -- via `Fin.consEquiv`.
      have hsplit :
          (∑ w : Fin (N + 1) → A,
              ∑ s', (M.step s) (s', w 0) * outputBlockProb M s' N (fun i => w i.succ))
            = ∑ a : A, ∑ w' : Fin N → A,
                ∑ s', (M.step s) (s', a) * outputBlockProb M s' N w' := by
        rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => A)).sum_comp]
        simp [Fin.cons_zero, Fin.cons_succ, Fintype.sum_prod_type]
      rw [hsplit]
      -- Pull the (M.step s)(s', a) out, and use the inductive hypothesis on the inner sum.
      have hinner :
          (∑ a : A, ∑ w' : Fin N → A,
              ∑ s', (M.step s) (s', a) * outputBlockProb M s' N w')
            = ∑ a : A, ∑ s', (M.step s) (s', a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        -- Swap the inner two sums, pull the kernel out, apply IH.
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.mul_sum, outputBlockProb_sum_eq_one M s' N, mul_one]
      rw [hinner]
      -- The double sum over (a, s') is `prob_sum_eq_one` for the joint step kernel.
      calc (∑ a : A, ∑ s', (M.step s) (s', a))
          = ∑ s', ∑ a, (M.step s) (s', a) := Finset.sum_comm
        _ = ∑ x : S × A, (M.step s) x := by
              rw [Fintype.sum_prod_type]
        _ = 1 := prob_sum_eq_one (M.step s)

/-- Length-`N` output-block distribution under `M`: mixture of the kernel-driven
emission laws weighted by the initial state distribution. -/
def outputDist (M : FiniteStateSource S A) (N : ℕ) : ProbDist (Fin N → A) := by
  refine ⟨fun w => ∑ s, M.init s * outputBlockProb M s N w, ?_⟩
  refine ⟨?_, ?_⟩
  · intro w
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (prob_nonneg M.init s) (outputBlockProb_nonneg M s N w)
  · -- ∑_w ∑_s init(s) * outputBlockProb s N w = ∑_s init(s) * (∑_w outputBlockProb s N w) = 1
    calc
      (∑ w : Fin N → A, ∑ s, M.init s * outputBlockProb M s N w)
          = ∑ s, ∑ w : Fin N → A, M.init s * outputBlockProb M s N w := Finset.sum_comm
      _ = ∑ s, M.init s * (∑ w : Fin N → A, outputBlockProb M s N w) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ s, M.init s * 1 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [outputBlockProb_sum_eq_one]
      _ = 1 := by simp [prob_sum_eq_one M.init]

@[simp] lemma outputDist_apply (M : FiniteStateSource S A) (N : ℕ) (w : Fin N → A) :
    (outputDist M N) w = ∑ s, M.init s * outputBlockProb M s N w := rfl

@[simp] lemma outputBlockProb_zero (M : FiniteStateSource S A) (s : S) (w : Fin 0 → A) :
    outputBlockProb M s 0 w = 1 := rfl

@[simp] lemma outputBlockProb_succ (M : FiniteStateSource S A) (s : S) (N : ℕ)
    (w : Fin (N + 1) → A) :
    outputBlockProb M s (N + 1) w
      = ∑ s', (M.step s) (s', w 0) * outputBlockProb M s' N (fun i => w i.succ) := rfl

/-! ## Stationarity predicates -/

/-- `π` is stationary for the state-marginal chain induced by `step`. -/
def IsStationary (π : ProbDist S) (step : S → ProbDist (S × A)) : Prop :=
  ∀ s', π s' = ∑ s, π s * marginalFst (step s) s'

/-- The source is stationary when its initial distribution is stationary. -/
def IsStationarySource (M : FiniteStateSource S A) : Prop :=
  IsStationary M.init M.step

/-- A visible-state Markov source: the emitted symbol equals the next state
(on the `A = S` alphabet). The joint step kernel's mass is concentrated on the
diagonal `a = s'`. -/
def IsVisibleMarkov (M : FiniteStateSource A A) : Prop :=
  ∀ s s' a, a ≠ s' → M.step s (s', a) = 0

/-! ## Structural constructors -/

/-- I.i.d. source: single hidden state `Unit`, step kernel pairs the unit-Dirac
with the i.i.d. draw from `p`. -/
def ofIID {α : Type} [Fintype α] (p : ProbDist α) : FiniteStateSource Unit α where
  init := ⟨fun _ => 1, by
    refine ⟨?_, ?_⟩
    · intro _; norm_num
    · simp⟩
  step _ := ⟨fun x => p x.2, by
    refine ⟨?_, ?_⟩
    · intro x; exact prob_nonneg p x.2
    · rw [Fintype.sum_prod_type]
      change (∑ _ : Unit, ∑ a, p a) = 1
      rw [prob_sum_eq_one p]
      simp⟩

/-- Visible-state Markov source: states and alphabet coincide, step kernel
places mass `K s s'` on `(s', s')`. -/
def ofVisibleMarkov {B : Type} [Fintype B] [DecidableEq B]
    (init : ProbDist B) (K : B → ProbDist B) : FiniteStateSource B B where
  init := init
  step s := ⟨fun x => if x.1 = x.2 then K s x.1 else 0, by
    classical
    refine ⟨?_, ?_⟩
    · intro x
      change (0 : ℝ) ≤ if x.1 = x.2 then K s x.1 else 0
      split_ifs with h
      · exact prob_nonneg (K s) x.1
      · exact le_refl 0
    · rw [Fintype.sum_prod_type]
      change (∑ s' : B, ∑ a : B, (if s' = a then K s s' else 0)) = 1
      have hfiber : ∀ s' : B,
          (∑ a : B, (if s' = a then K s s' else 0)) = K s s' := by
        intro s'
        calc (∑ a : B, (if s' = a then K s s' else 0))
            = ∑ a : B, (if a = s' then K s s' else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases hab : s' = a
                · rw [if_pos hab, if_pos hab.symm]
                · rw [if_neg hab, if_neg (fun h => hab h.symm)]
          _ = K s s' := Fintype.sum_ite_eq' s' (fun _ : B => K s s')
      rw [Finset.sum_congr rfl (fun s' _ => hfiber s')]
      exact prob_sum_eq_one (K s)⟩

/-! ## Specialization lemmas -/

/-- For the `ofIID` source, the one-step `outputBlockProb` from the unique
state matches `p`-evaluation on the emitted symbol. -/
lemma outputBlockProb_ofIID {α : Type} [Fintype α] (p : ProbDist α) (s : Unit) :
    ∀ (N : ℕ) (w : Fin N → α),
      outputBlockProb (ofIID p) s N w = ∏ i, p (w i)
  | 0, _ => by simp [outputBlockProb]
  | N + 1, w => by
      unfold outputBlockProb
      simp only [Fin.prod_univ_succ]
      -- ∑ u, ((ofIID p).step ()) (u, w 0) * outputBlockProb (ofIID p) u N (tail w)
      -- Reduces via the `ofIID` step kernel being `p (w 0)` on any (u, w 0).
      have htail : ∀ u : Unit,
          outputBlockProb (ofIID p) u N (fun (i : Fin N) => w i.succ)
            = ∏ i : Fin N, p (w i.succ) :=
        fun u => outputBlockProb_ofIID p u N _
      have hkernel : ∀ u : Unit, ((ofIID p).step s) (u, w 0) = p (w 0) := by
        intro u; rfl
      calc (∑ u : Unit, ((ofIID p).step s) (u, w 0)
                * outputBlockProb (ofIID p) u N (fun (i : Fin N) => w i.succ))
          = ∑ u : Unit, p (w 0) * ∏ i : Fin N, p (w i.succ) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hkernel, htail]
        _ = p (w 0) * ∏ i : Fin N, p (w i.succ) := by
              rw [Fintype.sum_unique]

/-- The i.i.d. source reproduces Phase D's `iidDist` up to the trivial
`Unit`-initial-state factor. -/
theorem outputDist_ofIID {α : Type} [Fintype α] (p : ProbDist α) (N : ℕ) :
    outputDist (ofIID p) N = iidDist p N := by
  ext w
  change (∑ s : Unit, (ofIID p).init s * outputBlockProb (ofIID p) s N w) = ∏ i, p (w i)
  rw [Fintype.sum_unique, outputBlockProb_ofIID p () N w]
  change (1 : ℝ) * ∏ i, p (w i) = ∏ i, p (w i)
  ring

/-- The i.i.d. source is stationary: the unique state distribution is trivially
fixed under any step. -/
theorem isStationarySource_ofIID {α : Type} [Fintype α] (p : ProbDist α) :
    IsStationarySource (ofIID p) := by
  intro s'
  match s' with
  | () =>
      change (1 : ℝ) = ∑ s : Unit, 1 * marginalFst ((ofIID p).step s) ()
      rw [Fintype.sum_unique]
      change (1 : ℝ) = 1 * ∑ a : α, p a
      rw [prob_sum_eq_one p]
      ring

/-- The visible-state constructor produces a visible Markov source. -/
theorem isVisibleMarkov_ofVisibleMarkov {B : Type} [Fintype B] [DecidableEq B]
    (init : ProbDist B) (K : B → ProbDist B) :
    IsVisibleMarkov (ofVisibleMarkov init K) := by
  intro s s' a h
  change (if s' = a then K s s' else 0) = 0
  rw [if_neg h.symm]

end

end Shannon
