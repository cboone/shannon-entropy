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
- `nextState`, `cesaroAverage`: the state-marginal chain acting on `ProbDist S`,
  and its Cesàro averages used for stationary existence

## Main results

- `outputBlockProb_sum_eq_one`: the emission-block mass sums to one
- `outputDist_ofIID`: the i.i.d. source recovers Phase D's `iidDist`
- `isStationarySource_ofIID`: the i.i.d. source is stationary
- `isVisibleMarkov_ofVisibleMarkov`: the visible-state constructor produces
  a visible Markov source
- `exists_stationary`: every finite-state source admits a stationary state
  distribution (Cesàro-average subsequence in the compact simplex)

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
  /-- Initial hidden-state distribution. -/
  init : ProbDist S
  /-- Joint next-state and emitted-symbol kernel from each hidden state. -/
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

/-! ## Stationary existence via Cesàro averaging

The state-marginal chain `π ↦ T π := ∑_s π s · marginalFst (step s)` is a
continuous linear map of `S → ℝ` that preserves the (compact) probability
simplex. Cesàro-averaging the orbit `π₀, T π₀, T² π₀, …` yields a sequence of
simplex points whose subsequential limit `π̄` is fixed by `T`, i.e., a
stationary distribution for the chain. -/

section Stationary

open Filter
open scoped Topology

variable {S A : Type} [Fintype S] [Fintype A]

/-- The probability simplex over `S`, regarded as a subset of `S → ℝ`. -/
private def stateSimplex (S : Type) [Fintype S] : Set (S → ℝ) :=
  {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

private lemma probDist_val_mem_stateSimplex (π : ProbDist S) :
    π.1 ∈ stateSimplex S := ⟨π.2.1, π.2.2⟩

private lemma isClosed_stateSimplex : IsClosed (stateSimplex S) := by
  have h_nn : IsClosed {p : S → ℝ | ∀ s, 0 ≤ p s} := by
    have hset : {p : S → ℝ | ∀ s, 0 ≤ p s} = ⋂ s, {p : S → ℝ | 0 ≤ p s} := by
      ext p; simp
    rw [hset]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have h_sum : IsClosed {p : S → ℝ | ∑ s, p s = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finset_sum _ fun s _ => continuous_apply s
  have heq : stateSimplex S =
      {p : S → ℝ | ∀ s, 0 ≤ p s} ∩ {p | ∑ s, p s = 1} := by
    ext p; exact Iff.rfl
  rw [heq]
  exact h_nn.inter h_sum

private lemma isBounded_stateSimplex :
    Bornology.IsBounded (stateSimplex S) := by
  have h_big : Bornology.IsBounded
      (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc (0 : ℝ) 1
  refine h_big.subset ?_
  intro p hp s _
  refine ⟨hp.1 s, ?_⟩
  have hle : p s ≤ ∑ s', p s' :=
    Finset.single_le_sum (f := p) (fun s' _ => hp.1 s') (Finset.mem_univ s)
  linarith [hp.2]

private lemma isCompact_stateSimplex : IsCompact (stateSimplex S) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_stateSimplex, isBounded_stateSimplex⟩

/-- Raw next-state transformation on `S → ℝ` (the ℝ-linear extension of the
state-marginal chain). -/
private def nextStateRaw (step : S → ProbDist (S × A)) (p : S → ℝ) : S → ℝ :=
  fun s' => ∑ s, p s * marginalFst (step s) s'

private lemma continuous_nextStateRaw (step : S → ProbDist (S × A)) :
    Continuous (nextStateRaw step) := by
  refine continuous_pi fun s' => ?_
  exact continuous_finset_sum _ fun s _ =>
    (continuous_apply s).mul continuous_const

private lemma nextStateRaw_mem_stateSimplex
    (step : S → ProbDist (S × A)) {p : S → ℝ} (hp : p ∈ stateSimplex S) :
    nextStateRaw step p ∈ stateSimplex S := by
  refine ⟨?_, ?_⟩
  · intro s'
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hp.1 s) (prob_nonneg (marginalFst (step s)) s')
  · calc (∑ s', ∑ s, p s * marginalFst (step s) s')
        = ∑ s, ∑ s', p s * marginalFst (step s) s' := Finset.sum_comm
      _ = ∑ s, p s * (∑ s', marginalFst (step s) s') := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ s, p s * 1 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [prob_sum_eq_one]
      _ = 1 := by simpa using hp.2

private lemma nextStateRaw_add (step : S → ProbDist (S × A)) (p q : S → ℝ) :
    nextStateRaw step (p + q) = nextStateRaw step p + nextStateRaw step q := by
  funext s'
  simp only [nextStateRaw, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma nextStateRaw_smul (step : S → ProbDist (S × A)) (c : ℝ)
    (p : S → ℝ) :
    nextStateRaw step (c • p) = c • nextStateRaw step p := by
  funext s'
  simp only [nextStateRaw, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma nextStateRaw_sum (step : S → ProbDist (S × A))
    {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) :
    nextStateRaw step (∑ i ∈ s, f i) = ∑ i ∈ s, nextStateRaw step (f i) := by
  classical
  refine s.induction_on ?_ ?_
  · funext s'; simp [nextStateRaw]
  · intro i t hit ih
    rw [Finset.sum_insert hit, nextStateRaw_add, ih, Finset.sum_insert hit]

/-- Reindex the sum of shifted iterates: `∑_{k<N} T^{k+1} p = ∑_{k<N} T^k p +
T^N p - T^0 p`. -/
private lemma sum_iterate_shift (step : S → ProbDist (S × A))
    (p : S → ℝ) : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (nextStateRaw step)^[k + 1] p)
        = (∑ k ∈ Finset.range N, (nextStateRaw step)^[k] p)
          + (nextStateRaw step)^[N] p - (nextStateRaw step)^[0] p
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ (f := fun k => (nextStateRaw step)^[k + 1] p) N,
          sum_iterate_shift step p N,
          Finset.sum_range_succ (f := fun k => (nextStateRaw step)^[k] p) N]
      abel

/-- Telescoping identity: applying `T` to the partial orbit sum shifts it by
one, yielding the `N`-th iterate minus the start. -/
private lemma nextStateRaw_sum_iterate (step : S → ProbDist (S × A))
    (p : S → ℝ) (N : ℕ) :
    nextStateRaw step (∑ k ∈ Finset.range N, (nextStateRaw step)^[k] p)
      = (∑ k ∈ Finset.range N, (nextStateRaw step)^[k] p)
          + (nextStateRaw step)^[N] p - (nextStateRaw step)^[0] p := by
  rw [nextStateRaw_sum]
  have hreindex :
      (∑ k ∈ Finset.range N, nextStateRaw step ((nextStateRaw step)^[k] p))
        = ∑ k ∈ Finset.range N, (nextStateRaw step)^[k + 1] p := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.iterate_succ']; rfl
  rw [hreindex, sum_iterate_shift]

/-- Iterates of `nextStateRaw` preserve the simplex. -/
private lemma iterate_nextStateRaw_mem_stateSimplex
    (step : S → ProbDist (S × A)) {p : S → ℝ} (hp : p ∈ stateSimplex S) :
    ∀ k, (nextStateRaw step)^[k] p ∈ stateSimplex S
  | 0 => hp
  | k + 1 => by
      rw [Function.iterate_succ']
      exact nextStateRaw_mem_stateSimplex step
        (iterate_nextStateRaw_mem_stateSimplex step hp k)

/-- Coordinate of an iterate is bounded in `[0, 1]`. -/
private lemma iterate_nextStateRaw_apply_le_one
    (step : S → ProbDist (S × A)) {p : S → ℝ} (hp : p ∈ stateSimplex S)
    (k : ℕ) (s : S) : (nextStateRaw step)^[k] p s ≤ 1 := by
  have hmem := iterate_nextStateRaw_mem_stateSimplex step hp k
  have hle : (nextStateRaw step)^[k] p s ≤ ∑ s', (nextStateRaw step)^[k] p s' :=
    Finset.single_le_sum (f := (nextStateRaw step)^[k] p)
      (fun s' _ => hmem.1 s') (Finset.mem_univ s)
  linarith [hmem.2]

private lemma iterate_nextStateRaw_apply_nonneg
    (step : S → ProbDist (S × A)) {p : S → ℝ} (hp : p ∈ stateSimplex S)
    (k : ℕ) (s : S) : 0 ≤ (nextStateRaw step)^[k] p s :=
  (iterate_nextStateRaw_mem_stateSimplex step hp k).1 s

/-- Cesàro average of the first `N` iterates of the state-marginal chain,
returned as a `ProbDist S`. -/
def cesaroAverage (step : S → ProbDist (S × A)) (π₀ : ProbDist S) (N : ℕ+) :
    ProbDist S := by
  refine ⟨fun s => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range (N : ℕ), (nextStateRaw step)^[k] π₀.1 s, ?_, ?_⟩
  · intro s
    have hN : (0 : ℝ) < N := by exact_mod_cast N.2
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun k _ =>
      iterate_nextStateRaw_apply_nonneg step
        (probDist_val_mem_stateSimplex π₀) k s
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.2
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    calc (∑ s, (1 / (N : ℝ)) *
            ∑ k ∈ Finset.range (N : ℕ), (nextStateRaw step)^[k] π₀.1 s)
        = (1 / (N : ℝ)) * ∑ s,
            ∑ k ∈ Finset.range (N : ℕ), (nextStateRaw step)^[k] π₀.1 s := by
          rw [Finset.mul_sum]
      _ = (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N : ℕ),
            ∑ s, (nextStateRaw step)^[k] π₀.1 s := by rw [Finset.sum_comm]
      _ = (1 / (N : ℝ)) * ∑ _k ∈ Finset.range (N : ℕ), (1 : ℝ) := by
            refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
            exact (iterate_nextStateRaw_mem_stateSimplex step
              (probDist_val_mem_stateSimplex π₀) k).2
      _ = (1 / (N : ℝ)) * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_range]
            simp
      _ = 1 := one_div_mul_cancel hNne

/-- Every finite-state source admits a stationary state distribution. -/
theorem exists_stationary (M : FiniteStateSource S A) :
    ∃ π : ProbDist S, IsStationary π M.step := by
  classical
  -- Raw Cesàro sequence in the simplex.
  set π₀ : S → ℝ := M.init.1 with hπ₀
  set T : (S → ℝ) → (S → ℝ) := nextStateRaw M.step with hT
  set seq : ℕ → (S → ℝ) := fun n =>
      fun s => (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), T^[k] π₀ s with hseq
  have hπ₀_mem : π₀ ∈ stateSimplex S := probDist_val_mem_stateSimplex M.init
  have hseq_mem : ∀ n, seq n ∈ stateSimplex S := by
    intro n
    refine ⟨?_, ?_⟩
    · intro s
      refine mul_nonneg (by positivity) ?_
      exact Finset.sum_nonneg fun k _ =>
        iterate_nextStateRaw_apply_nonneg M.step hπ₀_mem k s
    · have hNne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      calc (∑ s, (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.range (n + 1), T^[k] π₀ s)
          = (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ s, ∑ k ∈ Finset.range (n + 1), T^[k] π₀ s := by rw [Finset.mul_sum]
        _ = (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.range (n + 1), ∑ s, T^[k] π₀ s := by rw [Finset.sum_comm]
        _ = (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
              refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
              exact (iterate_nextStateRaw_mem_stateSimplex M.step hπ₀_mem k).2
        _ = (1 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range]; simp
        _ = 1 := one_div_mul_cancel hNne
  -- Rewrite `seq n` as a scalar multiple of the partial orbit sum `Sn`.
  set Sn : ℕ → (S → ℝ) := fun n => ∑ k ∈ Finset.range (n + 1), T^[k] π₀
    with hSn
  have hseq_eq : ∀ n, seq n = (1 / ((n + 1 : ℕ) : ℝ)) • Sn n := by
    intro n; funext s; simp [hseq, hSn, smul_eq_mul]
  -- Extract a convergent subsequence of `seq` in the compact simplex.
  obtain ⟨πlim, hπlim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_stateSimplex.tendsto_subseq (x := seq) (fun n => hseq_mem n)
  -- T applied to the subsequence tends to T πlim by continuity.
  have hTseq_tendsto : Tendsto (fun n => T (seq (φ n))) atTop (𝓝 (T πlim)) :=
    ((continuous_nextStateRaw M.step).tendsto πlim).comp hφ_tendsto
  -- Telescoping: T (seq n) - seq n = (1/(n+1)) • (T^{n+1} π₀ - π₀).
  have hdiff : ∀ n, T (seq n) - seq n =
      (1 / ((n + 1 : ℕ) : ℝ)) • (T^[n + 1] π₀ - T^[0] π₀) := by
    intro n
    rw [hseq_eq n]
    change nextStateRaw M.step ((1 / ((n + 1 : ℕ) : ℝ)) • Sn n) -
        (1 / ((n + 1 : ℕ) : ℝ)) • Sn n
        = (1 / ((n + 1 : ℕ) : ℝ)) • (T^[n + 1] π₀ - T^[0] π₀)
    rw [nextStateRaw_smul]
    have hTsum : nextStateRaw M.step (Sn n)
        = Sn n + T^[n + 1] π₀ - T^[0] π₀ := by
      simpa [hSn] using nextStateRaw_sum_iterate M.step π₀ (n + 1)
    rw [hTsum]
    funext s
    simp [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  -- Each coordinate of T^{n+1} π₀ - π₀ has absolute value ≤ 1.
  have hbound : ∀ (n : ℕ) (s : S),
      |(T^[n + 1] π₀ - T^[0] π₀) s| ≤ 1 := by
    intro n s
    simp only [Pi.sub_apply]
    have h1a := iterate_nextStateRaw_apply_nonneg M.step hπ₀_mem (n + 1) s
    have h1b := iterate_nextStateRaw_apply_le_one M.step hπ₀_mem (n + 1) s
    have h0a := iterate_nextStateRaw_apply_nonneg M.step hπ₀_mem 0 s
    have h0b := iterate_nextStateRaw_apply_le_one M.step hπ₀_mem 0 s
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  -- Therefore `T (seq n) - seq n → 0` coordinatewise, hence in `S → ℝ`.
  have h_one_div_tendsto :
      Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact h.comp (tendsto_add_atTop_nat 1)
  have hTseq_sub_seq_tendsto :
      Tendsto (fun n => T (seq n) - seq n) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro s
    refine squeeze_zero_norm ?_ h_one_div_tendsto
    intro n
    have hcoord : (T (seq n) - seq n) s =
        (1 / ((n + 1 : ℕ) : ℝ)) * (T^[n + 1] π₀ - T^[0] π₀) s := by
      rw [hdiff n]; rfl
    rw [Real.norm_eq_abs, hcoord, abs_mul]
    have habs : |(1 : ℝ) / ((n + 1 : ℕ) : ℝ)| = 1 / ((n + 1 : ℕ) : ℝ) :=
      abs_of_nonneg (by positivity)
    rw [habs]
    calc (1 / ((n + 1 : ℕ) : ℝ)) * |(T^[n + 1] π₀ - T^[0] π₀) s|
        ≤ (1 / ((n + 1 : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hbound n s) (by positivity)
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by ring
  -- Along the subsequence, the difference still tends to 0.
  have hTseq_sub_seq_sub_tendsto :
      Tendsto (fun n => T (seq (φ n)) - seq (φ n)) atTop (𝓝 0) :=
    hTseq_sub_seq_tendsto.comp hφ_mono.tendsto_atTop
  -- Combine with `seq (φ n) → πlim` to get `T πlim = πlim`.
  have hT_eq : T πlim = πlim := by
    have hsum : Tendsto (fun n => (T (seq (φ n)) - seq (φ n)) + seq (φ n))
        atTop (𝓝 (0 + πlim)) :=
      hTseq_sub_seq_sub_tendsto.add hφ_tendsto
    have hcalc : (fun n => (T (seq (φ n)) - seq (φ n)) + seq (φ n))
        = fun n => T (seq (φ n)) := by
      funext n; abel
    rw [hcalc, zero_add] at hsum
    exact tendsto_nhds_unique hTseq_tendsto hsum
  -- Package πlim as a `ProbDist S` and check stationarity.
  refine ⟨⟨πlim, hπlim_mem.1, hπlim_mem.2⟩, ?_⟩
  intro s'
  have := congrFun hT_eq s'
  simp only [hT, nextStateRaw] at this
  exact this.symm

end Stationary

end

end Shannon
