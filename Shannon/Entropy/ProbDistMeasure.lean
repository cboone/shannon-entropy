/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.IID
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shannon.Entropy.ProbDistMeasure

A `ProbDist α → PMF α → Measure α` adapter bundle shared by Phase D's AEP proof
and Phase E's finite-state AEP.

## Main definitions

- `probDistToPMF`: bundle a `ProbDist α` as a Mathlib `PMF α`
- `probDistToPMF_apply_toReal`: the bundled mass agrees with the original density

## Main results

- `probDist_integral_eq_sum`, `probDist_variance_eq_sum`: expectations and variances on the bundled measure reduce to finite sums on `ProbDist`
- `iidDist_toPMF_eq_pi`, `iidDist_toMeasure_eq_pi`: the i.i.d. product corresponds to `Measure.pi`
- `probDist_variance_eq_sum_kernel`: fiberwise variance on a state-indexed kernel

## References

- [Shannon1948]: Claude E. Shannon, *A Mathematical Theory of Communication*, *Bell System Technical Journal* 27 (1948), Sections 6-7.
-/

namespace Shannon

noncomputable section
open Filter
open Finset Real MeasureTheory
open scoped ProbabilityTheory Topology

section Discrete

variable {α : Type} [Fintype α]

/-- Finite alphabets use the discrete measurable structure in the PMF bridge. -/
@[reducible] local instance discreteMeasurableSpace : MeasurableSpace α := ⊤

/-- Bundle a `ProbDist α` as a `PMF α` via `ENNReal.ofReal` on each density. -/
def probDistToPMF (p : ProbDist α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) <| by
    simpa [prob_sum_eq_one p] using
      (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun a => p a)
        (fun a _ => prob_nonneg p a)).symm

@[simp]
lemma probDistToPMF_apply_toReal (p : ProbDist α) (a : α) :
    ((probDistToPMF p) a).toReal = p a := by
  simp [probDistToPMF, prob_nonneg]

lemma probDist_integral_eq_sum (p : ProbDist α) (f : α → ℝ) :
    ∫ a, f a ∂(probDistToPMF p).toMeasure = ∑ a, p a * f a := by
  simp [PMF.integral_eq_sum, probDistToPMF_apply_toReal, smul_eq_mul]

lemma probDist_variance_eq_sum (p : ProbDist α) (f : α → ℝ) :
    Var[f; (probDistToPMF p).toMeasure]
      = ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 := by
  have hmean : ∫ a, f a ∂(probDistToPMF p).toMeasure = ∑ b, p b * f b :=
    probDist_integral_eq_sum p f
  rw [ProbabilityTheory.variance_eq_integral]
  · simpa [hmean] using
      (probDist_integral_eq_sum p (fun a => (f a - ∫ b, f b ∂(probDistToPMF p).toMeasure) ^ 2))
  · exact Measurable.aemeasurable (by fun_prop)

lemma iidDist_toPMF_eq_pi (p : ProbDist α) (N : ℕ) :
    probDistToPMF (iidDist p N)
      = (Measure.pi fun _ : Fin N => (probDistToPMF p).toMeasure).toPMF := by
  ext x
  rw [Measure.toPMF_apply, Measure.pi_singleton]
  change ENNReal.ofReal ((iidDist p N) x) = ∏ i, (probDistToPMF p).toMeasure {x i}
  rw [iidDist_apply, ENNReal.ofReal_prod_of_nonneg (fun i _ => prob_nonneg p (x i))]
  refine Finset.prod_congr rfl ?_
  intro i _
  simpa [probDistToPMF] using
    (PMF.toMeasure_apply_singleton (p := probDistToPMF p) (a := x i) (MeasurableSet.singleton _)).symm

lemma iidDist_toMeasure_eq_pi (p : ProbDist α) (N : ℕ) :
    (probDistToPMF (iidDist p N)).toMeasure
      = Measure.pi fun _ : Fin N => (probDistToPMF p).toMeasure := by
  rw [iidDist_toPMF_eq_pi, Measure.toPMF_toMeasure]

/-- Fiberwise variance identity: for a family `f : S → α → ℝ` and a state-indexed
kernel `K : S → ProbDist α`, the variance of `a ↦ f s a` under the bundled measure
of `K s` is the centered sum against `K s`. Specialization of `probDist_variance_eq_sum`
at one fiber; Phase E uses this when a conditional sum on the hidden-state trajectory
needs a per-state variance bound. -/
lemma probDist_variance_eq_sum_kernel
    {S : Type}
    (K : S → ProbDist α) (f : S → α → ℝ) (s : S) :
    Var[fun a => f s a; (probDistToPMF (K s)).toMeasure]
      = ∑ a, K s a * (f s a - ∑ b, K s b * f s b) ^ 2 := by
  simpa using probDist_variance_eq_sum (K s) (f s)

end Discrete

end

end Shannon
