/-
SPDX-FileCopyrightText: 2026 Christopher Boone
SPDX-License-Identifier: Apache-2.0
-/

import Shannon.Entropy.ProbDistMeasure

/-!
# Shannon Entropy: ProbDistMeasure Tests

Regression tests for the `ProbDist → PMF → Measure` bridge hoisted out of
`Shannon/Entropy/AEP.lean` for sharing with Phase E.
-/

open Shannon MeasureTheory
open scoped ProbabilityTheory Topology

noncomputable section

@[reducible] local instance {α : Type} [Fintype α] : MeasurableSpace α := ⊤

example (p : ProbDist (Fin 3)) (a : Fin 3) :
    ((probDistToPMF p) a).toReal = p a :=
  probDistToPMF_apply_toReal p a

example (p : ProbDist (Fin 3)) (f : Fin 3 → ℝ) :
    ∫ a, f a ∂(probDistToPMF p).toMeasure = ∑ a, p a * f a :=
  probDist_integral_eq_sum p f

example (p : ProbDist (Fin 3)) (f : Fin 3 → ℝ) :
    Var[f; (probDistToPMF p).toMeasure]
      = ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 :=
  probDist_variance_eq_sum p f

example (p : ProbDist (Fin 3)) (N : ℕ) :
    (probDistToPMF (iidDist p N)).toMeasure
      = Measure.pi fun _ : Fin N => (probDistToPMF p).toMeasure :=
  iidDist_toMeasure_eq_pi p N

example (K : Fin 2 → ProbDist (Fin 3)) (f : Fin 2 → Fin 3 → ℝ) (s : Fin 2) :
    Var[fun a => f s a; (probDistToPMF (K s)).toMeasure]
      = ∑ a, K s a * (f s a - ∑ b, K s b * f s b) ^ 2 :=
  probDist_variance_eq_sum_kernel K f s

end
