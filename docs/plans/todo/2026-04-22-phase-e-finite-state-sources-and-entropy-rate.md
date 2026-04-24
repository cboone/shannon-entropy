# 2026-04-22 Phase E: Finite-state statistical sources and entropy rate (Theorems 3-7)

Date: 2026-04-22
Status: Planned. Implements Phase E of `docs/plans/todo/2026-04-14-shannon-proofs-roadmap.md` on branch `formalize/phase-e-finite-state-statistical-sources-and-entropy-rate` (already checked out). This is the final mechanized phase of the roadmap; Phase F is explicitly out of scope.

## Context

Phase D shipped on 2026-04-22 (`formalize/phase-d-iid-aep-and-typical-sets`, merged as commit `1b8027c`). The library now covers the i.i.d. case of Shannon's Theorems 3 and 4: `iidDist`, `typicalSet`, `aep_iid`, `typicalSet_iidDist_card_le`, `typicalSet_iidDist_card_ge`, `minCover`, and `tendsto_logb_minCover_iid` in `Shannon/Entropy/{IID, AEP}.lean`. The Phase D plan's landed AEP proof routes through a local `ProbDist -> PMF -> Measure` bridge to reuse Mathlib's variance and Chebyshev lemmas; the Phase D review recommends considering hoisting that bridge into a shared helper if Phase E wants it.

Phase E upgrades the transcription-faithful Shannon model from "single distribution `p` on an alphabet" (Phase D) to "stationary finite-state statistical source". Shannon's state-space model introduces hidden states that carry the residue of correlation between emitted symbols, turning the single-letter entropy `H(p)` into the entropy rate `H = lim G_N = lim F_N`. The transcription's wording for each theorem is:

- **Theorem 3 (AEP, general source)**: given `ε, δ > 0`, there is `N₀` such that for all `N ≥ N₀` the length-`N` output blocks split into a "high-probability bulk" and a "low-probability remainder of mass `< δ`", with the bulk satisfying `|(log p^{-1}) / N - H| < ε`. For the i.i.d. case, `H = entropyBits p`; Phase E replaces this with the entropy rate of the finite-state source.
- **Theorem 4 (typical set size, general source)**: `lim (log n(q)) / N = H` for any interior threshold `0 < q < 1`, where `n(q)` is the minimum number of length-`N` words needed (starting from the most probable) to accumulate probability at least `q`.
- **Theorem 5 (G_N convergence)**: `G_N := -(1/N) ∑ p(B) log p(B)` (sum over length-`N` blocks) is monotonically decreasing and converges to `H`.
- **Theorem 6 (F_N identities)**: `F_N := -∑ p(B, s) log p_B(s)` is the conditional entropy of the `N`-th symbol given the preceding `N - 1`, is monotonically decreasing, satisfies `F_N = N G_N - (N - 1) G_{N-1}`, `G_N = (1/N) ∑_{n=1}^{N} F_n`, `F_N ≤ G_N`, and `lim F_N = H`.
- **Theorem 7 (DPI for finite-state transducers)**: if `T` is a finite-state transducer driven by a finite-state statistical source `M`, then the output process is itself a finite-state statistical source, and its entropy rate is `≤` that of `M`, with equality when `T` is non-singular.

Implementation scope locked in for this branch: the library still introduces a general hidden-state `FiniteStateSource`, but Phase E splits the theory into two layers. Theorems 5 and 6 are stated for the output process of any stationary finite-state source, because they are block-entropy facts about `outputDist`. Theorems 3 and 4, together with the closed-form stationary entropy-rate formula, are stated only for the visible-state Markov subclass (`ofVisibleMarkov` or an equivalent `IsVisibleMarkov` hypothesis), where an output block determines the state path and the block-probability decomposition really is a sum of one-step transition logs. The fully hidden-state output-process AEP remains deferred to Phase F.

Three design observations shape Phase E. The first is acted on from Suggestion 1 of the Phase D review (`docs/reviews/2026-04-22-formalize-phase-d-iid-aep-and-typical-sets.md`); the other two are Phase E design decisions, not retrospective items:

1. **PMF / Measure bridge in `AEP.lean`** (Phase D review, Suggestion 1). The private adapters `probDistToPMF`, `probDistToPMF_apply_toReal`, `probDist_integral_eq_sum`, `probDist_variance_eq_sum`, `iidDist_toPMF_eq_pi`, and `iidDist_toMeasure_eq_pi` are currently local to `AEP.lean`. Phase E's finite-state AEP wants the same bridge (finite Chebyshev on the output distribution of an `N`-block, variance-scaling for weakly-dependent sums), so the first substantive Phase E task hoists the adapters into a new `Shannon/Entropy/ProbDistMeasure.lean` shared helper.
2. **Fintype assumption on alphabet** (Phase E design decision). Throughout Phase D, `α : Type` with `[Fintype α]`. Phase E keeps the same finiteness discipline for both the hidden state space `S` and the observed alphabet `A`; both are `Fintype` with `DecidableEq`. This matches Shannon's "finite state statistical source" definition exactly and keeps simplex arguments finite-dimensional throughout.
3. **`typicalSet` support restriction** (Phase E design decision). Phase D's definition carries a `∀ i, 0 < p (x i)` conjunct. In the finite-state setting the public typical set is stated in terms of the actual block law `outputDist`, so the support restriction is simply `0 < outputDist M N x`. This keeps the theorem about words, not hidden-state witnesses.

### Design decisions locked in for Phase E

- **Mathlib's Brouwer / Perron-Frobenius coverage is incomplete at 4.29.0.** `grep brouwer` on the pinned Mathlib returns only Heyting-algebra hits; there is no Brouwer fixed-point theorem, and `Mathlib.LinearAlgebra.Matrix.Stochastic` provides only the row / column stochastic definitions (no spectral results). **Consequence:** existence of a stationary distribution for an irreducible finite-state chain is proved via the direct averaged-iterates (Cesàro) route, not via Brouwer. The argument: on the compact simplex in `ℝ^{Fintype.card S}`, the sequence of Cesàro averages `π_N := (1/N) * ∑_{k=0}^{N-1} (T^k) π_0` has a convergent subsequence by Bolzano-Weierstrass (finite-dimensional compactness); any limit is stationary. This is roughly 50 lines of Lean, keeps Phase E self-contained, and does not add a Mathlib dependency Phase E would have to audit.
- **`IsStationary π M.step` is the default hypothesis everywhere `π` is needed.** Theorems 5 and 6, and the generic `entropyRate` limit, take stationarity as a hypothesis rather than constructing `π` internally. A separate `exists_stationary` lemma provides the existence witness (Task 1c). This matches Shannon's paper, which assumes stationarity implicitly after Section 5.
- **Theorems 5 and 6 are output-process statements, not hidden-state formulas.** `G` and `F` are defined from `outputDist` and the corresponding output-block conditional laws, so the monotonicity and convergence arguments apply to any stationary finite-state source. The closed-form identity between the resulting entropy rate and a one-step stationary average is proved separately only for visible-state sources.
- **Finite-state AEP proof route is visible-state only in Phase E.** Rather than route through a measure-theoretic ergodic theorem (Mathlib 4.29 has `ProbabilityTheory.Ergodic` but the Birkhoff / Shannon-McMillan-Breiman chain is thin), Phase E proves the finite-state AEP in a statistical sense for stationary visible-state Markov sources. In that subclass, an output block `x₀, …, x_{N-1}` is itself the state path, so `log p(B_N) = log π(x₀) + ∑_{k=0}^{N-2} log K(x_k, x_{k+1})`. The initial-state term is `O(1/N)` and the summands are a stationary additive functional of the Markov chain. The correlation decay needed for the variance scaling is bounded by a standard mixing argument; **Phase E makes the stronger positive-transition assumption on the visible transition matrix** to keep the variance bound clean. The fully hidden-state output-process AEP is folded into Phase F as a future refinement.
- **Trajectory data includes the initial state explicitly.** `trajectoryDist M N` stores an initial state together with `N` transition records, not just `Fin N → (S × A)`. This matches the block-probability formulas used later in the plan.
- **Block-length APIs are positive-length only.** The public `G`, `F`, `typicalSetFS`, and `minCoverFS` interfaces use `N : ℕ+` (or equivalent `1 ≤ N` hypotheses) so theorems never divide by zero or quantify over the degenerate `N = 0` block.
- **Transducers are deterministic and do not contribute their own randomness.** Phase E's `FiniteStateTransducer` has a fixed initial state and deterministic transition/output update. This is the Shannon Theorem 7 setting relevant to entropy-rate monotonicity. Allowing an independent random transducer state would let the transducer increase entropy, which is explicitly ruled out here.
- **Base-2 throughout the public surface.** As in Phase D, every Phase E theorem is stated in bits via `entropyBits`. `entropyRate` is base-2-valued by construction. Natural-log variants stay internal / private where a proof needs them.
- **`Book/` import discipline preserved.** Chapters under `Book/` continue not to `import Shannon` or any `Shannon.*` module (the `ARG_MAX` linker constraint). Phase E's four new chapters reference Lean identifiers by backticks only.
- **Facade and module chain extensions.** Phase E adds three modules (`FiniteStateSource`, `EntropyRate`, `Transducer`) plus the hoisted `ProbDistMeasure` helper. The module-chain diagram in `Shannon/Entropy.lean` gains a Phase E row: `{Joint, Bits, AEP} -> ProbDistMeasure -> FiniteStateSource -> EntropyRate -> Transducer`.

### Single-phase design caveats (inherited from the roadmap, honored unchanged)

- **Chapters under `Book/` must not `import Shannon` or any `Shannon.*` module.** The ARG_MAX constraint applies to every Phase E book chapter exactly as it did in Phases A-D.
- **`entropyBits` is the primary public surface.** Every Phase E theorem that produces an entropy-valued quantity (entropy rate, `G_N`, `F_N`, output-process entropy rate) uses `entropyBits` or its base-2 derivatives.
- **Mathlib version stays at 4.29.0.** Phase E does not bump the pin. Any Mathlib lemma Phase E needs that is not already present at 4.29.0 is proved locally.

## Goal

Deliver eight things on branch `formalize/phase-e-finite-state-statistical-sources-and-entropy-rate`:

1. `Shannon/Entropy/ProbDistMeasure.lean`: hoisted shared helper carrying `probDistToPMF`, `probDist_integral_eq_sum`, `probDist_variance_eq_sum`, plus Phase E's fiberwise `probDist_variance_eq_sum_kernel`. The Phase D `AEP.lean` locals are replaced by re-imports from this module. **Shipped in commit `d8bf48c` (2026-04-22).**
2. `Shannon/Entropy/FiniteStateSource.lean`: the `FiniteStateSource` structure, the output-distribution constructor `outputDist` (via a direct-recurrence `outputBlockProb` rather than a sigma-bundled trajectory), the stationarity predicate `IsStationary` / `IsStationarySource`, the visible-Markov predicate `IsVisibleMarkov`, the `nextStateKernel` marginal extractor, and the two structural constructors (`ofIID`, `ofVisibleMarkov`) recovering Phase D's i.i.d. case and the classical visible-state Markov chain. **Structure and constructors shipped in commit `de0a5ce` (2026-04-22); stationary-existence witness shipped in commit `ba025b5` (2026-04-23) via Plan 01.**
3. `Shannon/Entropy/EntropyRate.lean`: generic output-process `G` (per-symbol block entropy, base 2), generic output-process `F` (per-symbol conditional entropy, base 2, defined as `condEntropyBits` on the last-coordinate factorization of `outputDist M N`), `entropyRate` as the stationary `G`-infimum, the visible-state closed-form lemma `entropyRate_eq_stepAverage_of_visibleMarkov`, and the Phase E statements of Theorems 5 and 6 (`G_monotone_decreasing`, `G_tendsto_entropyRate`, `F_eq_NG_sub_prev`, `G_eq_avg_F`, `F_le_G`, `F_monotone_decreasing`, `F_tendsto_entropyRate`). **Scoped to Plan 02.**
4. The finite-state AEP in `EntropyRate.lean`: `aep_finiteState` (Theorem 3 upgrade), `typicalSet_finiteState_card_le`, `typicalSet_finiteState_card_ge`, `minCoverFS`, and `tendsto_logb_minCover_finiteState` (Theorem 4 upgrade). Stated for stationary visible-state Markov sources under the positive-transitions hypothesis that keeps the variance bound clean; the fully hidden-state AEP is out of Phase E scope. **Scoped to Plan 03.**
5. `Shannon/Entropy/Transducer.lean`: deterministic finite-state transducer `FiniteStateTransducer`, product-state construction `compose : FiniteStateSource → FiniteStateTransducer → FiniteStateSource`, blockwise entropy monotonicity under deterministic pushforward, `entropyRate_compose_le` (Theorem 7, base 2), and the non-singular equality case `entropyRate_compose_eq_of_nonSingular`. **Scoped to Plan 04.**
6. Test mirrors: `ShannonTest/Entropy/{ProbDistMeasure, FiniteStateSource, EntropyRate, Transducer}.lean`, one `example` per exported symbol. Concrete numerical tests on the plan's target two-state chain with transition matrix `[[0.8, 0.2], [0.4, 0.6]]`: verify stationarity, compute entropy rate, check `G_N` and `F_N` at `N = 1, 2, 3, 4` against hand-computed values on the stationary visible-state fixture, and exercise a deterministic merging transducer to confirm the strict entropy-rate decrease in the non-injective case. **ProbDistMeasure + FiniteStateSource tests shipped; EntropyRate and Transducer test mirrors ride Plans 02-04.**
7. Book chapters: `Book/{FiniteStateSources, FiniteStateAEP, PerSymbolEntropy, DataProcessing, Conclusion}.lean`, wired into `Book.lean` in that order after `IIDAndAEP`. `Book/IIDAndAEP.lean` is updated to mark itself as the "warm-up i.i.d. case" and forward-reference the new chapters. `Conclusion.lean` explicitly lists Phase F items. **Remains in this master plan (Task 6); executes after Plans 01-04 land.**
8. Documentation sync: transcription cross-references for Theorems 5, 6, 7 (plus upgraded Theorems 3, 4); `Shannon/Entropy.lean` facade update with Phase E imports and module-chain diagram; `AGENTS.md` module-layout entries; roadmap Phase E status line promoted to "shipped"; `cspell-words.txt` additions; Phase D `AEP.lean` adapters removed in favor of the hoisted `ProbDistMeasure` helper. **Remains in this master plan (Task 7); executes last.**

### Discrete execution plans

The four hard-proof deliverables (items 2c, 3, 4, 5 above) are split into their own dated plans, to be executed in order:

1. `docs/plans/done/2026-04-23-phase-e-01-stationary-existence-cesaro.md` — stationary distribution existence via Cesàro averaging (master Task 2c). **Shipped 2026-04-23 in commit `ba025b5`.**
2. `docs/plans/todo/2026-04-23-phase-e-02-theorems-5-6-block-entropy-convergence.md` — entropy rate, `G`, `F`, Theorems 5 and 6 (master Tasks 3, 3a, 3b).
3. `docs/plans/todo/2026-04-23-phase-e-03-theorems-3-4-finite-state-aep.md` — finite-state AEP and typical-set counting (master Tasks 3c, 3d).
4. `docs/plans/todo/2026-04-23-phase-e-04-theorem-7-transducer-dpi.md` — transducer data-processing inequality (master Task 4).

Tasks 5, 6, and 7 (tests, book chapters, and facade/documentation sync) remain in this master plan because they are either already partly shipped (Task 5) or mechanical prose / edits without new proof content (Tasks 6, 7).

Non-goals (Phase F; permanently out of scope for this roadmap):

- Continuous / differential entropy, channel capacity, noisy channel coding.
- Ergodic-theoretic AEP / Shannon-McMillan-Breiman in full generality (Phase E's AEP restricts to the positive-transitions case to sidestep the ergodic-theorem chain).
- Source coding theorem for the noiseless channel.
- Fully hidden-state output-process versions of Theorems 3 and 4, where block probabilities are sums over latent trajectories rather than a single visible path.
- Non-positive-entries irreducible aperiodic chains (the general ergodic case); these need a mixing-time argument Phase E explicitly defers.

## Tasks

### 1. `ProbDistMeasure` helper (`Shannon/Entropy/ProbDistMeasure.lean`) — **shipped 2026-04-22**

Landed in commit `d8bf48c`. `Shannon/Entropy/ProbDistMeasure.lean` hoists the six Phase D private adapters (`probDistToPMF`, `probDistToPMF_apply_toReal`, `probDist_integral_eq_sum`, `probDist_variance_eq_sum`, `iidDist_toPMF_eq_pi`, `iidDist_toMeasure_eq_pi`) plus adds the fiberwise `probDist_variance_eq_sum_kernel`. `Shannon/Entropy/AEP.lean` now imports the hoisted module; `ShannonTest/Entropy/ProbDistMeasure.lean` mirrors the public surface.

The `private` `iidDist_sum_apply_sample` helper stays in `AEP.lean` (specific to `aep_iid`'s mean identity; not generalized). The plan's original speculative `probDist_condKernel_toMeasure_eq_bind` lemma was deferred: if Plan 03's finite-state AEP needs it, add there with concrete type requirements rather than preemptively in the shared helper.

The remainder of this section (original module skeleton, docstring template, Phase D cleanup checklist) is preserved below as a reference for Plan 03 if it needs additional bridge lemmas.

<details>
<summary>Original Task 1 reference material (pre-ship)</summary>

Create `Shannon/Entropy/ProbDistMeasure.lean`. Imports: `Shannon.Entropy.IID`, `Mathlib.Probability.ProbabilityMassFunction.Integrals`, `Mathlib.Probability.Moments.Variance`, `Mathlib.MeasureTheory.Integral.Pi`. This is the hoisted shared helper that Phase D's `AEP.lean` currently keeps `private`.

Module skeleton:

```lean
import Shannon.Entropy.IID
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

namespace Shannon

noncomputable section
open MeasureTheory
open scoped ProbabilityTheory

variable {α : Type} [Fintype α]

@[reducible] local instance : MeasurableSpace α := ⊤

def probDistToPMF (p : ProbDist α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) <| by
    simpa [prob_sum_eq_one p] using
      (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun a => p a)
        (fun a _ => prob_nonneg p a)).symm

lemma probDistToPMF_apply_toReal (p : ProbDist α) (a : α) :
    ((probDistToPMF p) a).toReal = p a := by
  simp [probDistToPMF, prob_nonneg]

lemma probDist_integral_eq_sum (p : ProbDist α) (f : α → ℝ) :
    ∫ a, f a ∂(probDistToPMF p).toMeasure = ∑ a, p a * f a := ...

lemma probDist_variance_eq_sum (p : ProbDist α) (f : α → ℝ) :
    Var[f; (probDistToPMF p).toMeasure] = ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 := ...

lemma iidDist_toMeasure_eq_pi (p : ProbDist α) (N : ℕ) :
    (probDistToPMF (iidDist p N)).toMeasure
      = Measure.pi fun _ : Fin N => (probDistToPMF p).toMeasure := ...
```

These are exact copies of the private adapters in Phase D's `AEP.lean`, lifted to the top level of `ProbDistMeasure.lean`. The `@[reducible] local instance : MeasurableSpace α := ⊤` discrete-measurable structure stays local to the module so it does not leak into `Shannon.Entropy.IID` callers.

Two additional Phase-E-specific adapters:

```lean
/-- Kernel-composition bridge: the sigma-space distribution built from a base `p` and a
    kernel `K` corresponds to `Measure.bind` on the bundled measures. Phase E uses this
    (via a `Sigma`-to-product relabel) to lift Phase D's `iidDist_sum_apply_sample` to
    the conditional-on-state setting.

    `composeProb` in `Shannon.Entropy.Core` has codomain `ProbDist (Sigma β)` (with the
    dependent-type form `β : α → Type`); for Phase E the plan specializes to the constant
    case `β a := B`, so the lemma is stated on `Sigma (fun _ : α => B)`. Callers that want
    the product form apply the canonical `Equiv.sigmaEquivProd` via `relabelProb`. -/
lemma probDist_condKernel_toMeasure_eq_bind
    {α β : Type} [Fintype α] [Fintype β]
    (p : ProbDist α) (K : α → ProbDist β) :
    (probDistToPMF (composeProb (β := fun _ => β) p K)).toMeasure
      = MeasureTheory.Measure.bind (probDistToPMF p).toMeasure
          (fun a => (probDistToPMF (K a)).toMeasure) := ...

/-- A state-indexed variance identity: for a family `f : S → α → ℝ`,
    `Var[a ↦ f s a ; ⟨K s⟩] = ∑ a, K s a * (f s a - mean_s)^2`. Phase E's finite-state AEP
    uses this fiberwise over the hidden state trajectory. -/
lemma probDist_variance_eq_sum_kernel
    {S α : Type} [Fintype S] [Fintype α]
    (K : S → ProbDist α) (f : S → α → ℝ) (s : S) :
    Var[fun a => f s a ; (probDistToPMF (K s)).toMeasure]
      = ∑ a, K s a * (f s a - ∑ b, K s b * f s b) ^ 2 := ...
```

The first (`probDist_condKernel_toMeasure_eq_bind`) is a `Sigma`-indexed analog of `iidDist_toMeasure_eq_pi`; the second (`probDist_variance_eq_sum_kernel`) is a fiberwise specialization of `probDist_variance_eq_sum`. Both are short calc proofs that follow the same pattern as the existing Phase D adapters. The type match is explicit: `composeProb p K : ProbDist (Sigma (fun _ => β))`, and the Phase E state-block proofs compose this with `relabelProb (Equiv.sigmaEquivProd α β)` where they want the product form `ProbDist (α × β)`.

Phase D cleanup rides this commit: delete the `private` copies of `probDistToPMF`, `probDistToPMF_apply_toReal`, `probDist_integral_eq_sum`, `probDist_variance_eq_sum`, `iidDist_toPMF_eq_pi`, and `iidDist_toMeasure_eq_pi` from `Shannon/Entropy/AEP.lean`, add `import Shannon.Entropy.ProbDistMeasure`, and replace the usages with the re-imported names. The downstream `private` helper `iidDist_sum_apply_sample` stays in `AEP.lean`: it is specific to the i.i.d. product and is used only by `aep_iid`'s mean identity. Phase E's finite-state AEP writes its own kernel-composition analog on top of the new `probDist_condKernel_toMeasure_eq_bind` helper rather than generalizing `iidDist_sum_apply_sample` in place. Verify `lake build Shannon.Entropy.AEP` still compiles and `lake test` stays green; the replacement is mechanical since the adapter signatures are identical.

Module docstring follows the Phase B / C / D template:

```text
/-!
# Shannon.Entropy.ProbDistMeasure

A `ProbDist α → PMF α → Measure α` adapter bundle shared by Phase D's AEP proof
and Phase E's finite-state AEP.

## Main definitions

- `probDistToPMF`: bundle a `ProbDist α` as a Mathlib `PMF α`
- `probDistToPMF_apply_toReal`: the bundled mass agrees with the original density

## Main results

- `probDist_integral_eq_sum`, `probDist_variance_eq_sum`: expectations and variances on
  the bundled measure reduce to finite sums on `ProbDist`
- `iidDist_toPMF_eq_pi`, `iidDist_toMeasure_eq_pi`: the i.i.d. product corresponds to
  `Measure.pi`
- `probDist_condKernel_toMeasure_eq_bind`: the sigma-indexed kernel-composed distribution
  corresponds to `Measure.bind`
- `probDist_variance_eq_sum_kernel`: fiberwise variance on a state-indexed kernel

## References

- [Shannon1948]: Claude E. Shannon, *A Mathematical Theory of Communication*,
  *Bell System Technical Journal* 27 (1948), Sections 6-7.
-/
```

</details>

### 2. `FiniteStateSource` structure and stationary distributions (`Shannon/Entropy/FiniteStateSource.lean`)

**Structure and constructors shipped 2026-04-22 in commit `de0a5ce`.** `Shannon/Entropy/FiniteStateSource.lean` defines the `FiniteStateSource S A` structure, `nextStateKernel`, a direct-recurrence `outputBlockProb` and `outputDist` (simpler than the plan's original sigma-bundled `trajectoryDist`), the three predicates (`IsStationary`, `IsStationarySource`, `IsVisibleMarkov`), both constructors (`ofIID`, `ofVisibleMarkov`), and the three structural bridges (`outputDist_ofIID`, `isStationarySource_ofIID`, `isVisibleMarkov_ofVisibleMarkov`). `ShannonTest/Entropy/FiniteStateSource.lean` mirrors the public surface and adds the `stationaryTestChain` / `exploratoryTestChain` fixtures.

**Stationary-distribution existence shipped 2026-04-23 in commit `ba025b5`** via `docs/plans/done/2026-04-23-phase-e-01-stationary-existence-cesaro.md` (Plan 01). `exists_stationary M` returns `⟨π, hπ⟩` with `IsStationary π M.step`; the proof is the direct Cesàro-averaging subsequence in the compact simplex, using `IsCompact.tendsto_subseq` on `S → ℝ` (no coordinate-diagonal fallback was needed). The public `cesaroAverage` helper and the private topology helpers (`stateSimplex`, `nextStateRaw`, telescoping lemma `nextStateRaw_sum_iterate`) land alongside the theorem.

The remainder of this section is preserved below as reference material (the plan's original expanded design notes, simp-lemma sketches, and the 2a/2b subtasks). Plan 01 refers back to this block for the design rationale.

<details>
<summary>Original Task 2 reference material (pre-ship; Plan 01 supersedes Task 2c)</summary>

Create `Shannon/Entropy/FiniteStateSource.lean`. Imports: `Shannon.Entropy.ProbDistMeasure`.

Create `Shannon/Entropy/FiniteStateSource.lean`. Imports: `Shannon.Entropy.ProbDistMeasure`.

The core structure:

```lean
namespace Shannon

/-- A finite-state statistical source (Shannon 1948, Section 5): a hidden state
space `S`, an initial state distribution, and a transition-and-emission kernel
that produces a (next state, emitted symbol) pair from the current state. -/
structure FiniteStateSource (S A : Type) [Fintype S] [Fintype A] where
  init : ProbDist S
  step : S → ProbDist (S × A)
```

The output distribution is built by iterated kernel composition. The trajectory object must remember the initial hidden state explicitly, since later probability formulas need both the start state and the successive transition records:

```lean
/-- Joint distribution of an initial state together with `N` successive
transition records `(nextState, emittedSymbol)`, starting from `M.init`. -/
def trajectoryDist {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) : (N : ℕ) → ProbDist (S × (Fin N → (S × A)))
  | 0 =>
    -- Base case: only the initial state, no transitions yet.
    relabelProb (Equiv.prodPUnit _).symm M.init
      |>.relabelProb (Equiv.refl S |>.prodCongr (Equiv.ofUnique (Fin 0 → (S × A)) _))
  | N + 1 => by
    -- Inductive step: given trajectoryDist M N : ProbDist (S × (Fin N → (S × A))),
    -- run one more step from the current state (the last recorded transition's
    -- first component, or init if N = 0) and snoc the new record.
    ...

/-- Output-block distribution: marginalize the hidden-state trajectory to keep
only the emitted-symbol second-coordinates of each transition record. -/
def outputDist {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ) : ProbDist (Fin N → A) :=
  -- Pushforward of trajectoryDist along `(s₀, path) ↦ fun i => (path i).2`.
  relabelProb ... (trajectoryDist M N) -- or an explicit pushforward construction

/-- Named simp lemmas lining up with Phase D's `iidDist_apply` flavor: -/
@[simp] lemma trajectoryDist_zero_apply {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (s : S) (f : Fin 0 → (S × A)) :
    trajectoryDist M 0 (s, f) = M.init s := ...

@[simp] lemma trajectoryDist_succ_apply {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ)
    (s₀ : S) (path : Fin (N + 1) → (S × A)) :
    trajectoryDist M (N + 1) (s₀, path) =
      trajectoryDist M N (s₀, fun i => path i.castSucc)
        * M.step (Fin.lastRecState s₀ path) (path (Fin.last N)) := ...

@[simp] lemma outputDist_apply {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ) (w : Fin N → A) :
    outputDist M N w = ∑ s, ∑ path ∈ pathsEmitting w, trajectoryDist M N (s, path) := ...
```

The helper `Fin.lastRecState s₀ path := if N = 0 then s₀ else (path (Fin.last (N-1))).1` extracts the "current" hidden state from a trajectory record (either the initial state or the first coordinate of the last transition record); `pathsEmitting w := {path | ∀ i, (path i).2 = w i}` is the set of state-paths compatible with an output word.

The simplex proofs follow the Phase D `iidDist` pattern: the joint factors as a product of kernel-step masses, sums to 1 by repeated `prob_sum_eq_one`. `trajectoryDist` is built by induction on `N` with `composeProb`-style factorization, threading the initial-state mass through each step; `outputDist` is the `A`-pushforward collapsing the state-pair records to their second coordinates. Budget ≈ 100 lines for both definitions and their `apply` simp lemmas; the earlier 50-line estimate underweighted the sigma-to-product relabeling needed at each induction step.

The `step` kernel's induced state-marginal transition is separately named because Phase E's stationary-distribution construction (Task 2a) iterates it:

```lean
/-- The next-state kernel extracted from the joint transition/emission kernel:
forgets the emitted symbol and keeps only the state marginal. -/
def nextStateKernel {S A : Type} [Fintype S] [Fintype A]
    (step : S → ProbDist (S × A)) (s : S) : ProbDist S :=
  marginalFst (step s)

/-- The one-step state-marginal transition `T : ProbDist S → ProbDist S` used
in the Cesàro construction of a stationary distribution. -/
def nextState {S A : Type} [Fintype S] [Fintype A]
    (step : S → ProbDist (S × A)) (π : ProbDist S) : ProbDist S :=
  composeProb π (nextStateKernel step)
    |>.relabelProb (Equiv.sigmaEquivProd S S).symm |>.marginalSnd
-- or a direct construction; see Task 2a.
```

`nextStateKernel` is the named public export that Task 2a (existence of a stationary distribution) iterates. Phase E's roadmap entry listed it explicitly; surfacing it avoids re-deriving the state-marginal inside each theorem that needs it.

Stationarity:

```lean
/-- `π` is a stationary distribution for the hidden-state chain induced by the step kernel. -/
def IsStationary {S A : Type} [Fintype S] [Fintype A]
    (π : ProbDist S) (step : S → ProbDist (S × A)) : Prop :=
  ∀ s', π s' = ∑ s, π s * ∑ a, (step s) (s', a)

/-- Stationary version of the source: its initial distribution is stationary under its step. -/
def IsStationarySource {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) : Prop := IsStationary M.init M.step

/-- Visible-state Markov source: the emitted symbol records the next state.
This is the theorem-bearing Phase E subclass for the AEP and typical-set work. -/
def IsVisibleMarkov {A : Type} [Fintype A]
    (M : FiniteStateSource A A) : Prop :=
  ∀ s s' a, a ≠ s' → M.step s (s', a) = 0
```

#### 2a. Existence of a stationary distribution

Use the averaged-iterates (Cesàro) construction. Notation: `T : ProbDist S → ProbDist S` is the state-marginal transition (defined above as `nextState`); `T^k π₀` is the iterated push-forward; `π_N := (1/N) * ∑ k ∈ Finset.range N, T^k π₀` is the Cesàro average.

```lean
/-- Cesàro average of `N` iterated one-step transitions starting from `π₀`. -/
def cesaroAverage {S A : Type} [Fintype S] [Fintype A]
    (step : S → ProbDist (S × A)) (π₀ : ProbDist S) (N : ℕ+) : ProbDist S := by
  refine ⟨fun s => (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N : ℕ),
            ((nextState step)^[k] π₀) s, ?_⟩
  -- sum-of-simplex-vectors / positive-scalar closure of the simplex
  ...

/-- Existence of a stationary distribution for any finite-state source: the Cesàro
average of iterated transitions has a convergent subsequence whose limit is fixed. -/
theorem exists_stationary {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) :
    ∃ π : ProbDist S, IsStationary π M.step := ...
```

Proof outline, with the Mathlib lemma names each step will reach for:

1. **Simplex compactness.** The simplex `Δ := {p : S → ℝ | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}` sits inside the product space `S → ℝ` (topologized via `Pi.topologicalSpace`). Bounded-and-closed gives compactness: `isClosed_setOf_sum_eq_one ∩ isClosed_setOf_forall_nonneg` closes the predicate, `Bornology.isBounded_pi` bounds it by `fun _ => 1`, and `IsCompact.of_isClosed_subset` (or, at finite dimension, `Metric.isCompact_iff_isClosed_bounded`) closes it out. `[Fintype S]` ensures `S → ℝ` is finite-dimensional, so `ProperSpace` is automatic.
2. **Cesàro iterates land in the simplex.** Each `T^k π₀` is a `ProbDist S`; convex combinations of simplex points are simplex points (Minkowski convexity on the probability simplex). So the Cesàro sequence `(π_N)` is entirely in `Δ`.
3. **Subsequence extraction.** `IsCompact.tendsto_subseq` (`Mathlib/Topology/Sequences.lean:268`) gives a strictly-monotone `φ : ℕ → ℕ` and a limit `π̄ ∈ Δ` such that `Tendsto (fun N => π_{φ N}) atTop (𝓝 π̄)`.
4. **Cesàro difference vanishes.** Telescoping gives `T (π_N) - π_N = (1/N) · (T^N π₀ - π₀)`. Since `T^N π₀` and `π₀` both lie in `Δ` (bounded), the difference is `O(1/N)` in every coordinate, so `Tendsto (fun N => T (π_N) - π_N) atTop (𝓝 0)` (`tendsto_const_div_atTop_nhds_zero_nat` coordinate-by-coordinate).
5. **Continuity of `T`.** `T` is a finite linear combination of finite sums, hence continuous as a map `Δ → Δ`. Use `Continuous.finset_sum` and `continuous_pi` (both `Mathlib/Topology/Algebra/InfiniteSum/Basic.lean` / `Mathlib/Topology/Constructions.lean`).
6. **Pass to the limit.** Apply `Tendsto.comp` of `T`'s continuity with the subseq limit to get `Tendsto (fun N => T (π_{φ N})) atTop (𝓝 (T π̄))`. Combine with step 4 to conclude `T π̄ = π̄`, i.e. `IsStationary π̄ M.step`.

Budget: simplex compactness ≈ 25 lines; Cesàro iterate well-definedness ≈ 15 lines; subsequence extraction + continuity wire-up ≈ 20 lines; Cesàro-difference telescoping ≈ 20 lines; total ≈ 80 lines (slightly above the roadmap's 50-line estimate, since the simplex closedness predicate needs to be spelled out).

Fallback route if the `Pi.topologicalSpace` / `IsCompact.tendsto_subseq` path hits elaborator friction: do the Bolzano-Weierstrass extraction coordinate-by-coordinate. For each `s : S`, the coordinate projection `π_N s ∈ [0, 1]` is a bounded real sequence, so `tendsto_subseq_of_bounded` (`Mathlib/Topology/Instances/Real.lean`) extracts a convergent subsequence. Diagonalize over the finite `S` via `Fintype.induction_empty_option` or a direct nested extraction. The fallback is ≈ 60 lines and avoids any Pi-type instance search.

Open question for execution: does Mathlib 4.29 supply `IsCompact.tendsto_subseq` cleanly on `S → ℝ` with `[Fintype S]` without elaborator stalls on `ProperSpace`/`SeqCompactSpace` instance inference? If so, take the 80-line path; if the elaborator stalls, use the coordinate-diagonal fallback. Record the resolution in Task 2c's commit message.

#### 2b. Structural constructors: `ofIID` and `ofVisibleMarkov`

Recover Phase D's i.i.d. setting and the classical visible-state Markov chain as `FiniteStateSource` special cases. `ofIID` keeps the shared source infrastructure connected to Phase D. `ofVisibleMarkov` is the theorem-bearing model for the Phase E AEP and typical-set work and provides the concrete target for the two-state chain tests.

```lean
/-- I.i.d. source viewed as a finite-state source with single hidden state `Unit`.
The only distribution on `Unit` is `uniformPNat 1` (Dirac on `()`); the step kernel
pairs that Dirac with the i.i.d. draw from `p`. -/
def ofIID {α : Type} [Fintype α] (p : ProbDist α) : FiniteStateSource Unit α where
  init := relabelProb (Equiv.equivPUnit _).symm (uniformPNat 1)  -- Dirac on `()`
  step _ := prodDist (relabelProb (Equiv.equivPUnit _).symm (uniformPNat 1)) p

/-- Visible-state Markov chain: state and emitted symbol are the same. The step
kernel `K` lifts to a `ProbDist (S × S)` by placing mass `K s s'` on `(s', s')` and
zero elsewhere, so the emitted symbol is exactly the next state. -/
def ofVisibleMarkov {S : Type} [Fintype S] [DecidableEq S]
    (init : ProbDist S) (K : S → ProbDist S) : FiniteStateSource S S where
  init := init
  step s :=
    ⟨fun x : S × S => if x.1 = x.2 then K s x.1 else 0, by
      -- nonnegative + sums to 1 by splitting on the diagonal
      ...⟩
```

Key lemmas:

```lean
lemma outputDist_ofIID {α : Type} [Fintype α] (p : ProbDist α) (N : ℕ) :
    outputDist (ofIID p) N = iidDist p N := by ...

lemma isStationarySource_ofIID {α : Type} [Fintype α] (p : ProbDist α) :
    IsStationarySource (ofIID p) := by ...

lemma isVisibleMarkov_ofVisibleMarkov {A : Type} [Fintype A]
    (init : ProbDist A) (K : A → ProbDist A) :
    IsVisibleMarkov (ofVisibleMarkov init K) := by ...
```

`outputDist_ofIID` is the structural identity that keeps the Phase D APIs reusable inside the shared source infrastructure. The Phase D i.i.d. AEP remains its own theorem; Phase E's AEP upgrade is scoped to the visible-state subclass.

Module docstring follows the Phase D template, emphasizing that `FiniteStateSource` is Shannon's state-space model and that `outputDist` marginalizes the hidden-state trajectory.

</details>

### 3. `entropyRate`, `G`, `F`, and Theorems 3–6 (`Shannon/Entropy/EntropyRate.lean`) — **scoped to Plans 02, 02c, and 03**

This section's content is split across three discrete plans:

- **Plan 02** (`docs/plans/todo/2026-04-23-phase-e-02-theorems-5-6-block-entropy-convergence.md`) covers the definitional scaffolding (`G`, `F`, `outputDistSnoc`, `entropyRate` via `iInf`) together with Theorems 5 (`G_monotone_decreasing`, `G_tendsto_entropyRate`) and 6's generic `F`-identities (`F_eq_NG_sub_prev`, `G_eq_avg_F`, `F_monotone_decreasing`, `F_le_G`, `F_tendsto_entropyRate`). Three commits.
- **Plan 02c** (`docs/plans/done/2026-04-24-phase-e-02c-visible-markov-bridge.md`) delivers the visible-state closed-form bridge `entropyRate_eq_stepAverage_of_visibleMarkov`, originally scoped to Plan 02 Commit C but spun out when the planned `F_1`-based derivation proved incorrect. Implemented 2026-04-24 in this worktree.
- **Plan 03** (`docs/plans/todo/2026-04-23-phase-e-03-theorems-3-4-finite-state-aep.md`) covers the finite-state AEP (Theorem 3 upgrade) and typical-set cardinality / `minCoverFS` (Theorem 4 upgrade) for stationary visible-state Markov sources under positive transitions. Two commits.

The remainder of this section is preserved below as reference material (the original expanded sketches, proof strategies, and Mathlib lemma lists that Plans 02, 02c, and 03 elaborate on).

<details>
<summary>Original Task 3 reference material (pre-split; Plans 02 and 03 supersede)</summary>

Create `Shannon/Entropy/EntropyRate.lean`. Imports: `Shannon.Entropy.FiniteStateSource`.

```lean
/-- Per-symbol block entropy in bits for positive block length:
    `G_N := entropyBits (outputDist M N) / N`. -/
def G {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ+) : ℝ :=
  entropyBits (outputDist M N) / N

/-- The length-`N` output block rewritten as a `(prefix, last)` joint, obtained
    by splitting the `Fin N`-coordinate at its last index via `Fin.snocEquiv`. -/
def outputDistSnoc {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ) :
    ProbDist ((Fin N → A) × A) :=
  -- Pushforward along `Equiv.piFinSuccAbove` at `Fin.last N` (or the equivalent
  -- `(Fin.snocEquiv (fun _ => A))⁻¹`) so the last-coordinate marginalizes
  -- cleanly; concretely, relabel `outputDist M (N + 1)` via
  -- `Fin.snocEquiv (fun _ : Fin (N + 1) => A)`.
  relabelProb (Fin.snocEquiv (fun _ : Fin (N + 1) => A)).symm (outputDist M (N + 1))

/-- Per-symbol conditional entropy in bits: entropy of the `N`-th emitted symbol
    given the preceding `N - 1` emitted symbols. Defined as `condEntropyBits`
    on the factorized output joint from `outputDistSnoc`. For `N = 1` the
    prefix alphabet is `Fin 0 → A` (a singleton), so `F M 1 = G M 1`
    reduces definitionally to the block-0 case. -/
def F {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ+) : ℝ :=
  condEntropyBits (outputDistSnoc M (N - 1))
-- With the `Fin.snocEquiv` convention, `outputDistSnoc M (N - 1)` is the joint
-- `((Fin (N - 1) → A) × A)` distributed as the first `N - 1` symbols paired
-- with the `N`-th. `condEntropyBits` then reads as `H(last | prefix)` in bits.

/-- Helper: the `G`-sequence is antitone (Theorem 5 monotonicity) and bounded
    below by zero (Gibbs nonneg), so `tendsto_atTop_of_antitone` on `ℝ`
    produces a limit. Proved first so that `entropyRate` can be defined as
    `Classical.choose` of this witness without forward-referencing the named
    convergence theorem. -/
theorem G_converges {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) :
    ∃ L : ℝ, Tendsto (fun N : ℕ+ => G M N) atTop (𝓝 L) := by
  -- Apply `tendsto_atTop_of_antitone`
  -- (Mathlib/Topology/Order/MonotoneConvergence.lean:212) to the antitone
  -- `G M` (Theorem 5 monotonicity) with the `BddBelow` witness
  -- `0 ≤ G M N` (from `entropyBits_nonneg` divided by `(N : ℝ) > 0`).
  ...

/-- Entropy rate in bits: the stationary `G`-limit. `F_tendsto_entropyRate` later
    proves this is also the `F`-limit. -/
noncomputable def entropyRate {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) : ℝ :=
  Classical.choose (G_converges M hπ)

/-- Visible-state closed form: for a stationary visible-state Markov source, the
    generic entropy rate agrees with the one-step stationary average. -/
theorem entropyRate_eq_stepAverage_of_visibleMarkov {A : Type} [Fintype A]
    (M : FiniteStateSource A A) (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) :
    entropyRate M hπ = ∑ s, M.init s * entropyBits (marginalSnd (M.step s)) := ...
```

**Definition strategy for `F` (`F_N` as a conditional entropy, not as an algebraic rearrangement).** Phase E takes `F_N := H(X_N | X_1, …, X_{N-1})` as Shannon states it, computed as `condEntropyBits` on the factorized joint built from `outputDist M N` by splitting the last coordinate. The algebraic identity `F_N = N · G_N - (N - 1) · G_{N-1}` is then a *theorem* (`F_eq_NG_sub_prev`) derived from the block-level chain rule, not the definition. Consequences: `F_le_G` reduces directly to "conditioning reduces entropy" via `condEntropy_le_entropyNat` lifted to bits; `F_monotone_decreasing` uses stationarity to shift the conditioning window; `F_eq_NG_sub_prev` is a chain-rule rearrangement.

The alternative algebraic definition `F_N := N · G_N - (N - 1) · G_{N-1}` would make `F_eq_NG_sub_prev` definitional but would require reworking `F_le_G` into a block-entropy inequality (`entropyBits (outputDist M N) - entropyBits (outputDist M (N - 1)) ≤ entropyBits (outputDist M 1)`) that is messier and less faithful to Shannon's text. Phase E takes the conditional-entropy route.

#### 3a. Theorem 5 (G_N convergence)

```lean
/-- Theorem 5 (monotone decrease). `G_{N+1} ≤ G_N` under stationarity. -/
theorem G_monotone_decreasing {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) (N : ℕ+) :
    G M (N + 1) ≤ G M N := ...

/-- Theorem 5 (limit). `G_N → entropyRate M hπ` as `N → ∞`. -/
theorem G_tendsto_entropyRate {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) :
    Tendsto (fun N : ℕ+ => G M N) atTop (𝓝 (entropyRate M hπ)) := ...
```

Proof strategy for monotonicity: the per-symbol entropy of an `(N + 1)`-block decomposes by the chain rule into the entropy of the first `N` symbols plus the conditional entropy of the last symbol. Since `F` is defined from the output-block law itself, this is a generic stationary-process argument and does not need a visible-state hypothesis. Divide by `N + 1` to get `G_{N+1} ≤ G_N`. Budget ≈ 60 lines.

Limit: `G_N` is monotone decreasing and bounded below by zero (Gibbs nonnegativity), so `G_converges` produces an existential limit witness; `entropyRate` is `Classical.choose` of that witness, and `G_tendsto_entropyRate` is `Classical.choose_spec`. This ordering (`G_converges` first, then define `entropyRate`, then the named convergence theorem) avoids any forward-reference from the definition to its own convergence theorem. The visible-state closed form is proved separately as `entropyRate_eq_stepAverage_of_visibleMarkov`. Budget ≈ 40 lines.

#### 3b. Theorem 6 (F_N identities)

```lean
/-- Theorem 6 (algebraic identity). `F_N = N · G_N - (N - 1) · G_{N-1}`. -/
theorem F_eq_NG_sub_prev {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ+) :
    F M N = N * G M N - (N - 1) * G M (N - 1) := ...

/-- Theorem 6 (averaging identity). `G_N = (1/N) · ∑ n ∈ Finset.range N, F (n + 1)`. -/
theorem G_eq_avg_F {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (N : ℕ+) :
    G M N = (1 / N) * ∑ n ∈ Finset.range N, F M (n + 1) := ...

/-- Theorem 6 (bound). `F_N ≤ G_N`. -/
theorem F_le_G {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) (N : ℕ+) :
    F M N ≤ G M N := ...

/-- Theorem 6 (monotonicity). `F_{N+1} ≤ F_N`. -/
theorem F_monotone_decreasing {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) (N : ℕ+) :
    F M (N + 1) ≤ F M N := ...

/-- Theorem 6 (limit). `F_N → entropyRate M hπ`. -/
theorem F_tendsto_entropyRate {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) :
    Tendsto (fun N : ℕ+ => F M N) atTop (𝓝 (entropyRate M hπ)) := ...
```

Proof strategy:

- `F_eq_NG_sub_prev` follows directly from the chain rule on joint distributions applied to the output block: `entropyBits (outputDist M N) = entropyBits (outputDist M (N - 1)) + F_N`. Rearrange and divide.
- `G_eq_avg_F` is the telescoping sum of `F_eq_NG_sub_prev`: `N · G_N = ∑ n ∈ Finset.range N, F (n + 1)`.
- `F_le_G` is the "conditioning reduces entropy" step; Phase C's `condEntropy_le_entropyNat` (lifted to bits) applies fiberwise.
- `F_monotone_decreasing` combines stationarity with `F_le_G`: the future-given-past conditional entropy cannot increase under stationarity.
- `F_tendsto_entropyRate` is a squeeze: by `G_eq_avg_F` and `G_tendsto_entropyRate`, the Cesàro average of `F_n` tends to the entropy rate, and since `F_n` is monotone decreasing it converges to the same limit.

Budget collectively ≈ 200 lines. This is the largest single commit of Phase E (Theorems 5 and 6 are one commit).

#### 3c. Theorem 3 upgrade: finite-state AEP (`aep_finiteState`)

The centerpiece of Phase E's Tasks 3 and 4. This is where Phase E narrows from general hidden-state sources to the visible-state Markov subclass.

```lean
/-- Visible-state transition kernel has positive diagonal support entries everywhere:
    `∀ s s', 0 < M.step s (s', s')`. Combined with `IsVisibleMarkov`, this is exactly
    positivity of the underlying Markov transition matrix. -/
def HasPositiveTransitions {A : Type} [Fintype A]
    (M : FiniteStateSource A A) : Prop :=
  ∀ s s', 0 < M.step s (s', s')

/-- Shannon's Theorem 3, finite-state-source form for the visible-state subclass:
under stationarity, visibility, and positive transitions, for every `ε, δ > 0`
there is `N₀` such that for all `N ≥ N₀` the output-block typical set carries
mass at least `1 - δ`. -/
theorem aep_finiteState {A : Type} [Fintype A]
    (M : FiniteStateSource A A)
    (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (hpos : HasPositiveTransitions M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ+, ∀ N ≥ N₀,
      (1 - δ : ℝ) ≤ ∑ x ∈ typicalSetFS M hπ N ε, (outputDist M N) x := ...
```

where `typicalSetFS M N ε` is the base-2 `ε`-shell around the entropy rate:

```lean
def typicalSetFS {S A : Type} [Fintype S] [Fintype A]
    (M : FiniteStateSource S A) (hπ : IsStationarySource M) (N : ℕ+) (ε : ℝ) : Finset (Fin N → A) :=
  Finset.univ.filter fun x =>
    (0 < (outputDist M N) x) ∧
    |(-(Real.logb 2 ((outputDist M N) x))) / N - entropyRate M hπ| < ε
```

Note the support conjunct uses `0 < (outputDist M N) x` directly (simpler than Phase D's per-coordinate condition), matching the Phase D review observation that the support restriction is chiefly a mass-zero sink.

Proof route: visibility turns output words into state paths, so `log p(B_N)` really is a sum of one-step visible-transition terms:

```text
log p(x_0, …, x_{N-1}) = log M.init(x_0) + ∑_{k=0}^{N-2} log M.step(x_k)(x_{k+1}, x_{k+1}).
```

Take expectations under the output-block law. The initial-state term contributes only `O(1/N)`. Each one-step term contributes the stationary average `-∑ s, π s · entropyBits (marginalSnd (M.step s))`, which is identified with `entropyRate M hπ` by `entropyRate_eq_stepAverage_of_visibleMarkov`.

**Primary proof route: convergence in probability via `G_N → H` and a Markov-inequality tail bound.** The AEP statement is `P(|sample mean − H| ≥ ε) → 0`, which is exactly convergence in probability of the sample mean `Y_N := (−log₂ p(B_N)) / N` to `entropyRate M hπ`. Under positive transitions, the summands are uniformly bounded by `|log₂ c|` where `c := min_{s,s'} M.step s (s', s') > 0`, so the sample mean stays in a compact interval and tightness is automatic.

Step-by-step, with Mathlib lemma names:

1. **Pointwise identity.** Under visibility, `log₂ (outputDist M N w) = log₂ π(w 0) + ∑_{k=0}^{N-2} log₂ M.step (w k) (w (k+1), w (k+1))`. State as `outputDist_logb_eq_sum_visibleMarkov` (private helper). Proof uses `isVisibleMarkov_ofVisibleMarkov` and the induction on `N` from `trajectoryDist_succ_apply`.
2. **Expected value of `Y_N` is `G M N`.** Taking the expectation termwise, `E_{w ∼ outputDist M N}[Y_N] = entropyBits (outputDist M N) / N = G M N`. Closed by `entropyBits_eq_sum_negMulLog` (from `Bits.lean`) combined with Step 1.
3. **Uniform boundedness.** Define `logCmin := −log₂ c > 0`. Each summand `−log₂ M.step (x_k) (x_{k+1}, x_{k+1})` is in `[0, logCmin]` since `M.step (...) ∈ [c, 1]`. So `Y_N ∈ [0, logCmin]` for every `N` and every output word in the support. This gives a deterministic `|Y_N − E[Y_N]| ≤ logCmin` a.s. bound — a one-liner via `abs_sub_le_of_le_of_le`.
4. **Mean convergence.** `E[Y_N] = G M N → entropyRate M hπ` by Theorem 5 (`G_tendsto_entropyRate`).
5. **Markov / tightness tail.** For `ε > 0` and `N` large enough that `|G M N − entropyRate M hπ| < ε / 2`, decompose:

   ```text
   P(|Y_N − entropyRate M hπ| ≥ ε)
     ≤ P(|Y_N − E[Y_N]| ≥ ε / 2)           -- triangle
     ≤ ε / 2 · 1_{logCmin ≥ ε / 2} + 0 · 1_{logCmin < ε / 2}
   ```

   …but the deterministic bound Step 3 does *not* directly imply `P(|Y_N − E[Y_N]| ≥ ε / 2) → 0`. So Step 3 alone is insufficient; we additionally need *either* a variance bound (which pulls Chebyshev back in as a sub-argument) *or* a direct Cesàro-style in-probability argument. Phase E takes the latter:

   **Cesàro-in-probability via `G_eq_avg_F` + `F_tendsto_entropyRate`.** The key insight is that `Y_N = (1/N) · ∑_{k=0}^{N-1} Z_k` for centered-around-stationarity summands `Z_k` whose conditional means under the chain are exactly the `F_k` sequence. Theorem 6's `F_tendsto_entropyRate` combined with the Cesàro-in-probability lemma (`Filter.Tendsto.cesaro` or a direct `Finset.range`-sum argument) gives `Y_N → entropyRate M hπ` in probability under the output-block law.

   Concretely, invoke the bounded-convergence theorem: since the `Z_k` are uniformly bounded (Step 3) and converge in mean under stationarity (`condEntropyBits`-valued, from the `F` definition via `Fin.snocEquiv`), the Cesàro average converges both in mean and in probability (`MeasureTheory.integral_tendsto_of_tendsto_of_bounded` on the bounded-convergence side, plus `ProbabilityTheory.tendsto_of_tendsto_and_tight` on the probability side).

6. **Conclude.** `P(|Y_N − entropyRate M hπ| < ε) → 1` means the typical-set mass under `outputDist M N` tends to `1`, so for every `δ > 0` there is `N₀` with typical-set mass `≥ 1 − δ` for `N ≥ N₀`. That is the statement of `aep_finiteState`.

Budget: ≈ 120–180 lines. Step 5 is the core of the argument and is the most likely place to need backup if the `Cesàro` lemma is absent from Mathlib 4.29 in usable form; a direct `ε/N` argument via `Finset.range_succ` on the cumulative deviation is a 40-line fallback.

**Fallback if the in-probability argument resists formalization: variance-Chebyshev.** Keep the positive-transitions hypothesis, bound the centered summands by `|log c|`, use geometric mixing to get `Var(sum) = O(N)`, and close via Chebyshev as in Phase D's i.i.d. AEP. This buys an explicit rate but costs a mixing-time lemma that is the engineering bottleneck of Phase E. Budget ≈ 250 lines if this route is taken, and likely pulls in a Doeblin-contraction helper in `Shannon/Entropy/MixingBounds.lean` (see the Open Questions block).

Pick the in-probability route first; fall back to variance-Chebyshev only if Markov + tightness runs into a concrete obstruction (e.g., the Cesàro-in-probability step needs a mixing argument that is no simpler than the variance-scaling argument it was meant to replace). Record the resolution in Task 3c's commit message.

#### 3d. Theorem 4 upgrade: typical-set cardinality and `minCover_finiteState`

Direct analogs of Phase D's `typicalSet_iidDist_card_le`, `typicalSet_iidDist_card_ge`, and `tendsto_logb_minCover_iid`:

```lean
theorem typicalSet_finiteState_card_le {A : Type} [Fintype A]
    (M : FiniteStateSource A A)
    (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (hpos : HasPositiveTransitions M)
    (N : ℕ+) (ε : ℝ) :
    (typicalSetFS M hπ N ε).card ≤ (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ + ε)) := ...

theorem typicalSet_finiteState_card_ge {A : Type} [Fintype A]
    (M : FiniteStateSource A A)
    (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (hpos : HasPositiveTransitions M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ+, ∀ N ≥ N₀,
      (1 - δ) * (2 : ℝ) ^ ((N : ℝ) * (entropyRate M hπ - ε)) ≤ (typicalSetFS M hπ N ε).card := ...

def minCoverFS {S A : Type} [Fintype S] [Fintype A] [DecidableEq A]
    (M : FiniteStateSource S A) (N : ℕ+) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) : ℕ := ...

theorem tendsto_logb_minCover_finiteState {A : Type} [Fintype A] [DecidableEq A]
    (M : FiniteStateSource A A)
    (hπ : IsStationarySource M) (hvis : IsVisibleMarkov M) (hpos : HasPositiveTransitions M)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun N : ℕ+ => Real.logb 2 ((minCoverFS M N q hq₀ hq₁ : ℝ)) / N)
      atTop (𝓝 (entropyRate M hπ)) := ...
```

These are direct ports of Phase D's proofs inside the visible-state subclass: the cardinality bounds use the pointwise mass / typical set bounds; the `minCover` tendsto uses AEP + pointwise bounds combined with `typicalSet_finiteState_card_le`. The proofs are structurally identical to Phase D's once the visible-state block-probability identity is in place and should port in ≈ 150 lines.

Roadmap sync: after this task lands, update the transcription cross-references to mark Theorems 3 and 4 as complete (no longer "i.i.d. case") with both the Phase D and Phase E entries kept, Phase E as the primary.

</details>

### 4. Transducer (`Shannon/Entropy/Transducer.lean`, Theorem 7) — **scoped to Plan 04**

Scoped entirely to `docs/plans/todo/2026-04-23-phase-e-04-theorem-7-transducer-dpi.md` (Plan 04). That plan delivers `FiniteStateTransducer`, `blockMap`, `compose`, `IsNonSingular`, `G_compose_le`, `entropyRate_compose_le`, and `entropyRate_compose_eq_of_nonSingular` in two commits, plus the `ShannonTest/Entropy/Transducer.lean` test mirror including the merging-transducer strict-inequality example.

The remainder of this section is preserved below as reference material.

<details>
<summary>Original Task 4 reference material (pre-split; Plan 04 supersedes)</summary>

Create `Shannon/Entropy/Transducer.lean`. Imports: `Shannon.Entropy.EntropyRate`.

```lean
namespace Shannon

/-- A deterministic finite-state transducer with fixed initial state. It does not inject
independent randomness; the only randomness in the output process comes from the source. -/
structure FiniteStateTransducer (T A B : Type) [Fintype T] [Fintype A] [Fintype B] where
  init : T
  step : T → A → (T × B)

/-- Composition: driving a transducer by a source gives a new finite-state source
on the product state space, emitting the transducer's output alphabet. The composed
initial distribution places all of its `T`-coordinate mass on `tr.init`; the composed
step kernel runs one source step, then deterministically applies the transducer
update to get the new `(S × T)` state together with the emitted `B` symbol. -/
def compose {S A : Type} [Fintype S] [Fintype A]
    {T B : Type} [Fintype T] [Fintype B] [DecidableEq T]
    (M : FiniteStateSource S A) (tr : FiniteStateTransducer T A B) :
    FiniteStateSource (S × T) B where
  init :=
    -- source marginal `M.init` paired with a Dirac at `tr.init`:
    prodDist M.init ⟨fun t => if t = tr.init then 1 else 0, by ...⟩
  step := fun ⟨s, t⟩ => by
    -- draw `(s', a) ← M.step s`, then apply `(t', b) := tr.step t a`
    -- deterministically and emit `((s', t'), b)`.
    refine ⟨fun x : (S × T) × B => ?_, ?_⟩
    · -- joint mass: sum over the input symbol a that maps to x.2 via tr.step t
      exact ∑ a : A, if tr.step t a = (x.1.2, x.2)
              then (M.step s) (x.1.1, a) else 0
    · ...  -- nonneg + sums to 1 by splitting on the transducer image

/-- Deterministic block map induced by running the transducer on an input word
starting from the fixed initial transducer state. -/
def blockMap {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    (tr : FiniteStateTransducer T A B) (N : ℕ+) : (Fin N → A) → (Fin N → B) :=
  -- Run the transducer from `tr.init`, emitting one symbol per input symbol.
  fun w i =>
    (Fin.foldl (N : ℕ) (fun p a => let (t', b) := tr.step p.1 a; (t', b))
      (tr.init, default) (fun j => w ⟨j, by omega⟩)).2
-- Cleaner presentation uses an auxiliary `runFrom : T → (Fin N → A) → (Fin N → (T × B))`
-- that records the full transducer trajectory; `blockMap` is its second-coordinate
-- projection. The recorded trajectory is also what `IsNonSingular` quantifies over.

/-- Per-block entropy cannot increase under a deterministic transducer. -/
theorem G_compose_le {S A : Type} [Fintype S] [Fintype A]
    {T B : Type} [Fintype T] [Fintype B]
    (M : FiniteStateSource S A) (tr : FiniteStateTransducer T A B) (N : ℕ+) :
    G (compose M tr) N ≤ G M N := ...

/-- Theorem 7 (DPI form): the output entropy rate does not exceed the input entropy rate. -/
theorem entropyRate_compose_le {S A : Type} [Fintype S] [Fintype A]
    {T B : Type} [Fintype T] [Fintype B]
    (M : FiniteStateSource S A) (hM : IsStationarySource M)
    (tr : FiniteStateTransducer T A B) (hcompose : IsStationarySource (compose M tr)) :
    entropyRate (compose M tr) hcompose ≤ entropyRate M hM := ...

/-- Non-singular transducer: the output trajectory determines the input trajectory. -/
def IsNonSingular {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    (tr : FiniteStateTransducer T A B) : Prop := ...

/-- Theorem 7 (equality case): for a non-singular transducer, the output entropy rate
    equals the input entropy rate. -/
theorem entropyRate_compose_eq_of_nonSingular {S A : Type} [Fintype S] [Fintype A]
    {T B : Type} [Fintype T] [Fintype B]
    (M : FiniteStateSource S A) (hM : IsStationarySource M)
    (tr : FiniteStateTransducer T A B)
    (htr : IsNonSingular tr) (hcompose : IsStationarySource (compose M tr)) :
    entropyRate (compose M tr) hcompose = entropyRate M hM := ...
```

Proof strategy:

- `compose` builds the product state space `(S × T)` and combines the source step with the deterministic transducer update. The hidden-state chain evolves jointly, and the emitted symbol is just the transducer's output.
- `blockMap` runs the transducer with fixed initial state across an input word, producing an output word of the same length.
- `G_compose_le` is the real heart of Theorem 7: for every block length, the output-block law is the deterministic pushforward of the input-block law, so block entropy cannot increase.
- `entropyRate_compose_le` follows by taking the Theorem 5 limit of `G` on both the input and composed sources. The fixed initial transducer state contributes only a boundary effect and no extra entropy.
- Non-singularity means the block map is injective on the support of the input law, so the deterministic pushforward preserves entropy blockwise and hence preserves entropy rate.

Budget ≈ 200 lines total for this module.

</details>

### 5. Testing

Four new test files mirror the per-symbol discipline from Phase D. Each test file lands with its matching library module: Tasks 5a and 5b shipped alongside the library commits for Tasks 1 and 2; Tasks 5c and 5d ride Plans 02-03 and Plan 04 respectively. The status notes per sub-task below reflect this distribution.

#### 5a. `ShannonTest/Entropy/ProbDistMeasure.lean` — **shipped 2026-04-22**

`example`-based regression tests for every exported symbol in `Shannon/Entropy/ProbDistMeasure.lean`. Concrete tests on `uniformPNat 2`: `probDistToPMF (uniformPNat 2)`, integral / variance agreement. These rehydrate the Phase D adapters as public lemmas; the test file serves both as a regression for the hoisted helper and as documentation of the expected API.

#### 5b. `ShannonTest/Entropy/FiniteStateSource.lean` — **partially shipped 2026-04-22; existential smoke test rides Plan 01**

Structural mirrors, the two-state `stationaryTestChain`/`exploratoryTestChain` fixtures, `testChainStep`, and `stationaryTestDist` all landed in commit `de0a5ce`. Plan 01 extends the file with an existential smoke test on `exists_stationary exploratoryTestChain`.

The sketch below documents the full expected shape of the test file for reference.

Per-symbol mirrors plus concrete tests on the plan's two-state example. Build:

```lean
/-- Two-state transition matrix `[[0.8, 0.2], [0.4, 0.6]]` as a visible Markov
transition kernel. Row `s = 0`: `P(s' = 0) = 0.8`, `P(s' = 1) = 0.2`. Row `s = 1`:
`P(s' = 0) = 0.4`, `P(s' = 1) = 0.6`. -/
def testChainStep : Fin 2 → ProbDist (Fin 2) := fun s =>
  ⟨fun s' => match s, s' with
    | 0, 0 => 4 / 5     -- 0.8
    | 0, 1 => 1 / 5     -- 0.2
    | 1, 0 => 2 / 5     -- 0.4
    | 1, 1 => 3 / 5,    -- 0.6
  by
    constructor
    · intro s'; match s, s' with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => norm_num
    · match s with | 0 | 1 => simp [Fin.sum_univ_two]; norm_num⟩

/-- The stationary distribution of `testChainStep`: solving π · P = π gives
`π 0 = 2/3`, `π 1 = 1/3`. Derivation: stationarity says
`π 0 = 0.8 · π 0 + 0.4 · π 1`, which simplifies to `0.2 · π 0 = 0.4 · π 1`,
or `π 0 = 2 · π 1`. Combined with `π 0 + π 1 = 1`, this gives
`π 0 = 2/3` and `π 1 = 1/3`. -/
def stationaryTestDist : ProbDist (Fin 2) :=
  ⟨fun s => match s with | 0 => 2 / 3 | 1 => 1 / 3, by
    constructor
    · intro s; match s with | 0 | 1 => norm_num
    · simp [Fin.sum_univ_two]; norm_num⟩

/-- The Phase E test target: a stationary visible-state Markov chain with the
entropy rate `(2/3) · h₂(0.8) + (1/3) · h₂(0.4) ≈ 0.80` bits/symbol. -/
def stationaryTestChain : FiniteStateSource (Fin 2) (Fin 2) :=
  ofVisibleMarkov (init := stationaryTestDist) (K := testChainStep)

/-- An exploratory non-stationary version (uniform initial) used as a
test target for `exists_stationary`: verifies that the Cesàro construction
terminates on a non-trivial input. -/
def exploratoryTestChain : FiniteStateSource (Fin 2) (Fin 2) :=
  ofVisibleMarkov (init := uniformPNat 2) (K := testChainStep)
```

Verify:

1. `stationaryTestChain` and `exploratoryTestChain` are valid sources (simplex). Established by `match`-exhaustion and `norm_num` inside the constructors.
2. `IsStationarySource stationaryTestChain`: the stationary constraint `π · P = π` with `π = (2/3, 1/3)` and `P` the row-stochastic matrix above checks pointwise by `decide` or `norm_num` on each of the two components.
3. `outputDist stationaryTestChain 1 = stationaryTestDist` (single-symbol marginal) and `outputDist stationaryTestChain 2` matches the hand-computed joint over `Fin 2 × Fin 2`: `P(00) = (2/3)·(4/5)`, `P(01) = (2/3)·(1/5)`, `P(10) = (1/3)·(2/5)`, `P(11) = (1/3)·(3/5)`.
4. `exists_stationary exploratoryTestChain` produces a witness; pattern-match on the witness, confirm `∃ π : ProbDist (Fin 2), IsStationary π exploratoryTestChain.step` by destructing the existential. The specific concrete witness does not matter for this test — the point is that the definition elaborates and the `IsStationary` verification closes under the witness.

#### 5c. `ShannonTest/Entropy/EntropyRate.lean` — **rides Plans 02 and 03**

Per-symbol mirrors. Concrete tests:

1. `entropyRate stationaryTestChain hπ = (2/3) · h₂(0.8) + (1/3) · h₂(0.4) ≈ 0.80`, and `entropyRate_eq_stepAverage_of_visibleMarkov` closes on the same fixture.
2. `G stationaryTestChain 1`, `G stationaryTestChain 2`, `G stationaryTestChain 3`, `G stationaryTestChain 4` evaluated against hand-computed values; check that `G stationaryTestChain (N + 1) ≤ G stationaryTestChain N` via `G_monotone_decreasing`.
3. `F stationaryTestChain 1`, `F stationaryTestChain 2`, `F stationaryTestChain 3`, `F stationaryTestChain 4` against hand-computed values; verify `F stationaryTestChain N ≤ G stationaryTestChain N` via `F_le_G`.
4. Verify the algebraic identities `F_eq_NG_sub_prev` and `G_eq_avg_F` at `N = 3` numerically.
5. `aep_finiteState stationaryTestChain hπ hvis hpos (hε := by norm_num) (hδ := by norm_num)` on `ε = 0.1`, `δ = 0.01` produces an `N₀`; sanity-check (existential smoke test).
6. `typicalSet_finiteState_card_le stationaryTestChain hπ hvis hpos 4 0.1` evaluated numerically on the same stationary visible-state fixture.

Additional i.i.d. round-trip tests via `ofIID`:

```lean
example (p : ProbDist (Fin 2)) :
    outputDist (ofIID p) 3 = iidDist p 3 := outputDist_ofIID p 3
```

These act as regression tests that the finite-state machinery still subsumes Phase D at the source-constructor level, even though the Phase E AEP upgrade itself is scoped to the visible-state subclass.

#### 5d. `ShannonTest/Entropy/Transducer.lean` — **rides Plan 04**

Per-symbol mirrors plus a deterministic merging-transducer example:

```lean
/-- Merging transducer: stateless (`Unit`), reads `Fin 4`, emits `Fin 2` by the
2-to-1 quotient `a ↦ if a < 2 then 0 else 1`. Deterministic and *singular*
(the map `Fin 4 → Fin 2` is not injective), so Theorem 7 predicts strict
entropy-rate decrease when the input has any symbol-level variability. -/
def testMergingTransducer : FiniteStateTransducer Unit (Fin 4) (Fin 2) where
  init := ()
  step _ a := ((), if (a : ℕ) < 2 then (0 : Fin 2) else 1)

example : ¬ IsNonSingular testMergingTransducer := by
  -- Witness: input `0` and input `1` both emit output `0`, so the block map
  -- is not injective on length-1 words.
  intro h
  have : testMergingTransducer.step () 0 = testMergingTransducer.step () 1 := by decide
  exact absurd (h.injective ... this) (by decide)

-- Entropy rate strictly decreases when fed by a uniform source on Fin 4:
-- input is i.i.d. uniform on Fin 4 (rate = log₂ 4 = 2 bits/symbol).
-- Pushforward of uniform under a surjective 2-to-1 map is uniform
-- (here on Fin 2), and i.i.d. pushforward of i.i.d. is i.i.d., so the output
-- is i.i.d. uniform on Fin 2 (rate = log₂ 2 = 1 bit/symbol).
example
    (hcompose : IsStationarySource
      (compose (ofIID (uniformPNat 4)) testMergingTransducer))
    (hiid : IsStationarySource (ofIID (uniformPNat 4))) :
    entropyRate (compose (ofIID (uniformPNat 4)) testMergingTransducer) hcompose
      < entropyRate (ofIID (uniformPNat 4)) hiid := by
  -- reduce to `1 < 2` via `entropyRate_ofIID` bridge (tests an expected
  -- library bridge `entropyRate (ofIID p) ? = entropyBits p`; if the bridge
  -- is not yet named, prove the two concrete values via the step-average
  -- closed form instead).
  ...
```

Aggregator update: add `import ShannonTest.Entropy.ProbDistMeasure`, `import ShannonTest.Entropy.FiniteStateSource`, `import ShannonTest.Entropy.EntropyRate`, `import ShannonTest.Entropy.Transducer` to `ShannonTest/Entropy.lean`.

Skill compliance: run the `write-lean-tests` skill before writing each test file.

### 6. Verso book chapters

Four new chapters, wired into `Book.lean` in order after `IIDAndAEP`:

#### 6a. `Book/FiniteStateSources.lean`

Sections: "Shannon's State-Space Model", "The `FiniteStateSource` Structure", "Stationary Distributions and Their Existence", "Recovering the I.i.d. Case", "The Two-State Example".

Discuss Shannon's motivation for introducing hidden states (English text, written text with spelling dependencies), the `FiniteStateSource` Lean structure, stationarity, and the Cesàro-averaging existence argument. Explain explicitly that Phase E uses the general hidden-state structure for infrastructure, but the AEP chapter specializes to the visible-state subclass. Tie back to `Book/IIDAndAEP.lean` via the `ofIID` constructor. Include the two-state `[[0.8, 0.2], [0.4, 0.6]]` chain as a running example whose stationary distribution is `(2/3, 1/3)`.

#### 6b. `Book/FiniteStateAEP.lean`

Sections: "The Entropy Rate", "The Finite-State Typical Set", "Theorem 3: The Finite-State AEP", "Theorem 4: Counting Revisited", "Positive-Transitions Assumption".

Walk through the visible-state entropy-rate formula, the mixing-time argument, and the Theorem 3 and 4 statements. Explicitly discuss the scope cut from general hidden-state sources to visible-state Markov sources, and explain the positive-transitions hypothesis: why it is stronger than irreducibility + aperiodicity, why Phase E uses it, and what the hidden-state / non-mixing generalization would need (a pointer forward to Phase F).

#### 6c. `Book/PerSymbolEntropy.lean`

Sections: "Block Entropy `G_N`", "Conditional Entropy `F_N`", "Theorem 5: G_N Convergence", "Theorem 6: Algebraic Identities and F_N Convergence", "The `G_N` / `F_N` Gap".

Walk through the generic output-process definitions of `G_N` and `F_N` and the proofs of Theorems 5 and 6. Include a numerical worked example: compute `G_1, G_2, G_3, G_4` and `F_1, F_2, F_3, F_4` for the two-state chain and graph them (as a prose table, no Lean identifiers needed) as they both approach the entropy rate `≈ 0.80` bits/symbol.

#### 6d. `Book/DataProcessing.lean`

Sections: "Finite-State Transducers", "Product State Spaces", "Theorem 7: The Data-Processing Inequality for Transducers", "Non-Singular Transducers and Equality", "Relation to the Information-Form DPI".

Walk through the deterministic transducer model, the composition construction, and Theorem 7. Explicitly note why Phase E forbids independent transducer randomness: randomness injected by the machine itself would trivially violate the intended inequality. Tie back to `Book/RelativeEntropy.lean` (Phase C's information-form DPI via `mutualInfo_kernelPushforward_le`) and explain that the transducer form of the DPI is *different* from the information form (not a restatement): it is a claim about entropy rates of composite sources, not about mutual information between random variables.

#### 6e. `Book/Conclusion.lean`

Sections: "What Has Been Formalized", "What Has Not (Phase F)", "Next Steps".

Summarize the scope covered by the formalization. Explicit Phase F list:

- Continuous / differential entropy (Sections 17+ of Shannon's paper)
- Discrete memoryless channel capacity
- Noisy channel coding theorem (Section 13)
- Source coding theorem for the noiseless channel (Section 9, going beyond the AEP)
- Ergodic AEP in the general irreducible aperiodic case (not assumed positive-transitions)
- Theorems 3 and 4 for fully hidden-state output processes

Each Phase F item gets a one-paragraph note on why it is a separate project.

Book.lean ordering (after this phase):

```
{include 0 Book.Introduction}
{include 0 Book.AxiomaticEntropy}
{include 0 Book.Properties}
{include 0 Book.Logarithm}
{include 0 Book.MutualInformation}
{include 0 Book.RelativeEntropy}
{include 0 Book.FanoInequality}
{include 0 Book.IIDAndAEP}
{include 0 Book.FiniteStateSources}
{include 0 Book.FiniteStateAEP}
{include 0 Book.PerSymbolEntropy}
{include 0 Book.DataProcessing}
{include 0 Book.Conclusion}
{include 0 Book.Bibliography}
```

Update `Book/IIDAndAEP.lean` to mark itself as the "warm-up i.i.d. case" in its last section; upgrade the prose forward pointer to a real cross-reference to `Book.FiniteStateAEP`.

Update the `Book/Introduction.lean` reading-order list to include the four new chapters and `Conclusion`.

### 7. Facade, transcription, documentation, roadmap sync

- `Shannon/Entropy.lean`: add `import Shannon.Entropy.ProbDistMeasure`, `import Shannon.Entropy.FiniteStateSource`, `import Shannon.Entropy.EntropyRate`, `import Shannon.Entropy.Transducer`. Update the public-API bullet list:

  ```text
  - finite-state sources: `FiniteStateSource`, `outputDist`, `IsStationary`, `exists_stationary`
  - entropy rate: `entropyRate`, `G`, `F`, `G_converges`, `G_tendsto_entropyRate`, `F_tendsto_entropyRate`
  - finite-state AEP: `aep_finiteState`, `typicalSet_finiteState_card_le`, `tendsto_logb_minCover_finiteState`
  - transducer DPI: `compose`, `entropyRate_compose_le`, `entropyRate_compose_eq_of_nonSingular`
  ```

  Add a Phase E row to the module-chain DAG:

  ```text
  Phase E layer:
  - `{Joint, Bits, AEP} → ProbDistMeasure → FiniteStateSource → EntropyRate → Transducer`
  ```

- `references/shannon1948-transcription.md`: update the existing Theorem 3 and Theorem 4 cross-references to point at the Phase E statements (keep the Phase D entries as "i.i.d. special case"), and add new entries for Theorems 5, 6, 7:

  ```text
  - **Theorem 5** (G_N convergence): `G_monotone_decreasing`, `G_tendsto_entropyRate` in `Shannon/Entropy/EntropyRate.lean`
  - **Theorem 6** (F_N identities): `F_eq_NG_sub_prev`, `G_eq_avg_F`, `F_le_G`, `F_monotone_decreasing`, `F_tendsto_entropyRate` in `Shannon/Entropy/EntropyRate.lean`
  - **Theorem 7** (transducer DPI): `entropyRate_compose_le`, `entropyRate_compose_eq_of_nonSingular` in `Shannon/Entropy/Transducer.lean`
  ```

- `AGENTS.md` / `CLAUDE.md` (symlink): module-layout entries for `ProbDistMeasure`, `FiniteStateSource`, `EntropyRate`, `Transducer`. Extend the Phase C / D paragraph with the Phase E public API (entropy rate, `G_N` / `F_N`, finite-state AEP, transducer DPI).

- `docs/plans/todo/2026-04-14-shannon-proofs-roadmap.md`: update the status line to mark Phase E shipped; resolve the Phase E open question about stationary-distribution construction in the "Cesàro averaging, not Brouwer" direction; note the positive-transitions scoping decision. Move this plan file from `docs/plans/todo/` to `docs/plans/done/` once the branch merges.

- `cspell-words.txt`: run `make lint-spelling` on the landed branch and add anything flagged. Existing entries already cover `Brouwer`, `Cesaro`, `Cesàro`, `entropyrate`, `ergodicity`, `finitestate`, and `nonsingular`. Likely genuinely new: `ergodic` (the bare stem, if `ergodicity` does not cover it), `transducer`, and any namespace-style mixed-case variants such as `nonSingular` that cspell's case handling does not already accept. Avoid front-loading speculative additions; cspell will tell the truth.

- Phase D `AEP.lean` cleanup: remove the six private adapter functions (`probDistToPMF`, `probDistToPMF_apply_toReal`, `probDist_integral_eq_sum`, `probDist_variance_eq_sum`, `iidDist_toPMF_eq_pi`, `iidDist_toMeasure_eq_pi`) that are now re-imported from `ProbDistMeasure.lean`. The `private` helper `iidDist_sum_apply_sample` stays in `AEP.lean` (it is i.i.d.-specific and used only inside `aep_iid`'s mean identity). This is a mechanical deletion + import edit; it rides Task 1's commit.

## Mathlib lemma inventory

Pre-flight list of Mathlib 4.29.0 lemmas Phase E will reach for, grouped by task. Names drawn from the Mathlib copy under `.lake/packages/mathlib/` on this worktree's toolchain. If a rename lands between now and execution, resolve via `grep` in the same tree.

**Task 1 (`ProbDistMeasure` hoist):**

- `PMF.ofFintype` — `Mathlib/Probability/ProbabilityMassFunction/Basic.lean`
- `PMF.integral_eq_sum` — `Mathlib/Probability/ProbabilityMassFunction/Integrals.lean`
- `PMF.toMeasure_apply_singleton` — `Mathlib/Probability/ProbabilityMassFunction/Basic.lean`
- `ProbabilityTheory.variance_def'` — `Mathlib/Probability/Moments/Variance.lean`
- `MeasureTheory.Measure.pi` — `Mathlib/MeasureTheory/Constructions/Pi.lean`
- `MeasureTheory.Measure.bind` — `Mathlib/MeasureTheory/Measure/GiryMonad.lean`

**Task 2 (`FiniteStateSource` infrastructure, stationary existence):**

- `Fin.cons`, `Fin.snoc`, `Fin.consEquiv`, `Fin.snocEquiv` — `Mathlib/Data/Fin/Tuple/Basic.lean`
- `Equiv.sigmaEquivProd`, `Equiv.prodPUnit`, `Equiv.piFinSuccAbove`, `Equiv.equivPUnit` — `Mathlib/Logic/Equiv/Basic.lean`, `Mathlib/Logic/Equiv/Fin.lean`
- `IsCompact.tendsto_subseq` — `Mathlib/Topology/Sequences.lean:268`
- `Continuous.finset_sum`, `continuous_pi` — `Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`, `Mathlib/Topology/Constructions.lean`
- `Bornology.isBounded_pi`, `Metric.isCompact_iff_isClosed_bounded` — `Mathlib/Topology/Bornology/Basic.lean`, `Mathlib/Topology/MetricSpace/Bounded.lean`
- `tendsto_const_div_atTop_nhds_zero_nat` — `Mathlib/Topology/Algebra/Order/Field/Basic.lean` (or nearby; rank-1 `1 / n → 0` family)

**Task 3 (`G_N`, `F_N`, Theorems 5 and 6):**

- `tendsto_atTop_of_antitone` — `Mathlib/Topology/Order/MonotoneConvergence.lean:212` (used in `G_converges`, with `BddBelow` witnessed by `entropyBits_nonneg`)
- `tendsto_atTop_ciInf` — same module, alternative formulation if `Antitone` proof is easier when bundled with the inf
- `Classical.choose`, `Classical.choose_spec` — `Mathlib/Logic/Basic.lean`
- `Fin.snocEquiv` (again, for `F`) — see Task 2
- Phase C's `condEntropyBits`, `condEntropy_eq_shannon_form`, and `chain_rule` live in this library (`Shannon/Entropy/MutualInfo.lean`, `Shannon/Entropy/Joint.lean`)
- `Filter.Tendsto.congr'` (for the final monotone-bounded-sequence + Cesàro-squeeze argument in `F_tendsto_entropyRate`) — `Mathlib/Order/Filter/Basic.lean`

**Task 3c (finite-state AEP, in-probability route):**

- `MeasureTheory.integral_tendsto_of_tendsto_of_bounded` (bounded convergence) — `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`
- `Filter.Tendsto.cesaro` (if present) or `Finset.range`-direct alternative via `sum_div_nat_cast_tendsto_zero` — search Mathlib at execution time; the fallback is a direct 40-line `ε/N` proof.
- Phase D's `chebyshev_finite` (`Shannon/Entropy/AEP.lean`) if the variance-Chebyshev fallback is needed.

**Task 4 (transducer, Theorem 7):**

- `Finset.card_image_le`, `Finset.card_image_iff` — `Mathlib/Data/Finset/Image.lean` (for the deterministic-pushforward entropy bound)
- `entropyNat_le_log_card` / `entropyBits_le_log_card` (this library's `Shannon/Entropy/Properties.lean` and `Shannon/Entropy/Bits.lean`)
- `Fin.foldl` — `Mathlib/Data/Fin/Tuple/Basic.lean` (for `blockMap` construction)

This is a planning reference, not a commitment: if Mathlib has moved lemmas around by the time Phase E executes, the implementer resolves the drift via `grep` and updates the list in-place as part of Task 7's roadmap sync.

## Critical files

Existing, to modify (rough task order):

- `Shannon/Entropy/AEP.lean`: delete private adapter functions; import `Shannon.Entropy.ProbDistMeasure` (Task 1).
- `Shannon/Entropy.lean`: facade + module-chain diagram (Task 7).
- `Book.lean`: include the five new chapters (Task 6).
- `Book/IIDAndAEP.lean`: mark as i.i.d. warm-up, upgrade the forward-pointer prose to a real Verso cross-reference (Task 6).
- `Book/Introduction.lean`: extend the reading-order list (Task 6).
- `ShannonTest/Entropy.lean`: register the four new test modules (Task 5).
- `docs/plans/todo/2026-04-14-shannon-proofs-roadmap.md`: sync Phase E inventory and resolve the stationary-distribution open question (Task 7).
- `references/shannon1948-transcription.md`: add Theorems 5, 6, 7 cross-references and upgrade Theorems 3, 4 (Task 7).
- `AGENTS.md` / `CLAUDE.md` (symlink): module-layout entries (Task 7).
- `cspell-words.txt`: add words surfaced by prose (Task 7).

New, to create:

- `Shannon/Entropy/ProbDistMeasure.lean` (Task 1).
- `Shannon/Entropy/FiniteStateSource.lean` (Task 2).
- `Shannon/Entropy/EntropyRate.lean` (Task 3).
- `Shannon/Entropy/Transducer.lean` (Task 4).
- `ShannonTest/Entropy/ProbDistMeasure.lean` (Task 5).
- `ShannonTest/Entropy/FiniteStateSource.lean` (Task 5).
- `ShannonTest/Entropy/EntropyRate.lean` (Task 5).
- `ShannonTest/Entropy/Transducer.lean` (Task 5).
- `Book/FiniteStateSources.lean` (Task 6).
- `Book/FiniteStateAEP.lean` (Task 6).
- `Book/PerSymbolEntropy.lean` (Task 6).
- `Book/DataProcessing.lean` (Task 6).
- `Book/Conclusion.lean` (Task 6).

## Commit strategy

Phase E is the largest phase by line count. Twelve commits total, each self-contained (library + tests + any facade edits needed to keep `make check` green):

| # | Commit | Plan | Status |
|---|--------|------|--------|
| 1 | `refactor(entropy): hoist probDistToPMF bridge into ProbDistMeasure` | This master (Task 1) | **Shipped `d8bf48c` (2026-04-22)** |
| 2 | `feat(entropy): FiniteStateSource structure and output distribution` | This master (Task 2 core) | **Shipped `de0a5ce` (2026-04-22)** |
| 3 | `feat(entropy): stationary distribution existence via Cesàro averaging` | Plan 01 | **Shipped `ba025b5` (2026-04-23)** |
| 4 | `feat(entropy): entropy rate, G_N, F_N definitions` | Plan 02 (Commit A) | **Shipped `ab560af` (2026-04-23)** |
| 5 | `feat(entropy): Theorem 5 G_N monotone decrease and limit` | Plan 02 (Commit B) | **Shipped `d9f527c` (2026-04-23)** |
| 6 | `feat(entropy): Theorem 6 F_N identities and limit` | Plan 02 (Commit C) | **Partially shipped `e06b063` (2026-04-23)** — visible-Markov bridge `entropyRate_eq_stepAverage_of_visibleMarkov` moved to Plan 02c. |
| 6a | `feat(entropy): Theorem 6 visible-Markov entropy-rate bridge` | Plan 02c | **Implemented 2026-04-24 in this worktree** |
| 7 | `feat(entropy): visible-state AEP under positive transitions` | Plan 03 (Commit A) | Pending |
| 8 | `feat(entropy): finite-state typical-set cardinality bounds and minCoverFS rate` | Plan 03 (Commit B) | Pending |
| 9 | `feat(entropy): deterministic finite-state transducers and composition` | Plan 04 (Commit A) | Pending |
| 10 | `feat(entropy): Theorem 7 transducer data-processing inequality` | Plan 04 (Commit B) | Pending |
| 11 | `docs(book): Phase E companion chapters` | This master (Task 6) | Pending |
| 12 | `docs(entropy): Phase E facade, transcription, AGENTS, roadmap sync` | This master (Task 7) | Pending |

If commits 7 (finite-state AEP) or 10 (Theorem 7) grow past ≈ 250 insertions in the corresponding library file, split them in half per the fallback scheme in the respective discrete plans.

If the branch exceeds ≈ 15 commits during implementation, split into two PRs at the Task 3 / Task 4 boundary:

- PR 1: commits 1-8 (helper hoist; finite-state source + entropy rate + Theorems 3-6). Covers definitions and per-symbol-entropy theory.
- PR 2: commits 9-12 (transducer + Theorem 7, book chapters, documentation).

Both PRs keep the Phase E unit coherent; the split is an implementation convenience mirroring Phase D's proposed (but unneeded) split.

## Verification

Per-task tripwires (run locally before committing each task):

- Task 1: `lake build Shannon.Entropy.ProbDistMeasure` compiles; `lake build Shannon.Entropy.AEP` still compiles after the private adapters are replaced by imports; `lake test` stays green on `ShannonTest/Entropy/{ProbDistMeasure, AEP}.lean`.
- Task 2: `lake build Shannon.Entropy.FiniteStateSource` compiles; the simplex proofs in `outputDist` close; `outputDist_ofIID` is provable and its `example` test passes.
- Task 2c: `exists_stationary exploratoryTestChain` produces a concrete witness; the `ShannonTest/Entropy/FiniteStateSource.lean` pattern-match on the witness closes.
- Task 3 definitions: `G stationaryTestChain 1`, `F stationaryTestChain 1` numerically match hand-computed values; `entropyRate_eq_stepAverage_of_visibleMarkov stationaryTestChain hπ hvis` closes by `norm_num` given the stationary distribution.
- Task 3a (Theorem 5): `G_monotone_decreasing stationaryTestChain hπ N` closes for small `N` (numerically); `G_tendsto_entropyRate` elaborates and witnesses a `Metric.tendsto_atTop` style convergence.
- Task 3b (Theorem 6): all five identities land; `F_eq_NG_sub_prev` numerically at `N = 2, 3` on `stationaryTestChain`; `F_le_G` closes for a non-independent chain with strict inequality.
- Task 3c (Theorem 3 upgrade): `aep_finiteState stationaryTestChain hπ hvis hpos (hε := by norm_num) (hδ := by norm_num)` is typable and produces a concrete `N₀`.
- Task 3d (Theorem 4 upgrade): `typicalSet_finiteState_card_le stationaryTestChain hπ hvis hpos 4 0.1` numerically passes; `tendsto_logb_minCover_finiteState stationaryTestChain hπ hvis hpos (hq₀ := by norm_num) (hq₁ := by norm_num)` elaborates.
- Task 4 (Theorem 7): `G_compose_le (ofIID (uniformPNat 4)) testMergingTransducer N` closes for small `N`; `entropyRate_compose_le (ofIID (uniformPNat 4)) hiid testMergingTransducer` closes; the strict-inequality merging-transducer example passes.
- Task 5: `lake test` green end-to-end; every new public definition or theorem has a matching `example` in the appropriate `ShannonTest/Entropy/*.lean` file.
- Task 6: `lake build Book` compiles cold; `make book` produces `_site/html-multi/index.html` listing all 14 chapters in the TOC (Introduction, AxiomaticEntropy, Properties, Logarithm, MutualInformation, RelativeEntropy, FanoInequality, IIDAndAEP, FiniteStateSources, FiniteStateAEP, PerSymbolEntropy, DataProcessing, Conclusion, Bibliography).
- Task 7: `make check` passes end-to-end: markdownlint, cspell, `lake lint`, `lake build`, `lake test`.

End-of-phase checks (`make check` is the blanket command):

- `make check` passes end-to-end.
- `make book` produces non-empty rendered output under `_site/html-multi/` with the expected 14-chapter TOC.
- `bin/bootstrap-worktree` still works from a clean worktree (delete `.lake/` and re-run). Phase E adds no new Lake dependencies, so this is a regression check.
- Spot-check the rendered book via `make serve`: the five new chapters render, internal cross-references resolve (including the Phase D -> Phase E upgrade link in `Book/IIDAndAEP.lean`), and the depth-2 TOC view looks right after the additions.

Roadmap-level sanity checks (Phase E row of the roadmap's `## Verification` section):

- 2-state Markov chain with transition matrix `[[0.8, 0.2], [0.4, 0.6]]`, treated as a visible-state `FiniteStateSource` via `ofVisibleMarkov`; verify `G N`, `F N` converge to the analytically computed entropy rate as `N` grows (check `N = 1, 2, 3, 4`).
- Phase E's visible-state upgrade of Theorems 3 and 4 checked on the same stationary example: `aep_finiteState` and `typicalSet_finiteState_card_le` typecheck and return concrete bounds at small `N`.

Upstream-sync note: Phase E introduces four strictly new modules (`ProbDistMeasure`, `FiniteStateSource`, `EntropyRate`, `Transducer`) plus an additive facade update and a small cleanup in `Shannon/Entropy/AEP.lean` (private adapter deletion). The cleanup is strictly removal; it does not modify any public API. Upstream-PR consideration stays deferred to after merge.

## Open questions (to resolve during execution)

Plan-scoped open questions live in the discrete plans (01-04). The master-level open questions that remain after the split:

- **Merging-transducer entropy rate numerical check.** The Task 5d test example claims the entropy rate of the composed source is exactly `1 bit` (input is `2` bits, the deterministic merge is `a ↦ ⌊a/2⌋`). Hand-check: the input is i.i.d. uniform on `Fin 4` and the merge is the 2-to-1 quotient `{0, 1} ↦ 0`, `{2, 3} ↦ 1`, which pushes a uniform on `Fin 4` to a uniform on `Fin 2`; the output is therefore i.i.d. uniform on `Fin 2`, with entropy rate `entropyBits (uniformPNat 2) = 1`. Confirm this during Plan 04's execution; if the composed stationary distribution's entropy is not exactly `1`, pick a different merging transducer that gives a clean closed-form value. The test is for the strict inequality in Theorem 7, not for the specific numerical value, so the concrete example can change without affecting the theorem.
- **Two-PR split trigger.** If the branch crosses ≈ 15 commits during implementation, split into two PRs at the Plan 03 / Plan 04 boundary as noted under "Commit strategy".

Plan-level open questions (recorded here for cross-reference, resolved inside each plan):

- **Plan 01**: whether `IsCompact.tendsto_subseq` elaborates cleanly on `S → ℝ`, or the coordinate-diagonal fallback is needed.
- **Plan 02**: whether Mathlib 4.29 has a usable Cesàro-mean inversion lemma, or the ε-chase is written by hand; whether `iInf : ℕ+ → ℝ` elaborates cleanly.
- **Plan 03**: whether the Cesàro-in-probability route works as-stated or needs variance-Chebyshev fallback; whether to strengthen `HasPositiveTransitions` to `HasUniformlyMixingOneStep`; whether to extract `MixingBounds.lean`.
- **Plan 04**: `IsNonSingular` precise definition (block-map injectivity vs. structural); stationarity-of-composed-source derivation for test fixtures; `entropyBits_pushforward_le` placement (hoist vs. private).
