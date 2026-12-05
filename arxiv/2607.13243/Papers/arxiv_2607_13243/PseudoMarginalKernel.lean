module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2607_13243.ImportanceResampling

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Augmented Pseudo-Marginal Kernel and Algorithm 4

Formalizes the augmented state-space kernel, importance-sampling estimator
(`\eqref{eq:est}`, `\label{ass:rational}`(ii)), repaired augmented invariant
measure `\widehat{\Pi}`, conditional posterior kernel, and joint resampling reconstruction kernels.

## Main declarations

- `iidFiberKernel`, `pseudoMarginalRefMeasure`, `pseudoMarginalEstimator`:
  i.i.d. fiber product kernel, reference measure, and unbiased marginal estimator
  (`integral_pseudoMarginalEstimator_eq`, `variance_pseudoMarginalEstimator_eq`).
- `pseudoMarginalKernel`, `pseudoMarginalTarget`, `marginalTargetMeasure`,
  `conditionalTargetKernel`, `fullTargetMeasure`: Algorithm 4 kernel,
  stationary/target measures, reversibility, invariance, and `c`-marginal identity
  (`isReversible_pseudoMarginalKernel`, `invariant_pseudoMarginalKernel`,
  `map_fst_pseudoMarginalTarget_eq`).
- `jointResamplingKernel`, `reconstructedChainLaw`, `resampledMarginalKernel`,
  `resampledMarginalLaw`: parameter-sample reconstruction kernels and marginals.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.3 and Algorithm `\label{alg:IAPMCMC}` (L2471–3087).

## Formalization Notes

- In Theorem `\label{thm:weak-tv}`(i), the paper writes
  `\Pi(d\boldsymbol{c}, dU) \propto \tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})\,
  \mu_{N,\boldsymbol{c}}(dU)`, omitting the estimator factor in the target density. Since the MH
  ratio uses `\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)`, `pseudoMarginalTarget`
  normalizes `\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)` against
  `pseudoMarginalRefMeasure`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2607_13243

/-! ### Augmented Pseudo-Marginal Kernel and Algorithm `alg:IAPMCMC` -/

section AugmentedKernel

/-- Conditional i.i.d. product kernel `c \mapsto \mu_{N, c} = \mu_c^{\otimes N}` on `Fin N → E`. -/
def iidFiberKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] (N : ℕ) : Kernel C (Fin N → E) where
  toFun c := Measure.pi (fun _ : Fin N ↦ μ_c c)
  measurable' := by
    let P : C → ProbabilityMeasure E := fun c ↦ ⟨μ_c c, IsMarkovKernel.isProbabilityMeasure c⟩
    have hm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (m := N) P
      μ_c.measurable.subtype_mk
    rw [show (fun c ↦ Measure.pi fun _ : Fin N ↦ μ_c c) =
      fun c ↦ (ProbabilityMeasure.pi fun _ : Fin N ↦ P c).toMeasure from
      funext fun c ↦ (ProbabilityMeasure.toMeasure_pi (fun _ : Fin N ↦ P c)).symm]
    exact hm

theorem iidFiberKernel_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) :
    ⇑(iidFiberKernel μ_c N) = fun c ↦ Measure.pi (fun _ : Fin N ↦ μ_c c) := by rfl

@[simp, grind =]
theorem iidFiberKernel_apply {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) (c : C) :
    iidFiberKernel μ_c N c = Measure.pi (fun _ : Fin N ↦ μ_c c) := by rfl

theorem isMarkovKernel_iidFiberKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) :
    IsMarkovKernel (iidFiberKernel μ_c N) :=
  ⟨fun c ↦ by rw [iidFiberKernel_apply]; infer_instance⟩

private lemma sigmaFinite_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    SigmaFinite (μ ⊗ₘ κ) := by
  refine ⟨⟨⟨fun n ↦ spanningSets μ n ×ˢ Set.univ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
    simp only [measure_univ, setLIntegral_one]
    exact measure_spanningSets_lt_top μ n
  · ext ⟨a, b⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    have ha : a ∈ ⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; trivial
    exact Set.mem_iUnion.mp ha

/-- Augmented reference measure `\nu_{\mathrm{ref}} = \mu_{\mathcal{C}} \otimes_m \mu_{N, c}` on
`\mathcal{C} \times E^N`. -/
def pseudoMarginalRefMeasure {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) :
    Measure (C × (Fin N → E)) :=
  μ_C ⊗ₘ iidFiberKernel μ_c N

theorem pseudoMarginalRefMeasure_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) :
    pseudoMarginalRefMeasure μ_C μ_c N = μ_C ⊗ₘ iidFiberKernel μ_c N := by rfl

theorem sigmaFinite_pseudoMarginalRefMeasure {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) :
    SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  exact sigmaFinite_compProd μ_C (iidFiberKernel μ_c N)

theorem pseudoMarginalRefMeasure_ne_zero {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    {μ_C : Measure C} [SigmaFinite μ_C] (hμC : μ_C ≠ 0) (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) :
    pseudoMarginalRefMeasure μ_C μ_c N ≠ 0 := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  intro h0
  have huniv : (pseudoMarginalRefMeasure μ_C μ_c N) Set.univ = 0 := by rw [h0]; rfl
  rw [pseudoMarginalRefMeasure_def, Measure.compProd_apply_univ] at huniv
  exact hμC (Measure.measure_univ_eq_zero.mp huniv)

/-- Importance-sampling marginal density estimator `\widehat{\tilde{\pi}}_{\mathcal{C}}(c, U) =
N^{-1} \sum_{i=1}^N w(c, \theta^{(i)})` (`\eqref{eq:est}`). -/
def pseudoMarginalEstimator {C E : Type*} (N : ℕ) (w : C → E → ℝ) (c : C) (U : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, w c (U i)

theorem pseudoMarginalEstimator_def {C E : Type*} (N : ℕ) (w : C → E → ℝ) (c : C)
    (U : Fin N → E) :
    pseudoMarginalEstimator N w c U = (N : ℝ)⁻¹ * ∑ i : Fin N, w c (U i) := by rfl

@[simp, grind =]
theorem pseudoMarginalEstimator_apply {C E : Type*} (N : ℕ) (w : C → E → ℝ) (c : C)
    (U : Fin N → E) :
    pseudoMarginalEstimator N w c U = (N : ℝ)⁻¹ * ∑ i : Fin N, w c (U i) := by rfl

theorem pseudoMarginalEstimator_nonneg {C E : Type*} (N : ℕ) {w : C → E → ℝ}
    (hw_nn : ∀ c x, 0 ≤ w c x) (c : C) (U : Fin N → E) :
    0 ≤ pseudoMarginalEstimator N w c U :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hw_nn c (U i))

theorem pseudoMarginalEstimator_pos {C E : Type*} {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw_pos : ∀ c x, 0 < w c x) (c : C) (U : Fin N → E) :
    0 < pseudoMarginalEstimator N w c U := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_pos (fun i _ ↦ hw_pos c (U i)) Finset.univ_nonempty)

theorem measurable_uncurry_pseudoMarginalEstimator {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (N : ℕ) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (pseudoMarginalEstimator N w)) := by
  have heq : Function.uncurry (pseudoMarginalEstimator N w) =
      fun x : C × (Fin N → E) ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, w x.1 (x.2 i) := by
    ext ⟨c, U⟩; rfl
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hw.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- **Unbiasedness**: `\mathbb{E}_{U \sim \mu_{N, c}}[\widehat{\tilde{\pi}}_
{\mathcal{C}}(c, U)] = \int w(c, \theta)\,\mu_c(\mathrm{d}\theta)`. -/
theorem integral_pseudoMarginalEstimator_eq {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ} (c : C)
    (hw_int : Integrable (w c) (μ_c c)) :
    ∫ U, pseudoMarginalEstimator N w c U ∂(iidFiberKernel μ_c N c) =
      ∫ θ, w c θ ∂(μ_c c) := by
  rw [iidFiberKernel_apply]; exact integral_empAvg_eq hN hw_int

/-- **Finite variance (`\label{ass:rational}`(ii))**: the variance of
`\widehat{\tilde{\pi}}_{\mathcal{C}}(c, U)` under `\mu_{N, c}` equals
`\mathrm{Var}_{\mu_c}[w(c, \cdot)] / N`. -/
theorem variance_pseudoMarginalEstimator_eq {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ} (c : C)
    (hw_lp : MemLp (w c) 2 (μ_c c)) :
    Var[pseudoMarginalEstimator N w c; iidFiberKernel μ_c N c] = Var[w c; μ_c c] / N := by
  rw [iidFiberKernel_apply, show pseudoMarginalEstimator N w c =
      fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, w c (U i) from
      funext fun U ↦ pseudoMarginalEstimator_apply N w c U, variance_const_mul]
  have hpi := variance_sum_pi (μ := fun _ : Fin N ↦ μ_c c) (X := fun _ ↦ w c) (fun _ ↦ hw_lp)
  rw [show (∑ i : Fin N, fun U : Fin N → E ↦ w c (U i)) = fun U ↦ ∑ i : Fin N, w c (U i) from
    funext fun U ↦ by simp] at hpi
  rw [hpi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hNpos.ne']

/-- Augmented pseudo-marginal Metropolis--Hastings Markov kernel `\widetilde{P}` on
`\mathcal{C} \times E^N`. -/
def pseudoMarginalKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) (w : C → E → ℝ) (q : C → C → ℝ) :
    Kernel (C × (Fin N → E)) (C × (Fin N → E)) :=
  have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
    sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
  mhKernel (pseudoMarginalRefMeasure μ_C μ_c N)
    (fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2))
    (fun x y ↦ ENNReal.ofReal (q x.1 y.1))

theorem pseudoMarginalKernel_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) (w : C → E → ℝ) (q : C → C → ℝ) :
    have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
      sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
    pseudoMarginalKernel μ_C μ_c N w q =
      mhKernel (pseudoMarginalRefMeasure μ_C μ_c N)
        (fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2))
        (fun x y ↦ ENNReal.ofReal (q x.1 y.1)) := by rfl

/-- Normalization of the augmented proposal density against `pseudoMarginalRefMeasure`. -/
theorem lintegral_proposal_refMeasure_eq_one {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] (N : ℕ) {q : C → C → ℝ} (hq : Measurable (Function.uncurry q))
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1) (x : C × (Fin N → E)) :
    ∫⁻ y : C × (Fin N → E), ENNReal.ofReal (q x.1 y.1)
      ∂(pseudoMarginalRefMeasure μ_C μ_c N) = 1 := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  have hm : Measurable fun y : C × (Fin N → E) ↦ ENNReal.ofReal (q x.1 y.1) :=
    ENNReal.measurable_ofReal.comp ((hq.of_uncurry_left).comp measurable_fst)
  rw [pseudoMarginalRefMeasure_def, Measure.lintegral_compProd hm]
  simp_rw [lintegral_const, measure_univ, mul_one]
  exact hq_prob x.1

/-- Joint measurability of the augmented proposal kernel density `(x, y) \mapsto q(x.1, y.1)`. -/
theorem measurable_proposal_aug_real {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (N : ℕ) {q : C → C → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry fun x y : C × (Fin N → E) ↦ q x.1 y.1) := by
  have heq : Function.uncurry (fun x y : C × (Fin N → E) ↦ q x.1 y.1) =
      fun p : (C × (Fin N → E)) × (C × (Fin N → E)) ↦ q p.1.1 p.2.1 := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact hq.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

private noncomputable def augTargetWeight {C E : Type*} (N : ℕ) (w : C → E → ℝ)
    (x : C × (Fin N → E)) : ℝ≥0∞ :=
  ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2)

private noncomputable def augProposalWeight {C E : Type*} (N : ℕ) (q : C → C → ℝ)
    (x y : C × (Fin N → E)) : ℝ≥0∞ :=
  ENNReal.ofReal (q x.1 y.1)

private lemma measurable_augTargetWeight {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (N : ℕ) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (augTargetWeight N w) :=
  ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalEstimator N hw)

private lemma measurable_augProposalWeight {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (N : ℕ) {q : C → C → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (augProposalWeight (E := E) (N := N) q)) :=
  ENNReal.measurable_ofReal.comp (measurable_proposal_aug_real N hq)

theorem isMarkovKernel_pseudoMarginalKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) {q : C → C → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1) :
    IsMarkovKernel (pseudoMarginalKernel μ_C μ_c N w q) := by
  have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
    sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
  rw [pseudoMarginalKernel_def]
  exact isMarkovKernel_mhKernel (pseudoMarginalRefMeasure μ_C μ_c N)
    (measurable_augTargetWeight N hw) (measurable_augProposalWeight N hq)
    (lintegral_proposal_refMeasure_eq_one μ_C μ_c N hq hq_prob)

/-- Repaired stationary distribution `\widehat{\Pi}(\mathrm{d}c, \mathrm{d}U) \propto
\widehat{\tilde{\pi}}_{\mathcal{C}}(c, U)\,\mu_{N, c}(\mathrm{d}U)\,\mu_{\mathcal{C}}
(\mathrm{d}c)` on `\mathcal{C} \times E^N`. -/
def pseudoMarginalTarget {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) (w : C → E → ℝ) :
    Measure (C × (Fin N → E)) :=
  normalizedDensityMeasure (pseudoMarginalRefMeasure μ_C μ_c N)
    (fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2))

theorem pseudoMarginalTarget_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) (w : C → E → ℝ) :
    pseudoMarginalTarget μ_C μ_c N w =
      normalizedDensityMeasure (pseudoMarginalRefMeasure μ_C μ_c N)
        (fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2)) := by rfl

/-- Marginal posterior target probability measure `\pi_{\mathcal{C}}` on `\mathcal{C}`. -/
def marginalTargetMeasure {C : Type*} [MeasurableSpace C] (μ_C : Measure C)
    (tildePiC : C → ℝ) : Measure C :=
  normalizedDensityMeasure μ_C (fun c ↦ ENNReal.ofReal (tildePiC c))

theorem marginalTargetMeasure_def {C : Type*} [MeasurableSpace C] (μ_C : Measure C)
    (tildePiC : C → ℝ) :
    marginalTargetMeasure μ_C tildePiC =
      normalizedDensityMeasure μ_C (fun c ↦ ENNReal.ofReal (tildePiC c)) := by rfl

private lemma measurable_conditionalTarget {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    Measurable fun c ↦ normalizedDensityMeasure (μ_c c) (fun θ ↦ ENNReal.ofReal (w c θ)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [normalizedDensityMeasure_apply _ _ hs]
  have hw_enn : Measurable (Function.uncurry fun c θ ↦ ENNReal.ofReal (w c θ)) :=
    ENNReal.measurable_ofReal.comp hw
  have h1 : Measurable fun c ↦ ∫⁻ θ, ENNReal.ofReal (w c θ) ∂(μ_c c) :=
    hw_enn.lintegral_kernel_prod_right
  have h2 : Measurable fun c ↦ ∫⁻ θ in s, ENNReal.ofReal (w c θ) ∂(μ_c c) := by
    have heq : (fun c ↦ ∫⁻ θ in s, ENNReal.ofReal (w c θ) ∂(μ_c c)) =
        fun c ↦ ∫⁻ θ, s.indicator 1 θ * ENNReal.ofReal (w c θ) ∂(μ_c c) := by
      ext c; rw [← lintegral_indicator hs]
      exact lintegral_congr fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ]
    rw [heq]
    have hprod : Measurable (Function.uncurry fun c θ ↦
        s.indicator (1 : E → ℝ≥0∞) θ * ENNReal.ofReal (w c θ)) :=
      ((measurable_const.indicator hs).comp measurable_snd).mul hw_enn
    exact hprod.lintegral_kernel_prod_right
  exact h1.inv.mul h2

/-- Conditional posterior kernel `c \mapsto \pi(\cdot \mid c)` obtained by normalizing `w(c, \cdot)`
against `\mu_c`. -/
def conditionalTargetKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) : Kernel C E where
  toFun c := normalizedDensityMeasure (μ_c c) (fun θ ↦ ENNReal.ofReal (w c θ))
  measurable' := measurable_conditionalTarget μ_c hw

theorem conditionalTargetKernel_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    ⇑(conditionalTargetKernel μ_c hw) =
      fun c ↦ normalizedDensityMeasure (μ_c c) (fun θ ↦ ENNReal.ofReal (w c θ)) := by rfl

@[simp, grind =]
theorem conditionalTargetKernel_apply {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (c : C) :
    conditionalTargetKernel μ_c hw c =
      normalizedDensityMeasure (μ_c c) (fun θ ↦ ENNReal.ofReal (w c θ)) := by rfl

theorem isMarkovKernel_conditionalTargetKernel {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_c : Kernel C E) [IsMarkovKernel μ_c] {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x)
    (hw_int : ∀ c, Integrable (w c) (μ_c c)) (hZ : ∀ c, 0 < ∫ θ, w c θ ∂(μ_c c)) :
    IsMarkovKernel (conditionalTargetKernel μ_c hw) :=
  ⟨fun c ↦ by
    rw [conditionalTargetKernel_apply]
    exact isProbabilityMeasure_normalizedDensity_ofReal (hw_int c) (hw_nn c) (hZ c)⟩

/-- Full reconstructed target posterior `\pi = \pi_{\mathcal{C}} \otimes \pi(\cdot \mid \cdot)`.
-/
def fullTargetMeasure {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (tildePiC : C → ℝ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) : Measure E :=
  conditionalTargetKernel μ_c hw ∘ₘ marginalTargetMeasure μ_C tildePiC

theorem fullTargetMeasure_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) (μ_c : Kernel C E) [IsMarkovKernel μ_c] (tildePiC : C → ℝ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) :
    fullTargetMeasure μ_C μ_c tildePiC hw =
      conditionalTargetKernel μ_c hw ∘ₘ marginalTargetMeasure μ_C tildePiC := by rfl

/-- Joint importance-resampling kernel on `(c, U) \in \mathcal{C} \times E^N` (`\eqref{eq:recon}`,
Line 10 of Algorithm `\label{alg:IAPMCMC}`). -/
def jointResamplingKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E] (N : ℕ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) :
    Kernel (C × (Fin N → E)) E where
  toFun p := resamplingMeasure N (w p.1) p.2
  measurable' := measurable_resamplingMeasure_comp N (fun p : C × (Fin N → E) ↦ w p.1)
    (show Measurable (Function.uncurry fun p : C × (Fin N → E) ↦ w p.1) from
      hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    measurable_snd

theorem jointResamplingKernel_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E] (N : ℕ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) :
    ⇑(jointResamplingKernel N hw) = fun p ↦ resamplingMeasure N (w p.1) p.2 := by rfl

@[simp, grind =]
theorem jointResamplingKernel_apply {C E : Type*} [MeasurableSpace C] [MeasurableSpace E] (N : ℕ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (p : C × (Fin N → E)) :
    jointResamplingKernel N hw p = resamplingMeasure N (w p.1) p.2 := by rfl

theorem isMarkovKernel_jointResamplingKernel {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) :
    IsMarkovKernel (jointResamplingKernel N hw) :=
  ⟨fun p ↦ by
    rw [jointResamplingKernel_apply]
    exact isProbabilityMeasure_resamplingMeasure hN (hw_nn p.1) p.2⟩

/-- Law `\mathcal{L}(\boldsymbol{\theta}_k)` of the reconstructed parameter sample at step `k`
of Algorithm `\label{alg:IAPMCMC}` starting from augmented initial law `\rho_0`. -/
def reconstructedChainLaw {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (q : C → C → ℝ)
    (ρ₀ : Measure (C × (Fin N → E))) (k : ℕ) : Measure E :=
  jointResamplingKernel N hw ∘ₘ ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) ∘ₘ ρ₀)

theorem reconstructedChainLaw_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c]
    (N : ℕ) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (q : C → C → ℝ)
    (ρ₀ : Measure (C × (Fin N → E))) (k : ℕ) :
    reconstructedChainLaw μ_C μ_c N hw q ρ₀ k =
      jointResamplingKernel N hw ∘ₘ
        ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) ∘ₘ ρ₀) := by rfl

/-- Fiberwise kernel `c \mapsto \widehat{\pi}_N(\cdot \mid c)` drawing fresh `U \sim \mu_{N, c}`
and applying importance resampling. -/
def resampledMarginalKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) : Kernel C E :=
  jointResamplingKernel N hw ∘ₖ (Kernel.id ×ₖ iidFiberKernel μ_c N)

theorem resampledMarginalKernel_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    resampledMarginalKernel μ_c N hw =
      jointResamplingKernel N hw ∘ₖ (Kernel.id ×ₖ iidFiberKernel μ_c N) := by rfl

@[simp, grind =]
theorem resampledMarginalKernel_apply {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (c : C) :
    resampledMarginalKernel μ_c N hw c =
      resampledLaw (μ_c c) N (hw.of_uncurry_left (x := c)) := by
  ext s hs
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  rw [resampledMarginalKernel_def, Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left,
    resampledLaw_def, Measure.bind_apply hs (Kernel.aemeasurable _), iidFiberKernel_apply]
  refine lintegral_congr fun U ↦ ?_
  rw [jointResamplingKernel_apply, resamplingKernel_apply]

theorem isMarkovKernel_resampledMarginalKernel {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) :
    IsMarkovKernel (resampledMarginalKernel μ_c N hw) := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  have : IsMarkovKernel (jointResamplingKernel N hw) :=
    isMarkovKernel_jointResamplingKernel hN hw hw_nn
  rw [resampledMarginalKernel_def]; infer_instance

/-- Marginal law of `\boldsymbol{\theta}` reconstructed from fresh `U \sim \mu_{N, c}` given a
`\mathcal{C}`-marginal distribution `\rho_c`. -/
def resampledMarginalLaw {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (ρ_c : Measure C) : Measure E :=
  resampledMarginalKernel μ_c N hw ∘ₘ ρ_c

theorem resampledMarginalLaw_def {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (ρ_c : Measure C) :
    resampledMarginalLaw μ_c N hw ρ_c = resampledMarginalKernel μ_c N hw ∘ₘ ρ_c := by rfl

end AugmentedKernel

/-! ### Target Integrability, Reversibility, Invariance, and Marginal Identity -/

section TargetAndInvariance

theorem lintegral_ofReal_estimator_fiber {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) (c : C) :
    ∫⁻ U : Fin N → E, ENNReal.ofReal (pseudoMarginalEstimator N w c U)
        ∂(iidFiberKernel μ_c N c) =
      ∫⁻ θ, ENNReal.ofReal (w c θ) ∂(μ_c c) := by
  have hpt : (fun U : Fin N → E ↦ ENNReal.ofReal (pseudoMarginalEstimator N w c U)) =
      fun U ↦ ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (w c (U i)) := by
    ext U
    rw [pseudoMarginalEstimator_apply, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn c (U i)]
  rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hterm_meas : ∀ i : Fin N, Measurable fun U : Fin N → E ↦ ENNReal.ofReal (w c (U i)) :=
    fun i ↦ (ENNReal.measurable_ofReal.comp hw.of_uncurry_left).comp (measurable_pi_apply i)
  rw [lintegral_finset_sum_right Finset.univ fun i _ ↦ hterm_meas i]
  have hterm : ∀ i : Fin N, ∫⁻ U : Fin N → E, ENNReal.ofReal (w c (U i))
      ∂(iidFiberKernel μ_c N c) = ∫⁻ θ, ENNReal.ofReal (w c θ) ∂(μ_c c) := fun i ↦ by
    rw [iidFiberKernel_apply]
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N ↦ μ_c c) i).map_eq]
    exact (lintegral_map (ENNReal.measurable_ofReal.comp hw.of_uncurry_left)
      (measurable_pi_apply i)).symm
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show (N : ℝ≥0∞) = ENNReal.ofReal N by simp,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), inv_mul_cancel₀ hNpos.ne',
    ENNReal.ofReal_one, one_mul]

theorem lintegral_ofReal_estimator_ref {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) {tildePiC : C → ℝ}
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c) :
    ∫⁻ x : C × (Fin N → E), ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2)
        ∂(pseudoMarginalRefMeasure μ_C μ_c N) =
      ∫⁻ c, ENNReal.ofReal (tildePiC c) ∂μ_C := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  have hp : Measurable fun x : C × (Fin N → E) ↦
      ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalEstimator N hw)
  rw [pseudoMarginalRefMeasure_def, Measure.lintegral_compProd hp]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_int, hunbiased] with c hc_int hc_eq
  rw [lintegral_ofReal_estimator_fiber μ_c hN hw hw_nn c,
    lintegral_ofReal_eq_integral_of_nonneg hc_int (hw_nn c), hc_eq]

theorem integrable_pseudoMarginalEstimator_ref {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x)
    {tildePiC : C → ℝ} (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) :
    Integrable (fun x : C × (Fin N → E) ↦ pseudoMarginalEstimator N w x.1 x.2)
      (pseudoMarginalRefMeasure μ_C μ_c N) := by
  refine ⟨(measurable_uncurry_pseudoMarginalEstimator N hw).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hen : (fun x : C × (Fin N → E) ↦ ‖pseudoMarginalEstimator N w x.1 x.2‖ₑ) =
      fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2) := by
    ext ⟨c, U⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pseudoMarginalEstimator_nonneg N hw_nn c U)]
  rw [hen, lintegral_ofReal_estimator_ref μ_C μ_c hN hw hw_nn hw_int hunbiased]
  have hfin := htilde_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [htilde_nn] with c hc
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

/-- **Theorem (`\label{thm:weak-tv}`(i), reversibility)**: `\widetilde{P}` satisfies detailed
balance with respect to `\widehat{\Pi}`. -/
theorem isReversible_pseudoMarginalKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) {q : C → C → ℝ}
    (hq : Measurable (Function.uncurry q)) :
    (pseudoMarginalKernel μ_C μ_c N w q).IsReversible (pseudoMarginalTarget μ_C μ_c N w) := by
  have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
    sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
  rw [pseudoMarginalKernel_def, pseudoMarginalTarget_def]
  exact isReversible_mhKernel_normalizedDensityMeasure (pseudoMarginalRefMeasure μ_C μ_c N)
    (measurable_augTargetWeight N hw) (measurable_augProposalWeight N hq)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- **Theorem (`\label{thm:weak-tv}`(i), invariance)**: `\widehat{\Pi}` is invariant for
`\widetilde{P}`. -/
theorem invariant_pseudoMarginalKernel {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c] (N : ℕ)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) {q : C → C → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1) :
    (pseudoMarginalKernel μ_C μ_c N w q).Invariant (pseudoMarginalTarget μ_C μ_c N w) := by
  have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
    sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
  rw [pseudoMarginalKernel_def, pseudoMarginalTarget_def]
  exact invariant_mhKernel_normalizedDensityMeasure (pseudoMarginalRefMeasure μ_C μ_c N)
    (measurable_augTargetWeight N hw) (measurable_augProposalWeight N hq)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_proposal_refMeasure_eq_one μ_C μ_c N hq hq_prob)

/-- **Theorem (`\label{thm:weak-tv}`(i), `\boldsymbol{c}`-marginal identity)**: pushing
`\widehat{\Pi}` forward onto `\mathcal{C}` yields `\pi_{\mathcal{C}}`. -/
theorem map_fst_pseudoMarginalTarget_eq {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ}
    (hN : 0 < N) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w))
    (hw_nn : ∀ c x, 0 ≤ w c x) {tildePiC : C → ℝ}
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c) :
    (pseudoMarginalTarget μ_C μ_c N w).map Prod.fst = marginalTargetMeasure μ_C tildePiC := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  have hZ := lintegral_ofReal_estimator_ref μ_C μ_c hN hw hw_nn hw_int hunbiased
  have hind : Measurable fun x : C × (Fin N → E) ↦
      ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalEstimator N hw)
  ext s hs
  rw [Measure.map_apply measurable_fst hs, pseudoMarginalTarget_def,
    normalizedDensityMeasure_apply _ _ (measurable_fst hs),
    marginalTargetMeasure_def, normalizedDensityMeasure_apply _ _ hs, hZ]
  congr 1
  rw [← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    pseudoMarginalRefMeasure_def, Measure.lintegral_compProd (hind.indicator (measurable_fst hs))]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_int, hunbiased] with c hc_int hc_eq
  by_cases hcs : c ∈ s
  · have hmem : ∀ U : Fin N → E, (c, U) ∈ Prod.fst ⁻¹' s := fun _ ↦ hcs
    simp_rw [Set.indicator_of_mem (hmem _), Set.indicator_of_mem hcs]
    rw [lintegral_ofReal_estimator_fiber μ_c hN hw hw_nn c,
      lintegral_ofReal_eq_integral_of_nonneg hc_int (hw_nn c), hc_eq]
  · have hnmem : ∀ U : Fin N → E, (c, U) ∉ Prod.fst ⁻¹' s := fun _ ↦ hcs
    simp_rw [Set.indicator_of_notMem (hnmem _), Set.indicator_of_notMem hcs]; simp

theorem isProbabilityMeasure_pseudoMarginalTarget {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) {tildePiC : C → ℝ}
    (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_pos : 0 < ∫ c, tildePiC c ∂μ_C) :
    IsProbabilityMeasure (pseudoMarginalTarget μ_C μ_c N w) := by
  have hZ := lintegral_ofReal_estimator_ref μ_C μ_c hN hw hw_nn hw_int hunbiased
  rw [pseudoMarginalTarget_def]
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [hZ, ← ofReal_integral_eq_lintegral_ofReal htilde_int htilde_nn]
    exact ENNReal.ofReal_pos.mpr hZ_pos
  · rw [hZ, ← ofReal_integral_eq_lintegral_ofReal htilde_int htilde_nn]
    exact ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_marginalTargetMeasure {C : Type*} [MeasurableSpace C]
    {μ_C : Measure C} {tildePiC : C → ℝ} (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_pos : 0 < ∫ c, tildePiC c ∂μ_C) :
    IsProbabilityMeasure (marginalTargetMeasure μ_C tildePiC) := by
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal htilde_int htilde_nn]
    exact ENNReal.ofReal_pos.mpr hZ_pos
  · rw [← ofReal_integral_eq_lintegral_ofReal htilde_int htilde_nn]
    exact ENNReal.ofReal_ne_top

end TargetAndInvariance

end Papers.arxiv_2607_13243
