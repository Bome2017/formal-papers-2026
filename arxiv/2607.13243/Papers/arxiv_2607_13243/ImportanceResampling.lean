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
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_13243.Identifiability
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Probability.Moments.Variance

/-!
# Importance Resampling and Fiber Total-Variation Convergence

Formalizes the empirical importance-resampling mechanism on a fiber (`\eqref{eq:recon}`), the
explicit `O(N^{-1/2})` total-variation convergence estimate, and the
sufficient fiber `L^2` integrability condition (`\eqref{eq:L2-condition}`).

## Main declarations

- `normalizedImportanceWeight`, `resamplingMeasure`, `resamplingKernel`, `resampledLaw`:
  categorical importance resampling and its induced marginal law.
- `resamplingTVConst`, `tvDist_resampledLaw_le_explicit`, `tvDist_resampledLaw_le`:
  finite-sample total-variation bound.
- `memLp_div_of_integrable_sq_div`, `memLp_importanceWeight_of_integrable_sq_div`:
  `L^2` integrability criterion (`\eqref{eq:L2-condition}`).

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.3 (`\eqref{eq:recon}`, Lemma `\label{lem:3.4}`, `\eqref{eq:L2-condition}`,
  L2185–2470).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2607_13243

/-! ### Importance Resampling and Lemma 3.4 (`\label{lem:3.4}`, `\eqref{eq:recon}`) -/

section ImportanceResampling

private lemma measure_finset_sum_apply {E ι : Type*} [MeasurableSpace E] (I : Finset ι)
    (μ : ι → Measure E) (s : Set E) : (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.sum_insert hi, ih]

/-- Finite-sum interchange for extended nonnegative Lebesgue integrals. -/
theorem lintegral_finset_sum_right {E ι : Type*} [MeasurableSpace E] (I : Finset ι)
    {μ : Measure E} {f : ι → E → ℝ≥0∞} (hf : ∀ i ∈ I, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ I, f i x ∂μ = ∑ i ∈ I, ∫⁻ x, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i I)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Normalized importance weight `\bar{w}(\boldsymbol{\theta}^{(i)}) =
w(\boldsymbol{\theta}^{(i)}) / \sum_{j=1}^N w(\boldsymbol{\theta}^{(j)})` (`\eqref{eq:recon}`),
falling back to the uniform weight `N⁻¹` when the weight sum is nonpositive. -/
def normalizedImportanceWeight {E : Type*} (N : ℕ) (w : E → ℝ) (U : Fin N → E) (i : Fin N) :
    ℝ :=
  if 0 < ∑ j : Fin N, w (U j) then w (U i) / ∑ j : Fin N, w (U j) else (N : ℝ)⁻¹

theorem normalizedImportanceWeight_def {E : Type*} (N : ℕ) (w : E → ℝ) (U : Fin N → E) :
    normalizedImportanceWeight N w U = fun i ↦
      if 0 < ∑ j : Fin N, w (U j) then w (U i) / ∑ j : Fin N, w (U j) else (N : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem normalizedImportanceWeight_apply {E : Type*} (N : ℕ) (w : E → ℝ) (U : Fin N → E)
    (i : Fin N) :
    normalizedImportanceWeight N w U i =
      if 0 < ∑ j : Fin N, w (U j) then w (U i) / ∑ j : Fin N, w (U j) else (N : ℝ)⁻¹ := by rfl

theorem normalizedImportanceWeight_nonneg {E : Type*} (N : ℕ) {w : E → ℝ} (hw : ∀ x, 0 ≤ w x)
    (U : Fin N → E) (i : Fin N) :
    0 ≤ normalizedImportanceWeight N w U i := by
  rw [normalizedImportanceWeight_apply]
  split_ifs with h
  · exact div_nonneg (hw (U i)) h.le
  · positivity

theorem sum_normalizedImportanceWeight_eq_one {E : Type*} {N : ℕ} (hN : 0 < N) (w : E → ℝ)
    (U : Fin N → E) : ∑ i : Fin N, normalizedImportanceWeight N w U i = 1 := by
  simp only [normalizedImportanceWeight_apply]
  split_ifs with h
  · rw [← Finset.sum_div, div_self h.ne']
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Empirical categorical resampling measure `\sum_{i=1}^N \bar{w}(\boldsymbol{\theta}^{(i)})\,
\delta_{\boldsymbol{\theta}^{(i)}}` (`\eqref{eq:recon}`). -/
def resamplingMeasure {E : Type*} [MeasurableSpace E] (N : ℕ) (w : E → ℝ) (U : Fin N → E) :
    Measure E :=
  ∑ i : Fin N, ENNReal.ofReal (normalizedImportanceWeight N w U i) • Measure.dirac (U i)

theorem resamplingMeasure_def {E : Type*} [MeasurableSpace E] (N : ℕ) (w : E → ℝ)
    (U : Fin N → E) :
    resamplingMeasure N w U =
      ∑ i : Fin N, ENNReal.ofReal (normalizedImportanceWeight N w U i) •
        Measure.dirac (U i) := by rfl

@[simp, grind =]
theorem resamplingMeasure_apply {E : Type*} [MeasurableSpace E] (N : ℕ) (w : E → ℝ)
    (U : Fin N → E) {s : Set E} (hs : MeasurableSet s) :
    resamplingMeasure N w U s =
      ∑ i : Fin N, ENNReal.ofReal (normalizedImportanceWeight N w U i) *
        s.indicator 1 (U i) := by
  rw [resamplingMeasure_def, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (U i) hs]

theorem isProbabilityMeasure_resamplingMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    (hN : 0 < N) {w : E → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (U : Fin N → E) :
    IsProbabilityMeasure (resamplingMeasure N w U) := by
  refine ⟨?_⟩
  rw [resamplingMeasure_apply N w U MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ normalizedImportanceWeight_nonneg N hw_nn U i,
    sum_normalizedImportanceWeight_eq_one hN w U, ENNReal.ofReal_one]

/-- Measurability of the parametric empirical resampling measure family. -/
theorem measurable_resamplingMeasure_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (N : ℕ) (g : Ω → E → ℝ) (hg : Measurable (Function.uncurry g)) {U : Ω → Fin N → E}
    (hU : Measurable U) :
    Measurable fun ω ↦ resamplingMeasure N (g ω) (U ω) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [resamplingMeasure_apply N _ _ hs]
  have hgU : ∀ i : Fin N, Measurable fun ω ↦ g ω (U ω i) := fun i ↦
    hg.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hU))
  have hsum : Measurable fun ω ↦ ∑ j : Fin N, g ω (U ω j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hgU j
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hw_bar : Measurable fun ω ↦ normalizedImportanceWeight N (g ω) (U ω) i := by
    simp only [normalizedImportanceWeight_apply]
    exact Measurable.ite (measurableSet_lt measurable_const hsum)
      ((hgU i).div hsum) measurable_const
  exact (ENNReal.measurable_ofReal.comp hw_bar).mul
    ((measurable_const.indicator hs).comp ((measurable_pi_apply i).comp hU))

/-- Importance-resampling Markov kernel from `U \in E^N` to `E` (`\eqref{eq:recon}`). -/
def resamplingKernel {E : Type*} [MeasurableSpace E] (N : ℕ) {w : E → ℝ} (hw : Measurable w) :
    Kernel (Fin N → E) E where
  toFun := resamplingMeasure N w
  measurable' :=
    measurable_resamplingMeasure_comp N (fun _ ↦ w) (hw.comp measurable_snd) measurable_id

theorem resamplingKernel_def {E : Type*} [MeasurableSpace E] (N : ℕ) {w : E → ℝ}
    (hw : Measurable w) : ⇑(resamplingKernel N hw) = resamplingMeasure N w := by rfl

@[simp, grind =]
theorem resamplingKernel_apply {E : Type*} [MeasurableSpace E] (N : ℕ) {w : E → ℝ}
    (hw : Measurable w) (U : Fin N → E) :
    resamplingKernel N hw U = resamplingMeasure N w U := by rfl

theorem isMarkovKernel_resamplingKernel {E : Type*} [MeasurableSpace E] {N : ℕ} (hN : 0 < N)
    {w : E → ℝ} (hw : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) :
    IsMarkovKernel (resamplingKernel N hw) :=
  ⟨fun U ↦ by rw [resamplingKernel_apply]; exact isProbabilityMeasure_resamplingMeasure hN hw_nn U⟩

/-- Marginal distribution `\widehat{\pi}_N(\cdot \mid \boldsymbol{c})` of importance resampling
under i.i.d. fiber draws `U \sim \mu^{\otimes N}`. -/
def resampledLaw {E : Type*} [MeasurableSpace E] (μ : Measure E) (N : ℕ) {w : E → ℝ}
    (hw : Measurable w) : Measure E :=
  resamplingKernel N hw ∘ₘ Measure.pi (fun _ : Fin N ↦ μ)

theorem resampledLaw_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (N : ℕ) {w : E → ℝ}
    (hw : Measurable w) :
    resampledLaw μ N hw = resamplingKernel N hw ∘ₘ Measure.pi (fun _ : Fin N ↦ μ) := by rfl

theorem isProbabilityMeasure_resampledLaw {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {w : E → ℝ} (hw : Measurable w)
    (hw_nn : ∀ x, 0 ≤ w x) : IsProbabilityMeasure (resampledLaw μ N hw) := by
  have : IsMarkovKernel (resamplingKernel N hw) := isMarkovKernel_resamplingKernel hN hw hw_nn
  rw [resampledLaw_def]; infer_instance

/-- Explicit total-variation error constant `C(Z, M_2) = 8 \sqrt{M_2} / Z + 8 M_2 / Z^2`
for importance resampling, depending only on the mean `Z` and second moment
`M_2` of `w`. -/
def resamplingTVConst (Z M2 : ℝ) : ℝ :=
  8 * Real.sqrt M2 / Z + 8 * M2 / Z ^ 2

theorem resamplingTVConst_def (Z M2 : ℝ) :
    resamplingTVConst Z M2 = 8 * Real.sqrt M2 / Z + 8 * M2 / Z ^ 2 := by rfl

@[simp, grind =]
theorem resamplingTVConst_apply (Z M2 : ℝ) :
    resamplingTVConst Z M2 = 8 * Real.sqrt M2 / Z + 8 * M2 / Z ^ 2 := by rfl

theorem resamplingTVConst_nonneg {Z M2 : ℝ} (hZ : 0 ≤ Z) (hM2 : 0 ≤ M2) :
    0 ≤ resamplingTVConst Z M2 := by rw [resamplingTVConst_apply]; positivity

/-- Lebesgue integral of `ENNReal.ofReal ∘ f` equals `ENNReal.ofReal` of the Bochner integral for
nonnegative integrable `f`. -/
theorem lintegral_ofReal_eq_integral_of_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nn)).symm

/-- Normalizing a nonnegative integrable weight with positive integral yields a probability measure.
-/
theorem isProbabilityMeasure_normalizedDensity_ofReal {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {w : E → ℝ} (hw_int : Integrable w μ)
    (hw_nn : ∀ x, 0 ≤ w x) (hZ : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (w x))) := by
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [lintegral_ofReal_eq_integral_of_nonneg hw_int hw_nn]; exact ENNReal.ofReal_pos.mpr hZ
  · rw [lintegral_ofReal_eq_integral_of_nonneg hw_int hw_nn]; exact ENNReal.ofReal_ne_top

private lemma memLp_empAvg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {N : ℕ} {g : E → ℝ} (hg : MemLp g 2 μ) :
    MemLp (fun U : Fin N → E ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (U i)) 2
      (Measure.pi (fun _ : Fin N ↦ μ)) :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ μ) i)).const_mul _

/-- Expectation of the empirical average under an i.i.d. product probability measure. -/
theorem integral_empAvg_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {g : E → ℝ} (hg : Integrable g μ) :
    ∫ U : Fin N → E, (N : ℝ)⁻¹ * ∑ i : Fin N, g (U i) ∂Measure.pi (fun _ : Fin N ↦ μ) =
      ∫ x, g x ∂μ := by
  let μN := Measure.pi (fun _ : Fin N ↦ μ)
  have hi_int : ∀ i : Fin N, Integrable (fun U : Fin N → E ↦ g (U i)) μN := fun i ↦
    ((measurePreserving_eval (fun _ : Fin N ↦ μ) i).integrable_comp
      hg.aestronglyMeasurable).mpr hg
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
  have hterm : ∀ i : Fin N, ∫ U : Fin N → E, g (U i) ∂μN = ∫ x, g x ∂μ := fun i ↦ by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq]
    refine (integral_map (measurable_pi_apply i).aemeasurable ?_).symm
    dsimp only [μN]
    rw [(measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq]
    exact hg.aestronglyMeasurable
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

private lemma variance_empAvg_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {g : E → ℝ} (hg : MemLp g 2 μ) :
    Var[fun U : Fin N → E ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (U i);
        Measure.pi (fun _ : Fin N ↦ μ)] ≤ (∫ x, g x ^ 2 ∂μ) / N := by
  rw [variance_const_mul]
  have hpi := variance_sum_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ g) (fun _ ↦ hg)
  rw [show (∑ i : Fin N, fun U : Fin N → E ↦ g (U i)) = fun U ↦ ∑ i : Fin N, g (U i) from
    funext fun U ↦ by simp] at hpi
  rw [hpi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hle : Var[g; μ] ≤ ∫ x, g x ^ 2 ∂μ := by
    simpa [Pi.pow_apply] using variance_le_expectation_sq (μ := μ) hg.aestronglyMeasurable
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * Var[g; μ]) = Var[g; μ] / N := by field_simp [hNpos.ne']
    _ ≤ (∫ x, g x ^ 2 ∂μ) / N := div_le_div_of_nonneg_right hle hNpos.le

private lemma integral_abs_empAvg_sub_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {g : E → ℝ} (hg : MemLp g 2 μ) :
    ∫ U : Fin N → E, |(N : ℝ)⁻¹ * ∑ i : Fin N, g (U i) - ∫ x, g x ∂μ|
        ∂Measure.pi (fun _ : Fin N ↦ μ) ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) / Real.sqrt N := by
  let μN := Measure.pi (fun _ : Fin N ↦ μ)
  let GN : (Fin N → E) → ℝ := fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (U i)
  have hGN_lp : MemLp GN 2 μN := memLp_empAvg hg
  have hsq : ∫ U, |GN U - ∫ x, g x ∂μ| ^ 2 ∂μN = Var[GN; μN] := by
    simp_rw [sq_abs]
    rw [variance_eq_integral hGN_lp.aestronglyMeasurable.aemeasurable]
    dsimp only [GN]; rw [integral_empAvg_eq hN (hg.integrable one_le_two)]
  have h1 := (integral_le_sqrt_integral_sq (hGN_lp.sub (memLp_const _)).abs).trans_eq
    (congrArg Real.sqrt hsq)
  have h2 := h1.trans (Real.sqrt_le_sqrt (variance_empAvg_le hN hg))
  rwa [Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _)] at h2

private lemma tail_empAvg_prob_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {w : E → ℝ} (hw_lp : MemLp w 2 μ)
    {B : ℝ} (hZ : 0 < B) (hB : B = ∫ x, w x ∂μ) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
        {U : Fin N → E | (N : ℝ)⁻¹ * ∑ i : Fin N, w (U i) < B / 2} ≤
      4 * (∫ x, w x ^ 2 ∂μ) / (B ^ 2 * Real.sqrt N) := by
  let μN := Measure.pi (fun _ : Fin N ↦ μ)
  let BN : (Fin N → E) → ℝ := fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, w (U i)
  have hsub : {U : Fin N → E | BN U < B / 2} ⊆ {U : Fin N → E | B / 2 ≤ |BN U - μN[BN]|} :=
    fun U hU ↦ by
      rw [Set.mem_ofPred_eq, show μN[BN] = B from
        (integral_empAvg_eq hN (hw_lp.integrable one_le_two)).trans hB.symm]
      have hlt : BN U < B / 2 := hU
      exact (by linarith : B / 2 ≤ B - BN U).trans ((le_abs_self _).trans (by rw [abs_sub_comm]))
  have hcheb := meas_ge_le_variance_div_sq (μ := μN) (memLp_empAvg hw_lp) (half_pos hZ)
  have hreal : μN.real {U : Fin N → E | BN U < B / 2} ≤ Var[BN; μN] / (B / 2) ^ 2 := calc
    μN.real {U : Fin N → E | BN U < B / 2} ≤ μN.real {U | B / 2 ≤ |BN U - μN[BN]|} :=
      measureReal_mono hsub
    _ ≤ (ENNReal.ofReal (Var[BN; μN] / (B / 2) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = Var[BN; μN] / (B / 2) ^ 2 :=
        ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  have hsqrt_le : Real.sqrt N ≤ N := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc Real.sqrt N = 1 * Real.sqrt N := (one_mul _).symm
      _ ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr h1) (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  calc μN.real {U : Fin N → E | BN U < B / 2}
      ≤ ((∫ x, w x ^ 2 ∂μ) / N) / (B / 2) ^ 2 :=
        hreal.trans (div_le_div_of_nonneg_right (variance_empAvg_le hN hw_lp) (sq_nonneg _))
    _ = (4 * (∫ x, w x ^ 2 ∂μ) / B ^ 2) * (N : ℝ)⁻¹ := by field_simp [hZ.ne']; norm_num
    _ ≤ (4 * (∫ x, w x ^ 2 ∂μ) / B ^ 2) * (Real.sqrt N)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hsqrt_le)
        (by have := integral_nonneg (μ := μ) fun x ↦ sq_nonneg (w x); positivity)
    _ = 4 * (∫ x, w x ^ 2 ∂μ) / (B ^ 2 * Real.sqrt N) := by ring

/-- **Explicit finite-sample Lemma 3.4**: for every `N \ge 1`, the total
variation distance between the resampled law and the normalized conditional posterior is bounded
by `resamplingTVConst Z M_2 / \sqrt{N}`. -/
theorem tvDist_resampledLaw_le_explicit {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_lp : MemLp w 2 μ) (hZ : 0 < ∫ x, w x ∂μ) {N : ℕ} (hN : 0 < N) :
    tvDist (resampledLaw μ N hw_meas)
        (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (w x))) ≤
      resamplingTVConst (∫ x, w x ∂μ) (∫ x, w x ^ 2 ∂μ) / Real.sqrt N := by
  set B := ∫ x, w x ∂μ; set M2 := ∫ x, w x ^ 2 ∂μ
  let μN := Measure.pi (fun _ : Fin N ↦ μ)
  let πCond := normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (w x))
  have hw_int : Integrable w μ := hw_lp.integrable one_le_two
  have : IsProbabilityMeasure πCond := isProbabilityMeasure_normalizedDensity_ofReal hw_int hw_nn hZ
  have : IsMarkovKernel (resamplingKernel N hw_meas) :=
    isMarkovKernel_resamplingKernel hN hw_meas hw_nn
  have : IsProbabilityMeasure (resampledLaw μ N hw_meas) :=
    isProbabilityMeasure_resampledLaw μ hN hw_meas hw_nn
  let c : ℝ := 4 * Real.sqrt M2 / (B * Real.sqrt N) + 4 * M2 / (B ^ 2 * Real.sqrt N)
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ c := by positivity
  have hetv : etvDist (resampledLaw μ N hw_meas) πCond ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]
    intro s hs
    let fN : (Fin N → E) → ℝ := fun U ↦ ((resamplingKernel N hw_meas U) s).toReal
    have hL : (resampledLaw μ N hw_meas).real s = ∫ U : Fin N → E, fN U ∂μN := by
      rw [resampledLaw_def, Measure.real, Measure.bind_apply hs (Kernel.aemeasurable _),
        integral_toReal ((Kernel.measurable_coe _ hs).aemeasurable)
          (ae_of_all μN fun _ ↦ measure_lt_top _ _)]
    let g : E → ℝ := s.indicator w
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn x) x
    have hg_le_w : ∀ x, |g x| ≤ w x := fun x ↦ by
      rw [abs_of_nonneg (hg_nn x)]; by_cases hx : x ∈ s <;> simp [g, hx, hw_nn x]
    have hg_lp : MemLp g 2 μ := hw_lp.mono' (hw_meas.indicator hs).aestronglyMeasurable
      (ae_of_all μ fun x ↦ by simpa [Real.norm_eq_abs] using hg_le_w x)
    have hg_sq_le : ∫ x, g x ^ 2 ∂μ ≤ M2 :=
      integral_mono hg_lp.integrable_sq hw_lp.integrable_sq fun x ↦ by
        simpa [sq_abs] using sq_le_sq.mpr ((hg_le_w x).trans (le_abs_self _))
    set A := ∫ x, g x ∂μ
    have hA_nn : 0 ≤ A := integral_nonneg hg_nn
    have hA_le : A ≤ B :=
      integral_mono (hg_lp.integrable one_le_two) hw_int fun x ↦ (le_abs_self _).trans (hg_le_w x)
    have hR : πCond.real s = A / B := by
      rw [normalizedDensityMeasure_real_apply _ _ hs,
        lintegral_ofReal_eq_integral_of_nonneg hw_int hw_nn, ENNReal.toReal_ofReal hZ.le]
      have hset : ∫⁻ x in s, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal A := by
        rw [← lintegral_indicator hs,
          show s.indicator (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ENNReal.ofReal (g x) from
            funext fun x ↦ by by_cases hx : x ∈ s <;> simp [g, hx],
          lintegral_ofReal_eq_integral_of_nonneg (hg_lp.integrable one_le_two) hg_nn]
      rw [hset, ENNReal.toReal_ofReal hA_nn]
    let AN : (Fin N → E) → ℝ := fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (U i)
    let BN : (Fin N → E) → ℝ := fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, w (U i)
    have hfN_bd : ∀ U, 0 ≤ fN U ∧ fN U ≤ 1 := fun U ↦ by
      have : IsProbabilityMeasure (resamplingMeasure N w U) :=
        isProbabilityMeasure_resamplingMeasure hN hw_nn U
      exact ⟨ENNReal.toReal_nonneg,
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [fN] using prob_le_one)⟩
    have hfN_int : Integrable fN μN := Integrable.of_bound
      ((resamplingKernel N hw_meas).measurable_coe hs).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all μN fun U ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfN_bd U).1]; exact (hfN_bd U).2)
    let tailSet : Set (Fin N → E) := {U | BN U < B / 2}
    have htail_meas : MeasurableSet tailSet := measurableSet_lt
      (measurable_const.mul (Finset.measurable_sum Finset.univ
        fun i _ ↦ hw_meas.comp (measurable_pi_apply i))) measurable_const
    have hAN_int : Integrable (fun U ↦ |AN U - A|) μN :=
      ((memLp_empAvg hg_lp).integrable one_le_two |>.sub (integrable_const A)).abs
    have hBN_int : Integrable (fun U ↦ |BN U - B|) μN :=
      ((memLp_empAvg hw_lp).integrable one_le_two |>.sub (integrable_const B)).abs
    have hsum_int : Integrable (fun U ↦ (2 / B) * (|AN U - A| + |BN U - B|)) μN :=
      (hAN_int.add hBN_int).const_mul (2 / B)
    have hrhs_int : Integrable (fun U ↦ (2 / B) * (|AN U - A| + |BN U - B|) +
        tailSet.indicator (fun _ ↦ (1 : ℝ)) U) μN :=
      hsum_int.add ((integrable_const (1 : ℝ)).indicator htail_meas)
    have hpt : ∀ U : Fin N → E, |fN U - A / B| ≤ (2 / B) * (|AN U - A| + |BN U - B|) +
        tailSet.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
      have hAB_mem : A / B ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hA_nn hZ.le, div_le_one_of_le₀ hA_le hZ.le⟩
      by_cases hU : B / 2 ≤ BN U
      · have hBN_pos : 0 < BN U := lt_of_lt_of_le (half_pos hZ) hU
        have hsum_pos : 0 < ∑ i : Fin N, w (U i) :=
          pos_of_mul_pos_right hBN_pos (inv_nonneg.mpr (Nat.cast_nonneg N))
        have hfN_eq : fN U = AN U / BN U := by
          simp only [fN, resamplingKernel_apply, resamplingMeasure_apply _ _ _ hs]
          rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (by by_cases hmem : U i ∈ s <;> simp [hmem])]
          have hterm : ∀ i : Fin N, (ENNReal.ofReal (normalizedImportanceWeight N w U i) *
              s.indicator (1 : E → ℝ≥0∞) (U i)).toReal =
              s.indicator w (U i) / ∑ j : Fin N, w (U j) := fun i ↦ by
            rw [normalizedImportanceWeight_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hsum_pos).elim]
            by_cases hmem : U i ∈ s
            · simp [hmem, ENNReal.toReal_ofReal (div_nonneg (hw_nn (U i)) hsum_pos.le)]
            · simp [hmem]
          simp_rw [hterm, ← Finset.sum_div]
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          simp only [AN, BN, g]; field_simp [hNne, hsum_pos.ne']
        have hid : AN U / BN U - A / B = ((AN U - A) * B - A * (BN U - B)) / (B * BN U) := by
          field_simp [hZ.ne', hBN_pos.ne']; ring
        have hnum : |(AN U - A) * B - A * (BN U - B)| ≤ (|AN U - A| + |BN U - B|) * B := calc
          |(AN U - A) * B - A * (BN U - B)| ≤ |(AN U - A) * B| + |A * (BN U - B)| := abs_sub _ _
          _ = |AN U - A| * B + A * |BN U - B| := by
              rw [abs_mul, abs_mul, abs_of_pos hZ, abs_of_nonneg hA_nn]
          _ ≤ |AN U - A| * B + B * |BN U - B| := by gcongr
          _ = (|AN U - A| + |BN U - B|) * B := by ring
        have hquot : |fN U - A / B| ≤ (2 / B) * (|AN U - A| + |BN U - B|) := by
          rw [hfN_eq, hid, abs_div, abs_of_pos (mul_pos hZ hBN_pos)]
          calc |(AN U - A) * B - A * (BN U - B)| / (B * BN U)
              ≤ ((|AN U - A| + |BN U - B|) * B) / (B * BN U) :=
                div_le_div_of_nonneg_right hnum (mul_pos hZ hBN_pos).le
            _ ≤ ((|AN U - A| + |BN U - B|) * B) / (B * (B / 2)) :=
                div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
                  hZ.le) (mul_pos hZ (half_pos hZ)) (mul_le_mul_of_nonneg_left hU hZ.le)
            _ = (2 / B) * (|AN U - A| + |BN U - B|) := by field_simp [hZ.ne']
        have htail_nn : 0 ≤ tailSet.indicator (fun _ ↦ (1 : ℝ)) U :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
        linarith
      · have h1 : |fN U - A / B| ≤ 1 := by
          rw [abs_sub_le_iff]; constructor <;>
            linarith [(hfN_bd U).1, (hfN_bd U).2, hAB_mem.1, hAB_mem.2]
        have hfirst_nn : 0 ≤ (2 / B) * (|AN U - A| + |BN U - B|) := by positivity
        rw [Set.indicator_of_mem (lt_of_not_ge hU)]; linarith
    have hdiff_abs : |(resampledLaw μ N hw_meas).real s - πCond.real s| ≤
        (2 / B) * ((∫ U, |AN U - A| ∂μN) + ∫ U, |BN U - B| ∂μN) + μN.real tailSet := by
      rw [hL, hR, ← show ∫ _ : Fin N → E, A / B ∂μN = A / B by simp [probReal_univ],
        ← integral_sub hfN_int (integrable_const (A / B))]
      calc |∫ U, (fN U - A / B) ∂μN| ≤ ∫ U, |fN U - A / B| ∂μN := abs_integral_le_integral_abs
        _ ≤ ∫ U, ((2 / B) * (|AN U - A| + |BN U - B|) +
              tailSet.indicator (fun _ ↦ (1 : ℝ)) U) ∂μN :=
            integral_mono (hfN_int.sub (integrable_const (A / B))).abs hrhs_int hpt
        _ = (2 / B) * ((∫ U, |AN U - A| ∂μN) + ∫ U, |BN U - B| ∂μN) + μN.real tailSet := by
            rw [integral_add hsum_int ((integrable_const (1 : ℝ)).indicator htail_meas),
              integral_const_mul, integral_add hAN_int hBN_int,
              integral_indicator htail_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hAN_bd : ∫ U, |AN U - A| ∂μN ≤ Real.sqrt M2 / Real.sqrt N :=
      (integral_abs_empAvg_sub_le hN hg_lp).trans
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hg_sq_le) (Real.sqrt_nonneg _))
    have hBN_bd : ∫ U, |BN U - B| ∂μN ≤ Real.sqrt M2 / Real.sqrt N :=
      integral_abs_empAvg_sub_le hN hw_lp
    have htail_bd : μN.real tailSet ≤ 4 * M2 / (B ^ 2 * Real.sqrt N) :=
      tail_empAvg_prob_le hN hw_lp hZ rfl
    have htotal : (resampledLaw μ N hw_meas).real s - πCond.real s ≤ c := by
      have h1 : (resampledLaw μ N hw_meas).real s - πCond.real s ≤
          |(resampledLaw μ N hw_meas).real s - πCond.real s| := le_abs_self _
      have h2 : (2 / B) * ((∫ U, |AN U - A| ∂μN) + ∫ U, |BN U - B| ∂μN) + μN.real tailSet ≤
          (2 / B) * (Real.sqrt M2 / Real.sqrt N + Real.sqrt M2 / Real.sqrt N) +
            4 * M2 / (B ^ 2 * Real.sqrt N) := by gcongr
      have h3 : (2 / B) * (Real.sqrt M2 / Real.sqrt N + Real.sqrt M2 / Real.sqrt N) +
          4 * M2 / (B ^ 2 * Real.sqrt N) = c := by simp only [c]; ring
      linarith
    simp only [Measure.real] at htotal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (resampledLaw μ N hw_meas) s),
      ← ENNReal.ofReal_toReal (measure_ne_top πCond s),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2c : (2 : ℝ≥0∞) * ENNReal.ofReal c =
      ENNReal.ofReal (resamplingTVConst B M2 / Real.sqrt N) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; simp only [c, resamplingTVConst_apply]; ring
  rw [h2c] at hetv; rw [tvDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (resamplingTVConst_nonneg hZ.le hM2_nn)
      (Real.sqrt_nonneg N)))

/-- **Lemma 3.4**: there exists `C \ge 0`, depending only on the first and
second moments of `w` under `\mu`, such that `d_{\mathrm{TV}}(\widehat{\pi}_N, \pi) \le C /
\sqrt{N}` for all `N \ge 1`. -/
theorem tvDist_resampledLaw_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_lp : MemLp w 2 μ) (hZ : 0 < ∫ x, w x ∂μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      tvDist (resampledLaw μ N hw_meas)
        (normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (w x))) ≤ C / Real.sqrt N :=
  ⟨resamplingTVConst (∫ x, w x ∂μ) (∫ x, w x ^ 2 ∂μ),
    resamplingTVConst_nonneg hZ.le (integral_nonneg fun _ ↦ sq_nonneg _),
    fun _ hN ↦ tvDist_resampledLaw_le_explicit hw_meas hw_nn hw_lp hZ hN⟩

/-- General fiber `L^2` condition: if `\mu_c` has positive density `q_c` with respect to
`\nu_{\mathrm{fiber}}` and `\psi^2 / q_c` is `\nu_{\mathrm{fiber}}`-integrable, then
`\psi / q_c \in L^2(\mu_c)`. -/
theorem memLp_div_of_integrable_sq_div {E : Type*} [MeasurableSpace E] {ψ q_c : E → ℝ}
    (ν_fiber : Measure E) (hψ_meas : Measurable ψ) (hq_meas : Measurable q_c)
    (hq_pos : ∀ᵐ θ ∂ν_fiber, 0 < q_c θ)
    (hL2 : Integrable (fun θ ↦ ψ θ ^ 2 / q_c θ) ν_fiber) :
    MemLp (fun θ ↦ ψ θ / q_c θ) 2
      (ν_fiber.withDensity (fun θ ↦ ENNReal.ofReal (q_c θ))) := by
  have hm : Measurable fun θ ↦ ψ θ / q_c θ := hψ_meas.div hq_meas
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_withDensity_iff hq_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hL2.congr (hq_pos.mono fun θ hθ ↦ ?_)
  simp only [ENNReal.toReal_ofReal hθ.le]
  field_simp [hθ.ne']

/-- Fiber `L^2` condition (`\eqref{eq:L2-condition}`): if `\mu_c` has positive density `q_c` with
respect to `\nu_{\mathrm{fiber}}` and `(\tilde{\pi} / J_\xi)^2 / q_c` is `\nu_{\mathrm{fiber}}`-
integrable, then `w(\theta) = (\tilde{\pi}(\theta) / J_\xi(\theta)) / q_c(\theta)` lies in
`L^2(\mu_c)`. -/
theorem memLp_importanceWeight_of_integrable_sq_div {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {tildePi q_c : E → ℝ} (ν_fiber : Measure E) (h_tilde_meas : Measurable tildePi)
    (hq_meas : Measurable q_c) (hq_pos : ∀ᵐ θ ∂ν_fiber, 0 < q_c θ)
    (hL2 : Integrable (fun θ ↦ (tildePi θ / coareaJacobian f θ) ^ 2 / q_c θ) ν_fiber) :
    MemLp (fun θ ↦ (tildePi θ / coareaJacobian f θ) / q_c θ) 2
      (ν_fiber.withDensity (fun θ ↦ ENNReal.ofReal (q_c θ))) :=
  memLp_div_of_integrable_sq_div ν_fiber
    (h_tilde_meas.div (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ f))))
    hq_meas hq_pos hL2

end ImportanceResampling

end Papers.arxiv_2607_13243
