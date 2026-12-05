module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Measurability

/-!
# Heavy-Tailed Inhomogeneous Random Graph Model and Graph Observables

This module formalizes the inhomogeneous random graph model $\mathbb{G}_n(\alpha, \varepsilon)$
with independent Pareto vertex weights, the general symmetric-kernel inhomogeneous random graph
framework, vertex exchangeability, conditional binomial degree laws, hub vertex sets, connected
component observables, the upper incomplete Gamma identity for $\xi_\lambda$, and the canonical
infinite-mean scaling witness under standard Lean axioms.

## Main declarations

- **Pareto weight law and moments**:
  `Papers.arxiv_2610_29564.paretoLaw`, `Papers.arxiv_2610_29564.paretoLaw_real_Ioi`,
  `Papers.arxiv_2610_29564.paretoLaw_real_Ici`,
  `Papers.arxiv_2610_29564.integral_id_paretoLaw`,
  `Papers.arxiv_2610_29564.not_integrable_id_paretoLaw`,
  `Papers.arxiv_2610_29564.variance_id_paretoLaw`,
  `Papers.arxiv_2610_29564.not_memLp_two_id_paretoLaw`.
- **Upper incomplete Gamma and $\xi_\lambda$**:
  `Papers.arxiv_2610_29564.upperIncompleteGamma`, `Papers.arxiv_2610_29564.xiConst`,
  `Papers.arxiv_2610_29564.xiConst_pos_and_lt_one`,
  `Papers.arxiv_2610_29564.xiConst_eq_upperIncompleteGamma`.
- **Product weight law, general kernel model, and rank-one model**:
  `Papers.arxiv_2610_29564.SampleSpace`, `Papers.arxiv_2610_29564.weightLaw`,
  `Papers.arxiv_2610_29564.generalGraphKernel`, `Papers.arxiv_2610_29564.generalModelLaw`,
  `Papers.arxiv_2610_29564.edgeProbUnit`, `Papers.arxiv_2610_29564.graphKernel`,
  `Papers.arxiv_2610_29564.modelLaw`, `Papers.arxiv_2610_29564.graphLaw`,
  `Papers.arxiv_2610_29564.permSample`, `Papers.arxiv_2610_29564.map_permSample_modelLaw`,
  `Papers.arxiv_2610_29564.integral_mul_degreeRV_modelLaw`.
- **Degrees, hubs, connected components, diameter guard, and canonical scaling**:
  `Papers.arxiv_2610_29564.degreeRV`, `Papers.arxiv_2610_29564.isolatedCount`,
  `Papers.arxiv_2610_29564.coreHubs`, `Papers.arxiv_2610_29564.weakHubs`,
  `Papers.arxiv_2610_29564.closedWeakHubs`, `Papers.arxiv_2610_29564.componentsDesc`,
  `Papers.arxiv_2610_29564.largestComponentFinset`,
  `Papers.arxiv_2610_29564.largestComponentCard`,
  `Papers.arxiv_2610_29564.secondLargestComponentCard`,
  `Papers.arxiv_2610_29564.largestComponentSubgraph`,
  `Papers.arxiv_2610_29564.ediam_le_two_iff_connected_and_diam_le_two`,
  `Papers.arxiv_2610_29564.canonicalEps`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.1 (`\label{sec:modeldescription}`, lines 436–555):
  - Eq. (1.1) & lines 452–460: `paretoLaw`, `paretoLaw_real_Ioi`,
    `paretoLaw_real_Ici`, `integral_id_paretoLaw`, `not_integrable_id_paretoLaw`,
    `variance_id_paretoLaw`, `not_memLp_two_id_paretoLaw`.
  - Eq. (1.2) & lines 462–479: `weightLaw`, `edgeProbUnit`, `graphKernel`,
    `modelLaw`, `graphLaw`, `permSample`, `map_permSample_modelLaw`,
    `integral_mul_degreeRV_modelLaw`.
  - Eq. (1.3) (`\label{eq:degree_i}`, lines 519–525): `degreeRV`, `isolatedCount`.
  - Definitions 1.1–1.3 (`\label{core}`, lines 528–551):
    `coreHubs`, `weakHubs`, `closedWeakHubs`, `weakHubs_subset_closedWeakHubs`,
    `coreHubs_subset_weakHubs`.
  - Connected components & graph diameter (lines 552–554): `componentsDesc`,
    `largestComponentFinset`, `largestComponentCard`, `secondLargestComponentCard`,
    `largestComponentSubgraph`, `ediam_le_two_iff_connected_and_diam_le_two`.
- Section 1.2 (line 711) & Lemma 3.13 (`\label{isolatedornot}`, line 1180):
  `upperIncompleteGamma`, `xiConst`, `xiConst_pos_and_lt_one`,
  `xiConst_eq_upperIncompleteGamma`.
- Section 1.2.2 (line 697): `canonicalEps`, `canonicalEps_pos`, `canonicalEps_rpow_alpha`,
  `tendsto_canonicalEps_zero`.
- Appendix A.3 (`\label{isolated_vertices_with_small_weight}`, lines 2185–2199):
  `generalGraphKernel`, `generalModelLaw`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Pareto weight distribution, tails, and moments -/

/-- The Pareto fitness distribution on $[1, \infty)$ with shape parameter $\alpha > 0$ and scale
$1$, totalized to `Measure.dirac 1` for $\alpha \le 0$ so that it is unconditionally a probability
measure for all $\alpha \in \mathbb{R}$. -/
noncomputable def paretoLaw (α : ℝ) : Measure ℝ :=
  if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1

/-- Definitional unfolding of `paretoLaw`. -/
theorem paretoLaw_def (α : ℝ) :
    paretoLaw α = if 0 < α then ProbabilityTheory.paretoMeasure 1 α else Measure.dirac 1 := rfl

/-- For $\alpha > 0$, `paretoLaw α` coincides with `ProbabilityTheory.paretoMeasure 1 α`. -/
@[simp, grind =]
theorem paretoLaw_of_pos {α : ℝ} (hα : 0 < α) :
    paretoLaw α = ProbabilityTheory.paretoMeasure 1 α := by rw [paretoLaw_def, ite_eq_left hα]

/-- For $\alpha \le 0$, `paretoLaw α` reduces to `Measure.dirac 1`. -/
@[simp]
theorem paretoLaw_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    paretoLaw α = Measure.dirac 1 := by rw [paretoLaw_def, ite_eq_right (not_lt.mpr hα)]

/-- `paretoLaw α` is unconditionally a probability measure for all $\alpha \in \mathbb{R}$. -/
instance instIsProbabilityMeasureParetoLaw (α : ℝ) : IsProbabilityMeasure (paretoLaw α) := by
  rw [paretoLaw_def]; split_ifs with hα
  · exact isProbabilityMeasure_paretoMeasure zero_lt_one hα
  · infer_instance

/-- For $\alpha > 0$, `paretoLaw α` has no atoms (`NullSingletonClass`). -/
theorem noAtoms_paretoLaw {α : ℝ} (hα : 0 < α) : NullSingletonClass (paretoLaw α) := by
  rw [paretoLaw_of_pos hα, paretoMeasure]; infer_instance

/-- Almost every draw from `paretoLaw α` satisfies $1 \le w$, unconditionally in $\alpha$. -/
theorem ae_one_le_paretoLaw (α : ℝ) : ∀ᵐ w ∂paretoLaw α, 1 ≤ w := by
  by_cases hα : 0 < α
  · rw [paretoLaw_of_pos hα]; exact TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  · rw [paretoLaw_of_nonpos (not_lt.mp hα)]; simp

private lemma measureReal_compl_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]

/-- Exact Pareto survival tail on $(w, \infty)$: for $\alpha > 0$ and $w \ge 1$,
$\mathbb{P}(W > w) = w^{-\alpha}$. -/
theorem paretoLaw_real_Ioi {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    (paretoLaw α).real (Ioi w) = w ^ (-α) := by
  have hw_pos : 0 < w := zero_lt_one.trans_le hw
  rw [← compl_Iic, measureReal_compl_prob (paretoLaw α) measurableSet_Iic]
  have hcdf : (paretoLaw α).real (Iic w) = cdf (paretoMeasure 1 α) w := by
    rw [paretoLaw_of_pos hα]
    let _ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
    exact (cdf_eq_real (paretoMeasure 1 α) w).symm
  rw [hcdf, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα w,
    ite_eq_right (not_lt.mpr hw), one_div, inv_rpow hw_pos.le, ← rpow_neg hw_pos.le]; ring

/-- Exact Pareto survival tail on $[w, \infty)$: for $\alpha > 0$ and $w \ge 1$,
$\mathbb{P}(W \ge w) = w^{-\alpha}$. -/
theorem paretoLaw_real_Ici {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    (paretoLaw α).real (Ici w) = w ^ (-α) := by
  let _ : NullSingletonClass (paretoLaw α) := noAtoms_paretoLaw hα
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := paretoLaw α) (a := w)).symm]
  exact paretoLaw_real_Ioi hα hw

/-- Integral against `paretoLaw α` for $\alpha > 0$ written as a Lebesgue integral over
$(1, \infty)$ against the density $\alpha w^{-(\alpha + 1)}$. -/
theorem integral_paretoLaw_eq_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (g : ℝ → E) :
    ∫ w, g w ∂paretoLaw α = ∫ w in Ioi (1 : ℝ), (α * w ^ (-(α + 1))) • g w := by
  rw [paretoLaw_of_pos hα, TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le g]
  have hind : (fun w : ℝ ↦ paretoPDFReal 1 α w • g w) =
      (Ici (1 : ℝ)).indicator (fun w ↦ (α * w ^ (-(α + 1))) • g w) := by
    ext w; by_cases hw : 1 ≤ w <;> simp [paretoPDFReal, hw]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- For $\alpha > 1$, the Pareto weight mean is $\mathbb{E}[W] = \alpha / (\alpha - 1)$. -/
theorem integral_id_paretoLaw {α : ℝ} (hα : 1 < α) :
    ∫ w, w ∂paretoLaw α = α / (α - 1) := by
  rw [paretoLaw_of_pos (zero_lt_one.trans hα),
    TauCeti.Probability.integral_id_paretoMeasure zero_lt_one hα, mul_one]

/-- For $0 < \alpha \le 1$, the Pareto weight has infinite first moment (`¬ Integrable id`). -/
theorem not_integrable_id_paretoLaw {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ¬ Integrable (id : ℝ → ℝ) (paretoLaw α) := by
  rw [paretoLaw_of_pos hα₀]
  exact TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one hα₀ hα₁

/-- For $\alpha > 2$, the Pareto weight variance is
$\mathrm{Var}(W) = \alpha / ((\alpha - 2)(\alpha - 1)^2)$. -/
theorem variance_id_paretoLaw {α : ℝ} (hα : 2 < α) :
    ProbabilityTheory.variance id (paretoLaw α) = α / ((α - 2) * (α - 1) ^ 2) := by
  rw [paretoLaw_of_pos (by linarith), TauCeti.Probability.variance_id_paretoMeasure zero_lt_one hα]
  ring

/-- For $0 < \alpha \le 2$, the Pareto weight is not in $L^2$. -/
theorem not_memLp_two_id_paretoLaw {α : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) :
    ¬ MemLp (id : ℝ → ℝ) 2 (paretoLaw α) := by
  rw [paretoLaw_of_pos hα₀, memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  simpa [id_eq] using TauCeti.Probability.not_integrable_sq_paretoMeasure zero_lt_one hα₀ hα₂

/-! ### 2. Upper incomplete Gamma function and constant $\xi_\lambda$ -/

/-- The upper incomplete Gamma function $\Gamma(s, x) = \int_x^\infty t^{s - 1} e^{-t}\,dt$. -/
noncomputable def upperIncompleteGamma (s x : ℝ) : ℝ :=
  ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t)

/-- Definitional unfolding of `upperIncompleteGamma`. -/
theorem upperIncompleteGamma_def (s x : ℝ) :
    upperIncompleteGamma s x = ∫ t in Ioi x, t ^ (s - 1) * Real.exp (-t) := rfl

/-- Integrability of the upper incomplete Gamma integrand on $(x, \infty)$ for $x > 0$ and all
$s \in \mathbb{R}$. -/
theorem integrableOn_upperIncompleteGamma {s x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Ioi x) := by
  rcases le_or_gt s 0 with hs | hs
  · refine (integrableOn_exp_neg_Ioi x).const_mul (x ^ (s - 1)) |>.mono' ?_ ?_
    · exact ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (hx.trans ht).ne').mul
        continuous_neg.rexp.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (hx.trans ht).le _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hx ht.le (by linarith)) (Real.exp_pos _).le
  · exact ((Real.GammaIntegral_convergent hs).mono_set (Ioi_subset_Ioi hx.le)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- The asymptotic isolated-vertex probability constant
$\xi_\lambda = \mathbb{E}[\exp(-(\lambda / (1 - \alpha)) W^\alpha)]$ under
$W \sim \mathrm{Pareto}(\alpha)$. -/
noncomputable def xiConst (α lam : ℝ) : ℝ :=
  ∫ w, Real.exp (-(lam / (1 - α)) * w ^ α) ∂paretoLaw α

/-- Definitional unfolding of `xiConst`. -/
theorem xiConst_def (α lam : ℝ) :
    xiConst α lam = ∫ w, Real.exp (-(lam / (1 - α)) * w ^ α) ∂paretoLaw α := rfl

/-- For $\alpha \in (0, 1)$ and $\lambda > 0$, $\xi_\lambda \in (0, 1)$. -/
theorem xiConst_pos_and_lt_one {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    0 < xiConst α lam ∧ xiConst α lam < 1 := by
  set c : ℝ := lam / (1 - α)
  have hc : 0 < c := div_pos hlam (sub_pos.mpr hα₁)
  let f : ℝ → ℝ := fun w ↦ Real.exp (-c * w ^ α)
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const α))
  have hf_int : Integrable f (paretoLaw α) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_one_le_paretoLaw α] with w hw
    have hw₀ : 0 ≤ w ^ α := Real.rpow_nonneg (zero_le_one.trans hw) α
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  constructor
  · have hge : ∀ᵐ w ∂paretoLaw α,
        (Iic (2 : ℝ)).indicator (fun _ ↦ Real.exp (-c * (2 : ℝ) ^ α)) w ≤ f w := by
      filter_upwards [ae_one_le_paretoLaw α] with w hw
      by_cases hw2 : w ≤ 2
      · rw [indicator_of_mem hw2]
        have hpow : w ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (zero_le_one.trans hw) hw2 hα₀.le
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [indicator_of_notMem hw2]; exact (Real.exp_pos _).le
    have hle := integral_mono_ae ((integrable_const _).indicator measurableSet_Iic) hf_int hge
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul] at hle
    have hmeas_pos : 0 < (paretoLaw α).real (Iic 2) := by
      rw [← compl_Ioi, measureReal_compl_prob (paretoLaw α) measurableSet_Ioi,
        paretoLaw_real_Ioi hα₀ (by norm_num : (1 : ℝ) ≤ 2)]
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (z := -α) (by norm_num) (by linarith)]
    exact lt_of_lt_of_le (mul_pos hmeas_pos (Real.exp_pos _)) hle
  · have hle_ec : ∀ᵐ w ∂paretoLaw α, f w ≤ Real.exp (-c) := by
      filter_upwards [ae_one_le_paretoLaw α] with w hw
      have hpow : 1 ≤ w ^ α := Real.one_le_rpow hw hα₀.le
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hle := integral_mono_ae hf_int (integrable_const (Real.exp (-c))) hle_ec
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_le_of_lt hle (Real.exp_lt_one_iff.mpr (by linarith))

/-- Identity
$\xi_\lambda = \frac{\lambda}{1 - \alpha} \Gamma\!\left(-1, \frac{\lambda}{1 - \alpha}\right)$
for $\alpha \in (0, 1)$ and $\lambda > 0$. -/
theorem xiConst_eq_upperIncompleteGamma {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    xiConst α lam = (lam / (1 - α)) * upperIncompleteGamma (-1) (lam / (1 - α)) := by
  set c : ℝ := lam / (1 - α)
  have hc : 0 < c := div_pos hlam (sub_pos.mpr hα₁)
  rw [xiConst_def, integral_paretoLaw_eq_setIntegral_Ioi hα₀]; simp only [smul_eq_mul]
  let g : ℝ → ℝ := fun y ↦ y ^ (-2 : ℝ) * Real.exp (-c * y)
  have hsub := integral_comp_rpow_Ioi_of_pos' (g := g) hα₀ (zero_le_one : (0 : ℝ) ≤ 1)
  rw [Real.one_rpow] at hsub; simp only [smul_eq_mul, g] at hsub
  have hcongr1 : (∫ w in Ioi (1 : ℝ), α * w ^ (-(α + 1)) * Real.exp (-c * w ^ α)) =
      ∫ w in Ioi (1 : ℝ), α * w ^ (α - 1) * ((w ^ α) ^ (-2 : ℝ) * Real.exp (-c * w ^ α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw_pos : 0 < w := zero_lt_one.trans hw
    rw [← Real.rpow_mul hw_pos.le]
    have hmul : α * w ^ (α - 1) * (w ^ (α * (-2 : ℝ)) * Real.exp (-c * w ^ α)) =
        α * (w ^ (α - 1) * w ^ (α * (-2 : ℝ))) * Real.exp (-c * w ^ α) := by ring
    rw [hmul, ← Real.rpow_add hw_pos, show -(α + 1) = α - 1 + α * (-2 : ℝ) by ring]
  rw [hcongr1, hsub]
  let φ : ℝ → ℝ := fun y ↦ c * y
  have himg : φ '' Ioi (1 : ℝ) = Ioi c := by
    ext t; simp only [φ, mem_image, mem_Ioi]
    refine ⟨fun ⟨y, hy, hty⟩ ↦ by nlinarith, fun ht ↦ ⟨t / c, (one_lt_div hc).mpr ht,
      mul_div_cancel₀ t hc.ne'⟩⟩
  have hinj : InjOn φ (Ioi 1) := fun _ _ _ _ hxy ↦ mul_left_cancel₀ hc.ne' hxy
  have hderiv : ∀ y ∈ Ioi (1 : ℝ), HasDerivWithinAt φ c (Ioi 1) y := fun y _ ↦ by
    simpa [φ] using ((hasDerivAt_id y).const_mul c).hasDerivWithinAt
  have hsub2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t ↦ t ^ (-1 - 1 : ℝ) * Real.exp (-t))
  rw [himg] at hsub2; simp only [abs_of_pos hc, smul_eq_mul, φ] at hsub2
  rw [upperIncompleteGamma_def, hsub2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [show (-1 - 1 : ℝ) = -2 by norm_num, show -(c * y) = -c * y by ring,
    Real.mul_rpow hc.le (zero_lt_one.trans hy).le]
  have hc_pow : c * (c * (c ^ (-2 : ℝ) * y ^ (-2 : ℝ) * Real.exp (-c * y))) =
      (c ^ (1 : ℝ) * c ^ (1 : ℝ) * c ^ (-2 : ℝ)) * (y ^ (-2 : ℝ) * Real.exp (-c * y)) := by
    rw [Real.rpow_one]; ring
  rw [hc_pow, ← Real.rpow_add hc, ← Real.rpow_add hc]; norm_num

/-! ### 3. Sample space, product weight law, and general/rank-one graph kernels -/

/-- Canonical joint sample space for $n$-vertex inhomogeneous random graphs:
pairs `(w, G)` consisting of the fitness vector `w : Fin n → ℝ` and simple graph
`G : SimpleGraph (Fin n)`. -/
abbrev SampleSpace (n : ℕ) : Type := (Fin n → ℝ) × SimpleGraph (Fin n)

/-- Product law of $n$ independent `paretoLaw α` vertex weights on `Fin n → ℝ`. -/
noncomputable def weightLaw (n : ℕ) (α : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ paretoLaw α)

/-- Definitional unfolding of `weightLaw`. -/
theorem weightLaw_def (n : ℕ) (α : ℝ) :
    weightLaw n α = Measure.pi (fun _ : Fin n ↦ paretoLaw α) := rfl

/-- `weightLaw n α` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureWeightLaw (n : ℕ) (α : ℝ) :
    IsProbabilityMeasure (weightLaw n α) := by rw [weightLaw_def]; infer_instance

/-- Coordinate projections `w ↦ w i` are mutually independent under `weightLaw n α`. -/
theorem iIndepFun_eval_weightLaw (n : ℕ) (α : ℝ) :
    iIndepFun (fun (i : Fin n) (w : Fin n → ℝ) ↦ w i) (weightLaw n α) :=
  iIndepFun_pi (μ := fun _ : Fin n ↦ paretoLaw α) (fun _ ↦ aemeasurable_id)

/-- Each coordinate `w ↦ w i` has distribution `paretoLaw α` under `weightLaw n α`. -/
theorem hasLaw_eval_weightLaw (n : ℕ) (α : ℝ) (i : Fin n) :
    HasLaw (fun w : Fin n → ℝ ↦ w i) (paretoLaw α) (weightLaw n α) :=
  (measurePreserving_eval (fun _ : Fin n ↦ paretoLaw α) i).hasLaw

/-- Almost surely under `weightLaw n α`, every vertex weight is at least $1$. -/
theorem ae_forall_one_le_weightLaw (n : ℕ) (α : ℝ) :
    ∀ᵐ w ∂weightLaw n α, ∀ i : Fin n, 1 ≤ w i := by
  rw [eventually_all]
  exact fun i ↦ (quasiMeasurePreserving_eval (fun _ : Fin n ↦ paretoLaw α) i).ae
    (ae_one_le_paretoLaw α)

/-- For $\alpha > 0$, vertex weights are almost surely pairwise distinct (`Function.Injective`). -/
theorem ae_injective_weightLaw {n : ℕ} {α : ℝ} (hα : 0 < α) :
    ∀ᵐ w ∂weightLaw n α, Function.Injective w := by
  let _ : NullSingletonClass (paretoLaw α) := noAtoms_paretoLaw hα
  have hpairs : ∀ i : Fin n, ∀ j : Fin n, i ≠ j → ∀ᵐ w ∂weightLaw n α, w i ≠ w j := by
    intro i j hij
    have hind := (iIndepFun_eval_weightLaw n α).indepFun hij
    have hprod : ((weightLaw n α).map fun w ↦ (w i, w j)) = (paretoLaw α).prod (paretoLaw α) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).mp hind,
        (hasLaw_eval_weightLaw n α i).map_eq, (hasLaw_eval_weightLaw n α j).map_eq]
    have hdiag : ((paretoLaw α).prod (paretoLaw α)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have hfib : ∀ x : ℝ, paretoLaw α (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
          measure_singleton]
      simp_rw [hfib, lintegral_zero]
    rw [ae_iff, show {w : Fin n → ℝ | ¬ w i ≠ w j} =
        (fun w : Fin n → ℝ ↦ (w i, w j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by ext w; simp,
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        (measurableSet_eq_fun measurable_fst measurable_snd), hprod]
    exact hdiag
  have hall : ∀ᵐ w ∂weightLaw n α, ∀ i : Fin n, ∀ j : Fin n, i ≠ j → w i ≠ w j := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : i = j
    · subst hij; simp
    · filter_upwards [hpairs i j hij] with w hw _ using hw
  filter_upwards [hall] with w hw i j hij
  by_contra hne; exact hw i j hne hij

/-- Lift a symmetric connection function `f : ℝ → ℝ → unitInterval` to unordered vertex pairs
`Sym2 (Fin n)` given a weight vector `w : Fin n → ℝ`. -/
noncomputable def sym2EdgeProb {n : ℕ} (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (w : Fin n → ℝ) : Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun i j ↦ f (w i) (w j), fun i j ↦ hf_symm (w i) (w j)⟩

/-- Evaluation of `sym2EdgeProb` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem sym2EdgeProb_mk {n : ℕ} (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (w : Fin n → ℝ) (i j : Fin n) :
    sym2EdgeProb f hf_symm w s(i, j) = f (w i) (w j) := rfl

private lemma measurable_sym2EdgeProb {n : ℕ} (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f))
    (e : Sym2 (Fin n)) :
    Measurable (fun w : Fin n → ℝ ↦ (sym2EdgeProb f hf_symm w e : ℝ)) := by
  induction e using Sym2.ind with | _ i j =>
  have h : Measurable (fun w : Fin n → ℝ ↦ Function.uncurry f (w i, w j)) :=
    hf_meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact measurable_subtype_coe.comp h

private lemma measurable_inhomogeneousWeight_sym2EdgeProb {n : ℕ} (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f))
    (G : SimpleGraph (Fin n)) :
    Measurable (fun w : Fin n → ℝ ↦
      SimpleGraph.inhomogeneousWeight (sym2EdgeProb f hf_symm w) G) := by
  classical
  have hEq : (fun w : Fin n → ℝ ↦
      SimpleGraph.inhomogeneousWeight (sym2EdgeProb f hf_symm w) G) =
      fun w ↦ ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
        if e ∈ G.edgeSet then (sym2EdgeProb f hf_symm w e : ℝ)
        else 1 - (sym2EdgeProb f hf_symm w e : ℝ) :=
    funext fun _ ↦ SimpleGraph.inhomogeneousWeight_def _ G
  rw [hEq]; refine Finset.measurable_prod _ fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · simp only [he, ite_true]; exact measurable_sym2EdgeProb f hf_symm hf_meas e
  · simp only [he, ite_false]
    exact measurable_const.sub (measurable_sym2EdgeProb f hf_symm hf_meas e)

/-- General symmetric inhomogeneous random graph Markov kernel from vertex weights `Fin n → ℝ`
to `SimpleGraph (Fin n)`, sampling edges independently with probability `f (w i) (w j)`. -/
noncomputable def generalGraphKernel (n : ℕ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) :
    Kernel (Fin n → ℝ) (SimpleGraph (Fin n)) where
  toFun w := SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb f hf_symm w)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A _ ↦ ?_
    have hEq : (fun w : Fin n → ℝ ↦
        SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb f hf_symm w) A) =
        fun w ↦ ∑ G : SimpleGraph (Fin n), A.indicator (fun G ↦ ENNReal.ofReal
          (SimpleGraph.inhomogeneousWeight (sym2EdgeProb f hf_symm w) G)) G :=
      funext fun _ ↦ SimpleGraph.inhomogeneousRandomMeasure_apply _ A
    rw [hEq]; refine Finset.measurable_sum _ fun G _ ↦ ?_
    by_cases hG : G ∈ A
    · simp only [indicator_of_mem hG]
      exact (measurable_inhomogeneousWeight_sym2EdgeProb f hf_symm hf_meas G).ennreal_ofReal
    · simp only [indicator_of_notMem hG]; exact measurable_const

/-- Application of `generalGraphKernel` at a weight vector `w`. -/
@[simp, grind =]
theorem generalGraphKernel_apply (n : ℕ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) (w : Fin n → ℝ) :
    generalGraphKernel n f hf_symm hf_meas w =
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sym2EdgeProb f hf_symm w) := rfl

/-- `generalGraphKernel` is a Markov kernel. -/
instance instIsMarkovKernelGeneralGraphKernel (n : ℕ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) :
    IsMarkovKernel (generalGraphKernel n f hf_symm hf_meas) :=
  ⟨fun _ ↦ by rw [generalGraphKernel_apply]; infer_instance⟩

/-- Joint law on `SampleSpace n` for the general symmetric-kernel inhomogeneous random graph model
with Pareto($\alpha$) vertex weights. -/
noncomputable def generalModelLaw (n : ℕ) (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) :
    Measure (SampleSpace n) :=
  (weightLaw n α).compProd (generalGraphKernel n f hf_symm hf_meas)

/-- Definitional unfolding of `generalModelLaw`. -/
theorem generalModelLaw_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) :
    generalModelLaw n α f hf_symm hf_meas =
      (weightLaw n α).compProd (generalGraphKernel n f hf_symm hf_meas) := rfl

/-- `generalModelLaw` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureGeneralModelLaw (n : ℕ) (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f)) :
    IsProbabilityMeasure (generalModelLaw n α f hf_symm hf_meas) := by
  rw [generalModelLaw_def]; infer_instance

/-- Disintegration of real event probabilities under `generalModelLaw`. -/
theorem measureReal_generalModelLaw_eq_integral (n : ℕ) (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f))
    {A : Set (SampleSpace n)} (hA : MeasurableSet A) :
    (generalModelLaw n α f hf_symm hf_meas).real A =
      ∫ w, (SimpleGraph.inhomogeneousRandomMeasure (Fin n)
        (sym2EdgeProb f hf_symm w)).real (Prod.mk w ⁻¹' A) ∂weightLaw n α := by
  rw [generalModelLaw_def, measureReal_def, Measure.compProd_apply hA,
    ← integral_toReal (Kernel.measurable_kernel_prodMk_left hA).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]; rfl

/-- Bochner integral disintegration under `generalModelLaw`. -/
theorem integral_generalModelLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f))
    {g : SampleSpace n → E} (hg : Integrable g (generalModelLaw n α f hf_symm hf_meas)) :
    ∫ ω, g ω ∂generalModelLaw n α f hf_symm hf_meas =
      ∫ w, ∫ G, g (w, G) ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n)
        (sym2EdgeProb f hf_symm w) ∂weightLaw n α := by
  rw [generalModelLaw_def, Measure.integral_compProd hg]; rfl

/-- Clamped rank-one connection probability $\max(0, \min(\varepsilon x y, 1)) \in [0, 1]$, which
equals $\min(\varepsilon x y, 1)$ whenever $\varepsilon, x, y \ge 0$. -/
noncomputable def edgeProbUnit (ε x y : ℝ) : unitInterval :=
  ⟨max 0 (min (ε * x * y) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Underlying real value of `edgeProbUnit`. -/
@[simp, grind =]
theorem coe_edgeProbUnit (ε x y : ℝ) :
    (edgeProbUnit ε x y : ℝ) = max 0 (min (ε * x * y) 1) := rfl

/-- On nonnegative arguments $\varepsilon, x, y \ge 0$, `edgeProbUnit ε x y` equals
$\min(\varepsilon x y, 1)$. -/
theorem coe_edgeProbUnit_of_nonneg {ε x y : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (edgeProbUnit ε x y : ℝ) = min (ε * x * y) 1 :=
  max_eq_right (le_min (by positivity) zero_le_one)

/-- Symmetry of `edgeProbUnit ε` in the two vertex weights. -/
theorem edgeProbUnit_symm (ε x y : ℝ) : edgeProbUnit ε x y = edgeProbUnit ε y x := by
  ext; simp [mul_assoc, mul_comm x y]

/-- Joint measurability of `edgeProbUnit ε`. -/
@[fun_prop]
theorem measurable_uncurry_edgeProbUnit (ε : ℝ) :
    Measurable (Function.uncurry (edgeProbUnit ε)) :=
  Measurable.subtype_mk (measurable_const.max
    (((measurable_const.mul measurable_fst).mul measurable_snd).min measurable_const))

/-- Conditional inhomogeneous random graph Markov kernel for the rank-one model
$\mathbb{G}_n(\alpha, \varepsilon)$. -/
noncomputable def graphKernel (n : ℕ) (ε : ℝ) : Kernel (Fin n → ℝ) (SimpleGraph (Fin n)) :=
  generalGraphKernel n (edgeProbUnit ε) (edgeProbUnit_symm ε) (measurable_uncurry_edgeProbUnit ε)

/-- Application of `graphKernel n ε` at weight vector `w`. -/
@[simp, grind =]
theorem graphKernel_apply (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) :
    graphKernel n ε w = SimpleGraph.inhomogeneousRandomMeasure (Fin n)
      (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w) := rfl

/-- `graphKernel n ε` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelGraphKernel (n : ℕ) (ε : ℝ) : IsMarkovKernel (graphKernel n ε) := by
  rw [graphKernel]; infer_instance

/-- Joint probability law $\mathbb{P}$ on `SampleSpace n` of vertex weights and graph for
$\mathbb{G}_n(\alpha, \varepsilon)$. -/
noncomputable def modelLaw (n : ℕ) (α ε : ℝ) : Measure (SampleSpace n) :=
  (weightLaw n α).compProd (graphKernel n ε)

/-- Definitional unfolding of `modelLaw`. -/
theorem modelLaw_def (n : ℕ) (α ε : ℝ) :
    modelLaw n α ε = (weightLaw n α).compProd (graphKernel n ε) := rfl

/-- `modelLaw n α ε` is an instance of `generalModelLaw` for `edgeProbUnit ε`. -/
theorem modelLaw_eq_generalModelLaw (n : ℕ) (α ε : ℝ) :
    modelLaw n α ε = generalModelLaw n α (edgeProbUnit ε) (edgeProbUnit_symm ε)
      (measurable_uncurry_edgeProbUnit ε) := rfl

/-- `modelLaw n α ε` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureModelLaw (n : ℕ) (α ε : ℝ) :
    IsProbabilityMeasure (modelLaw n α ε) := by rw [modelLaw_def]; infer_instance

/-- Marginal probability law of the random graph $\mathbb{G}_n(\alpha, \varepsilon)$ on
`SimpleGraph (Fin n)`. -/
noncomputable def graphLaw (n : ℕ) (α ε : ℝ) : Measure (SimpleGraph (Fin n)) :=
  (modelLaw n α ε).map Prod.snd

/-- Definitional unfolding of `graphLaw`. -/
theorem graphLaw_def (n : ℕ) (α ε : ℝ) : graphLaw n α ε = (modelLaw n α ε).map Prod.snd := rfl

/-- `graphLaw n α ε` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureGraphLaw (n : ℕ) (α ε : ℝ) :
    IsProbabilityMeasure (graphLaw n α ε) := by rw [graphLaw_def]; infer_instance

/-- First-coordinate marginal of `modelLaw n α ε` is `weightLaw n α`. -/
@[simp]
theorem map_fst_modelLaw (n : ℕ) (α ε : ℝ) : (modelLaw n α ε).map Prod.fst = weightLaw n α := by
  rw [modelLaw_def]; exact Measure.fst_compProd (weightLaw n α) (graphKernel n ε)

/-- `ω ↦ ω.1 i` has law `paretoLaw α` under `modelLaw n α ε`. -/
theorem hasLaw_weight_modelLaw (n : ℕ) (α ε : ℝ) (i : Fin n) :
    HasLaw (fun ω : SampleSpace n ↦ ω.1 i) (paretoLaw α) (modelLaw n α ε) :=
  (hasLaw_eval_weightLaw n α i).comp ⟨measurable_fst.aemeasurable, map_fst_modelLaw n α ε⟩

/-- Almost surely under `modelLaw n α ε`, all vertex weights satisfy $1 \le W_i$. -/
theorem ae_forall_one_le_modelLaw (n : ℕ) (α ε : ℝ) :
    ∀ᵐ ω ∂modelLaw n α ε, ∀ i : Fin n, 1 ≤ ω.1 i := by
  rw [modelLaw_def]
  refine Measure.ae_compProd_of_ae_fst (graphKernel n ε) ?_ (ae_forall_one_le_weightLaw n α)
  rw [show {w : Fin n → ℝ | ∀ i : Fin n, 1 ≤ w i} = ⋂ i : Fin n, {w | 1 ≤ w i} by ext w; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

/-- Disintegration of real event probabilities under `modelLaw n α ε`. -/
theorem measureReal_modelLaw_eq_integral (n : ℕ) (α ε : ℝ)
    {A : Set (SampleSpace n)} (hA : MeasurableSet A) :
    (modelLaw n α ε).real A = ∫ w, (graphKernel n ε w).real (Prod.mk w ⁻¹' A) ∂weightLaw n α :=
  measureReal_generalModelLaw_eq_integral n α (edgeProbUnit ε) (edgeProbUnit_symm ε)
    (measurable_uncurry_edgeProbUnit ε) hA

/-- Disintegration of Bochner expectations under `modelLaw n α ε`. -/
theorem integral_modelLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α ε : ℝ) {g : SampleSpace n → E} (hg : Integrable g (modelLaw n α ε)) :
    ∫ ω, g ω ∂modelLaw n α ε = ∫ w, ∫ G, g (w, G) ∂graphKernel n ε w ∂weightLaw n α :=
  integral_generalModelLaw n α (edgeProbUnit ε) (edgeProbUnit_symm ε)
    (measurable_uncurry_edgeProbUnit ε) hg

/-! ### 4. Vertex exchangeability -/

/-- Action of a vertex permutation $\tau \in S_n$ on `SampleSpace n` via pullback
`(w, G) ↦ (w ∘ τ, G.comap τ)`. -/
def permSample {n : ℕ} (τ : Equiv.Perm (Fin n)) : SampleSpace n ≃ SampleSpace n where
  toFun ω := (ω.1 ∘ τ, SimpleGraph.comap τ ω.2)
  invFun ω := (ω.1 ∘ τ.symm, SimpleGraph.comap τ.symm ω.2)
  left_inv _ := by ext1 <;> [ext i; ext i j] <;> simp
  right_inv _ := by ext1 <;> [ext i; ext i j] <;> simp

/-- Coordinate unfolding of `permSample`. -/
@[simp, grind =]
theorem permSample_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (ω : SampleSpace n) :
    permSample τ ω = (ω.1 ∘ τ, SimpleGraph.comap τ ω.2) := rfl

/-- `permSample τ` is measurable. -/
@[fun_prop]
theorem measurable_permSample {n : ℕ} (τ : Equiv.Perm (Fin n)) : Measurable (permSample τ) :=
  Measurable.prodMk
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst)
    ((SimpleGraph.measurable_comap τ).comp measurable_snd)

private def sym2PermEquiv {n : ℕ} (τ : Equiv.Perm (Fin n)) : Sym2 (Fin n) ≃ Sym2 (Fin n) where
  toFun := Sym2.map τ
  invFun := Sym2.map τ.symm
  left_inv e := by induction e using Sym2.ind with | _ i j => simp
  right_inv e := by induction e using Sym2.ind with | _ i j => simp

private lemma inhomogeneousWeight_comap_perm {n : ℕ} (τ : Equiv.Perm (Fin n))
    (p : Sym2 (Fin n) → unitInterval) (G : SimpleGraph (Fin n)) :
    SimpleGraph.inhomogeneousWeight (fun e ↦ p (e.map τ)) (SimpleGraph.comap τ G) =
      SimpleGraph.inhomogeneousWeight p G := by
  classical
  rw [SimpleGraph.inhomogeneousWeight_def, SimpleGraph.inhomogeneousWeight_def]
  let eSym := sym2PermEquiv τ
  have hmem : ∀ e : Sym2 (Fin n), e ∈ SimpleGraph.nonDiagSym2Finset (Fin n) ↔
      eSym e ∈ SimpleGraph.nonDiagSym2Finset (Fin n) := fun e ↦ by
    induction e using Sym2.ind with | _ i j => simp [eSym, sym2PermEquiv, τ.injective.eq_iff]
  refine Finset.prod_bij (fun e _ ↦ eSym e) (fun e he ↦ (hmem e).mp he)
    (fun _ _ _ _ h ↦ eSym.injective h)
    (fun e he ↦ ⟨eSym.symm e, (hmem (eSym.symm e)).mpr (by simp [he]), by simp⟩) fun e _ ↦ ?_
  have hedge : e ∈ (SimpleGraph.comap τ G).edgeSet ↔ eSym e ∈ G.edgeSet := by
    induction e using Sym2.ind with | _ i j => simp [eSym, sym2PermEquiv]
  by_cases h : e ∈ (SimpleGraph.comap τ G).edgeSet
  · rw [ite_eq_left h, ite_eq_left (hedge.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt hedge.mpr h)]; rfl

private lemma map_comap_inhomogeneousRandomMeasure {n : ℕ} (τ : Equiv.Perm (Fin n))
    (p : Sym2 (Fin n) → unitInterval) :
    (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).map (SimpleGraph.comap τ) =
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (fun e ↦ p (e.map τ)) := by
  classical
  refine Measure.ext_of_singleton fun H ↦ ?_
  rw [Measure.map_apply (SimpleGraph.measurable_comap τ) (measurableSet_singleton H),
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  let gEquiv : SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) :=
    { toFun := SimpleGraph.comap τ, invFun := SimpleGraph.comap τ.symm
      left_inv := fun G ↦ by ext i j; simp, right_inv := fun G ↦ by ext i j; simp }
  rw [show SimpleGraph.comap τ ⁻¹' ({H} : Set _) = {gEquiv.symm H} by
      ext G; exact gEquiv.eq_symm_apply.symm,
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  congr 1
  have h := (inhomogeneousWeight_comap_perm τ p (gEquiv.symm H)).symm
  rwa [show SimpleGraph.comap τ (gEquiv.symm H) = H from gEquiv.apply_symm_apply H] at h

/-- Exchangeability of `generalModelLaw` under any vertex permutation $\tau \in S_n$. -/
theorem map_permSample_generalModelLaw {n : ℕ} (α : ℝ) (f : ℝ → ℝ → unitInterval)
    (hf_symm : ∀ x y, f x y = f y x) (hf_meas : Measurable (Function.uncurry f))
    (τ : Equiv.Perm (Fin n)) :
    (generalModelLaw n α f hf_symm hf_meas).map (permSample τ) =
      generalModelLaw n α f hf_symm hf_meas := by
  ext A hA
  rw [Measure.map_apply (measurable_permSample τ) hA, generalModelLaw_def,
    Measure.compProd_apply (hA.preimage (measurable_permSample τ)), Measure.compProd_apply hA]
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm :
      (Fin n → ℝ) → (Fin n → ℝ)) = fun w ↦ w ∘ τ := by
    ext w i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  have hmp : MeasurePreserving (fun w : Fin n → ℝ ↦ w ∘ τ) (weightLaw n α) (weightLaw n α) := by
    simpa [weightLaw_def, hfun] using measurePreserving_piCongrLeft
      (α := fun _ : Fin n ↦ ℝ) (fun _ : Fin n ↦ paretoLaw α) τ.symm
  have hinner : ∀ w : Fin n → ℝ,
      generalGraphKernel n f hf_symm hf_meas w (Prod.mk w ⁻¹' (permSample τ ⁻¹' A)) =
        generalGraphKernel n f hf_symm hf_meas (w ∘ τ) (Prod.mk (w ∘ τ) ⁻¹' A) := fun w ↦ by
    rw [show Prod.mk w ⁻¹' (permSample τ ⁻¹' A) =
          SimpleGraph.comap τ ⁻¹' (Prod.mk (w ∘ τ) ⁻¹' A) from rfl,
      generalGraphKernel_apply,
      ← Measure.map_apply (SimpleGraph.measurable_comap τ) (measurable_prodMk_left hA),
      map_comap_inhomogeneousRandomMeasure, generalGraphKernel_apply]
    congr 2; ext e; induction e using Sym2.ind with | _ i j => rfl
  simp_rw [hinner]; exact hmp.lintegral_comp (Kernel.measurable_kernel_prodMk_left hA)

/-- Exchangeability of `modelLaw n α ε` under any vertex permutation $\tau \in S_n$. -/
theorem map_permSample_modelLaw {n : ℕ} (α ε : ℝ) (τ : Equiv.Perm (Fin n)) :
    (modelLaw n α ε).map (permSample τ) = modelLaw n α ε :=
  map_permSample_generalModelLaw α (edgeProbUnit ε) (edgeProbUnit_symm ε)
    (measurable_uncurry_edgeProbUnit ε) τ

/-! ### 5. Graph observables, conditional degree law, and hubs -/

/-- Degree $D_n(i)$ of vertex $i$ on `SampleSpace n`, defined via `(ω.2.neighborSet i).ncard`
so that signatures carry no `DecidableRel` parameter. -/
noncomputable def degreeRV (n : ℕ) (i : Fin n) (ω : SampleSpace n) : ℕ :=
  (ω.2.neighborSet i).ncard

/-- Definitional unfolding of `degreeRV`. -/
theorem degreeRV_def (n : ℕ) (i : Fin n) (ω : SampleSpace n) :
    degreeRV n i ω = (ω.2.neighborSet i).ncard := rfl

/-- The neighbor-set `ncard` coincides with `SimpleGraph.degree` whenever `[DecidableRel G.Adj]`. -/
theorem ncard_neighborSet_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    (G.neighborSet i).ncard = G.degree i := by
  have hncard := congrArg Set.ncard (SimpleGraph.coe_neighborFinset G i).symm
  rwa [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hncard

/-- On a sample `(w, G)` with decidable adjacency, `degreeRV n i (w, G) = G.degree i`. -/
theorem degreeRV_eq_degree {n : ℕ} (i : Fin n) (w : Fin n → ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    degreeRV n i (w, G) = G.degree i :=
  ncard_neighborSet_eq_degree G i

/-- `degreeRV n i` is measurable on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_degreeRV (n : ℕ) (i : Fin n) :
    Measurable (degreeRV n i) :=
  (Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦ (G.neighborSet i).ncard)).comp
    measurable_snd

/-- Every vertex degree in `SampleSpace n` is at most $n - 1$. -/
theorem degreeRV_le_pred {n : ℕ} (i : Fin n) (ω : SampleSpace n) :
    degreeRV n i ω ≤ n - 1 := by
  classical
  rw [degreeRV_def, ncard_neighborSet_eq_degree]
  have hlt := ω.2.degree_lt_card_verts i
  rw [Fintype.card_fin] at hlt
  omega

/-- Equivariance of `degreeRV` under `permSample`: the degree of `i` in `permSample τ ω` is the
degree of `τ i` in `ω`. -/
theorem degreeRV_permSample {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) (ω : SampleSpace n) :
    degreeRV n i (permSample τ ω) = degreeRV n (τ i) ω := by
  rw [degreeRV_def, degreeRV_def, permSample_apply]
  have himg : (SimpleGraph.comap τ ω.2).neighborSet i = τ.symm '' (ω.2.neighborSet (τ i)) := by
    ext j; simp
  rw [himg, Set.ncard_image_of_injective _ τ.symm.injective]

/-- Vertex exchangeability of degrees: for any $i, j \in \mathrm{Fin}\,n$, `degreeRV n i` and
`degreeRV n j` have identical distributions under `modelLaw n α ε`. -/
theorem map_degreeRV_eq {n : ℕ} (α ε : ℝ) (i j : Fin n) :
    (modelLaw n α ε).map (degreeRV n i) = (modelLaw n α ε).map (degreeRV n j) := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  conv_lhs => rw [← map_permSample_modelLaw α ε τ]
  rw [Measure.map_map (measurable_degreeRV n i) (measurable_permSample τ)]
  have hcomp : degreeRV n i ∘ permSample τ = degreeRV n j := by
    ext ω; rw [Function.comp_apply, degreeRV_permSample, Equiv.swap_apply_left]
  rw [hcomp]

/-- Conditional edge probability profile $\bar p_\alpha(\varepsilon, x)$ given vertex weight $x$,
valued in `unitInterval`. -/
noncomputable def condEdgeProbUnit (α ε x : ℝ) : unitInterval :=
  ⟨max 0 (min (∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α) 1),
    le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma measurable_edgeProbUnit_right (ε x : ℝ) :
    Measurable (fun y : ℝ ↦ (edgeProbUnit ε x y : ℝ)) :=
  measurable_subtype_coe.comp
    ((measurable_uncurry_edgeProbUnit ε).comp ((measurable_const (a := x)).prodMk measurable_id))

private lemma integrable_edgeProbUnit_right (α ε x : ℝ) :
    Integrable (fun y : ℝ ↦ (edgeProbUnit ε x y : ℝ)) (paretoLaw α) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_edgeProbUnit_right ε x).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (edgeProbUnit ε x y).2.1]
  exact (edgeProbUnit ε x y).2.2

/-- Underlying real value of `condEdgeProbUnit`. -/
@[simp, grind =]
theorem coe_condEdgeProbUnit (α ε x : ℝ) :
    (condEdgeProbUnit α ε x : ℝ) = ∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α := by
  have h0 : 0 ≤ ∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α :=
    integral_nonneg fun y ↦ (edgeProbUnit ε x y).2.1
  have h1 : ∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α ≤ 1 := by
    calc ∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α
      _ ≤ ∫ _, (1 : ℝ) ∂paretoLaw α :=
          integral_mono (integrable_edgeProbUnit_right α ε x) (integrable_const 1)
            fun y ↦ (edgeProbUnit ε x y).2.2
      _ = 1 := by simp [integral_const]
  change max 0 (min (∫ y, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α) 1) = _
  rw [min_eq_left h1, max_eq_right h0]

private lemma measurable_coe_condEdgeProbUnit (α ε : ℝ) :
    Measurable (fun x : ℝ ↦ (condEdgeProbUnit α ε x : ℝ)) := by
  simp_rw [coe_condEdgeProbUnit]
  exact (measurable_subtype_coe.comp (measurable_uncurry_edgeProbUnit ε)).stronglyMeasurable
    |>.integral_prod_right'.measurable

/-- Conditional binomial degree law identity: for any $i \in \mathrm{Fin}\,n$, integrable
$\psi : \mathbb{R} \to \mathbb{R}$ under `paretoLaw α`, and $\varphi : \mathbb{N} \to \mathbb{R}$,
$\mathbb{E}[\psi(W_i)\,\varphi(D_n(i))]$ equals
$\int \psi(x) \left(\int \varphi(k)\,d\mathrm{Bin}(n - 1, \bar p_\alpha(\varepsilon, x))(k)\right)
d\mathrm{paretoLaw}_\alpha(x)$. -/
theorem integral_mul_degreeRV_modelLaw (n : ℕ) (α ε : ℝ) (i : Fin n)
    {ψ : ℝ → ℝ} (hψ : Integrable ψ (paretoLaw α)) (φ : ℕ → ℝ) :
    ∫ ω, ψ (ω.1 i) * φ (degreeRV n i ω) ∂modelLaw n α ε =
      ∫ x, ψ x * (∫ k, φ k ∂Bin(n - 1, condEdgeProbUnit α ε x)) ∂paretoLaw α := by
  classical
  have hφ_decomp : ∀ ω : SampleSpace n, ψ (ω.1 i) * φ (degreeRV n i ω) =
      ∑ m ∈ Finset.Iic (n - 1), φ m * (ψ (ω.1 i) * if degreeRV n i ω = m then (1 : ℝ) else 0) :=
    fun ω ↦ by
      rw [Finset.sum_eq_single (degreeRV n i ω)]
      · simp [mul_comm (φ _)]
      · intro m _ hm; simp [hm.symm]
      · intro hnot; exact (hnot (Finset.mem_Iic.mpr (degreeRV_le_pred i ω))).elim
  have hbin_decomp : ∀ x : ℝ, ψ x * (∫ k, φ k ∂Bin(n - 1, condEdgeProbUnit α ε x)) =
      ∑ m ∈ Finset.Iic (n - 1), φ m * (ψ x * ((n - 1).choose m *
        (condEdgeProbUnit α ε x : ℝ) ^ m * (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m))) :=
    fun x ↦ by
      rw [integral_binomial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [smul_eq_mul]; ring
  simp_rw [hφ_decomp, hbin_decomp]
  have hψ_fst : Integrable (fun ω : SampleSpace n ↦ ψ (ω.1 i)) (modelLaw n α ε) :=
    (hasLaw_weight_modelLaw n α ε i).integrable_comp hψ
  have hint_ind_m : ∀ m : ℕ, Integrable (fun ω : SampleSpace n ↦
      ψ (ω.1 i) * if degreeRV n i ω = m then (1 : ℝ) else 0) (modelLaw n α ε) := fun m ↦ by
    have hm_ind := (Measurable.of_discrete (f := fun k : ℕ ↦ if k = m then (1 : ℝ) else 0)).comp
      (measurable_degreeRV n i)
    refine Integrable.mono' hψ_fst.norm
      (hψ_fst.aestronglyMeasurable.mul hm_ind.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul]; split_ifs <;> simp
  have hint_rhs : ∀ m ∈ Finset.Iic (n - 1), Integrable (fun x : ℝ ↦ φ m * (ψ x *
      ((n - 1).choose m * (condEdgeProbUnit α ε x : ℝ) ^ m *
        (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m)))) (paretoLaw α) := fun m _ ↦ by
    refine Integrable.const_mul ?_ (φ m)
    have hm_c := measurable_coe_condEdgeProbUnit α ε
    have hm_fac : Measurable (fun x : ℝ ↦
        ((n - 1).choose m : ℝ) * (condEdgeProbUnit α ε x : ℝ) ^ m *
          (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m)) :=
      (measurable_const.mul (hm_c.pow_const m)).mul ((measurable_const.sub hm_c).pow_const _)
    refine Integrable.mono' (hψ.norm.mul_const (((n - 1).choose m : ℝ)))
      (hψ.aestronglyMeasurable.mul hm_fac.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    set p := (condEdgeProbUnit α ε x : ℝ)
    have hp0 : 0 ≤ p := (condEdgeProbUnit α ε x).2.1
    have hp1 : p ≤ 1 := (condEdgeProbUnit α ε x).2.2
    have hfac0 : 0 ≤ ((n - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (n - 1 - m) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
        (pow_nonneg (sub_nonneg.mpr hp1) _)
    have hp_le : p ^ m * (1 - p) ^ (n - 1 - m) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hp0 hp1) (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
        (pow_nonneg (sub_nonneg.mpr hp1) _) zero_le_one).trans_eq (mul_one 1)
    have hfac_le : ((n - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (n - 1 - m) ≤ (n - 1).choose m := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)).trans_eq (mul_one _)
    rw [norm_mul, Real.norm_of_nonneg hfac0]
    exact mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _)
  rw [integral_finsetSum _ (fun m _ ↦ (hint_ind_m m).const_mul (φ m)),
    integral_finsetSum _ hint_rhs]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]; congr 1
  rw [integral_modelLaw n α ε (hint_ind_m m)]
  let E := (Finset.univ : Finset (Fin n)).erase i
  have hcardE : E.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hpoint_ind : ∀ w : Fin n → ℝ,
      ∫ G, ψ (w i) * (if degreeRV n i (w, G) = m then (1 : ℝ) else 0) ∂graphKernel n ε w =
        ∑ S ∈ E.powersetCard m, ψ (w i) * ∏ j ∈ E,
          (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
            else 1 - (edgeProbUnit ε (w i) (w j) : ℝ)) := fun w ↦ by
    rw [integral_const_mul, ← Finset.mul_sum]; congr 1
    rw [show (fun G : SimpleGraph (Fin n) ↦ if degreeRV n i (w, G) = m then (1 : ℝ) else 0) =
          ({G | degreeRV n i (w, G) = m}).indicator (1 : SimpleGraph (Fin n) → ℝ) by
        ext G; by_cases h : degreeRV n i (w, G) = m <;> simp [h],
      integral_indicator_one (Set.toFinite _).measurableSet]
    let fN : SimpleGraph (Fin n) → Finset (Fin n) := fun G ↦ E.filter (fun j ↦ G.Adj i j)
    have hfN_mem : ∀ G : SimpleGraph (Fin n),
        degreeRV n i (w, G) = m ↔ fN G ∈ E.powersetCard m := fun G ↦ by
      rw [Finset.mem_powersetCard, degreeRV_def,
        show G.neighborSet i = (fN G : Set (Fin n)) by
          ext j; simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, fN, Finset.mem_filter, E,
            Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨fun h ↦ ⟨h.ne', h⟩, fun h ↦ h.2⟩,
        Set.ncard_coe_finset]
      exact ⟨fun h ↦ ⟨Finset.filter_subset _ _, h⟩, fun h ↦ h.2⟩
    have hdisj_fN : Set.PairwiseDisjoint (E.powersetCard m : Set (Finset (Fin n)))
        (fun S ↦ {G : SimpleGraph (Fin n) | fN G = S}) :=
      fun S₁ _ S₂ _ hne ↦ Set.disjoint_left.mpr fun G (h1 : fN G = S₁) (h2 : fN G = S₂) ↦
        hne (h1.symm.trans h2)
    rw [show {G : SimpleGraph (Fin n) | degreeRV n i (w, G) = m} =
          ⋃ S ∈ E.powersetCard m, {G | fN G = S} by ext G; simp [hfN_mem G],
      measureReal_biUnion_finset hdisj_fN (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (by finiteness)]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSE : S ⊆ E := (Finset.mem_powersetCard.mp hS).1
    let A : Finset (Sym2 (Fin n)) := S.image (fun j ↦ s(i, j))
    let B : Finset (Sym2 (Fin n)) := (E \ S).image (fun j ↦ s(i, j))
    have hinj_ij : ∀ j₁ ∈ E, ∀ j₂ ∈ E, (s(i, j₁) : Sym2 (Fin n)) = s(i, j₂) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hji⟩
      · rfl
      · exact ((Finset.mem_erase.mp hj₁).1 hji).elim
    have hA_nd : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp (hSE hj)).1.symm
    have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp (Finset.sdiff_subset hj)).1.symm
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp heA
      obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp heB
      exact (Finset.mem_sdiff.mp hj₂).2
        (hinj_ij j₁ (hSE hj₁) j₂ (Finset.sdiff_subset hj₂) heq.symm ▸ hj₁)
    have hcyl_set : {G : SimpleGraph (Fin n) | fN G = S} =
        {G : SimpleGraph (Fin n) | (∀ e ∈ A, e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet} := by
      ext G
      simp only [Set.mem_ofPred_eq, A, B, Finset.forall_mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · intro hG; rw [← hG]
        exact ⟨fun _ hj ↦ (Finset.mem_filter.mp hj).2, fun _ hj hadj ↦
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hadj⟩)⟩
      · rintro ⟨h1, h2⟩; ext j; simp only [fN, Finset.mem_filter]
        exact ⟨fun ⟨hjE, hadj⟩ ↦ by_contra fun hjS ↦ h2 (Finset.mem_sdiff.mpr ⟨hjE, hjS⟩) hadj,
          fun hjS ↦ ⟨hSE hjS, h1 hjS⟩⟩
    rw [hcyl_set, graphKernel_apply, measureReal_def,
      SimpleGraph.inhomogeneousRandomMeasure_cylinder _ hA_nd hB_nd hdisjAB,
      ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg fun e _ ↦ (sym2EdgeProb _ _ w e).2.1)
        (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (sym2EdgeProb _ _ w e).2.2)),
      Finset.prod_image (fun j₁ hj₁ j₂ hj₂ h ↦ hinj_ij j₁ (hSE hj₁) j₂ (hSE hj₂) h),
      Finset.prod_image (fun j₁ hj₁ j₂ hj₂ h ↦
        hinj_ij j₁ (Finset.sdiff_subset hj₁) j₂ (Finset.sdiff_subset hj₂) h),
      Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSE]
    exact congrArg _ (Finset.prod_congr (by ext j; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl)
  simp_rw [hpoint_ind]
  have hint_S : ∀ S ∈ E.powersetCard m, Integrable (fun w : Fin n → ℝ ↦ ψ (w i) *
      ∏ j ∈ E, (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
        else 1 - (edgeProbUnit ε (w i) (w j) : ℝ))) (weightLaw n α) := fun S _ ↦ by
    have hψw : Integrable (fun w : Fin n → ℝ ↦ ψ (w i)) (weightLaw n α) :=
      (hasLaw_eval_weightLaw n α i).integrable_comp hψ
    have hm_prod : Measurable (fun w : Fin n → ℝ ↦ ∏ j ∈ E,
        if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
          else 1 - (edgeProbUnit ε (w i) (w j) : ℝ)) := by
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      have hm_u : Measurable (fun w : Fin n → ℝ ↦ Function.uncurry (edgeProbUnit ε) (w i, w j)) :=
        (measurable_uncurry_edgeProbUnit ε).comp
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      have hm_ep : Measurable (fun w : Fin n → ℝ ↦ (edgeProbUnit ε (w i) (w j) : ℝ)) :=
        measurable_subtype_coe.comp hm_u
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true]; exact hm_ep
      · simp only [hjS, ite_false]; exact measurable_const.sub hm_ep
    refine Integrable.mono' hψw.norm (hψw.aestronglyMeasurable.mul hm_prod.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    have h0 : ∀ j ∈ E, 0 ≤ (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
        else 1 - (edgeProbUnit ε (w i) (w j) : ℝ)) := fun j _ ↦ by
      split_ifs
      · exact (edgeProbUnit ε (w i) (w j)).2.1
      · exact sub_nonneg.mpr (edgeProbUnit ε (w i) (w j)).2.2
    have hle1 : (∏ j ∈ E, (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
        else 1 - (edgeProbUnit ε (w i) (w j) : ℝ))) ≤ 1 := by
      refine Finset.prod_le_one₀ h0 fun j _ ↦ ?_
      split_ifs
      · exact (edgeProbUnit ε (w i) (w j)).2.2
      · exact sub_le_self 1 (edgeProbUnit ε (w i) (w j)).2.1
    rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg h0)]
    exact mul_le_of_le_one_right (norm_nonneg _) hle1
  rw [integral_finsetSum _ hint_S]
  have heval_S : ∀ S ∈ E.powersetCard m,
      (∫ w, ψ (w i) * ∏ j ∈ E, (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ)
          else 1 - (edgeProbUnit ε (w i) (w j) : ℝ)) ∂weightLaw n α) =
        ∫ x, ψ x * ((condEdgeProbUnit α ε x : ℝ) ^ m *
          (1 - (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1 - m)) ∂paretoLaw α := fun S hS ↦ by
    have hSE : S ⊆ E := (Finset.mem_powersetCard.mp hS).1
    have hcardS : S.card = m := (Finset.mem_powersetCard.mp hS).2
    let pPred : Fin n → Prop := fun j ↦ j = i
    let eSub := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) pPred).symm
    have hmp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ paretoLaw α) pPred).symm
    let Fw : (Fin n → ℝ) → ℝ := fun w ↦ ψ (w i) * ∏ j ∈ E,
      (if j ∈ S then (edgeProbUnit ε (w i) (w j) : ℝ) else 1 - (edgeProbUnit ε (w i) (w j) : ℝ))
    have hint_fub := integral_prod (Fw ∘ eSub)
      ((hmp.integrable_comp_emb eSub.measurableEmbedding).mpr (hint_S S hS))
    dsimp only [Function.comp_def] at hint_fub
    change ∫ w, Fw w ∂weightLaw n α = _
    rw [weightLaw_def, ← hmp.integral_comp', hint_fub]
    let huniq : Unique (Subtype pPred) :=
      { default := ⟨i, rfl⟩, uniq := fun ⟨j, hj⟩ ↦ Subtype.ext hj }
    have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm
        (paretoLaw α)
        (@Measure.pi (Subtype pPred) _ (Subtype.fintype pPred) _ fun _ ↦ paretoLaw α) := by
      convert (measurePreserving_funUnique (paretoLaw α) (Subtype pPred)).symm
    have hint_u := hmp1.integral_comp' (fun u : Subtype pPred → ℝ ↦
      ∫ y : {j : Fin n // ¬ pPred j} → ℝ, Fw (eSub (u, y))
        ∂Measure.pi (fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α))
    refine hint_u.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only [Function.comp_def]
    have hux : ∀ uv2 : {j : Fin n // ¬ pPred j} → ℝ,
        Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, uv2)) =
          ψ x * ∏ j : {j : Fin n // ¬ pPred j},
            (if j.1 ∈ S then (edgeProbUnit ε x (uv2 j) : ℝ)
              else 1 - (edgeProbUnit ε x (uv2 j) : ℝ)) := fun uv2 ↦ by
      dsimp only [Fw]
      rw [show eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, uv2) i = x by
        simp [eSub, pPred, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique]]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) fun j hj ↦ ?_
      have hjne : ¬ pPred j := (Finset.mem_erase.mp hj).1
      rw [show eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, uv2) j = uv2 ⟨j, hjne⟩ by
        simp [eSub, pPred, MeasurableEquiv.piEquivPiSubtypeProd, hjne]]
    simp_rw [hux]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun (j : {j : Fin n // ¬ pPred j}) y ↦
        if j.1 ∈ S then (edgeProbUnit ε x y : ℝ) else 1 - (edgeProbUnit ε x y : ℝ))]
    congr 1
    have hfac_eval : ∀ j : {j : Fin n // ¬ pPred j},
        (∫ y, (if j.1 ∈ S then (edgeProbUnit ε x y : ℝ)
          else 1 - (edgeProbUnit ε x y : ℝ)) ∂paretoLaw α) =
          if j.1 ∈ S then (condEdgeProbUnit α ε x : ℝ)
          else 1 - (condEdgeProbUnit α ε x : ℝ) := fun j ↦ by
      split_ifs
      · exact (coe_condEdgeProbUnit α ε x).symm
      · rw [integral_sub (integrable_const 1) (integrable_edgeProbUnit_right α ε x),
          integral_const, probReal_univ, one_smul, coe_condEdgeProbUnit α ε x]
    simp_rw [hfac_eval]
    have hbijE : (∏ j : {j : Fin n // ¬ pPred j},
        (if j.1 ∈ S then (condEdgeProbUnit α ε x : ℝ)
          else 1 - (condEdgeProbUnit α ε x : ℝ))) =
        ∏ j ∈ E, (if j ∈ S then (condEdgeProbUnit α ε x : ℝ)
          else 1 - (condEdgeProbUnit α ε x : ℝ)) :=
      Finset.prod_bij (fun (j : {j : Fin n // ¬ pPred j}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbijE, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSE,
      Finset.prod_const, Finset.prod_const, hcardS,
      show (E.filter (· ∉ S)).card = n - 1 - m by
        rw [show E.filter (· ∉ S) = E \ S by ext j; simp [Finset.mem_sdiff],
          Finset.card_sdiff_of_subset hSE, hcardE, hcardS]]
  rw [Finset.sum_congr rfl heval_S, Finset.sum_const, Finset.card_powersetCard, hcardE,
    nsmul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Number of isolated vertices $\mathcal{I} = |\{i \in [n] : D_n(i) = 0\}|$ on `SampleSpace n`. -/
noncomputable def isolatedCount (n : ℕ) (ω : SampleSpace n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ degreeRV n i ω = 0)).card

/-- Definitional unfolding of `isolatedCount`. -/
theorem isolatedCount_def (n : ℕ) (ω : SampleSpace n) :
    isolatedCount n ω = (Finset.univ.filter (fun i : Fin n ↦ degreeRV n i ω = 0)).card := rfl

/-- `isolatedCount n` is measurable. -/
@[fun_prop]
theorem measurable_isolatedCount (n : ℕ) : Measurable (isolatedCount n) := by
  rw [show isolatedCount n = fun ω ↦ ∑ i : Fin n, if degreeRV n i ω = 0 then 1 else 0 by
    ext ω; rw [isolatedCount_def, Finset.card_filter]]
  exact Finset.measurable_sum _ fun i _ ↦
    (Measurable.of_discrete (f := fun k : ℕ ↦ if k = 0 then 1 else 0)).comp
      (measurable_degreeRV n i)

/-- The core $\mathcal{H}_\varepsilon = \{i \in [n] : W_i \ge \varepsilon^{-1}\}$ of hubs in
$\mathbb{G}_n(\alpha, \varepsilon)$. -/
noncomputable def coreHubs (n : ℕ) (ε : ℝ) (ω : SampleSpace n) : Finset (Fin n) :=
  let _ := Classical.decPred (fun i : Fin n ↦ ε⁻¹ ≤ ω.1 i)
  Finset.univ.filter (fun i : Fin n ↦ ε⁻¹ ≤ ω.1 i)

/-- Definitional membership characterization for `coreHubs`. -/
@[simp, grind =]
theorem mem_coreHubs_iff {n : ℕ} {ε : ℝ} {ω : SampleSpace n} {i : Fin n} :
    i ∈ coreHubs n ε ω ↔ ε⁻¹ ≤ ω.1 i := by simp [coreHubs]

/-- Measurability of `(coreHubs n ε ω).card`. -/
@[fun_prop]
theorem measurable_card_coreHubs (n : ℕ) (ε : ℝ) :
    Measurable (fun ω : SampleSpace n ↦ (coreHubs n ε ω).card) := by
  rw [show (fun ω : SampleSpace n ↦ (coreHubs n ε ω).card) =
      fun ω ↦ ∑ i : Fin n, ({ω' : SampleSpace n | ε⁻¹ ≤ ω'.1 i}).indicator (fun _ ↦ 1) ω by
    ext ω; rw [coreHubs, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ε⁻¹ ≤ ω.1 i <;> simp [h]]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_const (a := (1 : ℕ))).indicator
    (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst))

/-- For $\alpha > 0$ and $\varepsilon \in (0, 1]$, `ε ^ α` lies in `unitInterval`. -/
noncomputable def hubProbUnit {α ε : ℝ} (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    unitInterval := ⟨ε ^ α, Real.rpow_nonneg hε₀.le α, Real.rpow_le_one hε₀.le hε₁ hα.le⟩

/-- When $\alpha > 0$ and $\varepsilon \in (0, 1]$, the hub count $|\mathcal{H}_\varepsilon|$ has
exact binomial distribution $\mathrm{Bin}(n, \varepsilon^\alpha)$ under `modelLaw n α ε`. -/
theorem hasLaw_card_coreHubs {n : ℕ} {α ε : ℝ} (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    HasLaw (fun ω : SampleSpace n ↦ (coreHubs n ε ω).card)
      Bin(n, hubProbUnit hα hε₀ hε₁) (modelLaw n α ε) := by
  let p := hubProbUnit hα hε₀ hε₁
  let X : Fin n → (Fin n → ℝ) → ℕ := fun i w ↦
    ({w' : Fin n → ℝ | ε⁻¹ ≤ w' i}).indicator (fun _ ↦ 1) w
  have hm_set : ∀ i : Fin n, MeasurableSet {w : Fin n → ℝ | ε⁻¹ ≤ w i} :=
    fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hindW : iIndepFun X (weightLaw n α) := by
    rw [show X = fun i w ↦ ((Ici ε⁻¹).indicator (fun _ : ℝ ↦ (1 : ℕ))) (w i) by
      ext i w; by_cases h : ε⁻¹ ≤ w i <;> simp [X, h]]
    exact (iIndepFun_eval_weightLaw n α).comp _
      (fun _ ↦ (measurable_const (a := (1 : ℕ))).indicator measurableSet_Ici)
  have hberW : ∀ i : Fin n, HasLaw (X i) Ber((1 : ℕ), 0, p) (weightLaw n α) := fun i ↦ by
    have hmX : Measurable (X i) := (measurable_const (a := (1 : ℕ))).indicator (hm_set i)
    refine ⟨hmX.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply hmX (measurableSet_singleton k)]
    have hprob : (weightLaw n α).real {w : Fin n → ℝ | ε⁻¹ ≤ w i} = (p : ℝ) := by
      rw [show {w : Fin n → ℝ | ε⁻¹ ≤ w i} = (fun w : Fin n → ℝ ↦ w i) ⁻¹' Ici ε⁻¹ from rfl,
        ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ici,
        (hasLaw_eval_weightLaw n α i).map_eq, paretoLaw_real_Ici hα ((one_le_inv₀ hε₀).mpr hε₁),
        Real.inv_rpow hε₀.le, ← Real.rpow_neg hε₀.le, neg_neg]; rfl
    match k with
    | 0 =>
      rw [show X i ⁻¹' ({0} : Set ℕ) = ({w : Fin n → ℝ | ε⁻¹ ≤ w i})ᶜ by
          ext w; by_cases h : ε⁻¹ ≤ w i <;> simp [X, h],
        measureReal_compl_prob (weightLaw n α) (hm_set i), hprob,
        bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
          (by simp) (by simp)]
    | 1 =>
      rw [show X i ⁻¹' ({1} : Set ℕ) = {w : Fin n → ℝ | ε⁻¹ ≤ w i} by
          ext w; by_cases h : ε⁻¹ ≤ w i <;> simp [X, h],
        hprob, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
          (by simp) (by simp)]
    | k + 2 =>
      rw [show X i ⁻¹' ({k + 2} : Set ℕ) = ∅ by ext w; by_cases h : ε⁻¹ ≤ w i <;> simp [X, h],
        measureReal_empty,
        bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
          (by simp) (by simp)]
  have hsumW : HasLaw (fun w : Fin n → ℝ ↦ ∑ i : Fin n, X i w) Bin(n, p) (weightLaw n α) := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindW hberW
  rw [show (fun ω : SampleSpace n ↦ (coreHubs n ε ω).card) =
      (fun w : Fin n → ℝ ↦ ∑ i : Fin n, X i w) ∘ Prod.fst by
    ext ω; rw [Function.comp_apply, coreHubs, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ε⁻¹ ≤ ω.1 i <;> simp [X, h]]
  exact hsumW.comp ⟨measurable_fst.aemeasurable, map_fst_modelLaw n α ε⟩

/-- For $\alpha > 0$ and $\varepsilon \in (0, 1]$,
$\mathbb{P}(|\mathcal{H}_\varepsilon| = 0) = (1 - \varepsilon^\alpha)^n$. -/
theorem modelLaw_real_card_coreHubs_eq_zero {n : ℕ} {α ε : ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (modelLaw n α ε).real {ω | (coreHubs n ε ω).card = 0} = (1 - ε ^ α) ^ n := by
  rw [show {ω : SampleSpace n | (coreHubs n ε ω).card = 0} =
      (fun ω ↦ (coreHubs n ε ω).card) ⁻¹' ({0} : Set ℕ) from rfl,
    ← map_measureReal_apply (measurable_card_coreHubs n ε) (measurableSet_singleton 0),
    (hasLaw_card_coreHubs (n := n) hα hε₀ hε₁).map_eq, binomial_real_zero]; rfl

/-- For $\varepsilon > 1$ and $n \ge 1$, every vertex weight $W_i \ge 1 > \varepsilon^{-1}$ is a
hub almost surely, so $\mathbb{P}(|\mathcal{H}_\varepsilon| = 0) = 0$. -/
theorem modelLaw_real_card_coreHubs_eq_zero_of_one_lt {n : ℕ} {α ε : ℝ}
    (hn : 1 ≤ n) (hε : 1 < ε) :
    (modelLaw n α ε).real {ω | (coreHubs n ε ω).card = 0} = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hae : ∀ᵐ ω ∂modelLaw n α ε, (coreHubs n ε ω).card ≠ 0 := by
    filter_upwards [ae_forall_one_le_modelLaw n α ε] with ω hω hzero
    exact (Finset.card_pos.mpr ⟨i₀, mem_coreHubs_iff.mpr
      ((inv_lt_one_of_one_lt₀ hε).le.trans (hω i₀))⟩).ne' hzero
  rw [measureReal_def, show modelLaw n α ε {ω | (coreHubs n ε ω).card = 0} = 0 by
    simpa [ae_iff] using hae, ENNReal.toReal_zero]

/-- The $\delta$-core of weak hubs
$\mathcal{W}_\delta = \{i \in [n] : W_i > n^{(1 - \delta) / \alpha}\}$. -/
noncomputable def weakHubs (n : ℕ) (α δ : ℝ) (ω : SampleSpace n) : Finset (Fin n) :=
  let _ := Classical.decPred (fun i : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < ω.1 i)
  Finset.univ.filter (fun i : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < ω.1 i)

/-- Membership in `weakHubs n α δ ω`. -/
@[simp, grind =]
theorem mem_weakHubs_iff {n : ℕ} {α δ : ℝ} {ω : SampleSpace n} {i : Fin n} :
    i ∈ weakHubs n α δ ω ↔ (n : ℝ) ^ ((1 - δ) / α) < ω.1 i := by simp [weakHubs]

/-- Exact probability that the $\delta$-core is empty: for $\alpha > 0$, $\delta \le 1$, and
$n \ge 1$, $\mathbb{P}(|\mathcal{W}_\delta| = 0) = (1 - n^{\delta - 1})^n$. -/
theorem modelLaw_real_card_weakHubs_eq_zero {n : ℕ} {α δ ε : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hδ₁ : δ ≤ 1) :
    (modelLaw n α ε).real {ω | (weakHubs n α δ ω).card = 0} = (1 - (n : ℝ) ^ (δ - 1)) ^ n := by
  set thr : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
  have hthr : 1 ≤ thr := Real.one_le_rpow hn_one (div_nonneg (sub_nonneg.mpr hδ₁) hα.le)
  rw [show {ω : SampleSpace n | (weakHubs n α δ ω).card = 0} =
        Prod.fst ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Iic thr) by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Finset.ext_iff, mem_weakHubs_iff,
        Finset.notMem_empty, iff_false, not_lt, mem_preimage, Set.mem_pi, mem_univ, mem_Iic,
        forall_const, thr],
    ← map_measureReal_apply measurable_fst (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic),
    map_fst_modelLaw, weightLaw_def, measureReal_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_fin, ENNReal.toReal_pow]
  congr 1
  rw [← measureReal_def, ← compl_Ioi, measureReal_compl_prob (paretoLaw α) measurableSet_Ioi,
    paretoLaw_real_Ioi hα hthr]
  congr 1; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hα.ne']; ring

/-- The closed neighborhood $\widebar{\mathcal{W}}_\delta$ of the weak hubs: vertices either in
$\mathcal{W}_\delta$ or directly adjacent to a vertex in $\mathcal{W}_\delta$. -/
noncomputable def closedWeakHubs (n : ℕ) (α δ : ℝ) (ω : SampleSpace n) : Finset (Fin n) :=
  let _ := Classical.decPred
    (fun i : Fin n ↦ i ∈ weakHubs n α δ ω ∨ ∃ j ∈ weakHubs n α δ ω, ω.2.Adj i j)
  Finset.univ.filter
    (fun i : Fin n ↦ i ∈ weakHubs n α δ ω ∨ ∃ j ∈ weakHubs n α δ ω, ω.2.Adj i j)

/-- Membership in `closedWeakHubs n α δ ω`. -/
@[simp, grind =]
theorem mem_closedWeakHubs_iff {n : ℕ} {α δ : ℝ} {ω : SampleSpace n} {i : Fin n} :
    i ∈ closedWeakHubs n α δ ω ↔
      i ∈ weakHubs n α δ ω ∨ ∃ j ∈ weakHubs n α δ ω, ω.2.Adj i j := by simp [closedWeakHubs]

/-- Every weak hub belongs to `closedWeakHubs`
($\mathcal{W}_\delta \subseteq \widebar{\mathcal{W}}_\delta$). -/
theorem weakHubs_subset_closedWeakHubs {n : ℕ} {α δ : ℝ} (ω : SampleSpace n) :
    weakHubs n α δ ω ⊆ closedWeakHubs n α δ ω := fun _ hi ↦ mem_closedWeakHubs_iff.mpr (Or.inl hi)

/-- Whenever $n^{(1 - \delta) / \alpha} < \varepsilon^{-1}$, every core hub is a weak hub
($\mathcal{H}_\varepsilon \subseteq \mathcal{W}_\delta$). -/
theorem coreHubs_subset_weakHubs {n : ℕ} {α δ ε : ℝ}
    (h : (n : ℝ) ^ ((1 - δ) / α) < ε⁻¹) (ω : SampleSpace n) :
    coreHubs n ε ω ⊆ weakHubs n α δ ω :=
  fun _ hi ↦ mem_weakHubs_iff.mpr (h.trans_le (mem_coreHubs_iff.mp hi))

/-! ### 6. Connected components, giant component subgraph, and diameter guard -/

/-- Vertex `Finset` of a connected component `c` of `G : SimpleGraph (Fin n)`. -/
noncomputable def componentFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : Finset (Fin n) := c.supp.toFinite.toFinset

/-- Membership in `componentFinset G c` iff membership in `c.supp`. -/
@[simp, grind =]
theorem mem_componentFinset_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {c : G.ConnectedComponent} {v : Fin n} :
    v ∈ componentFinset G c ↔ v ∈ c.supp := by simp [componentFinset]

/-- Cardinality of `componentFinset G c` equals `c.supp.ncard`. -/
@[simp]
theorem card_componentFinset {n : ℕ} (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent) :
    (componentFinset G c).card = c.supp.ncard := by
  rw [← Set.ncard_coe_finset, componentFinset, Set.Finite.coe_toFinset]

/-- Connected components of `G : SimpleGraph (Fin n)` represented as vertex `Finset`s sorted in
non-increasing order of cardinality (breaking ties canonically by minimum vertex index). -/
noncomputable def componentsDesc {n : ℕ} (G : SimpleGraph (Fin n)) : List (Finset (Fin n)) :=
  let _ := Classical.decRel G.Adj
  let roots : Finset (Fin n) := Finset.univ.filter (fun v ↦
    ∀ w ∈ componentFinset G (G.connectedComponentMk v), v ≤ w)
  (roots.sort (· ≤ ·)).map (fun v ↦ componentFinset G (G.connectedComponentMk v))
    |>.mergeSort (fun s₁ s₂ ↦ decide (s₂.card ≤ s₁.card))

private lemma unique_min_in_component {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) :
    ∃! v : Fin n, v ∈ componentFinset G c ∧ ∀ w ∈ componentFinset G c, v ≤ w := by
  have hne : (componentFinset G c).Nonempty := Finset.coe_nonempty.mp (by
    rw [componentFinset, Set.Finite.coe_toFinset]; exact c.nonempty_supp)
  refine ⟨(componentFinset G c).min' hne, ⟨Finset.min'_mem _ hne, fun w hw ↦ Finset.min'_le _ w hw⟩,
    fun v ⟨hv, hmin⟩ ↦ le_antisymm (hmin _ (Finset.min'_mem _ hne)) (Finset.min'_le _ v hv)⟩

/-- Length of `componentsDesc G` equals the number of connected components of `G`. -/
theorem length_componentsDesc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (componentsDesc G).length = Fintype.card G.ConnectedComponent := by
  classical
  have hcard : Nat.card G.ConnectedComponent = Fintype.card G.ConnectedComponent :=
    Nat.card_eq_fintype_card
  unfold componentsDesc
  rw [List.length_mergeSort, List.length_map, Finset.length_sort, ← Nat.card_eq_fintype_card, hcard,
    ← Finset.card_univ]
  refine Finset.card_bij (fun v _ ↦ G.connectedComponentMk v) (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_) (fun c _ ↦ ?_)
  · have hm1 := (Finset.mem_filter.mp hv₁).2
    have hm2 := (Finset.mem_filter.mp hv₂).2
    have hv1_in : v₁ ∈ componentFinset G (G.connectedComponentMk v₂) := by
      rw [← hEq, mem_componentFinset_iff]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hv2_in : v₂ ∈ componentFinset G (G.connectedComponentMk v₁) := by
      rw [hEq, mem_componentFinset_iff]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    exact le_antisymm (hm1 v₂ hv2_in) (hm2 v₁ hv1_in)
  · obtain ⟨v, ⟨hv_mem, hv_min⟩, _⟩ := unique_min_in_component G c
    have hc_eq : G.connectedComponentMk v = c :=
      (c.mem_supp_iff v).mp (mem_componentFinset_iff.mp hv_mem)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc_eq.symm ▸ hv_min⟩, hc_eq⟩

/-- Membership in `componentsDesc G`: a finset `S` belongs to `componentsDesc G` iff `S` is the
vertex set of a connected component of `G`. -/
theorem mem_componentsDesc_iff {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} :
    S ∈ componentsDesc G ↔ ∃ c : G.ConnectedComponent, (S : Set (Fin n)) = c.supp := by
  classical
  unfold componentsDesc
  rw [List.mem_mergeSort, List.mem_map]
  simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v, _, hv⟩ ↦ ⟨G.connectedComponentMk v, by rw [← hv]; ext x; simp⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨v, ⟨hv_mem, hv_min⟩, _⟩ := unique_min_in_component G c
  have hc_eq : G.connectedComponentMk v = c :=
    (c.mem_supp_iff v).mp (mem_componentFinset_iff.mp hv_mem)
  exact ⟨v, hc_eq.symm ▸ hv_min, by rw [hc_eq]; ext x; simpa using Set.ext_iff.mp hc.symm x⟩

/-- The cardinalities along `componentsDesc G` are sorted in non-increasing (`≥`) order. -/
theorem pairwise_ge_card_componentsDesc {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((componentsDesc G).map Finset.card).Pairwise (· ≥ ·) := by
  classical
  unfold componentsDesc; rw [List.pairwise_map]
  exact (List.pairwise_mergeSort
    (le := fun s₁ s₂ : Finset (Fin n) ↦ decide (s₂.card ≤ s₁.card))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b ↦ by simp only [decide_eq_true_eq, Bool.or_eq_true]; omega) _).imp
    fun hab ↦ of_decide_eq_true hab

/-- For $n \ge 1$, `componentsDesc G` is nonempty. -/
theorem componentsDesc_ne_nil {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    componentsDesc G ≠ [] := fun hnil ↦ by
  have hmem : componentFinset G (G.connectedComponentMk ⟨0, by omega⟩) ∈ componentsDesc G :=
    mem_componentsDesc_iff.mpr ⟨G.connectedComponentMk ⟨0, by omega⟩, by ext v; simp⟩
  rw [hnil] at hmem; exact List.not_mem_nil hmem

/-- Largest connected component $\mathcal{C}_{\max}$ as a `Finset (Fin n)` (`∅` when $n = 0$). -/
noncomputable def largestComponentFinset {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (componentsDesc G).headD ∅

/-- Definitional unfolding of `largestComponentFinset`. -/
theorem largestComponentFinset_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    largestComponentFinset G = (componentsDesc G).headD ∅ := rfl

/-- Cardinality $|\mathcal{C}_{\max}|$ of the largest connected component (`0` when $n = 0$). -/
noncomputable def largestComponentCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (largestComponentFinset G).card

/-- Definitional unfolding: `(largestComponentFinset G).card = largestComponentCard G`. -/
@[simp, grind =]
theorem card_largestComponentFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    (largestComponentFinset G).card = largestComponentCard G := rfl

/-- Cardinality $|\mathcal{C}_{(2)}|$ of the second-largest connected component (`0` if $G$ has
fewer than $2$ connected components). -/
noncomputable def secondLargestComponentCard {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  match componentsDesc G with | _ :: c₂ :: _ => c₂.card | _ => 0

/-- Induced subgraph on `largestComponentFinset G`, representing $\mathcal{C}_{\max}$ as a
`SimpleGraph`. -/
noncomputable def largestComponentSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (largestComponentFinset G) :=
  G.induce (largestComponentFinset G : Set (Fin n))

/-- For $n \ge 1$, `largestComponentFinset G` is the support of a connected component of `G`. -/
theorem exists_connectedComponent_largestComponentFinset {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) :
    ∃ c : G.ConnectedComponent, (largestComponentFinset G : Set (Fin n)) = c.supp := by
  obtain ⟨hd, tl, hEq⟩ := List.exists_cons_of_ne_nil (componentsDesc_ne_nil hn G)
  have hmem : hd ∈ componentsDesc G := by rw [hEq]; exact List.mem_cons_self
  rw [show largestComponentFinset G = hd by simp [largestComponentFinset, hEq]]
  exact mem_componentsDesc_iff.mp hmem

/-- Every connected component of `G` has cardinality at most `largestComponentCard G`. -/
theorem ncard_supp_le_largestComponentCard {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : c.supp.ncard ≤ largestComponentCard G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact IsEmpty.elim (inferInstanceAs (IsEmpty (Fin 0))) c.nonempty_supp.some
  obtain ⟨hd, tl, hEq⟩ := List.exists_cons_of_ne_nil (componentsDesc_ne_nil hn G)
  have hmem : componentFinset G c ∈ hd :: tl := hEq ▸ mem_componentsDesc_iff.mpr ⟨c, by ext v; simp⟩
  have hpair := pairwise_ge_card_componentsDesc G
  rw [hEq, List.map_cons, List.pairwise_cons] at hpair
  have hhd : largestComponentCard G = hd.card := by
    simp [largestComponentCard, largestComponentFinset, hEq]
  rw [hhd, ← card_componentFinset G c]
  rcases List.mem_cons.mp hmem with rfl | htl
  · exact le_rfl
  · exact hpair.1 _ (List.mem_map_of_mem htl)

/-- `largestComponentCard G` never exceeds $n$. -/
theorem largestComponentCard_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    largestComponentCard G ≤ n := by simpa using (largestComponentFinset G).card_le_univ

/-- For $n \ge 1$, `largestComponentFinset G` is nonempty. -/
theorem largestComponentFinset_nonempty {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (largestComponentFinset G).Nonempty := by
  obtain ⟨c, hc⟩ := exists_connectedComponent_largestComponentFinset hn G
  exact Finset.coe_nonempty.mp (hc ▸ c.nonempty_supp)

/-- Any two vertices in `largestComponentFinset G` are reachable in `G`. -/
theorem reachable_of_mem_largestComponentFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (hu : u ∈ largestComponentFinset G) (hv : v ∈ largestComponentFinset G) :
    G.Reachable u v := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact Fin.elim0 u
  obtain ⟨c, hc⟩ := exists_connectedComponent_largestComponentFinset hn G
  exact c.reachable_of_mem_supp (hc ▸ Finset.mem_coe.mpr hu) (hc ▸ Finset.mem_coe.mpr hv)

/-- `largestComponentFinset G` is closed under adjacency in `G`. -/
theorem mem_largestComponentFinset_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (hu : u ∈ largestComponentFinset G) (hadj : G.Adj u v) :
    v ∈ largestComponentFinset G := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by subst h0; exact Fin.elim0 u
  obtain ⟨c, hc⟩ := exists_connectedComponent_largestComponentFinset hn G
  exact Finset.mem_coe.mp (hc.symm ▸ c.mem_supp_of_adj_mem_supp (hc ▸ Finset.mem_coe.mpr hu) hadj)

private lemma exists_walk_largestComponentSubgraph {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin n} (hx : x ∈ largestComponentFinset G) (hy : y ∈ largestComponentFinset G)
    (q : G.Walk x y) :
    ∃ q' : (largestComponentSubgraph G).Walk ⟨x, hx⟩ ⟨y, hy⟩, q'.length = q.length := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b _ hab q ih =>
    have hb : b ∈ largestComponentFinset G := mem_largestComponentFinset_of_adj hx hab
    obtain ⟨q', hq'⟩ := ih hb hy
    have hab' : (largestComponentSubgraph G).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hab
    exact ⟨SimpleGraph.Walk.cons hab' q', congrArg (· + 1) hq'⟩

/-- For $n \ge 1$, the induced subgraph `largestComponentSubgraph G` is connected. -/
theorem connected_largestComponentSubgraph {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (largestComponentSubgraph G).Connected := by
  obtain ⟨v₀, hv₀⟩ := largestComponentFinset_nonempty hn G
  have : Nonempty (largestComponentFinset G) := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨p⟩ := reachable_of_mem_largestComponentFinset hu hv
  exact ⟨(exists_walk_largestComponentSubgraph hu hv p).choose⟩

/-- Extended distances in `largestComponentSubgraph G` agree identically with extended distances in
the ambient graph `G`. -/
theorem edist_largestComponentSubgraph {n : ℕ} (G : SimpleGraph (Fin n))
    {u v : Fin n} (hu : u ∈ largestComponentFinset G) (hv : v ∈ largestComponentFinset G) :
    (largestComponentSubgraph G).edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (reachable_of_mem_largestComponentFinset hu hv).exists_walk_length_eq_edist
    obtain ⟨p', hp'⟩ := exists_walk_largestComponentSubgraph hu hv p
    exact (SimpleGraph.Walk.edist_le p').trans_eq ((congrArg Nat.cast hp').trans hp)
  · exact (SimpleGraph.Embedding.induce (largestComponentFinset G : Set (Fin n))).toHom.edist_le
      ⟨u, hu⟩ ⟨v, hv⟩

/-- For $n \ge 1$, $|\mathcal{C}_{\max}| = n$ if and only if $G$ is connected. -/
theorem largestComponentCard_eq_iff_connected {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    largestComponentCard G = n ↔ G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun hcard ↦ ?_, fun hconn ↦ ?_⟩
  · have huniv : largestComponentFinset G = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    exact ⟨fun u v ↦ reachable_of_mem_largestComponentFinset
      (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v)⟩
  · obtain ⟨c, hc⟩ := exists_connectedComponent_largestComponentFinset hn G
    obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
    have huniv : c.supp = Set.univ := Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦
      (c.mem_supp_iff v).mpr (((c.mem_supp_iff v₀).mp hv₀) ▸
        SimpleGraph.ConnectedComponent.sound (hconn v v₀))⟩
    have hfin : largestComponentFinset G = Finset.univ :=
      Finset.ext fun v ↦ by simpa using Set.ext_iff.mp (hc.trans huniv) v
    simp [← card_largestComponentFinset, hfin]

/-- Guarded diameter equivalence for $n \ge 1$: `G.ediam ≤ 2` if and only if `G.Connected` and
`G.diam ≤ 2`, preventing Mathlib's totalized `G.diam = 0` junk value on disconnected graphs. -/
theorem ediam_le_two_iff_connected_and_diam_le_two {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) : G.ediam ≤ 2 ↔ G.Connected ∧ G.diam ≤ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun hle ↦ ⟨G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hle), ?_⟩,
    fun ⟨hconn, hdiam⟩ ↦ ?_⟩
  · rw [SimpleGraph.diam]; exact (ENat.toNat_le_toNat hle (by decide)).trans (by decide)
  · have hne_top : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top]; exact_mod_cast hdiam

/-! ### 7. Canonical scaling witness $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ -/

/-- Canonical edge-density scaling sequence $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (set to
`1` at $n = 0$) satisfying $\varepsilon_n^\alpha = \lambda / n$ for all $n \ge 1$. -/
noncomputable def canonicalEps (α lam : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (lam / (n : ℝ)) ^ (1 / α)

/-- Definitional unfolding of `canonicalEps`. -/
theorem canonicalEps_def (α lam : ℝ) (n : ℕ) :
    canonicalEps α lam n = if n = 0 then 1 else (lam / (n : ℝ)) ^ (1 / α) := rfl

/-- For $\lambda > 0$, `canonicalEps α lam n > 0` for every $n \in \mathbb{N}$. -/
theorem canonicalEps_pos (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < canonicalEps α lam n := by
  rw [canonicalEps_def]; split_ifs with hn
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (div_pos hlam (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) _

/-- For $\alpha > 0$, $\lambda > 0$, and $n \ge 1$, $(\varepsilon_n)^\alpha = \lambda / n$. -/
@[simp]
theorem canonicalEps_rpow_alpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) : (canonicalEps α lam n) ^ α = lam / (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  rw [canonicalEps_def, ite_eq_right hne, ← Real.rpow_mul (div_pos hlam hn_pos).le,
    one_div_mul_cancel hα.ne', Real.rpow_one]

/-- For $\alpha > 0$, $\varepsilon_n \to 0$ as $n \to \infty$. -/
theorem tendsto_canonicalEps_zero {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    Tendsto (canonicalEps α lam) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ lam / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ (lam / (n : ℝ)) ^ (1 / α)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ) ^ (1 / α) from (Real.zero_rpow (one_div_ne_zero hα.ne')).symm]
    exact (Real.continuous_rpow_const (one_div_pos.mpr hα).le).tendsto 0 |>.comp hdiv
  refine hrpow.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [canonicalEps_def, ite_eq_right hn]

end Papers.arxiv_2610_29564
