module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.KarlinRinott
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2609_10528.Defs

/-!
# Exponential-Tilt Moment Bounds, Symmetric Truncation, and FKG Positivity

This module formalizes the exponential-tilt moment bounds and field-derivative identities from
Section 1.1 (lines 160--169 and 192--194, `\label{eq:field-derivative}`), the symmetric truncation
reduction to bounded spins from Section 3.1 (`\label{sec:truncation}`, lines 270--294), and the
multi-site FKG covariance positivity inequality from Section 2 (`\label{eq:fkg}`, lines 251--266)
of Fu-Hsuan Ho, *The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`):

1. **Exponential-tilt moment bounds and field derivatives (Section 1.1, lines 160--169)**:
   - `integrable_coord_mul_gibbsWeight`, `integrable_coord_gibbsMeasure`,
     `integrable_coord_mul_coord_mul_gibbsWeight`, `integrable_coord_mul_coord_gibbsMeasure`,
     and `memLp_coord_two_gibbsMeasure`: finiteness of first and second polynomial moments under
     `\mu_f` from `|x_o| ≤ e^{x_o} + e^{-x_o}` and partition function finiteness `Z(f) < ∞`.
   - `hasDerivAt_gibbsPartition_single` and `hasDerivAt_log_gibbsPartition_single`:
     `m_o(f) = \partial_{f_o} \log Z(f)` (Section 1.1, line 107).
   - `hasDerivAt_magnetization_single` and `deriv_magnetization_single`:
     `\partial_{f_v} m_o(f) = \Cov_f(x_o, x_v)` (`\label{eq:field-derivative}`, line 168).
   - `spinCov_zero_eq_integral`: zero-field two-point function identity
     `\Cov_0(x_o, x_v) = \int x_o x_v \mu_0(dx)` (Section 1.1, lines 192--194).
2. **Reduction to bounded spins (Section 3.1, `\label{sec:truncation}`, lines 270--294)**:
   - `IsEMNSingleSiteMeasure.measureReal_Icc_pos`, `isProbabilityMeasure_symmetricRestrictMeasure`,
     and `symmetricRestrictMeasure_compl_Icc`: normalization and support on `[-M, M]`.
   - `integral_pi_symmetricRestrictMeasure`, `gibbsPartition_symmetricRestrictMeasure`, and
     `magnetization_symmetricRestrictMeasure`: conditional expectation formulas on `[-M, M]^V`.
   - `tendsto_gibbsPartition_symmetricRestrictMeasure`,
     `tendsto_magnetization_symmetricRestrictMeasure`, and
     `tendsto_spinCov_symmetricRestrictMeasure`: convergence as `M \to \infty` by dominated
     convergence.
3. **FKG positivity (Section 2, `\label{eq:fkg}`, lines 251--266)**:
   - `hasFourFunctions_gibbsWeight`: ferromagnetic log-supermodularity of `gibbsWeight J f`.
   - `spinCov_nonneg_of_forall_integrable`, `spinCov_nonneg`, and `spinCov_nonneg_of_bounded_emn`:
     `\Cov_f(x_u, x_v) \ge 0` for all external fields `f \in \mathbb{R}^V`.
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Exponential-Tilt Moment Bounds and Field-Derivative Identity (Section 1.1) -/

/-- Elementary exponential-tilt bound `|t| ≤ e^t + e^{-t}` (Section 3.1, line 279). -/
theorem abs_le_exp_add_exp_neg (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h1 : t ≤ Real.exp t := (Real.add_one_le_exp t).trans' (by linarith)
    linarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos ht]
    have h1 : -t ≤ Real.exp (-t) := (Real.add_one_le_exp (-t)).trans' (by linarith)
    linarith [Real.exp_pos t]

/-- Product exponential-tilt bound `|t * s| ≤ (e^t + e^{-t}) * (e^s + e^{-s})`. -/
theorem abs_mul_le_exp_add_exp_neg (t s : ℝ) :
    |t * s| ≤ (Real.exp t + Real.exp (-t)) * (Real.exp s + Real.exp (-s)) := by
  rw [abs_mul]
  exact mul_le_mul (abs_le_exp_add_exp_neg t) (abs_le_exp_add_exp_neg s)
    (abs_nonneg s) (by positivity)

/-- For `s ∈ [-1, 1]`, `e^{s x}` is bounded by `e^x + e^{-x}` (corner domination on `[-1, 1]`). -/
theorem exp_mul_le_exp_add_exp_neg {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    Real.exp (s * x) ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · have hsx : s * x ≤ x := by nlinarith [hs.2]
    linarith [Real.exp_le_exp.mpr hsx, Real.exp_pos (-x)]
  · have hsx : s * x ≤ -x := by nlinarith [hs.1]
    linarith [Real.exp_le_exp.mpr hsx, Real.exp_pos x]

/-- Adding a single-site field perturbation `c • Pi.single v 1` shifts `gibbsExponent` by
`c * x v`. -/
theorem gibbsExponent_add_smul_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (f : V → ℝ) (v : V) (c : ℝ) (x : V → ℝ) :
    gibbsExponent J (f + c • Pi.single v 1) x = gibbsExponent J f x + c * x v := by
  simp only [gibbsExponent_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, add_assoc]
  congr 2
  simp [Pi.single_apply]

/-- Adding a single-site field perturbation `c • Pi.single v 1` multiplies `gibbsWeight` by
`Real.exp (c * x v)`. -/
theorem gibbsWeight_add_smul_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (f : V → ℝ) (v : V) (c : ℝ) (x : V → ℝ) :
    gibbsWeight J (f + c • Pi.single v 1) x = gibbsWeight J f x * Real.exp (c * x v) := by
  rw [gibbsWeight_def, gibbsWeight_def, gibbsExponent_add_smul_single, Real.exp_add]

/-- First-moment integrability `x_o * gibbsWeight J f x ∈ L¹(∏_v ν_v)` from partition-function
finiteness `∀ g, Integrable (gibbsWeight J g) (Measure.pi ν)` (Section 1.1, lines 160--165, and
Section 3.1, lines 279--280). -/
theorem integrable_coord_mul_gibbsWeight {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (f : V → ℝ) :
    Integrable (fun x : V → ℝ ↦ x o * gibbsWeight J f x) (Measure.pi ν) := by
  classical
  have hdom : Integrable
      (fun x : V → ℝ ↦ gibbsWeight J (f + (1 : ℝ) • Pi.single o 1) x +
        gibbsWeight J (f + (-1 : ℝ) • Pi.single o 1) x) (Measure.pi ν) :=
    (hZ (f + (1 : ℝ) • Pi.single o 1)).add (hZ (f + (-1 : ℝ) • Pi.single o 1))
  have hmeas : AEStronglyMeasurable (fun x : V → ℝ ↦ x o * gibbsWeight J f x) (Measure.pi ν) :=
    ((continuous_apply o).mul (continuous_gibbsWeight J f)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos J f x),
    gibbsWeight_add_smul_single, gibbsWeight_add_smul_single]
  simp only [one_mul, neg_one_mul]
  have h1 := mul_le_mul_of_nonneg_right (abs_le_exp_add_exp_neg (x o)) (gibbsWeight_nonneg J f x)
  linarith

/-- First-moment integrability `x_o ∈ L¹(\mu_f)` under the Gibbs measure (Section 3.1, line 280). -/
theorem integrable_coord_gibbsMeasure {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (f : V → ℝ) :
    Integrable (fun x : V → ℝ ↦ x o) (gibbsMeasure J ν f) := by
  have hZ_nn : 0 ≤ gibbsPartition J ν f := by
    rw [gibbsPartition_def]
    exact integral_nonneg fun x ↦ gibbsWeight_nonneg J f x
  have hmeas : AEMeasurable (fun x ↦ gibbsWeight J f x / gibbsPartition J ν f) (Measure.pi ν) :=
    ((continuous_gibbsWeight J f).measurable.div_const _).aemeasurable
  have hnn : ∀ x, 0 ≤ gibbsWeight J f x / gibbsPartition J ν f :=
    fun x ↦ div_nonneg (gibbsWeight_nonneg J f x) hZ_nn
  rw [gibbsMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas (Eventually.of_forall hnn)]
  have hcongr : (fun x : V → ℝ ↦ (gibbsWeight J f x / gibbsPartition J ν f) • x o) =
      fun x : V → ℝ ↦ (x o * gibbsWeight J f x) / gibbsPartition J ν f := by
    ext x; rw [smul_eq_mul]; ring
  rw [hcongr]
  exact (integrable_coord_mul_gibbsWeight hZ o f).div_const (gibbsPartition J ν f)

/-- Second-moment integrability `x_o * x_v * gibbsWeight J f x ∈ L¹(∏_v ν_v)` from partition
function finiteness (Section 1.1, lines 160--165, and Section 3.1, lines 290--291). -/
theorem integrable_coord_mul_coord_mul_gibbsWeight {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o v : V) (f : V → ℝ) :
    Integrable (fun x : V → ℝ ↦ x o * x v * gibbsWeight J f x) (Measure.pi ν) := by
  classical
  let f₁ := f + (1 : ℝ) • Pi.single o 1
  let f₂ := f + (-1 : ℝ) • Pi.single o 1
  have hdom : Integrable
      (fun x : V → ℝ ↦
        (gibbsWeight J (f₁ + (1 : ℝ) • Pi.single v 1) x +
          gibbsWeight J (f₁ + (-1 : ℝ) • Pi.single v 1) x) +
        (gibbsWeight J (f₂ + (1 : ℝ) • Pi.single v 1) x +
          gibbsWeight J (f₂ + (-1 : ℝ) • Pi.single v 1) x)) (Measure.pi ν) :=
    ((hZ _).add (hZ _)).add ((hZ _).add (hZ _))
  have hmeas : AEStronglyMeasurable
      (fun x : V → ℝ ↦ x o * x v * gibbsWeight J f x) (Measure.pi ν) :=
    (((continuous_apply o).mul (continuous_apply v)).mul
      (continuous_gibbsWeight J f)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos J f x)]
  have h1 := mul_le_mul_of_nonneg_right
    (abs_mul_le_exp_add_exp_neg (x o) (x v)) (gibbsWeight_nonneg J f x)
  simp only [f₁, f₂, gibbsWeight_add_smul_single, one_mul, neg_one_mul]
  linarith

/-- Second-moment integrability `x_o * x_v ∈ L¹(\mu_f)` under the Gibbs measure
(Section 1.1, lines 188--189, and Section 3.1, lines 290--291). -/
theorem integrable_coord_mul_coord_gibbsMeasure {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o v : V) (f : V → ℝ) :
    Integrable (fun x : V → ℝ ↦ x o * x v) (gibbsMeasure J ν f) := by
  have hZ_nn : 0 ≤ gibbsPartition J ν f := by
    rw [gibbsPartition_def]
    exact integral_nonneg fun x ↦ gibbsWeight_nonneg J f x
  have hmeas : AEMeasurable (fun x ↦ gibbsWeight J f x / gibbsPartition J ν f) (Measure.pi ν) :=
    ((continuous_gibbsWeight J f).measurable.div_const _).aemeasurable
  have hnn : ∀ x, 0 ≤ gibbsWeight J f x / gibbsPartition J ν f :=
    fun x ↦ div_nonneg (gibbsWeight_nonneg J f x) hZ_nn
  rw [gibbsMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas (Eventually.of_forall hnn)]
  have hcongr : (fun x : V → ℝ ↦ (gibbsWeight J f x / gibbsPartition J ν f) • (x o * x v)) =
      fun x : V → ℝ ↦ (x o * x v * gibbsWeight J f x) / gibbsPartition J ν f := by
    ext x; rw [smul_eq_mul]; ring
  rw [hcongr]
  exact (integrable_coord_mul_coord_mul_gibbsWeight hZ o v f).div_const (gibbsPartition J ν f)

/-- Every spin coordinate belongs to `L²(\mu_f)` (`MemLp (fun x ↦ x o) 2 (gibbsMeasure J ν f)`). -/
theorem memLp_coord_two_gibbsMeasure {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (f : V → ℝ) :
    MemLp (fun x : V → ℝ ↦ x o) 2 (gibbsMeasure J ν f) := by
  rw [memLp_two_iff_integrable_sq (continuous_apply o).aestronglyMeasurable]
  have hcongr : (fun x : V → ℝ ↦ x o ^ 2) = fun x : V → ℝ ↦ x o * x o := by
    ext x; ring
  rw [hcongr]
  exact integrable_coord_mul_coord_gibbsMeasure hZ o o f

/-- Expansion of `\Cov_f(x_o, x_v)` as `\int x_o x_v \mu_f(dx) - m_o(f) m_v(f)`. -/
theorem spinCov_eq_integral_sub {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    spinCov J ν f o v =
      (∫ x, x o * x v ∂gibbsMeasure J ν f) -
        magnetization J ν o f * magnetization J ν v f := by
  have : IsProbabilityMeasure (gibbsMeasure J ν f) :=
    isProbabilityMeasure_gibbsMeasure J ν (hZ f)
  rw [spinCov_def,
    ProbabilityTheory.covariance_eq_sub (memLp_coord_two_gibbsMeasure hZ o f)
      (memLp_coord_two_gibbsMeasure hZ v f),
    magnetization_def, magnetization_def]
  rfl

/-- Expansion of `\Cov_f(x_o, x_v)` in terms of unnormalized `Measure.pi ν` integrals and
`gibbsPartition J ν f`. -/
theorem spinCov_eq_partition_div {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    spinCov J ν f o v =
      (∫ x, x o * x v * gibbsWeight J f x ∂Measure.pi ν) / gibbsPartition J ν f -
        magnetization J ν o f * magnetization J ν v f := by
  have hZ_nn : 0 ≤ gibbsPartition J ν f := (gibbsPartition_pos J ν (hZ f)).le
  rw [spinCov_eq_integral_sub J ν hZ f o v,
    integral_gibbsMeasure J ν hZ_nn (fun x ↦ x o * x v)]

/-- Zero-field covariance identity `\Cov_0(x_o, x_v) = \int x_o x_v \mu_0(dx)` by spin-flip
symmetry `m_o(0) = m_v(0) = 0` (Section 1.1, lines 192--194). -/
theorem spinCov_zero_eq_integral {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (o v : V) :
    spinCov J ν 0 o v = ∫ x, x o * x v ∂gibbsMeasure J ν 0 := by
  rw [spinCov_def, ProbabilityTheory.covariance]
  simp_rw [← magnetization_def, magnetization_zero J hν, sub_zero]

private lemma hasDerivAt_gibbsWeight_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (f : V → ℝ) (v : V) (x : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gibbsWeight J (f + t • Pi.single v 1) x)
      (x v * gibbsWeight J (f + s • Pi.single v 1) x) s := by
  have hfun : (fun t : ℝ ↦ gibbsWeight J (f + t • Pi.single v 1) x) =
      fun t : ℝ ↦ gibbsWeight J f x * Real.exp (t * x v) := by
    ext t; exact gibbsWeight_add_smul_single J f v t x
  rw [hfun, gibbsWeight_add_smul_single]
  have hd : HasDerivAt (fun t : ℝ ↦ t * x v) (x v) s := by
    simpa using (hasDerivAt_id s).mul_const (x v)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * x v)) (Real.exp (s * x v) * x v) s :=
    hd.exp
  convert hexp.const_mul (gibbsWeight J f x) using 1
  ring

/-- Differentiation under the integral sign for the partition function `Z(f + s e_o)` at `s = 0`
(Section 1.1, lines 162--168). -/
theorem hasDerivAt_gibbsPartition_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o : V) :
    HasDerivAt (fun s : ℝ ↦ gibbsPartition J ν (f + s • Pi.single o 1))
      (∫ x, x o * gibbsWeight J f x ∂Measure.pi ν) 0 := by
  let F : ℝ → (V → ℝ) → ℝ := fun s x ↦ gibbsWeight J (f + s • Pi.single o 1) x
  let F' : ℝ → (V → ℝ) → ℝ := fun s x ↦ x o * gibbsWeight J (f + s • Pi.single o 1) x
  let bound : (V → ℝ) → ℝ := fun x ↦
    |x o * gibbsWeight J (f + (1 : ℝ) • Pi.single o 1) x| +
      |x o * gibbsWeight J (f + (-1 : ℝ) • Pi.single o 1) x|
  have hs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (Measure.pi ν) :=
    Eventually.of_forall fun s ↦ (continuous_gibbsWeight J _).aestronglyMeasurable
  have hF_int : Integrable (F 0) (Measure.pi ν) := by
    dsimp only [F]; simpa using hZ f
  have hF'_meas : AEStronglyMeasurable (F' 0) (Measure.pi ν) := by
    dsimp only [F']
    exact ((continuous_apply o).mul (continuous_gibbsWeight J _)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂Measure.pi ν, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖F' s x‖ ≤ bound x := by
    refine Eventually.of_forall fun x s hs_mem ↦ ?_
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, gibbsWeight_add_smul_single, gibbsWeight_add_smul_single,
      gibbsWeight_add_smul_single]
    simp only [one_mul, neg_one_mul, abs_mul, abs_of_pos (gibbsWeight_pos J f x),
      abs_of_pos (Real.exp_pos _)]
    have hexp := exp_mul_le_exp_add_exp_neg hs_mem (x o)
    have hnn : 0 ≤ |x o| * gibbsWeight J f x :=
      mul_nonneg (abs_nonneg _) (gibbsWeight_nonneg J f x)
    nlinarith
  have hbound_int : Integrable bound (Measure.pi ν) :=
    (integrable_coord_mul_gibbsWeight hZ o (f + (1 : ℝ) • Pi.single o 1)).norm.add
      (integrable_coord_mul_gibbsWeight hZ o (f + (-1 : ℝ) • Pi.single o 1)).norm
  have h_diff : ∀ᵐ x ∂Measure.pi ν, ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (F · x) (F' s x) s :=
    Eventually.of_forall fun x s _ ↦ hasDerivAt_gibbsWeight_single J f o x s
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa [F, F', gibbsPartition_def] using hmain

private lemma hasDerivAt_coord_mul_gibbsWeight_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ}
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, x o * gibbsWeight J (f + s • Pi.single v 1) x ∂Measure.pi ν)
      (∫ x, x o * x v * gibbsWeight J f x ∂Measure.pi ν) 0 := by
  let G : ℝ → (V → ℝ) → ℝ := fun s x ↦ x o * gibbsWeight J (f + s • Pi.single v 1) x
  let G' : ℝ → (V → ℝ) → ℝ := fun s x ↦ x o * x v * gibbsWeight J (f + s • Pi.single v 1) x
  let bound : (V → ℝ) → ℝ := fun x ↦
    |x o * x v * gibbsWeight J (f + (1 : ℝ) • Pi.single v 1) x| +
      |x o * x v * gibbsWeight J (f + (-1 : ℝ) • Pi.single v 1) x|
  have hs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hG_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (G s) (Measure.pi ν) :=
    Eventually.of_forall fun s ↦
      ((continuous_apply o).mul (continuous_gibbsWeight J _)).aestronglyMeasurable
  have hG_int : Integrable (G 0) (Measure.pi ν) := by
    dsimp only [G]; simpa using integrable_coord_mul_gibbsWeight hZ o f
  have hG'_meas : AEStronglyMeasurable (G' 0) (Measure.pi ν) := by
    dsimp only [G']
    exact (((continuous_apply o).mul (continuous_apply v)).mul
      (continuous_gibbsWeight J _)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂Measure.pi ν, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖G' s x‖ ≤ bound x := by
    refine Eventually.of_forall fun x s hs_mem ↦ ?_
    dsimp only [G', bound]
    rw [Real.norm_eq_abs, gibbsWeight_add_smul_single, gibbsWeight_add_smul_single,
      gibbsWeight_add_smul_single]
    simp only [one_mul, neg_one_mul, abs_mul, abs_of_pos (gibbsWeight_pos J f x),
      abs_of_pos (Real.exp_pos _)]
    have hexp := exp_mul_le_exp_add_exp_neg hs_mem (x v)
    have hnn : 0 ≤ |x o| * |x v| * gibbsWeight J f x :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (gibbsWeight_nonneg J f x)
    nlinarith
  have hbound_int : Integrable bound (Measure.pi ν) :=
    (integrable_coord_mul_coord_mul_gibbsWeight hZ o v (f + (1 : ℝ) • Pi.single v 1)).norm.add
      (integrable_coord_mul_coord_mul_gibbsWeight hZ o v (f + (-1 : ℝ) • Pi.single v 1)).norm
  have h_diff : ∀ᵐ x ∂Measure.pi ν, ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (G · x) (G' s x) s := by
    refine Eventually.of_forall fun x s _ ↦ ?_
    dsimp only [G, G']
    convert (hasDerivAt_gibbsWeight_single J f v x s).const_mul (x o) using 1
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hG_meas hG_int hG'_meas h_bound hbound_int h_diff).2
  simpa [G, G'] using hmain

/-- Log-partition derivative identity `\partial_{f_o} \log Z(f) = m_o(f)`
(Section 1.1, line 107). -/
theorem hasDerivAt_log_gibbsPartition_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o : V) :
    HasDerivAt (fun s : ℝ ↦ Real.log (gibbsPartition J ν (f + s • Pi.single o 1)))
      (magnetization J ν o f) 0 := by
  have hZ_pos : 0 < gibbsPartition J ν f := gibbsPartition_pos J ν (hZ f)
  have hZ0 : gibbsPartition J ν (f + (0 : ℝ) • Pi.single o 1) ≠ 0 := by
    simpa using hZ_pos.ne'
  have hlog := (hasDerivAt_gibbsPartition_single J hZ f o).log hZ0
  rw [magnetization_def, integral_gibbsMeasure J ν hZ_pos.le]
  simpa using hlog

/-- `deriv` form of `\partial_{f_o} \log Z(f) = m_o(f)` (Section 1.1, line 107). -/
theorem deriv_log_gibbsPartition_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o : V) :
    deriv (fun s : ℝ ↦ Real.log (gibbsPartition J ν (f + s • Pi.single o 1))) 0 =
      magnetization J ν o f :=
  (hasDerivAt_log_gibbsPartition_single J ν hZ f o).deriv

/-- Field-derivative identity `\partial_{f_v} m_o(f) = \Cov_f(x_o, x_v)`
(Section 1.1, Equation `(1.4)`, `\label{eq:field-derivative}`, line 168). -/
theorem hasDerivAt_magnetization_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    HasDerivAt (fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1))
      (spinCov J ν f o v) 0 := by
  have hZ_pos : 0 < gibbsPartition J ν f := gibbsPartition_pos J ν (hZ f)
  have hZ0 : gibbsPartition J ν (f + (0 : ℝ) • Pi.single v 1) ≠ 0 := by
    simpa using hZ_pos.ne'
  have hnum := hasDerivAt_coord_mul_gibbsWeight_single J hZ f o v
  have hden := hasDerivAt_gibbsPartition_single J hZ f v
  have hdiv := hnum.div hden hZ0
  have hfun : (fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1)) =
      fun s : ℝ ↦
        (∫ x, x o * gibbsWeight J (f + s • Pi.single v 1) x ∂Measure.pi ν) /
          gibbsPartition J ν (f + s • Pi.single v 1) := by
    ext s
    have hZs_nn : 0 ≤ gibbsPartition J ν (f + s • Pi.single v 1) := by
      rw [gibbsPartition_def]
      exact integral_nonneg fun x ↦ gibbsWeight_nonneg J _ x
    rw [magnetization_def, integral_gibbsMeasure J ν hZs_nn]
  rw [hfun]
  convert hdiv using 1
  simp only [zero_smul, add_zero]
  rw [spinCov_eq_partition_div J ν hZ f o v, magnetization_def, magnetization_def,
    integral_gibbsMeasure J ν hZ_pos.le, integral_gibbsMeasure J ν hZ_pos.le]
  have hne : gibbsPartition J ν f ≠ 0 := hZ_pos.ne'
  field_simp [hne]

/-- `deriv` form of Equation `(1.4)` (`\label{eq:field-derivative}`, line 168):
`\partial_{f_v} m_o(f) = \Cov_f(x_o, x_v)`. -/
theorem deriv_magnetization_single {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    deriv (fun s : ℝ ↦ magnetization J ν o (f + s • Pi.single v 1)) 0 =
      spinCov J ν f o v :=
  (hasDerivAt_magnetization_single J ν hZ f o v).deriv

/-! ### 2. Reduction to Bounded Spins via Symmetric Truncation (Section 3.1) -/

/-- Any single-site measure in the Ellis--Monroe--Newman class assigns strictly positive mass to
`[-M, M]` for every `M > 0` (Section 3.1, lines 274--276). -/
theorem IsEMNPotential.measureReal_Icc_pos {a : ℝ≥0∞} {V₀ : ℝ → ℝ}
    (h : IsEMNPotential a V₀) {M : ℝ} (hM : 0 < M) :
    0 < (emnPotentialMeasure a V₀).real (Set.Icc (-M) M) := by
  have ha : 0 < a := (isEMNPotential_iff.mp h).1
  have hreal : (emnPotentialMeasure a V₀).real (Set.Icc (-M) M) =
      ∫ x in Set.Icc (-M) M, emnPotentialDensity a V₀ x := by
    rw [Measure.real, emnPotentialMeasure_def, withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable_emnPotentialDensity.integrableOn
        (Eventually.of_forall h.emnPotentialDensity_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ h.emnPotentialDensity_nonneg x)]
  rw [hreal, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall h.emnPotentialDensity_nonneg)
      h.integrable_emnPotentialDensity.integrableOn]
  have hsub : emnSupport a ∩ Set.Ioo (-M) M ⊆
      Function.support (emnPotentialDensity a V₀) ∩ Set.Icc (-M) M := by
    intro x ⟨hx1, hx2⟩
    refine ⟨?_, Set.Ioo_subset_Icc_self hx2⟩
    rw [Function.mem_support, emnPotentialDensity_of_mem hx1]
    exact div_ne_zero (Real.exp_ne_zero _) h.emnPotentialPartition_pos.ne'
  have hopen : IsOpen (emnSupport a ∩ Set.Ioo (-M) M) :=
    (isOpen_emnSupport a).inter isOpen_Ioo
  have h0 : (0 : ℝ) ∈ emnSupport a ∩ Set.Ioo (-M) M :=
    ⟨zero_mem_emnSupport ha, by simp [hM]⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hopen.measure_ne_zero volume ⟨0, h0⟩))
    (measure_mono hsub)

/-- Any `IsEMNSingleSiteMeasure` assigns strictly positive real mass to `[-M, M]` for `M > 0`. -/
theorem IsEMNSingleSiteMeasure.measureReal_Icc_pos {ν₀ : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν₀) {M : ℝ} (hM : 0 < M) :
    0 < ν₀.real (Set.Icc (-M) M) := by
  rcases isEMNSingleSiteMeasure_iff.mp hν with ⟨a, V₀, h, rfl⟩
  exact h.measureReal_Icc_pos hM

/-- `symmetricRestrictMeasure ν₀ M` is the scalar multiple
`ENNReal.ofReal (1 / ν₀.real (Set.Icc (-M) M)) • ν₀.restrict (Set.Icc (-M) M)`. -/
theorem symmetricRestrictMeasure_eq_smul_restrict (ν₀ : Measure ℝ) (M : ℝ) :
    symmetricRestrictMeasure ν₀ M =
      ENNReal.ofReal (1 / ν₀.real (Set.Icc (-M) M)) • ν₀.restrict (Set.Icc (-M) M) := by
  rw [symmetricRestrictMeasure_def]
  have hfun : (fun x ↦ ENNReal.ofReal
      ((Set.Icc (-M) M).indicator (fun _ ↦ 1 / ν₀.real (Set.Icc (-M) M)) x)) =
      (Set.Icc (-M) M).indicator
        (fun _ ↦ ENNReal.ofReal (1 / ν₀.real (Set.Icc (-M) M))) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-M) M <;> simp [hx]
  rw [hfun, withDensity_indicator measurableSet_Icc, withDensity_const]

/-- When `0 < ν₀.real (Set.Icc (-M) M)`, `symmetricRestrictMeasure ν₀ M` is a probability
measure. -/
theorem isProbabilityMeasure_symmetricRestrictMeasure {ν₀ : Measure ℝ} {M : ℝ}
    (hpos : 0 < ν₀.real (Set.Icc (-M) M)) :
    IsProbabilityMeasure (symmetricRestrictMeasure ν₀ M) := by
  refine ⟨?_⟩
  rw [symmetricRestrictMeasure_eq_smul_restrict, smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul]
  have hne_top : ν₀ (Set.Icc (-M) M) ≠ ⊤ := by
    intro htop
    simp [Measure.real, htop] at hpos
  rw [← ENNReal.ofReal_toReal hne_top, ← Measure.real,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hpos.ne', ENNReal.ofReal_one]

/-- For `hν : IsEMNSingleSiteMeasure ν₀` and `M > 0`, `symmetricRestrictMeasure ν₀ M` is a
probability measure. -/
theorem IsEMNSingleSiteMeasure.isProbabilityMeasure_symmetricRestrictMeasure {ν₀ : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν₀) {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (symmetricRestrictMeasure ν₀ M) :=
  Papers.arxiv_2609_10528.isProbabilityMeasure_symmetricRestrictMeasure
    (hν.measureReal_Icc_pos hM)

/-- `symmetricRestrictMeasure ν₀ M` is supported in `[-M, M]`: the complement `(Set.Icc (-M) M)ᶜ`
has measure zero. -/
theorem symmetricRestrictMeasure_compl_Icc (ν₀ : Measure ℝ) (M : ℝ) :
    symmetricRestrictMeasure ν₀ M (Set.Icc (-M) M)ᶜ = 0 := by
  rw [symmetricRestrictMeasure_eq_smul_restrict, smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    smul_zero]

private lemma isFiniteMeasure_symmetricRestrictMeasure (ν₀ : Measure ℝ) [IsFiniteMeasure ν₀]
    (M : ℝ) : IsFiniteMeasure (symmetricRestrictMeasure ν₀ M) := by
  refine ⟨?_⟩
  rw [symmetricRestrictMeasure_eq_smul_restrict, smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν₀ _)

/-- Product of `symmetricRestrictMeasure (ν v) M` equals the normalized restriction of
`Measure.pi ν` to the box `[-M, M]^V` (Section 3.1, lines 275--278). -/
theorem measure_pi_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (ν : V → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)] (M : ℝ) :
    Measure.pi (fun v ↦ symmetricRestrictMeasure (ν v) M) =
      (∏ v : V, ENNReal.ofReal (1 / (ν v).real (Set.Icc (-M) M))) •
        (Measure.pi ν).restrict (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) := by
  have : ∀ v, IsFiniteMeasure (symmetricRestrictMeasure (ν v) M) :=
    fun v ↦ isFiniteMeasure_symmetricRestrictMeasure (ν v) M
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, Measure.restrict_pi_pi, Measure.pi_pi, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [symmetricRestrictMeasure_eq_smul_restrict, smul_apply, smul_eq_mul]

/-- Integration against `Measure.pi (fun v ↦ symmetricRestrictMeasure (ν v) M)` reduces to the
set integral on `[-M, M]^V` divided by `∏ v, (ν v).real (Set.Icc (-M) M)`. -/
theorem integral_pi_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (ν : V → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)] (M : ℝ) (F : (V → ℝ) → ℝ) :
    ∫ x, F x ∂Measure.pi (fun v ↦ symmetricRestrictMeasure (ν v) M) =
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M), F x ∂Measure.pi ν) /
        ∏ v : V, (ν v).real (Set.Icc (-M) M) := by
  rw [measure_pi_symmetricRestrictMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_prod]
  have hprod : (∏ v : V, (ENNReal.ofReal (1 / (ν v).real (Set.Icc (-M) M))).toReal) =
      1 / ∏ v : V, (ν v).real (Set.Icc (-M) M) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [one_div, ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg)]
  rw [hprod, one_div_mul_eq_div]

/-- Under `symmetricRestrictMeasure (ν v) M`, the continuous function `gibbsWeight J f` is always
integrable on the compact box `[-M, M]^V`, for any external field `f : V → ℝ`. -/
theorem integrable_gibbsWeight_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)]
    (M : ℝ) (f : V → ℝ) :
    Integrable (gibbsWeight J f)
      (Measure.pi (fun v ↦ symmetricRestrictMeasure (ν v) M)) := by
  rw [measure_pi_symmetricRestrictMeasure]
  have hc : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn (gibbsWeight J f)
      (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) (Measure.pi ν) :=
    (continuous_gibbsWeight J f).continuousOn.integrableOn_compact hc
  exact hint.smul_measure (ENNReal.prod_ne_top fun v _ ↦ ENNReal.ofReal_ne_top)

/-- Partition function of the symmetrically truncated model on `[-M, M]^V`. -/
theorem gibbsPartition_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)]
    (M : ℝ) (f : V → ℝ) :
    gibbsPartition J (fun v ↦ symmetricRestrictMeasure (ν v) M) f =
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M), gibbsWeight J f x ∂Measure.pi ν) /
        ∏ v : V, (ν v).real (Set.Icc (-M) M) := by
  rw [gibbsPartition_def, integral_pi_symmetricRestrictMeasure]

/-- Conditional-measure formula for the truncated magnetization `m_o^{(M)}(f)` on `[-M, M]^V`
(Section 3.1, lines 283--285). -/
theorem magnetization_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    {M : ℝ} (hM : 0 < M) (o : V) (f : V → ℝ) :
    magnetization J (fun v ↦ symmetricRestrictMeasure (ν v) M) o f =
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        x o * gibbsWeight J f x ∂Measure.pi ν) /
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        gibbsWeight J f x ∂Measure.pi ν) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).isProbabilityMeasure
  have hZ_nn : 0 ≤ gibbsPartition J (fun v ↦ symmetricRestrictMeasure (ν v) M) f := by
    rw [gibbsPartition_def]
    exact integral_nonneg fun x ↦ gibbsWeight_nonneg J f x
  rw [magnetization_def, integral_gibbsMeasure J _ hZ_nn,
    integral_pi_symmetricRestrictMeasure, gibbsPartition_symmetricRestrictMeasure]
  have hprod_pos : 0 < ∏ v : V, (ν v).real (Set.Icc (-M) M) :=
    Finset.prod_pos fun v _ ↦ (hν v).measureReal_Icc_pos hM
  exact div_div_div_cancel_right₀ hprod_pos.ne' _ _

/-- Second-moment formula for the symmetrically truncated Gibbs measure on `[-M, M]^V`
(Section 3.1, lines 290--293). -/
theorem integral_coord_mul_coord_gibbsMeasure_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    {M : ℝ} (hM : 0 < M) (o v : V) (f : V → ℝ) :
    (∫ x, x o * x v ∂gibbsMeasure J (fun w ↦ symmetricRestrictMeasure (ν w) M) f) =
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        x o * x v * gibbsWeight J f x ∂Measure.pi ν) /
      (∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        gibbsWeight J f x ∂Measure.pi ν) := by
  have : ∀ w, IsProbabilityMeasure (ν w) := fun w ↦ (hν w).isProbabilityMeasure
  have hZ_nn : 0 ≤ gibbsPartition J (fun w ↦ symmetricRestrictMeasure (ν w) M) f := by
    rw [gibbsPartition_def]
    exact integral_nonneg fun x ↦ gibbsWeight_nonneg J f x
  rw [integral_gibbsMeasure J _ hZ_nn,
    integral_pi_symmetricRestrictMeasure, gibbsPartition_symmetricRestrictMeasure]
  have hprod_pos : 0 < ∏ w : V, (ν w).real (Set.Icc (-M) M) :=
    Finset.prod_pos fun w _ ↦ (hν w).measureReal_Icc_pos hM
  exact div_div_div_cancel_right₀ hprod_pos.ne' _ _

/-- Dominated convergence for set integrals over the expanding boxes `[-M, M]^V` as `M → ∞`. -/
theorem tendsto_setIntegral_pi_Icc_atTop {V : Type*} [Finite V]
    {μ : Measure (V → ℝ)} {F : (V → ℝ) → ℝ} (hF : Integrable F μ) :
    Tendsto (fun M : ℝ ↦ ∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M), F x ∂μ)
      atTop (𝓝 (∫ x, F x ∂μ)) := by
  let _ : Fintype V := Fintype.ofFinite V
  simp_rw [← MeasureTheory.integral_indicator
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖F x‖) ?_ ?_ hF.norm ?_
  · exact Eventually.of_forall fun M ↦
      hF.aestronglyMeasurable.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  · refine Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ ?_
    exact norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun x ↦ ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop (∑ v : V, |x v|)] with M hM
    have hx_mem : x ∈ Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M) := by
      intro v _
      have hv : |x v| ≤ M :=
        (Finset.single_le_sum (fun w _ ↦ abs_nonneg (x w)) (Finset.mem_univ v)).trans hM
      exact abs_le.mp hv
    exact Set.indicator_of_mem hx_mem F

private lemma tendsto_measureReal_Icc_atTop (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    Tendsto (fun M : ℝ ↦ ν₀.real (Set.Icc (-M) M)) atTop (𝓝 1) := by
  have h1 : ∀ M : ℝ, ν₀.real (Set.Icc (-M) M) =
      ∫ x, (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ)) x ∂ν₀ := by
    intro M
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
    simp
  have htend : Tendsto
      (fun M : ℝ ↦ ∫ x, (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ)) x ∂ν₀)
      atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂ν₀)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · exact Eventually.of_forall fun M ↦
        (integrable_const (1 : ℝ)).aestronglyMeasurable.indicator measurableSet_Icc
    · refine Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ ?_
      exact (norm_indicator_le_norm_self _ _).trans (by simp)
    · refine Eventually.of_forall fun x ↦ tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_ge_atTop |x|] with M hM
      have hx : x ∈ Set.Icc (-M) M := Set.mem_Icc.mpr (abs_le.mp hM)
      exact Set.indicator_of_mem hx _
  simp_rw [h1]
  simpa using htend

private lemma tendsto_setIntegral_gibbsWeight_pi_Icc_atTop {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ)
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) :
    Tendsto
      (fun M : ℝ ↦ ∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        gibbsWeight J f x ∂Measure.pi ν)
      atTop (𝓝 (gibbsPartition J ν f)) := by
  rw [gibbsPartition_def]
  exact tendsto_setIntegral_pi_Icc_atTop (hZ f)

/-- As `M → ∞`, the truncated partition function `Z^{(M)}(f)` converges to `Z(f)`
(Section 3.1, lines 281--286). -/
theorem tendsto_gibbsPartition_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) :
    Tendsto (fun M : ℝ ↦ gibbsPartition J (fun v ↦ symmetricRestrictMeasure (ν v) M) f)
      atTop (𝓝 (gibbsPartition J ν f)) := by
  simp_rw [gibbsPartition_symmetricRestrictMeasure]
  have hnum := tendsto_setIntegral_gibbsWeight_pi_Icc_atTop J ν hZ f
  have hden_s : ∀ s : Finset V,
      Tendsto (fun M : ℝ ↦ ∏ v ∈ s, (ν v).real (Set.Icc (-M) M)) atTop (𝓝 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp_rw [Finset.prod_insert hv]
      simpa using (tendsto_measureReal_Icc_atTop (ν v)).mul ih
  have hden := hden_s Finset.univ
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  exact hquot

/-- As `M → ∞`, the truncated magnetization `m_o^{(M)}(f)` converges to `m_o(f)`
(Section 3.1, lines 282--286). -/
theorem tendsto_magnetization_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (o : V) (f : V → ℝ) :
    Tendsto (fun M : ℝ ↦ magnetization J (fun v ↦ symmetricRestrictMeasure (ν v) M) o f)
      atTop (𝓝 (magnetization J ν o f)) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).isProbabilityMeasure
  have hZ_pos : 0 < gibbsPartition J ν f := gibbsPartition_pos J ν (hZ f)
  have hnum : Tendsto
      (fun M : ℝ ↦ ∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        x o * gibbsWeight J f x ∂Measure.pi ν)
      atTop (𝓝 (∫ x, x o * gibbsWeight J f x ∂Measure.pi ν)) :=
    tendsto_setIntegral_pi_Icc_atTop (integrable_coord_mul_gibbsWeight hZ o f)
  have hden := tendsto_setIntegral_gibbsWeight_pi_Icc_atTop J ν hZ f
  have hquot := hnum.div hden hZ_pos.ne'
  rw [magnetization_def, integral_gibbsMeasure J ν hZ_pos.le]
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  exact (magnetization_symmetricRestrictMeasure J hν hM o f).symm

/-- As `M → ∞`, the truncated spin-spin covariance `\Cov_f^{(M)}(x_o, x_v)` converges to
`\Cov_f(x_o, x_v)` (Section 3.1, lines 290--293). -/
theorem tendsto_spinCov_symmetricRestrictMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (o v : V) :
    Tendsto (fun M : ℝ ↦ spinCov J (fun w ↦ symmetricRestrictMeasure (ν w) M) f o v)
      atTop (𝓝 (spinCov J ν f o v)) := by
  have : ∀ w, IsProbabilityMeasure (ν w) := fun w ↦ (hν w).isProbabilityMeasure
  have hZ_pos : 0 < gibbsPartition J ν f := gibbsPartition_pos J ν (hZ f)
  have hnum2 : Tendsto
      (fun M : ℝ ↦ ∫ x in Set.univ.pi (fun _ : V ↦ Set.Icc (-M) M),
        x o * x v * gibbsWeight J f x ∂Measure.pi ν)
      atTop (𝓝 (∫ x, x o * x v * gibbsWeight J f x ∂Measure.pi ν)) :=
    tendsto_setIntegral_pi_Icc_atTop (integrable_coord_mul_coord_mul_gibbsWeight hZ o v f)
  have hden := tendsto_setIntegral_gibbsWeight_pi_Icc_atTop J ν hZ f
  have h2 := hnum2.div hden hZ_pos.ne'
  have hm_o := tendsto_magnetization_symmetricRestrictMeasure J hν hZ o f
  have hm_v := tendsto_magnetization_symmetricRestrictMeasure J hν hZ v f
  have hdiff := h2.sub (hm_o.mul hm_v)
  rw [spinCov_eq_partition_div J ν hZ f o v]
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  have : ∀ w, IsProbabilityMeasure (symmetricRestrictMeasure (ν w) M) :=
    fun w ↦ (hν w).isProbabilityMeasure_symmetricRestrictMeasure hM
  have hZM : ∀ g : V → ℝ, Integrable (gibbsWeight J g)
      (Measure.pi (fun w ↦ symmetricRestrictMeasure (ν w) M)) :=
    integrable_gibbsWeight_symmetricRestrictMeasure J ν M
  rw [spinCov_eq_integral_sub J (fun w ↦ symmetricRestrictMeasure (ν w) M) hZM f o v,
    integral_coord_mul_coord_gibbsMeasure_symmetricRestrictMeasure J hν hM o v f]
  rfl

/-! ### 3. Multi-Site FKG Covariance Positivity (Section 2, Equation (2.1)) -/

private lemma mul_add_mul_le_max_mul_max_add_min_mul_min (a b c d : ℝ) :
    a * c + b * d ≤ max a b * max c d + min a b * min c d := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd]; linarith
  · simp only [max_eq_right hab, min_eq_left hab, max_eq_left hdc, min_eq_right hdc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc)]
  · simp only [max_eq_left hba, min_eq_right hba, max_eq_right hcd, min_eq_left hcd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hcd)]
  · simp only [max_eq_left hba, min_eq_right hba, max_eq_left hdc, min_eq_right hdc]; linarith

/-- Supermodularity of `gibbsExponent J f` on the configuration lattice `V → ℝ` for any
ferromagnetic coupling matrix `J` and arbitrary external field `f : V → ℝ`
(Section 2, lines 257--263). -/
theorem gibbsExponent_supermodular {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (f x y : V → ℝ) :
    gibbsExponent J f x + gibbsExponent J f y ≤
      gibbsExponent J f (x ⊔ y) + gibbsExponent J f (x ⊓ y) := by
  simp only [gibbsExponent_def]
  have hquad : (∑ u : V, ∑ v : V, J u v * x u * x v) +
        (∑ u : V, ∑ v : V, J u v * y u * y v) ≤
      (∑ u : V, ∑ v : V, J u v * (x ⊔ y) u * (x ⊔ y) v) +
        (∑ u : V, ∑ v : V, J u v * (x ⊓ y) u * (x ⊓ y) v) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    change J u v * x u * x v + J u v * y u * y v ≤
      J u v * max (x u) (y u) * max (x v) (y v) +
        J u v * min (x u) (y u) * min (x v) (y v)
    have h1 := mul_le_mul_of_nonneg_left
      (mul_add_mul_le_max_mul_max_add_min_mul_min (x u) (y u) (x v) (y v))
      (hJ.nonneg u v)
    linarith
  have hlin : (∑ v : V, f v * x v) + (∑ v : V, f v * y v) =
      (∑ v : V, f v * (x ⊔ y) v) + (∑ v : V, f v * (x ⊓ y) v) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change f v * x v + f v * y v = f v * max (x v) (y v) + f v * min (x v) (y v)
    have hm := max_add_min (x v) (y v)
    linear_combination f v * hm.symm
  linarith

/-- Log-supermodularity (`MeasureTheory.HasFourFunctions`) of `gibbsWeight J f` for any
ferromagnetic coupling matrix `J` and arbitrary external field `f : V → ℝ`
(Section 2, lines 257--263). -/
theorem hasFourFunctions_gibbsWeight {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (f : V → ℝ) :
    HasFourFunctions (gibbsWeight J f) (gibbsWeight J f)
      (gibbsWeight J f) (gibbsWeight J f) := by
  rw [hasFourFunctions_iff]
  intro x y
  simp only [gibbsWeight_def, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (gibbsExponent_supermodular hJ f x y)

/-- General multi-site FKG covariance nonnegativity `\Cov_f(x_u, x_v) ≥ 0` for any product of
single-site probability measures `ν : V → Measure ℝ` with finite partition functions
`∀ g, Integrable (gibbsWeight J g) (Measure.pi ν)` (Section 2, Equation `(2.1)`, `\label{eq:fkg}`,
lines 251--266). -/
theorem spinCov_nonneg_of_forall_integrable {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (u v : V) :
    0 ≤ spinCov J ν f u v := by
  let clamp : ℝ → ℝ → ℝ := fun M r ↦ max (-M) (min M r)
  have hclamp_mono (M : ℝ) : Monotone (clamp M) := fun r₁ r₂ hr ↦
    max_le_max_left (-M) (min_le_min_left M hr)
  have hclamp_nn (M : ℝ) (r : ℝ) : 0 ≤ clamp M r + M := by
    dsimp only [clamp]; linarith [le_max_left (-M) (min M r)]
  have hclamp_bd {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clamp M r + M| ≤ 2 * M := by
    have hhi : clamp M r + M ≤ 2 * M := by
      dsimp only [clamp]
      have : max (-M) (min M r) ≤ M := max_le (by linarith) (min_le_left _ _)
      linarith
    rw [abs_of_nonneg (hclamp_nn M r)]
    exact hhi
  have hclamp_abs (n : ℕ) (r : ℝ) : |clamp (n : ℝ) r| ≤ |r| := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [clamp]
    rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        rcases le_total (-|r|) (-(n : ℝ)) with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (le_min (by linarith [abs_nonneg r]) (neg_abs_le r)))
    · exact max_le (by linarith [abs_nonneg r])
        (le_trans (min_le_right _ _) (le_abs_self r))
  have hw_int : Integrable (gibbsWeight J f) (Measure.pi ν) := hZ f
  have hstep (M : ℝ) (hM : 0 ≤ M) :
      (∫ x, clamp M (x u) * gibbsWeight J f x ∂Measure.pi ν) *
        (∫ x, clamp M (x v) * gibbsWeight J f x ∂Measure.pi ν) ≤
      (∫ x, clamp M (x u) * clamp M (x v) * gibbsWeight J f x ∂Measure.pi ν) *
        (∫ x, gibbsWeight J f x ∂Measure.pi ν) ∧
      Integrable (fun x : V → ℝ ↦ clamp M (x u) * gibbsWeight J f x) (Measure.pi ν) ∧
      Integrable (fun x : V → ℝ ↦ clamp M (x u) * clamp M (x v) * gibbsWeight J f x)
        (Measure.pi ν) := by
    let φ : (V → ℝ) → ℝ := fun x ↦ clamp M (x u) + M
    let ψ : (V → ℝ) → ℝ := fun x ↦ clamp M (x v) + M
    let f₁ : (V → ℝ) → ℝ := fun x ↦ φ x * gibbsWeight J f x
    let f₂ : (V → ℝ) → ℝ := fun x ↦ ψ x * gibbsWeight J f x
    let f₃ : (V → ℝ) → ℝ := fun x ↦ (φ x * ψ x) * gibbsWeight J f x
    let f₄ : (V → ℝ) → ℝ := gibbsWeight J f
    have hφ_cont : Continuous φ :=
      (continuous_const.max (continuous_const.min (continuous_apply u))).add continuous_const
    have hψ_cont : Continuous ψ :=
      (continuous_const.max (continuous_const.min (continuous_apply v))).add continuous_const
    have hf₁_meas : Measurable f₁ := (hφ_cont.mul (continuous_gibbsWeight J f)).measurable
    have hf₂_meas : Measurable f₂ := (hψ_cont.mul (continuous_gibbsWeight J f)).measurable
    have hf₃_meas : Measurable f₃ :=
      ((hφ_cont.mul hψ_cont).mul (continuous_gibbsWeight J f)).measurable
    have hf₄_meas : Measurable f₄ := (continuous_gibbsWeight J f).measurable
    have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦
      mul_nonneg (hclamp_nn M (x u)) (gibbsWeight_nonneg J f x)
    have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦
      mul_nonneg (hclamp_nn M (x v)) (gibbsWeight_nonneg J f x)
    have hf₃_nn : ∀ x, 0 ≤ f₃ x := fun x ↦
      mul_nonneg (mul_nonneg (hclamp_nn M (x u)) (hclamp_nn M (x v)))
        (gibbsWeight_nonneg J f x)
    have hf₁_int : Integrable f₁ (Measure.pi ν) := by
      refine (hw_int.const_mul (2 * M)).mono' hf₁_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f₁, φ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos J f x)]
      exact mul_le_mul_of_nonneg_right (hclamp_bd hM (x u)) (gibbsWeight_nonneg J f x)
    have hf₂_int : Integrable f₂ (Measure.pi ν) := by
      refine (hw_int.const_mul (2 * M)).mono' hf₂_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f₂, ψ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsWeight_pos J f x)]
      exact mul_le_mul_of_nonneg_right (hclamp_bd hM (x v)) (gibbsWeight_nonneg J f x)
    have hf₃_int : Integrable f₃ (Measure.pi ν) := by
      refine (hw_int.const_mul ((2 * M) * (2 * M))).mono' hf₃_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f₃, φ, ψ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gibbsWeight_pos J f x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hclamp_bd hM (x u)) (hclamp_bd hM (x v)) (abs_nonneg _) (by positivity))
        (gibbsWeight_nonneg J f x)
    have hfour_obs : HasFourFunctions φ ψ (fun x ↦ φ x * ψ x) (fun _ ↦ (1 : ℝ)) := by
      rw [hasFourFunctions_iff]
      intro x y
      rw [mul_one]
      have h1 : φ x ≤ φ (x ⊔ y) :=
        add_le_add_left (hclamp_mono M ((le_sup_left : x ≤ x ⊔ y) u)) M
      have h2 : ψ y ≤ ψ (x ⊔ y) :=
        add_le_add_left (hclamp_mono M ((le_sup_right : y ≤ x ⊔ y) v)) M
      exact mul_le_mul h1 h2 (hclamp_nn M (y v)) (le_trans (hclamp_nn M (x u)) h1)
    have hfour : HasFourFunctions f₁ f₂ f₃ f₄ := by
      simpa only [f₁, f₂, f₃, f₄, one_mul] using
        hfour_obs.mul_of_nonneg (hasFourFunctions_gibbsWeight hJ f)
          (fun x ↦ mul_nonneg (hclamp_nn M (x u)) (hclamp_nn M (x v)))
          (fun _ ↦ zero_le_one)
          (gibbsWeight_nonneg J f) (gibbsWeight_nonneg J f)
    have hineq := hfour.integral_pi_mul_le ν hf₁_meas hf₂_meas hf₃_meas hf₄_meas
      hf₁_nn hf₂_nn hf₃_nn (gibbsWeight_nonneg J f) hf₃_int hw_int
    have hcu_int : Integrable (fun x : V → ℝ ↦ clamp M (x u) * gibbsWeight J f x)
        (Measure.pi ν) := by
      have heq : (fun x : V → ℝ ↦ clamp M (x u) * gibbsWeight J f x) =
          fun x : V → ℝ ↦ f₁ x - M * gibbsWeight J f x := by
        ext x; dsimp only [f₁, φ]; ring
      rw [heq]
      exact hf₁_int.sub (hw_int.const_mul M)
    have hcv_int : Integrable (fun x : V → ℝ ↦ clamp M (x v) * gibbsWeight J f x)
        (Measure.pi ν) := by
      have heq : (fun x : V → ℝ ↦ clamp M (x v) * gibbsWeight J f x) =
          fun x : V → ℝ ↦ f₂ x - M * gibbsWeight J f x := by
        ext x; dsimp only [f₂, ψ]; ring
      rw [heq]
      exact hf₂_int.sub (hw_int.const_mul M)
    have hcuv_int : Integrable
        (fun x : V → ℝ ↦ clamp M (x u) * clamp M (x v) * gibbsWeight J f x)
        (Measure.pi ν) := by
      have heq : (fun x : V → ℝ ↦ clamp M (x u) * clamp M (x v) * gibbsWeight J f x) =
          fun x : V → ℝ ↦
            f₃ x - M * (clamp M (x u) * gibbsWeight J f x) -
              M * (clamp M (x v) * gibbsWeight J f x) - M * M * gibbsWeight J f x := by
        ext x; dsimp only [f₃, φ, ψ]; ring
      rw [heq]
      exact ((hf₃_int.sub (hcu_int.const_mul M)).sub (hcv_int.const_mul M)).sub
        (hw_int.const_mul (M * M))
    have hI₁ : ∫ x, f₁ x ∂Measure.pi ν =
        (∫ x, clamp M (x u) * gibbsWeight J f x ∂Measure.pi ν) +
          M * (∫ x, gibbsWeight J f x ∂Measure.pi ν) := by
      have heq : f₁ = fun x : V → ℝ ↦
          clamp M (x u) * gibbsWeight J f x + M * gibbsWeight J f x := by
        ext x; dsimp only [f₁, φ]; ring
      rw [heq, integral_add hcu_int (hw_int.const_mul M), integral_const_mul]
    have hI₂ : ∫ x, f₂ x ∂Measure.pi ν =
        (∫ x, clamp M (x v) * gibbsWeight J f x ∂Measure.pi ν) +
          M * (∫ x, gibbsWeight J f x ∂Measure.pi ν) := by
      have heq : f₂ = fun x : V → ℝ ↦
          clamp M (x v) * gibbsWeight J f x + M * gibbsWeight J f x := by
        ext x; dsimp only [f₂, ψ]; ring
      rw [heq, integral_add hcv_int (hw_int.const_mul M), integral_const_mul]
    have hI₃ : ∫ x, f₃ x ∂Measure.pi ν =
        (∫ x, clamp M (x u) * clamp M (x v) * gibbsWeight J f x ∂Measure.pi ν) +
          M * (∫ x, clamp M (x u) * gibbsWeight J f x ∂Measure.pi ν) +
          M * (∫ x, clamp M (x v) * gibbsWeight J f x ∂Measure.pi ν) +
          M * M * (∫ x, gibbsWeight J f x ∂Measure.pi ν) := by
      let t₁ : (V → ℝ) → ℝ := fun x ↦ clamp M (x u) * clamp M (x v) * gibbsWeight J f x
      let t₂ : (V → ℝ) → ℝ := fun x ↦ M * (clamp M (x u) * gibbsWeight J f x)
      let t₃ : (V → ℝ) → ℝ := fun x ↦ M * (clamp M (x v) * gibbsWeight J f x)
      let t₄ : (V → ℝ) → ℝ := fun x ↦ (M * M) * gibbsWeight J f x
      have heq : f₃ = ((t₁ + t₂) + t₃) + t₄ := by
        ext x
        simp only [Pi.add_apply, f₃, φ, ψ, t₁, t₂, t₃, t₄]
        ring
      have ht₁ : Integrable t₁ (Measure.pi ν) := hcuv_int
      have ht₂ : Integrable t₂ (Measure.pi ν) := hcu_int.const_mul M
      have ht₃ : Integrable t₃ (Measure.pi ν) := hcv_int.const_mul M
      have ht₄ : Integrable t₄ (Measure.pi ν) := hw_int.const_mul (M * M)
      rw [heq, MeasureTheory.integral_add' ((ht₁.add ht₂).add ht₃) ht₄,
        MeasureTheory.integral_add' (ht₁.add ht₂) ht₃,
        MeasureTheory.integral_add' ht₁ ht₂]
      dsimp only [t₁, t₂, t₃, t₄]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [f₄] at hineq
    rw [hI₁, hI₂, hI₃] at hineq
    exact ⟨by linarith, hcu_int, hcuv_int⟩
  have htend_coord (w : V) :
      Tendsto (fun n : ℕ ↦ ∫ x, clamp (n : ℝ) (x w) * gibbsWeight J f x ∂Measure.pi ν)
        atTop (𝓝 (∫ x, x w * gibbsWeight J f x ∂Measure.pi ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : V → ℝ ↦ |x w * gibbsWeight J f x|) ?_
      (integrable_coord_mul_gibbsWeight hZ w f).norm ?_ ?_
    · intro n
      exact ((continuous_const.max (continuous_const.min (continuous_apply w))).mul
        (continuous_gibbsWeight J f)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gibbsWeight_pos J f x)]
      exact mul_le_mul_of_nonneg_right (hclamp_abs n (x w)) (gibbsWeight_nonneg J f x)
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x w|) fun n hn ↦ ?_
      have hge : |x w| ≤ (n : ℝ) := (Nat.le_ceil |x w|).trans (by exact_mod_cast hn)
      have hbd := abs_le.mp hge
      dsimp only [clamp]
      rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have htend_prod :
      Tendsto
        (fun n : ℕ ↦
          ∫ x, clamp (n : ℝ) (x u) * clamp (n : ℝ) (x v) * gibbsWeight J f x ∂Measure.pi ν)
        atTop (𝓝 (∫ x, x u * x v * gibbsWeight J f x ∂Measure.pi ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : V → ℝ ↦ |x u * x v * gibbsWeight J f x|) ?_
      (integrable_coord_mul_coord_mul_gibbsWeight hZ u v f).norm ?_ ?_
    · intro n
      exact (hstep (n : ℝ) (Nat.cast_nonneg n)).2.2.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (gibbsWeight_pos J f x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hclamp_abs n (x u)) (hclamp_abs n (x v)) (abs_nonneg _) (abs_nonneg _))
        (gibbsWeight_nonneg J f x)
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_atTop_of_eventually_const
        (i₀ := max (Nat.ceil |x u|) (Nat.ceil |x v|)) fun n hn ↦ ?_
      have hge_u : |x u| ≤ (n : ℝ) :=
        (Nat.le_ceil |x u|).trans (by exact_mod_cast (le_max_left _ _ |>.trans hn))
      have hge_v : |x v| ≤ (n : ℝ) :=
        (Nat.le_ceil |x v|).trans (by exact_mod_cast (le_max_right _ _ |>.trans hn))
      have hbd_u := abs_le.mp hge_u
      have hbd_v := abs_le.mp hge_v
      dsimp only [clamp]
      rw [min_eq_right hbd_u.2, max_eq_right hbd_u.1,
        min_eq_right hbd_v.2, max_eq_right hbd_v.1]
  have hlim :
      (∫ x, x u * gibbsWeight J f x ∂Measure.pi ν) *
        (∫ x, x v * gibbsWeight J f x ∂Measure.pi ν) ≤
      (∫ x, x u * x v * gibbsWeight J f x ∂Measure.pi ν) *
        gibbsPartition J ν f := by
    rw [gibbsPartition_def]
    exact le_of_tendsto_of_tendsto
      ((htend_coord u).mul (htend_coord v))
      (htend_prod.mul tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hstep (n : ℝ) (Nat.cast_nonneg n)).1)
  have hZ_pos : 0 < gibbsPartition J ν f := gibbsPartition_pos J ν (hZ f)
  rw [spinCov_eq_partition_div J ν hZ f u v, magnetization_def, magnetization_def,
    integral_gibbsMeasure J ν hZ_pos.le, integral_gibbsMeasure J ν hZ_pos.le,
    sub_nonneg, div_mul_div_comm, ← sq]
  rw [div_le_iff₀ (sq_pos_of_pos hZ_pos)]
  calc (∫ x, x u * gibbsWeight J f x ∂Measure.pi ν) *
        (∫ x, x v * gibbsWeight J f x ∂Measure.pi ν)
      ≤ (∫ x, x u * x v * gibbsWeight J f x ∂Measure.pi ν) * gibbsPartition J ν f := hlim
    _ = (∫ x, x u * x v * gibbsWeight J f x ∂Measure.pi ν) / gibbsPartition J ν f *
          gibbsPartition J ν f ^ 2 := by
        field_simp [hZ_pos.ne']

/-- Multi-site FKG covariance positivity `\Cov_f(x_u, x_v) ≥ 0` for the Ellis--Monroe--Newman
single-site class (Section 2, Equation `(2.1)`, `\label{eq:fkg}`, lines 251--266). -/
theorem spinCov_nonneg {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (hZ : ∀ f : V → ℝ, Integrable (gibbsWeight J f) (Measure.pi ν))
    (f : V → ℝ) (u v : V) :
    0 ≤ spinCov J ν f u v := by
  have : ∀ w, IsProbabilityMeasure (ν w) := fun w ↦ (hν w).isProbabilityMeasure
  exact spinCov_nonneg_of_forall_integrable hJ ν hZ f u v

/-- Standalone bounded-support FKG covariance positivity `\Cov_f^{(M)}(x_u, x_v) ≥ 0` for the
symmetrically truncated single-site measures `symmetricRestrictMeasure (ν v) M` with `M > 0`
(Section 2, lines 257--263, and Section 3.1, lines 274--278). -/
theorem spinCov_nonneg_of_bounded_emn {V : Type*} [Fintype V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J)
    {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    {M : ℝ} (hM : 0 < M) (f : V → ℝ) (u v : V) :
    0 ≤ spinCov J (fun w ↦ symmetricRestrictMeasure (ν w) M) f u v := by
  have : ∀ w, IsProbabilityMeasure (ν w) := fun w ↦ (hν w).isProbabilityMeasure
  have : ∀ w, IsProbabilityMeasure (symmetricRestrictMeasure (ν w) M) :=
    fun w ↦ (hν w).isProbabilityMeasure_symmetricRestrictMeasure hM
  exact spinCov_nonneg_of_forall_integrable hJ
    (fun w ↦ symmetricRestrictMeasure (ν w) M)
    (integrable_gibbsWeight_symmetricRestrictMeasure J ν M) f u v

end Papers.arxiv_2609_10528

end
