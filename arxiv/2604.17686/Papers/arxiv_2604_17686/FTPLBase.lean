module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijeth Hebbar, Spencer Hutchinson,
   Mahnoosh Alizadeh, and Cédric Langbort, "Steady-state Based Approach to Online Non-stochastic
   Control", arXiv:2604.17686v1, https://arxiv.org/abs/2604.17686. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential

/-!
# Follow-the-Perturbed-Leader Base Definitions and Be-the-Leader Regret Bound

This module develops the coordinate $\ell_1$ norm on `EuclideanSpace ℝ (Fin N)`, the
$\varepsilon$-approximate minimization oracle predicate, the independent $\mathrm{Exp}(\eta)^N$
perturbation measure on `EuclideanSpace ℝ (Fin N)`, and the pointwise and expected Be-the-Leader
regret decompositions for approximate FTPL sequences (`arXiv:2604.17686v1`, Algorithm 1,
Definition 6, and Appendix B, Theorem 9).

## Main declarations

* `l1Norm`: coordinate $\ell_1$ norm $\sum_i |x_i|$ on `EuclideanSpace ℝ (Fin N)`, along with
  norm comparisons `norm_le_l1Norm` and `l1Norm_le_card_mul_of_abs_le`.
* `IsApproxMinOn`: $\varepsilon$-approximate minimization oracle predicate over a feasible set
  $S$, with `isApproxMinOn_iff` and `isApproxMinOn_iff_le_sInf`.
* `expVecMeasure`: distribution on `EuclideanSpace ℝ (Fin N)` of a vector whose coordinates are
  independent $\mathrm{Exp}(\eta)$ random variables, with `isProbabilityMeasure_expVecMeasure`,
  `ae_nonneg_expVecMeasure`, `integral_id_expMeasure`, `integral_coord_expVecMeasure`, and
  bounded inner-product expectation bounds `integral_inner_sub_expVecMeasure_le` and
  `integral_inner_sub_expVecMeasure_le_of_abs_le`.
* `ftpl_regret_le_pointwise`, `expected_ftpl_regret_le`: pointwise and expected Be-the-Leader
  regret decompositions for approximate FTPL sequences.

## Source correspondence

* Algorithm 1, Line 1 (`root.tex:313`, `arXiv:2604.17686v1`): `expVecMeasure`,
  `isProbabilityMeasure_expVecMeasure`, `ae_nonneg_expVecMeasure`, `integral_coord_expVecMeasure`.
* Section III, Definition 6 (`root.tex:346-349`, `arXiv:2604.17686v1`): `IsApproxMinOn`,
  `isApproxMinOn_iff`, `isApproxMinOn_iff_le_sInf`.
* Appendix B, Theorem 9 (`root.tex:527-534`, `arXiv:2604.17686v1`):
  `ftpl_regret_le_pointwise`, `expected_ftpl_regret_le`.

## Formalization Notes

* Statement discrepancy in Appendix C, Term $(A)$ display (`root.tex:625, 637-639`,
  `arXiv:2604.17686v1`): when the feasible set satisfies the $\ell_\infty$ radius bound
  $\|z\|_\infty \le \bar D$, the coordinatewise diameter is $2 \bar D$, so
  $\mathbb{E}[\langle \sigma, z^\star - z^1 \rangle]$ is bounded by $2 \bar D N / \eta$ rather
  than $\bar D N / \eta$ (whereas $D_\infty N / \eta$ holds in terms of the $\ell_\infty$ diameter
  $D_\infty$). Both forms are formalized in `integral_inner_sub_expVecMeasure_le` and
  `integral_inner_sub_expVecMeasure_le_of_abs_le`.
-/

public section

namespace Papers.arxiv_2604_17686

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Coordinate $\ell_1$ norm on `EuclideanSpace ℝ (Fin N)` -/

section L1Norm

variable {N : ℕ}

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_{i=0}^{N-1} |x_i|$ on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def l1Norm (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, |x i|

/-- Definitional unfolding of `l1Norm`. -/
lemma l1Norm_def (x : EuclideanSpace ℝ (Fin N)) : l1Norm x = ∑ i : Fin N, |x i| :=
  rfl

@[simp, grind =]
lemma l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [l1Norm_def]

/-- Nonnegativity of `l1Norm`. -/
lemma l1Norm_nonneg (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma l1Norm_neg (x : EuclideanSpace ℝ (Fin N)) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

@[simp, grind =]
lemma l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (x y : EuclideanSpace ℝ (Fin N)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Symmetry of $\ell_1$ distance: $\|x - y\|_1 = \|y - x\|_1$. -/
theorem l1Norm_sub_comm (x y : EuclideanSpace ℝ (Fin N)) :
    l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]

/-- The Euclidean $\ell_2$ norm is bounded above by the coordinate $\ell_1$ norm:
$\|x\|_2 \le \|x\|_1$. -/
theorem norm_le_l1Norm (x : EuclideanSpace ℝ (Fin N)) : ‖x‖ ≤ l1Norm x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (l1Norm_nonneg x), EuclideanSpace.real_norm_sq_eq, l1Norm_def,
    show ∑ i : Fin N, (x i) ^ 2 = ∑ i : Fin N, |x i| ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

/-- If every coordinate of $x \in \mathbb{R}^N$ has absolute value at most $R$, then
$\|x\|_1 \le N R$. -/
theorem l1Norm_le_card_mul_of_abs_le {x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hx : ∀ i, |x i| ≤ R) : l1Norm x ≤ (N : ℝ) * R := by
  calc
    l1Norm x = ∑ i : Fin N, |x i| := l1Norm_def x
    _ ≤ ∑ _i : Fin N, R := Finset.sum_le_sum fun i _ ↦ hx i
    _ = (N : ℝ) * R := by simp

/-- Continuity of `l1Norm`. -/
@[continuity, fun_prop]
theorem continuous_l1Norm : Continuous (l1Norm : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [show (l1Norm : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦ ∑ i : Fin N, |x i| from
    funext l1Norm_def]
  fun_prop

/-- Measurability of `l1Norm`. -/
@[fun_prop]
theorem measurable_l1Norm : Measurable (l1Norm : EuclideanSpace ℝ (Fin N) → ℝ) :=
  continuous_l1Norm.measurable

end L1Norm

/-! ### Approximate minimization oracle -/

section ApproxMin

variable {α : Type*}

/-- Predicate stating that `xStar` is an $\varepsilon$-approximate minimizer of `f` over `S`:
`xStar ∈ S` and `f xStar ≤ f x + ε` for every `x ∈ S`. -/
@[expose] def IsApproxMinOn (f : α → ℝ) (S : Set α) (ε : ℝ) (xStar : α) : Prop :=
  xStar ∈ S ∧ ∀ x ∈ S, f xStar ≤ f x + ε

/-- Definitional unfolding of `IsApproxMinOn`. -/
lemma isApproxMinOn_def (f : α → ℝ) (S : Set α) (ε : ℝ) (xStar : α) :
    IsApproxMinOn f S ε xStar = (xStar ∈ S ∧ ∀ x ∈ S, f xStar ≤ f x + ε) :=
  rfl

@[simp, grind =]
lemma isApproxMinOn_iff {f : α → ℝ} {S : Set α} {ε : ℝ} {xStar : α} :
    IsApproxMinOn f S ε xStar ↔ xStar ∈ S ∧ ∀ x ∈ S, f xStar ≤ f x + ε :=
  Iff.rfl

/-- When `f '' S` is bounded below, `xStar` is an $\varepsilon$-approximate minimizer of `f` on `S`
if and only if `xStar ∈ S` and `f xStar ≤ sInf (f '' S) + ε`. -/
theorem isApproxMinOn_iff_le_sInf {f : α → ℝ} {S : Set α} {ε : ℝ} {xStar : α}
    (hBdd : BddBelow (f '' S)) :
    IsApproxMinOn f S ε xStar ↔ xStar ∈ S ∧ f xStar ≤ sInf (f '' S) + ε := by
  rw [isApproxMinOn_iff]
  refine ⟨fun ⟨hxStar, hmin⟩ ↦ ⟨hxStar, ?_⟩, fun ⟨hxStar, hle⟩ ↦ ⟨hxStar, fun x hx ↦ ?_⟩⟩
  · have hne : (f '' S).Nonempty := ⟨f xStar, xStar, hxStar, rfl⟩
    have hsub : f xStar - ε ≤ sInf (f '' S) := by
      refine le_csInf hne ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hmin x hx]
    linarith
  · have hinf : sInf (f '' S) ≤ f x := csInf_le hBdd ⟨x, hx, rfl⟩
    linarith

end ApproxMin

/-! ### Exponential perturbation vector measure on `EuclideanSpace ℝ (Fin N)` -/

section ExpVecMeasure

/-- Joint distribution on `EuclideanSpace ℝ (Fin N)` of $N$ independent $\mathrm{Exp}(\eta)$
coordinates. -/
@[expose] noncomputable def expVecMeasure (N : ℕ) (η : ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  Measure.map (WithLp.equiv 2 (Fin N → ℝ)).symm (Measure.pi fun _ : Fin N ↦ expMeasure η)

/-- Definitional unfolding of `expVecMeasure`. -/
lemma expVecMeasure_def (N : ℕ) (η : ℝ) :
    expVecMeasure N η =
      Measure.map (WithLp.equiv 2 (Fin N → ℝ)).symm (Measure.pi fun _ : Fin N ↦ expMeasure η) :=
  rfl

lemma measurePreserving_toLp_expVecMeasure (N : ℕ) (η : ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ))
      (Measure.pi fun _ : Fin N ↦ expMeasure η) (expVecMeasure N η) where
  measurable := (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable
  map_eq := rfl

lemma measurePreserving_ofLp_expVecMeasure (N : ℕ) (η : ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm
      (expVecMeasure N η) (Measure.pi fun _ : Fin N ↦ expMeasure η) :=
  (measurePreserving_toLp_expVecMeasure N η).symm

/-- For `0 < η`, `expVecMeasure N η` is a probability measure. -/
theorem isProbabilityMeasure_expVecMeasure (N : ℕ) {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (expVecMeasure N η) := by
  have : IsProbabilityMeasure (expMeasure η) := isProbabilityMeasure_expMeasure hη
  exact ⟨by
    rw [← (measurePreserving_toLp_expVecMeasure N η).map_eq,
      Measure.map_apply (MeasurableEquiv.toLp 2 _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- An $\mathrm{Exp}(\eta)$ random variable is almost surely nonnegative. -/
theorem ae_nonneg_expMeasure {η : ℝ} : ∀ᵐ x ∂(expMeasure η), 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure η (Iio 0) = 0
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private lemma measurePreserving_coord_expVecMeasure {N : ℕ} {η : ℝ} (hη : 0 < η) (i : Fin N) :
    MeasurePreserving (fun σ : EuclideanSpace ℝ (Fin N) ↦ σ i)
      (expVecMeasure N η) (expMeasure η) := by
  have : IsProbabilityMeasure (expMeasure η) := isProbabilityMeasure_expMeasure hη
  exact (measurePreserving_eval (μ := fun _ : Fin N ↦ expMeasure η) i).comp
    (measurePreserving_ofLp_expVecMeasure N η)

/-- Under `expVecMeasure N η` (`0 < η`), almost every perturbation vector has all coordinates
nonnegative. -/
theorem ae_nonneg_expVecMeasure (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ σ ∂(expVecMeasure N η), ∀ i : Fin N, 0 ≤ σ i :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_coord_expVecMeasure hη i).quasiMeasurePreserving.ae ae_nonneg_expMeasure

lemma toReal_exponentialPDF_eq {η x : ℝ} (hη : 0 < η) :
    (exponentialPDF η x).toReal = if 0 ≤ x then η * Real.exp (-(η * x)) else 0 := by
  rw [exponentialPDF_eq]
  split_ifs with hx
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

/-- The identity function is integrable under `expMeasure η` for `0 < η`. -/
theorem integrable_id_expMeasure {η : ℝ} (hη : 0 < η) : Integrable id (expMeasure η) := by
  have hpdf_eq : gammaPDF 1 η = exponentialPDF η := rfl
  have hpdf_meas : Measurable (exponentialPDF η) := (measurable_exponentialPDFReal η).ennreal_ofReal
  rw [expMeasure, gammaMeasure, hpdf_eq,
    integrable_withDensity_iff hpdf_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind_eq : (fun x : ℝ ↦ id x * (exponentialPDF η x).toReal) =
      (Ici (0 : ℝ)).indicator (fun x ↦ η * Real.exp (-(η * x)) * x) := by
    ext x
    simp only [toReal_exponentialPDF_eq hη, id_eq, indicator, mem_Ici]
    by_cases hx : 0 ≤ x
    · simp [hx]; ring
    · simp [hx]
  rw [hind_eq, integrable_indicator_iff measurableSet_Ici]
  have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp (-(η / 2) * x)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (half_pos hη)).const_mul 2
  refine hdom.mono' ?_ ?_
  · exact ((measurable_const.mul (measurable_id.const_mul η).neg.exp).mul
      measurable_id).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ici]
    refine ae_of_all _ fun x hx ↦ ?_
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have hlin : (η / 2) * x ≤ Real.exp ((η / 2) * x) := by
      linarith [Real.add_one_le_exp ((η / 2) * x)]
    have hnonneg : 0 ≤ η * Real.exp (-(η * x)) * x := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    calc
      η * Real.exp (-(η * x)) * x
          = 2 * (((η / 2) * x) * Real.exp (-(η * x))) := by ring
      _ ≤ 2 * (Real.exp ((η / 2) * x) * Real.exp (-(η * x))) := by
          gcongr
      _ = 2 * Real.exp (-(η / 2) * x) := by
          rw [← Real.exp_add]
          ring_nf

/-- The expectation of an $\mathrm{Exp}(\eta)$ random variable (`0 < η`) equals $1 / \eta$. -/
theorem integral_id_expMeasure {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, x ∂(expMeasure η) = 1 / η := by
  have hpdf_eq : gammaPDF 1 η = exponentialPDF η := rfl
  have hpdf_meas : Measurable (exponentialPDF η) := (measurable_exponentialPDFReal η).ennreal_ofReal
  rw [expMeasure, gammaMeasure, hpdf_eq,
    integral_withDensity_eq_integral_toReal_smul hpdf_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind_eq : (fun x : ℝ ↦ (exponentialPDF η x).toReal • x) =
      (Ici (0 : ℝ)).indicator (fun x ↦ η * (x ^ ((2 : ℝ) - 1) * Real.exp (-(η * x)))) := by
    ext x
    simp only [toReal_exponentialPDF_eq hη, smul_eq_mul, indicator, mem_Ici]
    split_ifs with hx
    · norm_num
      ring
    · simp
  rw [hind_eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hη]
  have hGamma : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hGamma, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- Coordinate projection `σ ↦ σ i` is integrable under `expVecMeasure N η` for `0 < η`. -/
theorem integrable_coord_expVecMeasure {N : ℕ} {η : ℝ} (hη : 0 < η) (i : Fin N) :
    Integrable (fun σ : EuclideanSpace ℝ (Fin N) ↦ σ i) (expVecMeasure N η) :=
  (measurePreserving_coord_expVecMeasure hη i).integrable_comp_of_integrable
    (integrable_id_expMeasure hη)

/-- Each coordinate has expectation $1 / \eta$ under `expVecMeasure N η` (`0 < η`). -/
theorem integral_coord_expVecMeasure {N : ℕ} {η : ℝ} (hη : 0 < η) (i : Fin N) :
    ∫ σ, σ i ∂(expVecMeasure N η) = 1 / η := by
  have hmp := measurePreserving_coord_expVecMeasure hη i
  have hmap : ∫ x : ℝ, id x ∂(Measure.map (fun σ : EuclideanSpace ℝ (Fin N) ↦ σ i)
      (expVecMeasure N η)) = ∫ σ, σ i ∂(expVecMeasure N η) :=
    integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id
  rw [hmp.map_eq] at hmap
  simpa [id_eq, integral_id_expMeasure hη] using hmap.symm

/-- Integrability of `σ ↦ ⟪σ, zStar - z σ⟫` under `expVecMeasure N η` (`0 < η`) when `z` is
measurable and takes values in a set `S` of coordinatewise diameter at most `D_inf`. -/
theorem integrable_inner_sub_expVecMeasure {N : ℕ} {η D_inf : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    {z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hz_meas : Measurable z)
    (hz_mem : ∀ σ, z σ ∈ S) (hDiam : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i - y i| ≤ D_inf) :
    Integrable (fun σ ↦ inner ℝ σ (zStar - z σ)) (expVecMeasure N η) := by
  have h_eq : (fun σ ↦ inner ℝ σ (zStar - z σ)) =
      fun σ : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (zStar i - z σ i) * σ i := by
    ext σ
    simp [PiLp.inner_apply]
  rw [h_eq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hdom : Integrable (fun σ : EuclideanSpace ℝ (Fin N) ↦ |D_inf| * |σ i|)
      (expVecMeasure N η) :=
    (integrable_coord_expVecMeasure hη i).norm.const_mul |D_inf|
  refine hdom.mono' ?_ (ae_of_all _ fun σ ↦ ?_)
  · have hcoord_z : Measurable fun σ : EuclideanSpace ℝ (Fin N) ↦ z σ i :=
      (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hz_meas)
    have hcoord_σ : Measurable fun σ : EuclideanSpace ℝ (Fin N) ↦ σ i :=
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
    exact ((measurable_const.sub hcoord_z).mul hcoord_σ).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((hDiam zStar hzStar (z σ) (hz_mem σ) i).trans (le_abs_self D_inf)) (abs_nonneg (σ i))

/-- If `S` has coordinatewise $\ell_\infty$ diameter at most `D_inf`, `zStar ∈ S`, and `z` is a
measurable selector into `S`, then $\mathbb{E}[\langle \sigma, z^\star - z(\sigma) \rangle] \le
D_\infty N / \eta$ under `expVecMeasure N η` (`0 < η`). -/
theorem integral_inner_sub_expVecMeasure_le {N : ℕ} {η D_inf : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    {z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hz_meas : Measurable z)
    (hz_mem : ∀ σ, z σ ∈ S) (hDiam : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i - y i| ≤ D_inf) :
    ∫ σ, inner ℝ σ (zStar - z σ) ∂(expVecMeasure N η) ≤ D_inf * (N : ℝ) / η := by
  have hint := integrable_inner_sub_expVecMeasure hη hzStar hz_meas hz_mem hDiam
  have hdom : Integrable (fun σ : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, D_inf * σ i)
      (expVecMeasure N η) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_expVecMeasure hη i).const_mul D_inf
  have hae : (fun σ ↦ inner ℝ σ (zStar - z σ)) ≤ᵐ[expVecMeasure N η]
      fun σ : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, D_inf * σ i := by
    filter_upwards [ae_nonneg_expVecMeasure N hη] with σ hσ
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hdiff : zStar i - z σ i ≤ D_inf :=
      (le_abs_self _).trans (hDiam zStar hzStar (z σ) (hz_mem σ) i)
    exact mul_comm (σ i) (zStar i - z σ i) ▸ mul_le_mul_of_nonneg_right hdiff (hσ i)
  calc
    ∫ σ, inner ℝ σ (zStar - z σ) ∂(expVecMeasure N η)
        ≤ ∫ σ, (∑ i : Fin N, D_inf * σ i) ∂(expVecMeasure N η) :=
          integral_mono_ae hint hdom hae
    _ = ∑ i : Fin N, D_inf * (∫ σ, σ i ∂(expVecMeasure N η)) := by
          rw [integral_finsetSum Finset.univ
            (fun i _ ↦ (integrable_coord_expVecMeasure hη i).const_mul D_inf)]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul D_inf _
    _ = ∑ _i : Fin N, D_inf * (1 / η) := by
          simp_rw [integral_coord_expVecMeasure hη]
    _ = D_inf * (N : ℝ) / η := by
          simp [mul_comm, mul_div_assoc]
          ring

/-- Integrability of `σ ↦ ⟪σ, zStar - z σ⟫` under `expVecMeasure N η` (`0 < η`) when `S` has
coordinatewise $\ell_\infty$ radius at most `barD`. -/
theorem integrable_inner_sub_expVecMeasure_of_abs_le {N : ℕ} {η barD : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    {z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hz_meas : Measurable z)
    (hz_mem : ∀ σ, z σ ∈ S) (hbarD : ∀ x ∈ S, ∀ i, |x i| ≤ barD) :
    Integrable (fun σ ↦ inner ℝ σ (zStar - z σ)) (expVecMeasure N η) :=
  integrable_inner_sub_expVecMeasure hη hzStar hz_meas hz_mem fun x hx y hy i ↦ by
    calc
      |x i - y i| ≤ |x i| + |y i| := abs_sub (x i) (y i)
      _ ≤ barD + barD := add_le_add (hbarD x hx i) (hbarD y hy i)
      _ = 2 * barD := by ring

/-- If every point in `S` has coordinatewise magnitude at most `barD`, `zStar ∈ S`, and `z` is a
measurable selector into `S`, then $\mathbb{E}[\langle \sigma, z^\star - z(\sigma) \rangle] \le
2 \bar D N / \eta$ under `expVecMeasure N η` (`0 < η`). -/
theorem integral_inner_sub_expVecMeasure_le_of_abs_le {N : ℕ} {η barD : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    {z : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hz_meas : Measurable z)
    (hz_mem : ∀ σ, z σ ∈ S) (hbarD : ∀ x ∈ S, ∀ i, |x i| ≤ barD) :
    ∫ σ, inner ℝ σ (zStar - z σ) ∂(expVecMeasure N η) ≤ 2 * barD * (N : ℝ) / η :=
  integral_inner_sub_expVecMeasure_le hη hzStar hz_meas hz_mem fun x hx y hy i ↦ by
    calc
      |x i - y i| ≤ |x i| + |y i| := abs_sub (x i) (y i)
      _ ≤ barD + barD := add_le_add (hbarD x hx i) (hbarD y hy i)
      _ = 2 * barD := by ring

end ExpVecMeasure

/-! ### Pointwise and expected FTPL Be-the-Leader regret bounds -/

section FTPLGeneralBound

private lemma ftpl_be_the_leader_aux {N : ℕ} (K : ℕ) {S : Set (EuclideanSpace ℝ (Fin N))}
    (F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ) (σ : EuclideanSpace ℝ (Fin N))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin N))
    (hApprox : ∀ n ≤ K, IsApproxMinOn
      (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, F m x) S ε (zSeq n)) :
    ∀ x ∈ S, ∑ m ∈ Finset.range K, F m (zSeq (m + 1)) + inner ℝ σ (zSeq 0) ≤
      inner ℝ σ x + ∑ m ∈ Finset.range K, F m x + ε * ((K : ℝ) + 1) := by
  induction K with
  | zero =>
    intro x hx
    have h0 := (hApprox 0 (Nat.zero_le 0)).2 x hx
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Nat.cast_zero,
      mul_one] at h0 ⊢
    exact h0
  | succ K ih =>
    intro x hx
    have ih' := ih (fun n hn ↦ hApprox n (Nat.le_succ_of_le hn))
    obtain ⟨hzK1_mem, hzK1_min⟩ := hApprox (K + 1) le_rfl
    have hstep1 := ih' (zSeq (K + 1)) hzK1_mem
    have hstep2 := hzK1_min x hx
    dsimp only at hstep2
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hstep2
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    linarith

/-- Pointwise Be-the-Leader regret decomposition for an $\varepsilon$-approximate FTPL sequence:
if `zSeq n` approximately minimizes $x \mapsto \langle \sigma, x \rangle + \sum_{m < n} F_m(x)$ on
`S` up to error `ε` for every `n ≤ K`, then the cumulative regret against any `zStar ∈ S` is at
most $\sum_{n < K} (F_n(z_n) - F_n(z_{n+1})) + \langle \sigma, z^\star - z_0 \rangle +
\varepsilon (K + 1)$. -/
theorem ftpl_regret_le_pointwise {N : ℕ} (K : ℕ) {S : Set (EuclideanSpace ℝ (Fin N))}
    (F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ) (σ : EuclideanSpace ℝ (Fin N))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin N)) {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    (hApprox : ∀ n ≤ K, IsApproxMinOn
      (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, F m x) S ε (zSeq n)) :
    ∑ n ∈ Finset.range K, (F n (zSeq n) - F n zStar) ≤
      ∑ n ∈ Finset.range K, (F n (zSeq n) - F n (zSeq (n + 1))) +
        inner ℝ σ (zStar - zSeq 0) + ε * ((K : ℝ) + 1) := by
  have hbtl := ftpl_be_the_leader_aux K F ε σ zSeq hApprox zStar hzStar
  have hsum1 : ∑ n ∈ Finset.range K, (F n (zSeq n) - F n zStar) =
      ∑ n ∈ Finset.range K, F n (zSeq n) - ∑ n ∈ Finset.range K, F n zStar :=
    Finset.sum_sub_distrib _ _
  have hsum2 : ∑ n ∈ Finset.range K, (F n (zSeq n) - F n (zSeq (n + 1))) =
      ∑ n ∈ Finset.range K, F n (zSeq n) - ∑ n ∈ Finset.range K, F n (zSeq (n + 1)) :=
    Finset.sum_sub_distrib _ _
  rw [hsum1, hsum2, inner_sub_right]
  linarith

private lemma continuousOn_of_lipOn {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {g : E → ℝ} {L : ℝ} (hLip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ‖x - y‖) :
    ContinuousOn g S := by
  rw [Metric.continuousOn_iff]
  intro x hx δ hδ
  refine ⟨δ / (max L 0 + 1), div_pos hδ (by positivity), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm, norm_sub_rev] at hdist
  have hle : |g x - g y| ≤ max L 0 * ‖x - y‖ :=
    (hLip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  rw [abs_sub_comm] at hle
  have hpos : 0 < max L 0 + 1 := by positivity
  calc
    |g y - g x| ≤ max L 0 * ‖x - y‖ := hle
    _ ≤ (max L 0 + 1) * ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y)]
    _ < (max L 0 + 1) * (δ / (max L 0 + 1)) :=
        mul_lt_mul_of_pos_left hdist hpos
    _ = δ := mul_div_cancel₀ δ hpos.ne'

private lemma measurable_comp_of_lipOn {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hLip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ‖x - y‖)
    {z : Ω → EuclideanSpace ℝ (Fin N)} (hz_meas : Measurable z) (hz_mem : ∀ ω, z ω ∈ S) :
    Measurable fun ω ↦ g (z ω) := by
  have hcont : Continuous (S.domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_of_lipOn hLip)
  have hz_sub : Measurable (fun ω ↦ (⟨z ω, hz_mem ω⟩ : S)) := hz_meas.subtype_mk
  exact hcont.measurable.comp hz_sub

private lemma integrable_lip_diff_expVecMeasure {N : ℕ} {η barD L_F : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hbarD : ∀ x ∈ S, ∀ i, |x i| ≤ barD)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hLip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L_F * ‖x - y‖)
    {z₁ z₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz₁_meas : Measurable z₁) (hz₂_meas : Measurable z₂)
    (hz₁_mem : ∀ σ, z₁ σ ∈ S) (hz₂_mem : ∀ σ, z₂ σ ∈ S) :
    Integrable (fun σ ↦ g (z₁ σ) - g (z₂ σ)) (expVecMeasure N η) := by
  have : IsProbabilityMeasure (expVecMeasure N η) := isProbabilityMeasure_expVecMeasure N hη
  have hmeas : Measurable fun σ ↦ g (z₁ σ) - g (z₂ σ) :=
    (measurable_comp_of_lipOn hLip hz₁_meas hz₁_mem).sub
      (measurable_comp_of_lipOn hLip hz₂_meas hz₂_mem)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (max L_F 0 * ((N : ℝ) * (2 * max barD 0))) (ae_of_all _ fun σ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcoord : ∀ i : Fin N, |(z₁ σ - z₂ σ) i| ≤ 2 * max barD 0 := fun i ↦ by
    calc
      |z₁ σ i - z₂ σ i| ≤ |z₁ σ i| + |z₂ σ i| := abs_sub _ _
      _ ≤ barD + barD := add_le_add (hbarD _ (hz₁_mem σ) i) (hbarD _ (hz₂_mem σ) i)
      _ ≤ max barD 0 + max barD 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
      _ = 2 * max barD 0 := by ring
  have hnorm : ‖z₁ σ - z₂ σ‖ ≤ (N : ℝ) * (2 * max barD 0) :=
    (norm_le_l1Norm _).trans (l1Norm_le_card_mul_of_abs_le hcoord)
  calc
    |g (z₁ σ) - g (z₂ σ)| ≤ L_F * ‖z₁ σ - z₂ σ‖ := hLip _ (hz₁_mem σ) _ (hz₂_mem σ)
    _ ≤ max L_F 0 * ‖z₁ σ - z₂ σ‖ :=
        mul_le_mul_of_nonneg_right (le_max_left L_F 0) (norm_nonneg _)
    _ ≤ max L_F 0 * ((N : ℝ) * (2 * max barD 0)) :=
        mul_le_mul_of_nonneg_left hnorm (le_max_right L_F 0)

/-- Expected FTPL Be-the-Leader regret bound over `expVecMeasure N η` (`0 < η`): when `S` has
coordinatewise $\ell_\infty$ radius `barD`, each stage objective `F n` (`n < K`) is
`L_F`-Lipschitz on `S`, and each iterate `z n` (`n ≤ K`) is measurable into `S` and satisfies the
$\varepsilon$-approximate FTPL condition on the nonnegative orthant, all regret, stability, and
perturbation terms are integrable and
$\mathbb{E}[\sum_{n < K} (F_n(z_n) - F_n(z^\star))] \le
\sum_{n < K} \mathbb{E}[F_n(z_n) - F_n(z_{n+1})] +
\mathbb{E}[\langle \sigma, z^\star - z_0 \rangle] + \varepsilon (K + 1)$. -/
theorem expected_ftpl_regret_le {N : ℕ} (K : ℕ) {η barD L_F ε : ℝ} (hη : 0 < η)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hbarD : ∀ x ∈ S, ∀ i, |x i| ≤ barD)
    {F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hLip : ∀ n < K, ∀ x ∈ S, ∀ y ∈ S, |F n x - F n y| ≤ L_F * ‖x - y‖)
    {zStar : EuclideanSpace ℝ (Fin N)} (hzStar : zStar ∈ S)
    {z : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz_meas : ∀ n ≤ K, Measurable (z n))
    (hz_mem : ∀ n ≤ K, ∀ σ, z n σ ∈ S)
    (hApprox : ∀ σ, (∀ i, 0 ≤ σ i) → ∀ n ≤ K,
      IsApproxMinOn (fun x ↦ inner ℝ σ x + ∑ m ∈ Finset.range n, F m x) S ε (z n σ)) :
    (∀ n < K, Integrable (fun σ ↦ F n (z n σ) - F n zStar) (expVecMeasure N η)) ∧
    Integrable (fun σ ↦ ∑ n ∈ Finset.range K, (F n (z n σ) - F n zStar)) (expVecMeasure N η) ∧
    (∀ n < K, Integrable (fun σ ↦ F n (z n σ) - F n (z (n + 1) σ)) (expVecMeasure N η)) ∧
    Integrable (fun σ ↦ inner ℝ σ (zStar - z 0 σ)) (expVecMeasure N η) ∧
    ∫ σ, (∑ n ∈ Finset.range K, (F n (z n σ) - F n zStar)) ∂(expVecMeasure N η) ≤
      ∑ n ∈ Finset.range K,
          (∫ σ, (F n (z n σ) - F n (z (n + 1) σ)) ∂(expVecMeasure N η)) +
        (∫ σ, inner ℝ σ (zStar - z 0 σ) ∂(expVecMeasure N η)) + ε * ((K : ℝ) + 1) := by
  have : IsProbabilityMeasure (expVecMeasure N η) := isProbabilityMeasure_expVecMeasure N hη
  have hint_reg_term : ∀ n < K,
      Integrable (fun σ ↦ F n (z n σ) - F n zStar) (expVecMeasure N η) := fun n hn ↦
    integrable_lip_diff_expVecMeasure hη hbarD (hLip n hn) (hz_meas n hn.le) measurable_const
      (hz_mem n hn.le) (fun _ ↦ hzStar)
  have hint_reg : Integrable (fun σ ↦ ∑ n ∈ Finset.range K, (F n (z n σ) - F n zStar))
      (expVecMeasure N η) :=
    integrable_finsetSum _ fun n hn ↦ hint_reg_term n (Finset.mem_range.mp hn)
  have hint_stab_term : ∀ n < K,
      Integrable (fun σ ↦ F n (z n σ) - F n (z (n + 1) σ)) (expVecMeasure N η) := fun n hn ↦
    integrable_lip_diff_expVecMeasure hη hbarD (hLip n hn) (hz_meas n hn.le)
      (hz_meas (n + 1) hn) (hz_mem n hn.le) (hz_mem (n + 1) hn)
  have hint_stab : Integrable
      (fun σ ↦ ∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ))) (expVecMeasure N η) :=
    integrable_finsetSum _ fun n hn ↦ hint_stab_term n (Finset.mem_range.mp hn)
  have hint_inner : Integrable (fun σ ↦ inner ℝ σ (zStar - z 0 σ)) (expVecMeasure N η) :=
    integrable_inner_sub_expVecMeasure_of_abs_le hη hzStar (hz_meas 0 (Nat.zero_le K))
      (hz_mem 0 (Nat.zero_le K)) hbarD
  refine ⟨hint_reg_term, hint_reg, hint_stab_term, hint_inner, ?_⟩
  have hint_stab_inner : Integrable (fun σ ↦
      ∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ)) +
        inner ℝ σ (zStar - z 0 σ)) (expVecMeasure N η) := hint_stab.add hint_inner
  have hrhs_int : Integrable (fun σ ↦
      ∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ)) +
        inner ℝ σ (zStar - z 0 σ) + ε * ((K : ℝ) + 1)) (expVecMeasure N η) :=
    hint_stab_inner.add (integrable_const _)
  have hae : (fun σ ↦ ∑ n ∈ Finset.range K, (F n (z n σ) - F n zStar)) ≤ᵐ[expVecMeasure N η]
      fun σ ↦ ∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ)) +
        inner ℝ σ (zStar - z 0 σ) + ε * ((K : ℝ) + 1) := by
    filter_upwards [ae_nonneg_expVecMeasure N hη] with σ hσ
    exact ftpl_regret_le_pointwise K F ε σ (fun n ↦ z n σ) hzStar (hApprox σ hσ)
  calc
    ∫ σ, (∑ n ∈ Finset.range K, (F n (z n σ) - F n zStar)) ∂(expVecMeasure N η)
        ≤ ∫ σ, (∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ)) +
            inner ℝ σ (zStar - z 0 σ) + ε * ((K : ℝ) + 1)) ∂(expVecMeasure N η) :=
          integral_mono_ae hint_reg hrhs_int hae
    _ = (∫ σ, (∑ n ∈ Finset.range K, (F n (z n σ) - F n (z (n + 1) σ))) ∂(expVecMeasure N η)) +
          (∫ σ, inner ℝ σ (zStar - z 0 σ) ∂(expVecMeasure N η)) + ε * ((K : ℝ) + 1) := by
          rw [integral_add hint_stab_inner (integrable_const _),
            integral_add hint_stab hint_inner, integral_const]
          simp
    _ = ∑ n ∈ Finset.range K,
          (∫ σ, (F n (z n σ) - F n (z (n + 1) σ)) ∂(expVecMeasure N η)) +
          (∫ σ, inner ℝ σ (zStar - z 0 σ) ∂(expVecMeasure N η)) + ε * ((K : ℝ) + 1) := by
          rw [integral_finsetSum _ fun n hn ↦ hint_stab_term n (Finset.mem_range.mp hn)]

end FTPLGeneralBound

end Papers.arxiv_2604_17686

end
