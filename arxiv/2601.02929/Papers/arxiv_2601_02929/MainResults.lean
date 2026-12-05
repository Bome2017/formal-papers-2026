module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulamin Ismailov, "With what probability
   does an inscribed triangle contain a given point?", arXiv:2601.02929 (v1),
   https://arxiv.org/abs/2601.02929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02929.CalculusOfConditions
public import Papers.arxiv_2601_02929.ContourIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Results: Probability That an Inscribed Triangle Contains a Given Point

This module completes the formalization of Abdulamin Ismailov, *"With what probability does an
inscribed triangle contain a given point?"* (`arXiv:2601.02929v1`), under standard Lean axioms.

Combining the integral reduction of Section 2.1 (`CalculusOfConditions.lean`) with the
arc-difference and contour-integral evaluation of Section 2.2 (`ContourIntegral.lean`), we prove
Theorem 1.1: three points chosen independently and
uniformly on a circle of center $O$ and radius $R > 0$ form a triangle containing a point $X$
with $\mathrm{dist}(X, O) \le R$ with probability
$$
P(r) = \frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2(r^2), \qquad r = \frac{\mathrm{dist}(X, O)}{R}.
$$
We state and prove this result both in the complex plane $\mathbb{C}$ (`main_theorem`,
`main_theorem_tauCeti`) and in the canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`
(`main_theorem_euclidean`), together with:
* Equation `\label{p_r_exact}` (`triangleProb_eq_exact_integral`) for all $r \in [0, 1]$;
* Endpoint values `\label{end_values}` (`triangleProb_zero`, `triangleProb_one`,
  `main_theorem_center`, `main_theorem_boundary`);
* The dilogarithm series, ray integral, and
  special values $\mathrm{Li}_2(0) = 0$, $\mathrm{Li}_2(1) = \pi^2 / 6$;
* The introductory center-containment characterization (`origin_mem_convexHull_iff_nonobtuse`,
  Figure 1 `\label{center}`) and the barycentric angle-simplex area ratio $1/4$
  (`barycentric_nonobtuse_measure_ratio`, Figure 2 `\label{barycentric}`).

## Main declarations

* `Papers.arxiv_2601_02929.triangleProb_eq_exact_integral`: Equation `\label{p_r_exact}` for
  $r \in [0, 1]$.
* `Papers.arxiv_2601_02929.triangleProb_eq_polylog`: unit-circle form of Theorem 1.1.
* `Papers.arxiv_2601_02929.generalCircleUniformMeasure`: uniform probability measure on a
  circle of center $O$ and radius $R$ in $\mathbb{C}$.
* `Papers.arxiv_2601_02929.generalTriangleProb`: probability that a random triangle inscribed in
  the circle of center $O$ and radius $R$ contains $X$.
* `Papers.arxiv_2601_02929.main_theorem`: Theorem 1.1 in $\mathbb{C}$
  in terms of `MultipleZeta.polylog 2`.
* `Papers.arxiv_2601_02929.main_theorem_tauCeti`: Theorem 1.1 in terms of
  `TauCeti.Polylog.polylog 2`.
* `Papers.arxiv_2601_02929.euclideanCircleUniformMeasure`: uniform probability measure on a
  circle of center $O$ and radius $R$ in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2601_02929.main_theorem_euclidean`: Theorem 1.1 in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2601_02929.origin_mem_convexHull_iff_nonobtuse`: an inscribed triangle contains
  the circle center iff it is non-obtuse (Figure 1).
* `Papers.arxiv_2601_02929.barycentric_nonobtuse_measure_ratio`: area ratio $1/4$ of the
  non-obtuse region in the angle simplex (Figure 2).

## Source correspondence

* `uncia.tex:54-91` (Figure 1 `\label{center}`) ↔ `origin_mem_convexHull_iff_nonobtuse`
* `uncia.tex:92-126` (Figure 2 `\label{barycentric}`) ↔ `barycentric_nonobtuse_measure_ratio`
* `uncia.tex:127` ↔ `triangleProb_zero`, `triangleProb_one`,
  `main_theorem_center`, `main_theorem_boundary`
* `uncia.tex:131-136` ↔ `main_theorem`,
  `main_theorem_tauCeti`, `main_theorem_euclidean`, `triangleProb_eq_polylog`
* `uncia.tex:139-142` ↔ `dilogarithm_hasSum`,
  `dilogarithm_eq_ray_integral`
* `uncia.tex:167-169` ↔ `dilogarithm_zero`, `dilogarithm_one`
* `uncia.tex:368` ↔ `triangleProb_eq_exact_integral`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02929

open Complex MeasureTheory Set
open scoped Real

/-! ### Part 1: Boundary case `‖X‖ = 1` and Equation `\label{p_r_exact}` -/

private lemma re_conj_mul_lt_one_of_norm_one_ne {X V : ℂ}
    (hX : ‖X‖ = 1) (hV : ‖V‖ = 1) (hne : V ≠ X) :
    (starRingEnd ℂ X * V).re < 1 := by
  have hnorm_pos : 0 < Complex.normSq (V - X) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hXsq : Complex.normSq X = 1 := by
    rw [Complex.normSq_eq_norm_sq, hX, one_pow]
  have hVsq : Complex.normSq V = 1 := by
    rw [Complex.normSq_eq_norm_sq, hV, one_pow]
  have hsub : Complex.normSq (V - X) =
      Complex.normSq V + Complex.normSq X - 2 * (starRingEnd ℂ X * V).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- A point $X$ on the unit circle cannot lie in the triangle formed by three unit-circle points
$A, B, C$ all distinct from $X$. -/
theorem not_mem_convexHull_of_norm_eq_one {X A B C : ℂ}
    (hX : ‖X‖ = 1) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hAX : A ≠ X) (hBX : B ≠ X) (hCX : C ≠ X) :
    X ∉ convexHull ℝ ({A, B, C} : Set ℂ) := by
  intro hmem
  let S : Set ℂ := {z : ℂ | (starRingEnd ℂ X * z).re < 1}
  have hsub : ({A, B, C} : Set ℂ) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact re_conj_mul_lt_one_of_norm_one_ne hX hA hAX
    · exact re_conj_mul_lt_one_of_norm_one_ne hX hB hBX
    · exact re_conj_mul_lt_one_of_norm_one_ne hX hC hCX
  have hconv : Convex ℝ S := by
    intro z hz w hw a b ha hb hab
    change (starRingEnd ℂ X * (a • z + b • w)).re < 1
    have hlin : (starRingEnd ℂ X * (a • z + b • w)).re =
        a * (starRingEnd ℂ X * z).re + b * (starRingEnd ℂ X * w).re := by
      simp only [Complex.real_smul, mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [zero_mul, zero_add, hb1, one_mul]
      exact hw
    · have h1 : a * (starRingEnd ℂ X * z).re < a * 1 := mul_lt_mul_of_pos_left hz ha_pos
      have h2 : b * (starRingEnd ℂ X * w).re ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hw) hb
      linarith
  have hXS : (starRingEnd ℂ X * X).re < 1 := convexHull_min hsub hconv hmem
  have hXX : (starRingEnd ℂ X * X).re = 1 := by
    have : Complex.normSq X = 1 := by rw [Complex.normSq_eq_norm_sq, hX, one_pow]
    simpa [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, pow_two]
      using this
  linarith

/-- Boundary probability $P(X) = 0$ whenever $X$ lies on the unit circle ($\|X\| = 1$). -/
theorem triangleProb_of_norm_eq_one {X : ℂ} (hX : ‖X‖ = 1) :
    triangleProb X = 0 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hne : ∀ᵐ z ∂circleUniformMeasure, z ≠ X := by
    rw [ae_iff]
    have heq : {z : ℂ | ¬ z ≠ X} = {X} := by ext z; simp
    rw [heq]
    exact measure_circle_eq_zero_singleton X
  have hgood : ∀ᵐ z ∂circleUniformMeasure, ‖z‖ = 1 ∧ z ≠ X :=
    ae_norm_eq_one_circleUniformMeasure.and hne
  rw [triangleProb_def]
  have hinner : ∀ᵐ A ∂circleUniformMeasure,
      (∫ B, ∫ C, inTriangle X A B C ∂circleUniformMeasure ∂circleUniformMeasure) = 0 := by
    filter_upwards [hgood] with A ⟨hA1, hAne⟩
    have hinnerB : ∀ᵐ B ∂circleUniformMeasure,
        (∫ C, inTriangle X A B C ∂circleUniformMeasure) = 0 := by
      filter_upwards [hgood] with B ⟨hB1, hBne⟩
      have hinnerC : ∀ᵐ C ∂circleUniformMeasure, inTriangle X A B C = 0 := by
        filter_upwards [hgood] with C ⟨hC1, hCne⟩
        exact inTriangle_of_notMem
          (not_mem_convexHull_of_norm_eq_one hX hA1 hB1 hC1 hAne hBne hCne)
      rw [integral_congr_ae hinnerC, integral_zero]
    rw [integral_congr_ae hinnerB, integral_zero]
  rw [integral_congr_ae hinner, integral_zero]

/-- Equation `\label{p_r_exact}` (`uncia.tex:368`) for all $r \in [0, 1]$:
$P(r) = \frac{1}{4} - \frac{3}{2\pi^3} \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta$. -/
theorem triangleProb_eq_exact_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    triangleProb (r : ℂ) = 1 / 4 - (3 / (2 * Real.pi ^ 3)) * argSqIntegral r := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · rw [Complex.ofReal_one, triangleProb_of_norm_eq_one norm_one, argSqIntegral_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · have hnorm : ‖(r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr1
    rw [triangleProb_eq_quarter_sub_integral_sq hnorm]
    have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
    have hmeas_outer :
        AEStronglyMeasurable
          (fun C : ℂ ↦ (∫ A, rightSign A (r : ℂ) C ∂circleUniformMeasure) ^ 2)
          circleUniformMeasure := by
      have hmeas_pair :
          StronglyMeasurable (fun p : ℂ × ℂ ↦ rightSign p.2 (r : ℂ) p.1) :=
        (measurable_rightSign_uncurry.comp
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).stronglyMeasurable
      exact (hmeas_pair.integral_prod_right.pow 2).aestronglyMeasurable
    have houter := circleIntegralAvg_eq_intervalIntegral hmeas_outer
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∫ A, rightSign A (r : ℂ) (circleMap 0 1 θ) ∂circleUniformMeasure) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * Real.pi)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [circleIntegralAvg_eq_intervalIntegral
        (measurable_rightSign_first (r : ℂ) (circleMap 0 1 θ)).aestronglyMeasurable]
    rw [houter, hcongr, integral_inner_rightSign_integral_sq_eq hr0 hr_lt]
    ring

/-- Unit-circle probability formula for a real radial coordinate $r \in [0, 1]$:
$P(r) = \frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2(r^2)$. -/
theorem triangleProb_of_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    triangleProb (r : ℂ) = 1 / 4 - (3 / (2 * Real.pi ^ 2)) * MultipleZeta.polylog 2 (r ^ 2) := by
  rw [triangleProb_eq_exact_integral hr0 hr1, argSqIntegral_eq_pi_mul_polylog hr0 hr1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Unit-circle probability formula for any point $X \in \mathbb{C}$ with $\|X\| \le 1$:
$P(X) = \frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2(\|X\|^2)$. -/
theorem triangleProb_eq_polylog {X : ℂ} (hX : ‖X‖ ≤ 1) :
    triangleProb X = 1 / 4 - (3 / (2 * Real.pi ^ 2)) * MultipleZeta.polylog 2 (‖X‖ ^ 2) := by
  rw [triangleProb_eq_norm X]
  exact triangleProb_of_real (norm_nonneg X) hX

/-- Unit-circle probability formula in terms of the canonical complex dilogarithm
`TauCeti.Polylog.polylog 2`. -/
theorem triangleProb_eq_tauCeti_polylog {X : ℂ} (hX : ‖X‖ ≤ 1) :
    triangleProb X =
      1 / 4 - (3 / (2 * Real.pi ^ 2)) *
        (TauCeti.Polylog.polylog 2 ((‖X‖ ^ 2 : ℝ) : ℂ)).re := by
  have hx : |‖X‖ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg ‖X‖)]
    nlinarith [norm_nonneg X]
  rw [tauCeti_polylog_two_ofReal hx, Complex.ofReal_re]
  exact triangleProb_eq_polylog hX

/-- Endpoint value $P(0) = \frac{1}{4}$ (`\label{end_values}`, `uncia.tex:127`). -/
theorem triangleProb_zero : triangleProb 0 = 1 / 4 := by
  rw [triangleProb_eq_polylog (by norm_num)]
  simp

/-- Endpoint value $P(1) = 0$ (`\label{end_values}`, `uncia.tex:127`). -/
theorem triangleProb_one : triangleProb 1 = 0 :=
  triangleProb_of_norm_eq_one norm_one

/-! ### Part 2: Dilogarithm series, ray integral, and special values (`uncia.tex:139-169`) -/

/-- Power-series representation `\label{li_2_series}` (`uncia.tex:139`) of the dilogarithm on the
closed unit disk $|z| \le 1$. -/
theorem dilogarithm_hasSum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) (TauCeti.Polylog.polylog 2 z) :=
  TauCeti.Polylog.hasSum_polylog_two hz

/-- Ray-integral representation `\label{li_2_integral}` (`uncia.tex:141`) of the dilogarithm along
the segment $u = t z$, $t \in [0, 1]$, joining $0$ to $z$:
$\mathrm{Li}_2(z) = -\int_0^1 \frac{\log(1 - t z)}{t} \, dt$. -/
theorem dilogarithm_eq_ray_integral (z : ℂ) :
    TauCeti.Polylog.polylog 2 z =
      -∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * z) / (t : ℂ) := by
  rw [TauCeti.Polylog.polylog_two_eq_integral, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Special value $\mathrm{Li}_2(0) = 0$ (`uncia.tex:168`). -/
theorem dilogarithm_zero : TauCeti.Polylog.polylog 2 0 = 0 :=
  TauCeti.Polylog.polylog_zero 2

/-- Special value $\mathrm{Li}_2(1) = \pi^2 / 6$ (`uncia.tex:168`). -/
theorem dilogarithm_one : TauCeti.Polylog.polylog 2 1 = (Real.pi ^ 2 / 6 : ℂ) :=
  TauCeti.Polylog.polylog_two_one

/-! ### Part 3: General circle of center $O$ and radius $R > 0$ (Theorem 1.1) -/

private lemma continuous_circleMap_general (O : ℂ) (R : ℝ) : Continuous (circleMap O R) := by
  unfold circleMap
  fun_prop

/-- The uniform probability measure on the circle of center $O$ and radius $R$ in $\mathbb{C}$,
defined as the pushforward of `unitCircleProbMeasure` along `circleMap O R`. -/
noncomputable def generalCircleUniformMeasure (O : ℂ) (R : ℝ) : Measure ℂ :=
  Measure.map (circleMap O R) unitCircleProbMeasure

theorem generalCircleUniformMeasure_def (O : ℂ) (R : ℝ) :
    generalCircleUniformMeasure O R = Measure.map (circleMap O R) unitCircleProbMeasure := by
  rfl

/-- `generalCircleUniformMeasure O R` is a probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_generalCircleUniformMeasure (O : ℂ) (R : ℝ) :
    IsProbabilityMeasure (generalCircleUniformMeasure O R) := by
  have : IsProbabilityMeasure unitCircleProbMeasure := isProbabilityMeasure_unitCircleProbMeasure
  refine ⟨?_⟩
  rw [generalCircleUniformMeasure,
    Measure.map_apply (continuous_circleMap_general O R).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Almost every point with respect to `generalCircleUniformMeasure O R` lies on the circle
$\mathrm{dist}(z, O) = R$ whenever $R > 0$. -/
theorem ae_dist_eq_generalCircleUniformMeasure {O : ℂ} {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂generalCircleUniformMeasure O R, dist z O = R := by
  have hmeas : MeasurableSet {z : ℂ | dist z O = R} :=
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
  rw [generalCircleUniformMeasure,
    ae_map_iff (continuous_circleMap_general O R).measurable.aemeasurable hmeas]
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]

/-- Probability that three independent uniform points on the circle of center $O$ and radius $R$
form a triangle containing $X$. -/
noncomputable def generalTriangleProb (O : ℂ) (R : ℝ) (X : ℂ) : ℝ :=
  let μ := generalCircleUniformMeasure O R
  ((μ.prod (μ.prod μ)) {p : ℂ × ℂ × ℂ | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}).toReal

theorem generalTriangleProb_def (O : ℂ) (R : ℝ) (X : ℂ) :
    generalTriangleProb O R X =
      ((generalCircleUniformMeasure O R |>.prod
          ((generalCircleUniformMeasure O R).prod (generalCircleUniformMeasure O R)))
        {p : ℂ × ℂ × ℂ | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}).toReal := by
  rfl

/-- Affine scaling equivalence $z \mapsto O + R z$ mapping the unit circle to the circle of center
$O$ and radius $R > 0$. -/
private noncomputable def affineCircleEquiv (O : ℂ) {R : ℝ} (hR : 0 < R) : ℂ ≃ᵐ ℂ where
  toFun := fun z ↦ O + (R : ℂ) * z
  invFun := fun z ↦ (z - O) / (R : ℂ)
  left_inv := fun z ↦ by
    have hRℂ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
    simp [hRℂ]
  right_inv := fun z ↦ by
    have hRℂ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
    field_simp [hRℂ]
    ring
  measurable_toFun := measurable_const.add (measurable_const.mul measurable_id)
  measurable_invFun := (measurable_id.sub measurable_const).div_const (R : ℂ)

private lemma generalCircleUniformMeasure_eq_map (O : ℂ) {R : ℝ} (hR : 0 < R) :
    generalCircleUniformMeasure O R =
      Measure.map (affineCircleEquiv O hR) circleUniformMeasure := by
  have hcomp : (affineCircleEquiv O hR : ℂ → ℂ) ∘ circleMap 0 1 = circleMap O R := by
    funext θ
    simp only [Function.comp_apply, affineCircleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      circleMap, add_zero, Complex.ofReal_one, one_mul, add_comm]
  rw [generalCircleUniformMeasure, circleUniformMeasure_def,
    Measure.map_map (affineCircleEquiv O hR).measurable
      (continuous_circleMap_general 0 1).measurable,
    hcomp]

private lemma mem_convexHull_affine_iff (O : ℂ) {R : ℝ} (hR : 0 < R) (X A B C : ℂ) :
    X ∈ convexHull ℝ ({O + (R : ℂ) * A, O + (R : ℂ) * B, O + (R : ℂ) * C} : Set ℂ) ↔
      (X - O) / (R : ℂ) ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
  have hRℂ : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  let f : ℂ →ᵃ[ℝ] ℂ :=
    AffineMap.mk' (fun z : ℂ ↦ O + (R : ℂ) * z)
      ((R : ℝ) • LinearMap.id) 0 (by
        intro z
        simp only [LinearMap.smul_apply, LinearMap.id_apply, Complex.real_smul, vsub_eq_sub,
          sub_zero, vadd_eq_add]
        ring)
  have hf_apply : ∀ z : ℂ, f z = O + (R : ℂ) * z := fun _ ↦ rfl
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    have h' : (R : ℂ) * z₁ = (R : ℂ) * z₂ := add_left_cancel h
    exact mul_left_cancel₀ hRℂ h'
  have himg : (f : ℂ → ℂ) '' ({A, B, C} : Set ℂ) =
      {O + (R : ℂ) * A, O + (R : ℂ) * B, O + (R : ℂ) * C} := by
    ext z
    simp [hf_apply]
  rw [← himg, ← AffineMap.image_convexHull f]
  constructor
  · rintro ⟨Y, hY, hXY⟩
    have hYeq : Y = (X - O) / (R : ℂ) := by
      have h1 : O + (R : ℂ) * Y = X := hXY
      field_simp [hRℂ]
      linear_combination h1
    rwa [← hYeq]
  · intro hmem
    refine ⟨(X - O) / (R : ℂ), hmem, ?_⟩
    rw [hf_apply]
    field_simp [hRℂ]
    ring

/-- Translation and scaling reduction of `generalTriangleProb O R X` to the unit circle. -/
theorem generalTriangleProb_eq_triangleProb {O : ℂ} {R : ℝ} (hR : 0 < R) (X : ℂ) :
    generalTriangleProb O R X = triangleProb ((X - O) / (R : ℂ)) := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have : IsProbabilityMeasure (generalCircleUniformMeasure O R) :=
    isProbabilityMeasure_generalCircleUniformMeasure O R
  let e : ℂ ≃ᵐ ℂ := affineCircleEquiv O hR
  let e3 : ℂ × ℂ × ℂ ≃ᵐ ℂ × ℂ × ℂ := e.prodCongr (e.prodCongr e)
  have hmap1 : Measure.map e circleUniformMeasure = generalCircleUniformMeasure O R :=
    (generalCircleUniformMeasure_eq_map O hR).symm
  have hmp1 : MeasurePreserving e circleUniformMeasure (generalCircleUniformMeasure O R) :=
    ⟨e.measurable, hmap1⟩
  have hmp3 : MeasurePreserving e3
      (circleUniformMeasure.prod (circleUniformMeasure.prod circleUniformMeasure))
      ((generalCircleUniformMeasure O R).prod
        ((generalCircleUniformMeasure O R).prod (generalCircleUniformMeasure O R))) :=
    hmp1.prod (hmp1.prod hmp1)
  let S : Set (ℂ × ℂ × ℂ) := {p | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}
  let S₀ : Set (ℂ × ℂ × ℂ) :=
    {p | (X - O) / (R : ℂ) ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}
  have hpre : e3 ⁻¹' S = S₀ := by
    ext ⟨A, B, C⟩
    exact mem_convexHull_affine_iff O hR X A B C
  have hmeas :
      ((generalCircleUniformMeasure O R).prod
        ((generalCircleUniformMeasure O R).prod (generalCircleUniformMeasure O R))) S =
      (circleUniformMeasure.prod (circleUniformMeasure.prod circleUniformMeasure)) S₀ := by
    rw [← hmp3.map_eq, MeasurableEquiv.map_apply, hpre]
  rw [generalTriangleProb_def, hmeas, ← triangleProb_eq_measure]

/-- **Theorem 1.1** in $\mathbb{C}$:
Three points uniformly selected on a circle of center $O$ and radius $R > 0$ form a triangle
containing a point $X$ with $\mathrm{dist}(X, O) \le R$ with probability
$$
P(r) = \frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2(r^2), \qquad r = \frac{\mathrm{dist}(X, O)}{R}.
$$ -/
theorem main_theorem {O X : ℂ} {R : ℝ} (hR : 0 < R) (hX : dist X O ≤ R) :
    generalTriangleProb O R X =
      1 / 4 - (3 / (2 * Real.pi ^ 2)) * MultipleZeta.polylog 2 ((dist X O / R) ^ 2) := by
  rw [generalTriangleProb_eq_triangleProb hR X]
  have hnorm : ‖(X - O) / (R : ℂ)‖ = dist X O / R := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, dist_eq_norm]
  have hle : ‖(X - O) / (R : ℂ)‖ ≤ 1 := by
    rw [hnorm]
    exact (div_le_one hR).mpr hX
  rw [triangleProb_eq_polylog hle, hnorm]

/-- **Theorem 1.1** in terms of the canonical complex dilogarithm
`TauCeti.Polylog.polylog 2`. -/
theorem main_theorem_tauCeti {O X : ℂ} {R : ℝ} (hR : 0 < R) (hX : dist X O ≤ R) :
    generalTriangleProb O R X =
      1 / 4 - (3 / (2 * Real.pi ^ 2)) *
        (TauCeti.Polylog.polylog 2 (((dist X O / R) ^ 2 : ℝ) : ℂ)).re := by
  have hr0 : 0 ≤ dist X O / R := div_nonneg dist_nonneg hR.le
  have hr1 : dist X O / R ≤ 1 := (div_le_one hR).mpr hX
  have hx : |(dist X O / R) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [tauCeti_polylog_two_ofReal hx, Complex.ofReal_re]
  exact main_theorem hR hX

/-- Center specialization $P(0) = 1/4$ for any circle of center $O$ and radius $R > 0$. -/
theorem main_theorem_center {O : ℂ} {R : ℝ} (hR : 0 < R) :
    generalTriangleProb O R O = 1 / 4 := by
  rw [main_theorem hR (by simp [hR.le])]
  simp

/-- Boundary specialization $P(1) = 0$ for any point $X$ on the circle of center $O$ and radius
$R > 0$. -/
theorem main_theorem_boundary {O X : ℂ} {R : ℝ} (hR : 0 < R) (hX : dist X O = R) :
    generalTriangleProb O R X = 0 := by
  rw [main_theorem hR hX.le, hX, div_self (ne_of_gt hR), one_pow, MultipleZeta.polylog_two_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Part 4: `EuclideanSpace ℝ (Fin 2)` formulation of Theorem 1.1 -/

/-- Canonical linear isometry equivalence between $\mathbb{C}$ and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def complexToEuclidean : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := fun z ↦ WithLp.toLp 2 ![z.re, z.im]
  invFun := fun v ↦ ⟨v 0, v 1⟩
  map_add' := fun z w ↦ by
    ext i
    fin_cases i <;> simp
  map_smul' := fun c z ↦ by
    ext i
    fin_cases i <;> simp
  left_inv := fun z ↦ by
    apply Complex.ext <;> simp
  right_inv := fun v ↦ by
    ext i
    fin_cases i <;> simp
  norm_map' := fun z ↦ by
    dsimp only
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, pow_two]

@[simp]
theorem complexToEuclidean_apply (z : ℂ) :
    complexToEuclidean z = WithLp.toLp 2 ![z.re, z.im] := by
  rfl

@[simp]
theorem complexToEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean.symm v = ⟨v 0, v 1⟩ := by
  rfl

/-- Uniform probability measure on the circle of center $O$ and radius $R$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanCircleUniformMeasure
    (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (fun θ : ℝ ↦ O + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) unitCircleProbMeasure

theorem euclideanCircleUniformMeasure_def (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    euclideanCircleUniformMeasure O R =
      Measure.map (fun θ : ℝ ↦ O + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
        unitCircleProbMeasure := by
  rfl

private lemma euclideanCircleUniformMeasure_eq_map
    (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    euclideanCircleUniformMeasure O R =
      Measure.map complexToEuclidean
        (generalCircleUniformMeasure (complexToEuclidean.symm O) R) := by
  have hcomp :
      (complexToEuclidean : ℂ → EuclideanSpace ℝ (Fin 2)) ∘
        circleMap (complexToEuclidean.symm O) R =
      fun θ : ℝ ↦ O + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    funext θ
    ext i
    fin_cases i
    · simp [complexToEuclidean, circleMap, Complex.exp_ofReal_mul_I_re, add_comm]
      rfl
    · simp [complexToEuclidean, circleMap, Complex.exp_ofReal_mul_I_im, add_comm]
      rfl
  rw [generalCircleUniformMeasure,
    Measure.map_map complexToEuclidean.continuous.measurable
      (continuous_circleMap_general (complexToEuclidean.symm O) R).measurable,
    hcomp, euclideanCircleUniformMeasure]

/-- `euclideanCircleUniformMeasure O R` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_euclideanCircleUniformMeasure
    (O : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsProbabilityMeasure (euclideanCircleUniformMeasure O R) := by
  have : IsProbabilityMeasure (generalCircleUniformMeasure (complexToEuclidean.symm O) R) :=
    isProbabilityMeasure_generalCircleUniformMeasure _ R
  refine ⟨?_⟩
  rw [euclideanCircleUniformMeasure_eq_map,
    Measure.map_apply complexToEuclidean.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Almost every point under `euclideanCircleUniformMeasure O R` lies on the circle
$\mathrm{dist}(p, O) = R$ whenever $R > 0$. -/
theorem ae_dist_eq_euclideanCircleUniformMeasure
    {O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) :
    ∀ᵐ p ∂euclideanCircleUniformMeasure O R, dist p O = R := by
  have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | dist p O = R} :=
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
  rw [euclideanCircleUniformMeasure_eq_map,
    ae_map_iff complexToEuclidean.continuous.measurable.aemeasurable hmeas]
  filter_upwards [ae_dist_eq_generalCircleUniformMeasure (O := complexToEuclidean.symm O) hR]
    with z hz
  rw [← complexToEuclidean.apply_symm_apply O, complexToEuclidean.isometry.dist_eq]
  exact hz

/-- **Theorem 1.1** in `EuclideanSpace ℝ (Fin 2)`:
For any center $O \in \mathbb{R}^2$, radius $R > 0$, and point $X \in \mathbb{R}^2$ with
$\mathrm{dist}(X, O) \le R$, three independent uniform points on the circle of center $O$ and
radius $R$ form a triangle containing $X$ with probability
$\frac{1}{4} - \frac{3}{2\pi^2} \mathrm{Li}_2((\mathrm{dist}(X, O) / R)^2)$. -/
theorem main_theorem_euclidean {O X : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hX : dist X O ≤ R) :
    let μ := euclideanCircleUniformMeasure O R
    ((μ.prod (μ.prod μ))
      {p | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set (EuclideanSpace ℝ (Fin 2)))}).toReal =
      1 / 4 - (3 / (2 * Real.pi ^ 2)) * MultipleZeta.polylog 2 ((dist X O / R) ^ 2) := by
  let O' : ℂ := complexToEuclidean.symm O
  let X' : ℂ := complexToEuclidean.symm X
  have hdist : dist X' O' = dist X O := complexToEuclidean.symm.isometry.dist_eq X O
  have : IsProbabilityMeasure (generalCircleUniformMeasure O' R) :=
    isProbabilityMeasure_generalCircleUniformMeasure O' R
  have : IsProbabilityMeasure (euclideanCircleUniformMeasure O R) :=
    isProbabilityMeasure_euclideanCircleUniformMeasure O R
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) := complexToEuclidean.toHomeomorph.toMeasurableEquiv
  let e3 : ℂ × ℂ × ℂ ≃ᵐ
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    e.prodCongr (e.prodCongr e)
  have hmp1 : MeasurePreserving e
      (generalCircleUniformMeasure O' R) (euclideanCircleUniformMeasure O R) :=
    ⟨e.measurable, (euclideanCircleUniformMeasure_eq_map O R).symm⟩
  have hmp3 := hmp1.prod (hmp1.prod hmp1)
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {p | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set (EuclideanSpace ℝ (Fin 2)))}
  let S' : Set (ℂ × ℂ × ℂ) :=
    {p | X' ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}
  have hpre : e3 ⁻¹' S = S' := by
    ext ⟨A, B, C⟩
    change X ∈ convexHull ℝ
        ({complexToEuclidean A, complexToEuclidean B, complexToEuclidean C} :
          Set (EuclideanSpace ℝ (Fin 2))) ↔
      X' ∈ convexHull ℝ ({A, B, C} : Set ℂ)
    have himg : (complexToEuclidean.toLinearMap : ℂ → EuclideanSpace ℝ (Fin 2)) ''
        ({A, B, C} : Set ℂ) =
        {complexToEuclidean A, complexToEuclidean B, complexToEuclidean C} := by
      ext v
      simp
    rw [← himg, ← LinearMap.image_convexHull complexToEuclidean.toLinearMap]
    constructor
    · rintro ⟨Y, hY, hYX⟩
      have hYeq : Y = X' := by
        simpa [X'] using congrArg complexToEuclidean.symm hYX
      rwa [← hYeq]
    · intro hmem
      exact ⟨X', hmem, complexToEuclidean.apply_symm_apply X⟩
  have hmeas :
      ((euclideanCircleUniformMeasure O R).prod
        ((euclideanCircleUniformMeasure O R).prod (euclideanCircleUniformMeasure O R))) S =
      ((generalCircleUniformMeasure O' R).prod
        ((generalCircleUniformMeasure O' R).prod (generalCircleUniformMeasure O' R))) S' := by
    rw [← hmp3.map_eq]
    change (Measure.map e3
        ((generalCircleUniformMeasure O' R).prod
          ((generalCircleUniformMeasure O' R).prod (generalCircleUniformMeasure O' R)))) S = _
    rw [MeasurableEquiv.map_apply, hpre]
  dsimp only
  rw [hmeas, ← generalTriangleProb_def, main_theorem hR (hdist.symm ▸ hX), hdist]

/-! ### Part 5: Section 1 center containment and barycentric $1/4$ ratio (Figures 1–2) -/

private lemma conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  exact mul_left_cancel₀ hz0 (hmul.trans (mul_inv_cancel₀ hz0).symm)

/-- Exact algebraic identity linking the barycentric numerator `cross B C 0` with the vertex inner
product $\langle B - A, C - A \rangle_{\mathbb{R}}$ for points $A, B, C$ on the unit circle. -/
theorem cross_mul_cross_zero_eq {A B C : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) :
    cross A B C * cross B C 0 =
      (1 / 2 : ℝ) * ‖C - B‖ ^ 2 * inner ℝ (B - A) (C - A) := by
  have hA0 : A ≠ 0 := fun h ↦ by rw [h, norm_zero] at hA; norm_num at hA
  have hB0 : B ≠ 0 := fun h ↦ by rw [h, norm_zero] at hB; norm_num at hB
  have hC0 : C ≠ 0 := fun h ↦ by rw [h, norm_zero] at hC; norm_num at hC
  have hAc : starRingEnd ℂ A = A⁻¹ := conj_eq_inv_of_norm_eq_one hA
  have hBc : starRingEnd ℂ B = B⁻¹ := conj_eq_inv_of_norm_eq_one hB
  have hCc : starRingEnd ℂ C = C⁻¹ := conj_eq_inv_of_norm_eq_one hC
  apply Complex.ofReal_injective
  push_cast
  have hcross1 : (cross A B C : ℂ) =
      (starRingEnd ℂ (B - A) * (C - A) - (B - A) * starRingEnd ℂ (C - A)) / (2 * Complex.I) := by
    have him : cross A B C = (starRingEnd ℂ (B - A) * (C - A)).im := by
      rw [cross_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [him, Complex.im_eq_sub_conj]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hcross2 : (cross B C 0 : ℂ) =
      (starRingEnd ℂ B * C - B * starRingEnd ℂ C) / (2 * Complex.I) := by
    have him : cross B C 0 = (starRingEnd ℂ B * C).im := by
      rw [cross_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      simp only [zero_sub, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [him, Complex.im_eq_sub_conj]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hnorm_sq : ((‖C - B‖ : ℂ) ^ 2) = (C - B) * starRingEnd ℂ (C - B) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hinner : ((inner ℝ (B - A) (C - A) : ℝ) : ℂ) =
      ((B - A) * starRingEnd ℂ (C - A) + starRingEnd ℂ (B - A) * (C - A)) / 2 := by
    have hre : inner ℝ (B - A) (C - A) = ((B - A) * starRingEnd ℂ (C - A)).re := by
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre, Complex.re_eq_add_conj]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hcross1, hcross2, hnorm_sq, hinner]
  simp only [map_sub, hAc, hBc, hCc]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hA0, hB0, hC0, hI]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma baryWeightA_zero_nonneg_iff_angle {A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : cross A B C ≠ 0) :
    0 ≤ baryWeightA 0 A B C ↔ InnerProductGeometry.angle (B - A) (C - A) ≤ Real.pi / 2 := by
  have hBA : B - A ≠ 0 := by
    intro h
    have hBAeq : B = A := sub_eq_zero.mp h
    exact hD (hBAeq ▸ cross_self_left A C)
  have hCA : C - A ≠ 0 := by
    intro h
    have hCAeq : C = A := sub_eq_zero.mp h
    exact hD (hCAeq ▸ cross_self_right A B)
  have hCB : C - B ≠ 0 := by
    intro h
    have hCBeq : C = B := sub_eq_zero.mp h
    exact hD (hCBeq ▸ cross_self_mid A B)
  have hbw_eq : baryWeightA 0 A B C =
      (‖C - B‖ ^ 2 / (2 * (cross A B C) ^ 2)) * inner ℝ (B - A) (C - A) := by
    rw [baryWeightA_def]
    have hid := cross_mul_cross_zero_eq hA hB hC
    field_simp [hD]
    linarith
  have hcoeff_pos : 0 < ‖C - B‖ ^ 2 / (2 * (cross A B C) ^ 2) :=
    div_pos (pow_pos (norm_pos_iff.mpr hCB) 2) (mul_pos two_pos (sq_pos_of_ne_zero hD))
  have hinner_iff : 0 ≤ baryWeightA 0 A B C ↔ 0 ≤ inner ℝ (B - A) (C - A) := by
    rw [hbw_eq, mul_nonneg_iff_of_pos_left hcoeff_pos]
  rw [hinner_iff]
  have hcos_eq : Real.cos (InnerProductGeometry.angle (B - A) (C - A)) =
      inner ℝ (B - A) (C - A) / (‖B - A‖ * ‖C - A‖) :=
    InnerProductGeometry.cos_angle (B - A) (C - A)
  have hden_pos : 0 < ‖B - A‖ * ‖C - A‖ :=
    mul_pos (norm_pos_iff.mpr hBA) (norm_pos_iff.mpr hCA)
  have hang_nonneg : 0 ≤ InnerProductGeometry.angle (B - A) (C - A) :=
    InnerProductGeometry.angle_nonneg _ _
  have hang_le_pi : InnerProductGeometry.angle (B - A) (C - A) ≤ Real.pi :=
    InnerProductGeometry.angle_le_pi _ _
  constructor
  · intro hnn
    have hcos_nn : 0 ≤ Real.cos (InnerProductGeometry.angle (B - A) (C - A)) := by
      rw [hcos_eq]
      exact div_nonneg hnn hden_pos.le
    by_contra hgt
    push Not at hgt
    have hcos_neg : Real.cos (InnerProductGeometry.angle (B - A) (C - A)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt
        (lt_of_le_of_lt hang_le_pi (by linarith [Real.pi_pos]))
    linarith
  · intro hle
    have hcos_nn : 0 ≤ Real.cos (InnerProductGeometry.angle (B - A) (C - A)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    rw [hcos_eq] at hcos_nn
    exact (div_nonneg_iff.mp hcos_nn).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le_of_gt hden_pos))

/-- Figure 1 (`\label{center}`, `uncia.tex:54-91`): A non-degenerate triangle inscribed in the unit
circle contains the center $0$ if and only if all three of its interior angles are at most $\pi/2$
(i.e. the triangle is non-obtuse). -/
theorem origin_mem_convexHull_iff_nonobtuse {A B C : ℂ}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : cross A B C ≠ 0) :
    (0 : ℂ) ∈ convexHull ℝ ({A, B, C} : Set ℂ) ↔
      InnerProductGeometry.angle (B - A) (C - A) ≤ Real.pi / 2 ∧
      InnerProductGeometry.angle (C - B) (A - B) ≤ Real.pi / 2 ∧
      InnerProductGeometry.angle (A - C) (B - C) ≤ Real.pi / 2 := by
  rw [mem_convexHull_triangle_iff hD]
  have hD_BCA : cross B C A ≠ 0 := by rwa [cross_cycle]
  have hD_CAB : cross C A B ≠ 0 := by rwa [cross_cycle_twice]
  have h1 := baryWeightA_zero_nonneg_iff_angle hA hB hC hD
  have h2 : 0 ≤ baryWeightB 0 A B C ↔
      InnerProductGeometry.angle (C - B) (A - B) ≤ Real.pi / 2 := by
    have hbw : baryWeightB 0 A B C = baryWeightA 0 B C A := by
      rw [baryWeightB_def, baryWeightA_def]
      congr 1
      exact (cross_cycle A B C).symm
    rw [hbw]
    exact baryWeightA_zero_nonneg_iff_angle hB hC hA hD_BCA
  have h3 : 0 ≤ baryWeightC 0 A B C ↔
      InnerProductGeometry.angle (A - C) (B - C) ≤ Real.pi / 2 := by
    have hbw : baryWeightC 0 A B C = baryWeightA 0 C A B := by
      rw [baryWeightC_def, baryWeightA_def]
      congr 1
      exact (cross_cycle_twice A B C).symm
    rw [hbw]
    exact baryWeightA_zero_nonneg_iff_angle hC hA hB hD_CAB
  exact and_congr h1 (and_congr h2 h3)

/-- The 2D simplex of triangle angle pairs $(\alpha, \beta)$ with $\alpha, \beta \ge 0$ and
$\alpha + \beta \le \pi$ (so $\gamma = \pi - \alpha - \beta \ge 0$), corresponding to the outer
triangle of Figure 2. -/
def angleSimplex : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi}

theorem angleSimplex_def :
    angleSimplex = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi} := by
  rfl

@[simp]
theorem mem_angleSimplex_iff {p : ℝ × ℝ} :
    p ∈ angleSimplex ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi := by
  rfl

/-- The non-obtuse sub-triangle of `angleSimplex` where $\alpha \le \pi/2$, $\beta \le \pi/2$, and
$\gamma = \pi - \alpha - \beta \le \pi/2$, corresponding to the central sub-triangle of Figure 2
(`\label{barycentric}`, `uncia.tex:93-125`). -/
def nonobtuseAngleSimplex : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi ∧
    p.1 ≤ Real.pi / 2 ∧ p.2 ≤ Real.pi / 2 ∧ Real.pi - p.1 - p.2 ≤ Real.pi / 2}

theorem nonobtuseAngleSimplex_def :
    nonobtuseAngleSimplex =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi ∧
        p.1 ≤ Real.pi / 2 ∧ p.2 ≤ Real.pi / 2 ∧ Real.pi - p.1 - p.2 ≤ Real.pi / 2} := by
  rfl

@[simp]
theorem mem_nonobtuseAngleSimplex_iff {p : ℝ × ℝ} :
    p ∈ nonobtuseAngleSimplex ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ Real.pi ∧
        p.1 ≤ Real.pi / 2 ∧ p.2 ≤ Real.pi / 2 ∧ Real.pi - p.1 - p.2 ≤ Real.pi / 2 := by
  rfl

/-- Lebesgue area of the full angle simplex is $\pi^2 / 2$. -/
theorem volume_angleSimplex :
    volume angleSimplex = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  have hmeas : MeasurableSet angleSimplex :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' angleSimplex) =
      ENNReal.ofReal ((Icc (0 : ℝ) Real.pi).indicator (fun t ↦ Real.pi - t) x) := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' angleSimplex = Icc (0 : ℝ) (Real.pi - x) := by
        ext y
        simp only [mem_preimage, angleSimplex, mem_ofPred_eq, mem_Icc]
        constructor
        · intro ⟨_, hy, hxy⟩; exact ⟨hy, by linarith⟩
        · intro ⟨hy, hxy⟩; exact ⟨hx.1, hy, by linarith⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
      have hset : Prod.mk x ⁻¹' angleSimplex = ∅ := by
        ext y
        simp only [mem_preimage, angleSimplex, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hsec]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hpi]
    have hval : ∫ x in (0 : ℝ)..Real.pi, (Real.pi - x) = Real.pi ^ 2 / 2 := by
      have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 Real.pi :=
        (continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id]
      ring
    rw [hval]
  · refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards with x
    change (0 : ℝ) ≤ _
    by_cases hx : x ∈ Icc (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hx]; linarith [hx.2]
    · rw [Set.indicator_of_notMem hx]

/-- Lebesgue area of the non-obtuse angle simplex is $\pi^2 / 8$. -/
theorem volume_nonobtuseAngleSimplex :
    volume nonobtuseAngleSimplex = ENNReal.ofReal (Real.pi ^ 2 / 8) := by
  have hmeas : MeasurableSet nonobtuseAngleSimplex := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
      (isClosed_le continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} :=
      (isClosed_le continuous_const continuous_snd).measurableSet
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ Real.pi} :=
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
    have h4 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ Real.pi / 2} :=
      (isClosed_le continuous_fst continuous_const).measurableSet
    have h5 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ Real.pi / 2} :=
      (isClosed_le continuous_snd continuous_const).measurableSet
    have h6 : MeasurableSet {p : ℝ × ℝ | Real.pi - p.1 - p.2 ≤ Real.pi / 2} :=
      (isClosed_le ((continuous_const.sub continuous_fst).sub continuous_snd)
        continuous_const).measurableSet
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' nonobtuseAngleSimplex) =
      ENNReal.ofReal ((Icc (0 : ℝ) (Real.pi / 2)).indicator (fun t ↦ t) x) := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' nonobtuseAngleSimplex =
          Icc (Real.pi / 2 - x) (Real.pi / 2) := by
        ext y
        simp only [mem_preimage, nonobtuseAngleSimplex, mem_ofPred_eq, mem_Icc]
        constructor
        · intro ⟨_, _, _, _, hy2, hsum⟩; exact ⟨by linarith, hy2⟩
        · intro ⟨hy1, hy2⟩
          exact ⟨hx.1, by linarith [hx.2], by linarith [hx.2], hx.2, hy2, by linarith⟩
      rw [hset, Real.volume_Icc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
      have hset : Prod.mk x ⁻¹' nonobtuseAngleSimplex = ∅ := by
        ext y
        simp only [mem_preimage, nonobtuseAngleSimplex, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        intro ⟨hx0, _, _, hx2, _, _⟩
        exact hx ⟨hx0, hx2⟩
      rw [hset, measure_empty]
  simp_rw [hsec]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hpi2, integral_id]
    ring_nf
  · refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    exact continuous_id.continuousOn.integrableOn_Icc
  · filter_upwards with x
    change (0 : ℝ) ≤ _
    by_cases hx : x ∈ Icc (0 : ℝ) (Real.pi / 2)
    · rw [Set.indicator_of_mem hx]; exact hx.1
    · rw [Set.indicator_of_notMem hx]

/-- Figure 2 (`\label{barycentric}`, `uncia.tex:92-126`): The non-obtuse sub-triangle occupies
exactly $1/4$ of the area of the barycentric angle simplex. -/
theorem barycentric_nonobtuse_measure_ratio :
    (volume nonobtuseAngleSimplex).toReal / (volume angleSimplex).toReal = 1 / 4 := by
  rw [volume_nonobtuseAngleSimplex, volume_angleSimplex,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

end Papers.arxiv_2601_02929
