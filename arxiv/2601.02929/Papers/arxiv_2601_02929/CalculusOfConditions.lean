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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2601_02929.Notation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calculus of Conditions and Integral Reduction for Inscribed Triangles

This module formalizes the normalized uniform probability measure on the unit circle from
Section 1.2 and the integral calculus of conditions from Section 2.1 of Abdulamin Ismailov,
*"With what probability does an inscribed triangle contain a given point?"*
(`arXiv:2601.02929v1`), under standard Lean axioms.

We construct the normalized uniform probability measure `circleUniformMeasure` on the unit circle
in $\mathbb{C}$ as the pushforward along `circleMap 0 1` of normalized Lebesgue measure on
$(0, 2\pi]$, establish almost-everywhere non-collinearity of random unit-circle vertices and
sidelines, prove rotation invariance of `triangleProb`, and derive every identity of Section 2.1:

* `triangleProb_eq_measure`: equality between the triple integral of `inTriangle` and the product
  probability measure of $\{ (A, B, C) \mid X \in \mathrm{convexHull}_{\mathbb{R}} \{A, B, C\} \}$.
* `triangleProb_eq_two_mul_clockwise`: reduction to clockwise-oriented triangles.
* `triangleProb_eq_three_mul_clockwise_rightSign`: reduction to clockwise integral of `rightSign`.
* `clockwise_rightSign_eq_full_integral`: extension of the clockwise domain to all triangles.
* `integral_rightSign_eq_zero`: vanishing of the full integral of `rightSign X A B`.
* `integral_rightSign_mul_eq`: splitting via the third geometric relation and independence.
* `triangleProb_linear_eq` and `triangleProb_eq_quarter_sub_integral_sq`: the linear equation for
  $P(r)$ and its closed reduction $P(r) = \frac{1}{4} - \frac{3}{4} \int_C \left(\int_A
  \mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu$.

## Main declarations

* `Papers.arxiv_2601_02929.unitCircleProbMeasure`: normalized Lebesgue measure on $(0, 2\pi]$.
* `Papers.arxiv_2601_02929.circleUniformMeasure`: uniform probability measure on the unit circle.
* `Papers.arxiv_2601_02929.circleIntegralAvg`: expectation with respect to `circleUniformMeasure`.
* `Papers.arxiv_2601_02929.triangleProb`: probability $P(X)$ that a random inscribed triangle
  contains $X$.
* `Papers.arxiv_2601_02929.clockwiseIntegral`: integral restricted to clockwise triangles.
* `Papers.arxiv_2601_02929.triangleProb_eq_quarter_sub_integral_sq`: reduced integral formula
  for $P(X)$ when $\|X\| \le 1$.
* `Papers.arxiv_2601_02929.triangleProb_eq_norm`: radial symmetry $P(X) = P(\|X\|)$.

## Source correspondence

* `uncia.tex:216-220` ↔ `circleUniformMeasure`, `triangleProb`, `clockwiseIntegral`
* `uncia.tex:254-257` ↔ `triangleProb_eq_two_mul_clockwise`
* `uncia.tex:258-265` ↔ `triangleProb_eq_three_mul_clockwise_rightSign`
* `uncia.tex:267-270` ↔ `clockwise_rightSign_eq_full_integral`
* `uncia.tex:272-276` ↔ `integral_rightSign_eq_zero`
* `uncia.tex:322-324` ↔ `integral_rightSign_mul_eq`
* `uncia.tex:326-330` ↔ `triangleProb_linear_eq`
* `uncia.tex:331-335` ↔ `triangleProb_eq_quarter_sub_integral_sq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02929

open MeasureTheory Set

/-! ### Normalized uniform probability measure on the unit circle -/

private lemma continuous_circleMap_unit : Continuous (circleMap 0 1) := by
  unfold circleMap
  fun_prop

/-- Normalized Lebesgue probability measure on the angle interval $(0, 2\pi]$. -/
noncomputable def unitCircleProbMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi)⁻¹) • (volume.restrict (Ioc 0 (2 * Real.pi)))

theorem unitCircleProbMeasure_def :
    unitCircleProbMeasure =
      (ENNReal.ofReal (2 * Real.pi)⁻¹) • (volume.restrict (Ioc 0 (2 * Real.pi))) :=
  rfl

/-- `unitCircleProbMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_unitCircleProbMeasure :
    IsProbabilityMeasure unitCircleProbMeasure := by
  refine ⟨?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  simp only [unitCircleProbMeasure, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hpi), ENNReal.ofReal_one]

/-- The normalized uniform probability measure on the unit circle in $\mathbb{C}$, defined as the
pushforward of `unitCircleProbMeasure` along `circleMap 0 1`. -/
noncomputable def circleUniformMeasure : Measure ℂ :=
  Measure.map (circleMap 0 1) unitCircleProbMeasure

theorem circleUniformMeasure_def :
    circleUniformMeasure = Measure.map (circleMap 0 1) unitCircleProbMeasure :=
  rfl

/-- `circleUniformMeasure` is a probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_circleUniformMeasure :
    IsProbabilityMeasure circleUniformMeasure := by
  have : IsProbabilityMeasure unitCircleProbMeasure := isProbabilityMeasure_unitCircleProbMeasure
  refine ⟨?_⟩
  rw [circleUniformMeasure,
    Measure.map_apply continuous_circleMap_unit.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Almost every point with respect to `circleUniformMeasure` lies on the unit circle
$\|z\| = 1$. -/
theorem ae_norm_eq_one_circleUniformMeasure :
    ∀ᵐ z ∂circleUniformMeasure, ‖z‖ = 1 := by
  have hmeas : MeasurableSet {z : ℂ | ‖z‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [circleUniformMeasure, ae_map_iff continuous_circleMap_unit.measurable.aemeasurable hmeas]
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  simp [norm_circleMap_zero]

/-- Expectation of a real-valued function on the unit circle with respect to
`circleUniformMeasure`. -/
noncomputable def circleIntegralAvg (f : ℂ → ℝ) : ℝ :=
  ∫ z, f z ∂circleUniformMeasure

theorem circleIntegralAvg_def (f : ℂ → ℝ) :
    circleIntegralAvg f = ∫ z, f z ∂circleUniformMeasure :=
  rfl

/-- Evaluation of `circleIntegralAvg` as an interval integral over $[0, 2\pi]$. -/
theorem circleIntegralAvg_eq_intervalIntegral {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f circleUniformMeasure) :
    ∫ z, f z ∂circleUniformMeasure =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 1 θ) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [circleUniformMeasure, integral_map continuous_circleMap_unit.measurable.aemeasurable hf]
  rw [unitCircleProbMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, intervalIntegral.integral_of_le hpi]

/-- Probability that an inscribed triangle with three independent uniform vertices on the unit
circle contains the point $X$. -/
noncomputable def triangleProb (X : ℂ) : ℝ :=
  ∫ A, ∫ B, ∫ C, inTriangle X A B C
    ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure

theorem triangleProb_def (X : ℂ) :
    triangleProb X =
      ∫ A, ∫ B, ∫ C, inTriangle X A B C
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
  rfl

/-- Integral of a function of three unit-circle vertices restricted to clockwise-oriented triangles
($\widehat{ABC} = 1$). -/
noncomputable def clockwiseIntegral (f : ℂ → ℂ → ℂ → ℝ) : ℝ :=
  ∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then f A B C else 0)
    ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure

theorem clockwiseIntegral_def (f : ℂ → ℂ → ℂ → ℝ) :
    clockwiseIntegral f =
      ∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then f A B C else 0)
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
  rfl

private noncomputable abbrev circleProd3 : Measure (ℂ × ℂ × ℂ) :=
  circleUniformMeasure.prod (circleUniformMeasure.prod circleUniformMeasure)

/-! ### Almost-everywhere non-collinearity on the unit circle -/

/-- `circleMap 0 1` is injective on $(0, 2\pi]$. -/
private lemma circleMap_injOn_Ioc : Set.InjOn (circleMap 0 1) (Ioc 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  simp only [circleMap_zero, Complex.ofReal_one, one_mul] at hEq
  rw [Complex.exp_eq_exp_iff_exists_int] at hEq
  rcases hEq with ⟨n, hn⟩
  have hre : θ₁ = θ₂ + n * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im] using him
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlt1 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
  have hlt2 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have hn2 : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : n < 1 := by exact_mod_cast hn1
  have hn_gt : -1 < n := by exact_mod_cast hn2
  have hn0 : n = 0 := by omega
  simpa [hn0] using hre

/-- Every singleton has measure zero under `circleUniformMeasure`. -/
theorem measure_circle_eq_zero_singleton (z : ℂ) :
    circleUniformMeasure {z} = 0 := by
  rw [circleUniformMeasure,
    Measure.map_apply continuous_circleMap_unit.measurable (measurableSet_singleton z),
    unitCircleProbMeasure, smul_apply,
    Measure.restrict_apply (continuous_circleMap_unit.measurable (measurableSet_singleton z)),
    smul_eq_mul]
  have hsub : ((circleMap 0 1) ⁻¹' {z} ∩ Ioc 0 (2 * Real.pi)).Subsingleton := by
    intro θ₁ hθ₁ θ₂ hθ₂
    exact circleMap_injOn_Ioc hθ₁.2 hθ₂.2 (by simpa using hθ₁.1.trans hθ₂.1.symm)
  rw [hsub.countable.measure_zero, mul_zero]

/-- Any real quadratic equation with nonzero leading coefficient has at most two roots. -/
private lemma eq_of_quadratic_roots {p q r y₁ y₂ y₃ : ℝ} (hp : p ≠ 0)
    (h1 : p * y₁ ^ 2 + q * y₁ + r = 0) (h2 : p * y₂ ^ 2 + q * y₂ + r = 0)
    (h3 : p * y₃ ^ 2 + q * y₃ + r = 0) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  by_cases h12 : y₁ = y₂
  · exact Or.inl h12
  · by_cases h13 : y₁ = y₃
    · exact Or.inr (Or.inl h13)
    · right; right
      have hd12 : (y₁ - y₂) * (p * (y₁ + y₂) + q) = 0 := by linarith
      have hd13 : (y₁ - y₃) * (p * (y₁ + y₃) + q) = 0 := by linarith
      have hs12 : p * (y₁ + y₂) + q = 0 :=
        (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
      have hs13 : p * (y₁ + y₃) + q = 0 :=
        (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
      have hdiff : p * (y₂ - y₃) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp)

/-- A straight line through two distinct points $A \ne X$ intersects the unit circle in at most
two points. -/
private lemma eq_of_unit_circle_collinear {A X B₁ B₂ B₃ : ℂ} (hAX : A ≠ X)
    (hB₁ : ‖B₁‖ = 1) (hB₂ : ‖B₂‖ = 1) (hB₃ : ‖B₃‖ = 1)
    (hc₁ : cross A B₁ X = 0) (hc₂ : cross A B₂ X = 0) (hc₃ : cross A B₃ X = 0) :
    B₁ = B₂ ∨ B₁ = B₃ ∨ B₂ = B₃ := by
  set a : ℝ := (X - A).im
  set b : ℝ := -(X - A).re
  set c : ℝ := A.re * X.im - A.im * X.re
  have hlin : ∀ B : ℂ, cross A B X = 0 → a * B.re + b * B.im = c := by
    intro B hB
    simp only [cross_def, Complex.sub_re, Complex.sub_im] at hB
    simp only [a, b, c, Complex.sub_re, Complex.sub_im]
    linarith
  have hunit : ∀ B : ℂ, ‖B‖ = 1 → B.re ^ 2 + B.im ^ 2 = 1 := by
    intro B hB
    have hns : Complex.normSq B = 1 := by rw [Complex.normSq_eq_norm_sq, hB, one_pow]
    rw [Complex.normSq_apply] at hns
    linarith
  have hl1 := hlin B₁ hc₁
  have hl2 := hlin B₂ hc₂
  have hl3 := hlin B₃ hc₃
  have hu1 := hunit B₁ hB₁
  have hu2 := hunit B₂ hB₂
  have hu3 := hunit B₃ hB₃
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨ha0, hb0⟩
    apply hAX
    apply Complex.ext
    · simp only [b, Complex.sub_re] at hb0; linarith
    · simp only [a, Complex.sub_im] at ha0; linarith
  have hp : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with ha | hb
    · exact ne_of_gt (by positivity)
    · exact ne_of_gt (by positivity)
  rcases hab with ha | hb
  · have hq : ∀ B : ℂ, a * B.re + b * B.im = c → B.re ^ 2 + B.im ^ 2 = 1 →
        (a ^ 2 + b ^ 2) * B.im ^ 2 + (-2 * b * c) * B.im + (c ^ 2 - a ^ 2) = 0 := by
      intro B hl hu
      have hre : a * B.re = c - b * B.im := by linarith
      have hsq : (a * B.re) ^ 2 = (c - b * B.im) ^ 2 := by rw [hre]
      have hmu : a ^ 2 * (B.re ^ 2 + B.im ^ 2) = a ^ 2 := by rw [hu, mul_one]
      linarith
    have hroots := eq_of_quadratic_roots hp (hq B₁ hl1 hu1) (hq B₂ hl2 hu2) (hq B₃ hl3 hu3)
    have hre_of_im : ∀ U V : ℂ, a * U.re + b * U.im = c → a * V.re + b * V.im = c →
        U.im = V.im → U = V := by
      intro U V hU hV him
      apply Complex.ext _ him
      rw [him] at hU
      have hmul : a * (U.re - V.re) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
    rcases hroots with h | h | h
    · exact Or.inl (hre_of_im B₁ B₂ hl1 hl2 h)
    · exact Or.inr (Or.inl (hre_of_im B₁ B₃ hl1 hl3 h))
    · exact Or.inr (Or.inr (hre_of_im B₂ B₃ hl2 hl3 h))
  · have hq : ∀ B : ℂ, a * B.re + b * B.im = c → B.re ^ 2 + B.im ^ 2 = 1 →
        (a ^ 2 + b ^ 2) * B.re ^ 2 + (-2 * a * c) * B.re + (c ^ 2 - b ^ 2) = 0 := by
      intro B hl hu
      have him : b * B.im = c - a * B.re := by linarith
      have hsq : (b * B.im) ^ 2 = (c - a * B.re) ^ 2 := by rw [him]
      have hmu : b ^ 2 * (B.re ^ 2 + B.im ^ 2) = b ^ 2 := by rw [hu, mul_one]
      linarith
    have hroots := eq_of_quadratic_roots hp (hq B₁ hl1 hu1) (hq B₂ hl2 hu2) (hq B₃ hl3 hu3)
    have him_of_re : ∀ U V : ℂ, a * U.re + b * U.im = c → a * V.re + b * V.im = c →
        U.re = V.re → U = V := by
      intro U V hU hV hre
      apply Complex.ext hre
      rw [hre] at hU
      have hmul : b * (U.im - V.im) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)
    rcases hroots with h | h | h
    · exact Or.inl (him_of_re B₁ B₂ hl1 hl2 h)
    · exact Or.inr (Or.inl (him_of_re B₁ B₃ hl1 hl3 h))
    · exact Or.inr (Or.inr (him_of_re B₂ B₃ hl2 hl3 h))

/-- A set in which any three elements contain a duplicate is finite (has at most two elements). -/
private lemma set_finite_of_triple_eq {α : Type*} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x = y ∨ x = z ∨ y = z) : s.Finite := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x, hx⟩
    by_cases hne2 : (s \ {x}).Nonempty
    · rcases hne2 with ⟨y, hy, hyx⟩
      refine (Set.finite_singleton x |>.union (Set.finite_singleton y)).subset ?_
      intro z hz
      rcases h x hx y hy z hz with rfl | rfl | rfl
      · exact False.elim (hyx rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine (Set.finite_singleton x).subset ?_
      intro z hz
      by_contra hzx
      exact hne2 ⟨z, hz, hzx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Continuity of the 2D signed cross product as a function of all three points. -/
private lemma continuous_cross_uncurry :
    Continuous (fun p : ℂ × ℂ × ℂ ↦ cross p.1 p.2.1 p.2.2) := by
  simp only [cross_def]
  fun_prop

/-- For any two distinct points $A \ne X$, almost every point $B$ on the unit circle is not
collinear with $A$ and $X$. -/
theorem ae_cross_ne_zero_of_ne {A X : ℂ} (hAX : A ≠ X) :
    ∀ᵐ B ∂circleUniformMeasure, cross A B X ≠ 0 := by
  have hcont : Continuous (fun B : ℂ ↦ cross A B X) :=
    continuous_cross_uncurry.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hmeas : MeasurableSet {B : ℂ | cross A B X = 0} :=
    (isClosed_eq hcont continuous_const).measurableSet
  rw [ae_iff]
  have hset : {B : ℂ | ¬cross A B X ≠ 0} = {B : ℂ | cross A B X = 0} := by
    ext B; simp
  rw [hset, circleUniformMeasure,
    Measure.map_apply continuous_circleMap_unit.measurable hmeas,
    unitCircleProbMeasure, smul_apply,
    Measure.restrict_apply (continuous_circleMap_unit.measurable hmeas), smul_eq_mul]
  have hfin : ((circleMap 0 1) ⁻¹' {B : ℂ | cross A B X = 0} ∩ Ioc 0 (2 * Real.pi)).Finite := by
    refine set_finite_of_triple_eq ?_
    intro θ₁ hθ₁ θ₂ hθ₂ θ₃ hθ₃
    have hB : circleMap 0 1 θ₁ = circleMap 0 1 θ₂ ∨
        circleMap 0 1 θ₁ = circleMap 0 1 θ₃ ∨
        circleMap 0 1 θ₂ = circleMap 0 1 θ₃ :=
      eq_of_unit_circle_collinear hAX
        (by simp [norm_circleMap_zero])
        (by simp [norm_circleMap_zero])
        (by simp [norm_circleMap_zero])
        hθ₁.1 hθ₂.1 hθ₃.1
    rcases hB with h | h | h
    · exact Or.inl (circleMap_injOn_Ioc hθ₁.2 hθ₂.2 h)
    · exact Or.inr (Or.inl (circleMap_injOn_Ioc hθ₁.2 hθ₃.2 h))
    · exact Or.inr (Or.inr (circleMap_injOn_Ioc hθ₂.2 hθ₃.2 h))
  rw [hfin.countable.measure_zero, mul_zero]

/-- Almost every triple $(A, B, C)$ of independent uniform points on the unit circle is
non-collinear. -/
theorem ae_cross_triangle_ne_zero :
    ∀ᵐ A ∂circleUniformMeasure, ∀ᵐ B ∂circleUniformMeasure, ∀ᵐ C ∂circleUniformMeasure,
      cross A B C ≠ 0 := by
  refine Filter.Eventually.of_forall fun A ↦ ?_
  have hne : ∀ᵐ B ∂circleUniformMeasure, B ≠ A := by
    rw [ae_iff]
    have hset : {B : ℂ | ¬B ≠ A} = ({A} : Set ℂ) := by ext B; simp
    rw [hset]
    exact measure_circle_eq_zero_singleton A
  filter_upwards [hne] with B hBA
  filter_upwards [ae_cross_ne_zero_of_ne hBA.symm] with C hACB
  intro hABC
  exact hACB (by rw [cross_swap_right, hABC, neg_zero])

/-- Almost every triple $(A, B, C)$ of independent uniform points on the unit circle lies on the
unit circle, is non-collinear, and has none of its three sidelines passing through $X$. -/
theorem ae_nondegenerate_sidelines (X : ℂ) :
    ∀ᵐ A ∂circleUniformMeasure, ∀ᵐ B ∂circleUniformMeasure, ∀ᵐ C ∂circleUniformMeasure,
      ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧
        cross A B C ≠ 0 ∧ cross A B X ≠ 0 ∧ cross B C X ≠ 0 ∧ cross C A X ≠ 0 := by
  have hneX : ∀ᵐ z ∂circleUniformMeasure, z ≠ X := by
    rw [ae_iff]
    have hset : {z : ℂ | ¬z ≠ X} = ({X} : Set ℂ) := by ext z; simp
    rw [hset]
    exact measure_circle_eq_zero_singleton X
  filter_upwards [ae_norm_eq_one_circleUniformMeasure, hneX] with A hA hAX
  have hneA : ∀ᵐ B ∂circleUniformMeasure, B ≠ A := by
    rw [ae_iff]
    have hset : {B : ℂ | ¬B ≠ A} = ({A} : Set ℂ) := by ext B; simp
    rw [hset]
    exact measure_circle_eq_zero_singleton A
  filter_upwards [ae_norm_eq_one_circleUniformMeasure, hneX, hneA,
    ae_cross_ne_zero_of_ne hAX] with B hB hBX hBA hABX
  filter_upwards [ae_norm_eq_one_circleUniformMeasure, ae_cross_ne_zero_of_ne hBA.symm,
    ae_cross_ne_zero_of_ne hBX, ae_cross_ne_zero_of_ne hAX] with C hC hACB hBCX hACX
  refine ⟨hA, hB, hC, ?_, hABX, hBCX, ?_⟩
  · intro hABC
    exact hACB (by rw [cross_swap_right, hABC, neg_zero])
  · intro hCAX
    exact hACX (by rw [cross_swap, hCAX, neg_zero])

/-- Product-measure version of `ae_nondegenerate_sidelines`. -/
private lemma ae_nondegenerate_sidelines_prod (X : ℂ) :
    ∀ᵐ p ∂circleProd3,
      ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧
        cross p.1 p.2.1 p.2.2 ≠ 0 ∧ cross p.1 p.2.1 X ≠ 0 ∧
        cross p.2.1 p.2.2 X ≠ 0 ∧ cross p.2.2 p.1 X ≠ 0 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hmeas_set : MeasurableSet {p : ℂ × ℂ × ℂ |
      ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1 ∧
        cross p.1 p.2.1 p.2.2 ≠ 0 ∧ cross p.1 p.2.1 X ≠ 0 ∧
        cross p.2.1 p.2.2 X ≠ 0 ∧ cross p.2.2 p.1 X ≠ 0} := by
    have h1 : MeasurableSet {p : ℂ × ℂ × ℂ | ‖p.1‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have h2 : MeasurableSet {p : ℂ × ℂ × ℂ | ‖p.2.1‖ = 1} :=
      (isClosed_eq (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).measurableSet
    have h3 : MeasurableSet {p : ℂ × ℂ × ℂ | ‖p.2.2‖ = 1} :=
      (isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_snd))
        continuous_const).measurableSet
    have h4 : MeasurableSet {p : ℂ × ℂ × ℂ | cross p.1 p.2.1 p.2.2 ≠ 0} :=
      (isClosed_eq continuous_cross_uncurry continuous_const).measurableSet.compl
    have h5 : MeasurableSet {p : ℂ × ℂ × ℂ | cross p.1 p.2.1 X ≠ 0} :=
      (isClosed_eq (continuous_cross_uncurry.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)))
        continuous_const).measurableSet.compl
    have h6 : MeasurableSet {p : ℂ × ℂ × ℂ | cross p.2.1 p.2.2 X ≠ 0} :=
      (isClosed_eq (continuous_cross_uncurry.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const)))
        continuous_const).measurableSet.compl
    have h7 : MeasurableSet {p : ℂ × ℂ × ℂ | cross p.2.2 p.1 X ≠ 0} :=
      (isClosed_eq (continuous_cross_uncurry.comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.prodMk continuous_const)))
        continuous_const).measurableSet.compl
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
  rw [Measure.ae_prod_iff_ae_ae hmeas_set]
  filter_upwards [ae_nondegenerate_sidelines X] with A hA
  have hmeas_A : MeasurableSet {q : ℂ × ℂ |
      ‖A‖ = 1 ∧ ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧
        cross A q.1 q.2 ≠ 0 ∧ cross A q.1 X ≠ 0 ∧
        cross q.1 q.2 X ≠ 0 ∧ cross q.2 A X ≠ 0} :=
    hmeas_set.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.ae_prod_iff_ae_ae hmeas_A]
  exact hA

/-! ### Measurability, integrability, and Fubini symmetries -/

/-- Measurability of `rightSign` as a function of all three points. -/
theorem measurable_rightSign_uncurry :
    Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign p.1 p.2.1 p.2.2) := by
  have hc : Continuous (fun p : ℂ × ℂ × ℂ ↦ cross p.2.1 p.2.2 p.1) :=
    continuous_cross_uncurry.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hset : MeasurableSet {p : ℂ × ℂ × ℂ | cross p.2.1 p.2.2 p.1 ≤ 0} :=
    (isClosed_le hc continuous_const).measurableSet
  have hfun : (fun p : ℂ × ℂ × ℂ ↦ rightSign p.1 p.2.1 p.2.2) =
      fun p ↦ if cross p.2.1 p.2.2 p.1 ≤ 0 then (1 : ℝ) else -1 := by
    funext p
    rcases le_or_gt (cross p.2.1 p.2.2 p.1) 0 with hle | hgt
    · rw [rightSign_of_le_zero hle, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
    · rw [rightSign_of_pos hgt, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hgt h))]
  rw [hfun]
  exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of $A \mapsto \mathcal{R}(A, \overrightarrow{XC})$. -/
theorem measurable_rightSign_first (X C : ℂ) :
    Measurable (fun A : ℂ ↦ rightSign A X C) :=
  measurable_rightSign_uncurry.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-- Norm bound `‖rightSign X A B‖ ≤ 1`. -/
theorem norm_rightSign_le_one (X A B : ℂ) : ‖rightSign X A B‖ ≤ 1 := by
  rcases le_or_gt (cross A B X) 0 with hle | hgt
  · rw [rightSign_of_le_zero hle, norm_one]
  · rw [rightSign_of_pos hgt, norm_neg, norm_one]

/-- Norm bound `‖inTriangle X A B C‖ ≤ 1`. -/
theorem norm_inTriangle_le_one (X A B C : ℂ) : ‖inTriangle X A B C‖ ≤ 1 := by
  by_cases h : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)
  · rw [inTriangle_of_mem h, norm_one]
  · rw [inTriangle_of_notMem h, norm_zero]
    linarith

/-- Integrability of $A \mapsto \mathcal{R}(A, \overrightarrow{XC})$ on `circleUniformMeasure`. -/
theorem integrable_rightSign_first (X C : ℂ) :
    Integrable (fun A : ℂ ↦ rightSign A X C) circleUniformMeasure := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  exact Integrable.of_bound (measurable_rightSign_first X C).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun A ↦ norm_rightSign_le_one A X C)

/-- Measurable set where all three barycentric coordinates of $X$ are non-negative. -/
private def baryNonnegSet (X : ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | 0 ≤ baryWeightA X p.1 p.2.1 p.2.2 ∧ 0 ≤ baryWeightB X p.1 p.2.1 p.2.2 ∧
    0 ≤ baryWeightC X p.1 p.2.1 p.2.2}

private lemma measurableSet_baryNonnegSet (X : ℂ) : MeasurableSet (baryNonnegSet X) := by
  have hD : Measurable (fun p : ℂ × ℂ × ℂ ↦ cross p.1 p.2.1 p.2.2) :=
    continuous_cross_uncurry.measurable
  have hBCX : Measurable (fun p : ℂ × ℂ × ℂ ↦ cross p.2.1 p.2.2 X) :=
    (continuous_cross_uncurry.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).measurable
  have hCAX : Measurable (fun p : ℂ × ℂ × ℂ ↦ cross p.2.2 p.1 X) :=
    (continuous_cross_uncurry.comp
      ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.prodMk continuous_const))).measurable
  have hABX : Measurable (fun p : ℂ × ℂ × ℂ ↦ cross p.1 p.2.1 X) :=
    (continuous_cross_uncurry.comp
      (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const))).measurable
  exact (measurableSet_le measurable_const (hBCX.div hD)).inter
    ((measurableSet_le measurable_const (hCAX.div hD)).inter
      (measurableSet_le measurable_const (hABX.div hD)))

private lemma inTriangle_ae_eq_baryIndicator (X : ℂ) :
    (fun p : ℂ × ℂ × ℂ ↦ inTriangle X p.1 p.2.1 p.2.2) =ᵐ[circleProd3]
      (baryNonnegSet X).indicator (1 : ℂ × ℂ × ℂ → ℝ) := by
  filter_upwards [ae_nondegenerate_sidelines_prod X] with p hp
  have hD : cross p.1 p.2.1 p.2.2 ≠ 0 := hp.2.2.2.1
  by_cases hmem : X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)
  · rw [inTriangle_of_mem hmem]
    have hbw : p ∈ baryNonnegSet X := (mem_convexHull_triangle_iff hD).mp hmem
    rw [Set.indicator_of_mem hbw, Pi.one_apply]
  · rw [inTriangle_of_notMem hmem]
    have hbw : p ∉ baryNonnegSet X := fun h ↦ hmem ((mem_convexHull_triangle_iff hD).mpr h)
    rw [Set.indicator_of_notMem hbw]

/-- Integrability of `inTriangle X` on the triple product measure. -/
theorem integrable_inTriangle_prod (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ inTriangle X p.1 p.2.1 p.2.2)
      (circleUniformMeasure.prod (circleUniformMeasure.prod circleUniformMeasure)) := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hm : Measurable ((baryNonnegSet X).indicator (1 : ℂ × ℂ × ℂ → ℝ)) :=
    measurable_const.indicator (measurableSet_baryNonnegSet X)
  exact Integrable.of_bound (hm.aestronglyMeasurable.congr (inTriangle_ae_eq_baryIndicator X).symm)
    1 (Filter.Eventually.of_forall fun p ↦ norm_inTriangle_le_one X p.1 p.2.1 p.2.2)

private lemma measurableSet_clockwise :
    MeasurableSet {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = 1} := by
  have h : {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = 1} =
      {p : ℂ × ℂ × ℂ | cross p.1 p.2.1 p.2.2 ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq]
    rcases le_or_gt (cross p.1 p.2.1 p.2.2) 0 with hle | hgt
    · simp [hle]
    · simp [clockwiseSign_of_pos hgt, not_le_of_gt hgt]
      norm_num
  rw [h]
  exact (isClosed_le continuous_cross_uncurry continuous_const).measurableSet

private lemma measurableSet_counterclockwise :
    MeasurableSet {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = -1} := by
  have h : {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = -1} =
      {p : ℂ × ℂ × ℂ | cross p.1 p.2.1 p.2.2 ≤ 0}ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff]
    rcases le_or_gt (cross p.1 p.2.1 p.2.2) 0 with hle | hgt
    · simp [hle]
      norm_num
    · simp [clockwiseSign_of_pos hgt, not_le_of_gt hgt]
  rw [h]
  exact (isClosed_le continuous_cross_uncurry continuous_const).measurableSet.compl

private lemma triple_integral_eq_prod {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    (∫ A, ∫ B, ∫ C, f A B C
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      ∫ p : ℂ × ℂ × ℂ, f p.1 p.2.1 p.2.2 ∂circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  rw [integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with A hA
  exact (integral_prod _ hA).symm

private lemma triple_integral_swap_BC {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    (∫ A, ∫ B, ∫ C, f A C B
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      ∫ A, ∫ B, ∫ C, f A B C
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with A hA
  rw [← integral_prod_symm _ hA, integral_prod _ hA]

private lemma triple_integral_cycle {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.2.1 p.2.2 p.1) circleProd3) :
    (∫ A, ∫ B, ∫ C, f B C A
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      ∫ A, ∫ B, ∫ C, f A B C
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  rw [triple_integral_eq_prod (f := fun A B C ↦ f B C A) hf, integral_prod_symm _ hf]
  exact integral_prod _ hf.integral_prod_right

private lemma integrable_cycle_triple {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.2.1 p.2.2 p.1) circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  let e : ℂ × ℂ × ℂ ≃ᵐ ℂ × ℂ × ℂ :=
    (MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodAssoc)
  have hmap : Measure.map e circleProd3 = circleProd3 := by
    have hmp : MeasurePreserving e circleProd3 circleProd3 :=
      (measurePreserving_prodAssoc circleUniformMeasure circleUniformMeasure
        circleUniformMeasure).comp Measure.measurePreserving_swap
    exact hmp.map_eq
  have hcomp := (MeasureTheory.integrable_map_equiv e
    (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2)).mp (by rwa [hmap])
  have hfun : (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) ∘ e = fun p ↦ f p.2.1 p.2.2 p.1 := by
    funext ⟨A, B, C⟩; rfl
  rwa [hfun] at hcomp

private lemma integrable_swap_BC_triple {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.2 p.2.1) circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  let e : ℂ × ℂ × ℂ ≃ᵐ ℂ × ℂ × ℂ :=
    (MeasurableEquiv.refl ℂ).prodCongr MeasurableEquiv.prodComm
  have hmap : Measure.map e circleProd3 = circleProd3 :=
    ((MeasurePreserving.id circleUniformMeasure).prod Measure.measurePreserving_swap).map_eq
  have hcomp := (MeasureTheory.integrable_map_equiv e
    (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2)).mp (by rwa [hmap])
  have hfun : (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) ∘ e = fun p ↦ f p.1 p.2.2 p.2.1 := by
    funext ⟨A, B, C⟩; rfl
  rwa [hfun] at hcomp

private lemma triple_integral_swap_AB {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    (∫ A, ∫ B, ∫ C, f B A C
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      ∫ A, ∫ B, ∫ C, f A B C
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
  have hBC := integrable_swap_BC_triple hf
  have hcyc := integrable_cycle_triple (f := fun A B C ↦ f A C B) hBC
  calc
    (∫ A, ∫ B, ∫ C, f B A C
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure)
      = ∫ A, ∫ B, ∫ C, f A C B
          ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
        triple_integral_cycle (f := fun A B C ↦ f A C B) hcyc
    _ = ∫ A, ∫ B, ∫ C, f A B C
          ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
        triple_integral_swap_BC hf

/-- The triple integral `triangleProb X` equals the product probability measure of the event
$\{ (A, B, C) \mid X \in \mathrm{convexHull}_{\mathbb{R}} \{A, B, C\} \}$. -/
theorem triangleProb_eq_measure (X : ℂ) :
    triangleProb X =
      ((circleUniformMeasure.prod (circleUniformMeasure.prod circleUniformMeasure))
        {p : ℂ × ℂ × ℂ | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}).toReal := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  let S : Set (ℂ × ℂ × ℂ) := {p | X ∈ convexHull ℝ ({p.1, p.2.1, p.2.2} : Set ℂ)}
  have hnull : circleProd3 {p : ℂ × ℂ × ℂ | cross p.1 p.2.1 p.2.2 = 0} = 0 := by
    have hAE := ae_nondegenerate_sidelines_prod X
    rw [ae_iff] at hAE
    refine measure_mono_null ?_ hAE
    intro p hp h
    exact h.2.2.2.1 hp
  have hSS' : S =ᵐ[circleProd3] baryNonnegSet X := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun p ⟨hpS, hpS'⟩ ↦ ?_) hnull
      by_contra hD
      exact hpS' ((mem_convexHull_triangle_iff hD).mp hpS)
    · refine measure_mono_null (fun p ⟨hpS', hpS⟩ ↦ ?_) hnull
      by_contra hD
      exact hpS ((mem_convexHull_triangle_iff hD).mpr hpS')
  calc
    triangleProb X
      = ∫ p : ℂ × ℂ × ℂ, inTriangle X p.1 p.2.1 p.2.2 ∂circleProd3 :=
        triple_integral_eq_prod (integrable_inTriangle_prod X)
    _ = ∫ p : ℂ × ℂ × ℂ, (baryNonnegSet X).indicator (1 : ℂ × ℂ × ℂ → ℝ) p ∂circleProd3 :=
        integral_congr_ae (inTriangle_ae_eq_baryIndicator X)
    _ = (circleProd3 (baryNonnegSet X)).toReal := by
        rw [integral_indicator_one (measurableSet_baryNonnegSet X), Measure.real_def]
    _ = (circleProd3 S).toReal := by
        rw [measure_congr hSS']

/-! ### Calculus of conditions -/

private lemma clockwiseSign_eq_one_or_neg_one (A B C : ℂ) :
    clockwiseSign A B C = 1 ∨ clockwiseSign A B C = -1 := by
  rcases le_or_gt (cross A B C) 0 with hle | hgt
  · exact Or.inl (clockwiseSign_of_le_zero hle)
  · exact Or.inr (clockwiseSign_of_pos hgt)

private lemma integrable_clockwise_ite {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦
        if clockwiseSign p.1 p.2.1 p.2.2 = 1 then f p.1 p.2.1 p.2.2 else 0) circleProd3 := by
  have hfun : (fun p : ℂ × ℂ × ℂ ↦
      if clockwiseSign p.1 p.2.1 p.2.2 = 1 then f p.1 p.2.1 p.2.2 else 0) =
      Set.indicator {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = 1}
        (fun p ↦ f p.1 p.2.1 p.2.2) := by
    funext p; simp [Set.indicator]
  rw [hfun]
  exact hf.indicator measurableSet_clockwise

private lemma integrable_counterclockwise_ite {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦
        if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0) circleProd3 := by
  have hfun : (fun p : ℂ × ℂ × ℂ ↦
      if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0) =
      Set.indicator {p : ℂ × ℂ × ℂ | clockwiseSign p.1 p.2.1 p.2.2 = -1}
        (fun p ↦ f p.1 p.2.1 p.2.2) := by
    funext p; simp [Set.indicator]
  rw [hfun]
  exact hf.indicator measurableSet_counterclockwise

/-- Any integrable function symmetric in its first two vertices integrates to twice its integral
over clockwise-oriented triangles. -/
private lemma triple_integral_eq_two_mul_clockwise_of_swap {f : ℂ → ℂ → ℂ → ℝ}
    (hf : Integrable (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) circleProd3)
    (hswap : ∀ A B C, f B A C = f A B C) :
    (∫ A, ∫ B, ∫ C, f A B C
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      2 * clockwiseIntegral f := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hcw := integrable_clockwise_ite hf
  have hccw := integrable_counterclockwise_ite hf
  have hsplit : (fun p : ℂ × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2) =
      (fun p ↦ (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then f p.1 p.2.1 p.2.2 else 0) +
        (if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0)) := by
    funext p
    rcases clockwiseSign_eq_one_or_neg_one p.1 p.2.1 p.2.2 with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hccw_eq : (∫ p : ℂ × ℂ × ℂ,
      (if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0) ∂circleProd3) =
      clockwiseIntegral f := by
    have hae : (fun p : ℂ × ℂ × ℂ ↦
        if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0) =ᵐ[circleProd3]
        fun p : ℂ × ℂ × ℂ ↦
          if clockwiseSign p.2.1 p.1 p.2.2 = 1 then f p.2.1 p.1 p.2.2 else 0 := by
      filter_upwards [ae_nondegenerate_sidelines_prod 0] with p hp
      have hsw := clockwiseSign_swap_left hp.2.2.2.1
      rw [hswap p.1 p.2.1 p.2.2]
      have hiff : clockwiseSign p.1 p.2.1 p.2.2 = -1 ↔ clockwiseSign p.2.1 p.1 p.2.2 = 1 := by
        rw [hsw]; constructor <;> intro h <;> linarith
      by_cases h : clockwiseSign p.1 p.2.1 p.2.2 = -1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (hiff.mp h)))]
      · rw [ite_eq_right_iff.mpr (fun hp' ↦ False.elim (h hp')),
          ite_eq_right_iff.mpr (fun hp' ↦ False.elim (h (hiff.mpr hp')))]
    have hsw_int : Integrable (fun p : ℂ × ℂ × ℂ ↦
        if clockwiseSign p.2.1 p.1 p.2.2 = 1 then f p.2.1 p.1 p.2.2 else 0) circleProd3 :=
      hccw.congr hae
    rw [integral_congr_ae hae,
      ← triple_integral_eq_prod
        (f := fun A B C ↦ if clockwiseSign B A C = 1 then f B A C else 0) hsw_int,
      triple_integral_swap_AB (f := fun A B C ↦ if clockwiseSign A B C = 1 then f A B C else 0) hcw]
    rfl
  calc
    (∫ A, ∫ B, ∫ C, f A B C
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure)
      = ∫ p : ℂ × ℂ × ℂ, f p.1 p.2.1 p.2.2 ∂circleProd3 := triple_integral_eq_prod hf
    _ = ∫ p : ℂ × ℂ × ℂ,
          ((if clockwiseSign p.1 p.2.1 p.2.2 = 1 then f p.1 p.2.1 p.2.2 else 0) +
           (if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0)) ∂circleProd3 := by
        rw [hsplit]
    _ = (∫ p : ℂ × ℂ × ℂ,
          (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then f p.1 p.2.1 p.2.2 else 0) ∂circleProd3) +
        (∫ p : ℂ × ℂ × ℂ,
          (if clockwiseSign p.1 p.2.1 p.2.2 = -1 then f p.1 p.2.1 p.2.2 else 0) ∂circleProd3) :=
        integral_add hcw hccw
    _ = clockwiseIntegral f + clockwiseIntegral f := by
        rw [← triple_integral_eq_prod
          (f := fun A B C ↦ if clockwiseSign A B C = 1 then f A B C else 0) hcw, hccw_eq]
        rfl
    _ = 2 * clockwiseIntegral f := by ring

/-- Reduction of `triangleProb X` to clockwise-oriented triangles:
$P(X) = 2 \int_{\widehat{ABC} = 1} [X \in ABC]$. -/
theorem triangleProb_eq_two_mul_clockwise (X : ℂ) :
    triangleProb X = 2 * clockwiseIntegral (fun A B C ↦ inTriangle X A B C) :=
  triple_integral_eq_two_mul_clockwise_of_swap (integrable_inTriangle_prod X)
    (fun A B C ↦ inTriangle_swap_left X A B C)

/-- Half of all random inscribed triangles are oriented clockwise:
$\int_{\widehat{ABC} = 1} 1 = \frac{1}{2}$. -/
theorem clockwiseIntegral_one :
    clockwiseIntegral (fun _ _ _ ↦ (1 : ℝ)) = 1 / 2 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have h := triple_integral_eq_two_mul_clockwise_of_swap
    (f := fun _ _ _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) (fun _ _ _ ↦ rfl)
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private lemma integrable_rightSign_AB (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.1 p.2.1) circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hm : Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.1 p.2.1) :=
    measurable_rightSign_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ norm_rightSign_le_one X p.1 p.2.1)

private lemma integrable_rightSign_BC (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.2.1 p.2.2) circleProd3 :=
  integrable_cycle_triple (f := fun A B _ ↦ rightSign X A B) (integrable_rightSign_AB X)

private lemma integrable_rightSign_CA (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.2.2 p.1) circleProd3 :=
  integrable_cycle_triple (f := fun _ B C ↦ rightSign X B C) (integrable_rightSign_BC X)

/-- For $X$ in the closed unit disk ($\|X\| \le 1$),
$P(X) = 3 \int_{\widehat{ABC} = 1} \mathcal{R}(X, \overrightarrow{AB}) - \frac{1}{2}$. -/
theorem triangleProb_eq_three_mul_clockwise_rightSign {X : ℂ} (hX : ‖X‖ ≤ 1) :
    triangleProb X = 3 * clockwiseIntegral (fun A B _ ↦ rightSign X A B) - 1 / 2 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hI_in := integrable_clockwise_ite (integrable_inTriangle_prod X)
  have hI_AB := integrable_clockwise_ite (f := fun A B _ ↦ rightSign X A B)
    (integrable_rightSign_AB X)
  have hI_BC := integrable_clockwise_ite (f := fun _ B C ↦ rightSign X B C)
    (integrable_rightSign_BC X)
  have hI_CA := integrable_clockwise_ite (f := fun A _ C ↦ rightSign X C A)
    (integrable_rightSign_CA X)
  have hI_one := integrable_clockwise_ite (f := fun _ _ _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
  have hae : (fun p : ℂ × ℂ × ℂ ↦
      if clockwiseSign p.1 p.2.1 p.2.2 = 1 then 2 * inTriangle X p.1 p.2.1 p.2.2 else 0)
      =ᵐ[circleProd3]
      fun p : ℂ × ℂ × ℂ ↦
        (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.1 p.2.1 else 0) +
        (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.2.1 p.2.2 else 0) +
        (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.2.2 p.1 else 0) -
        (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then (1 : ℝ) else 0) := by
    filter_upwards [ae_nondegenerate_sidelines_prod X] with p hp
    rcases hp with ⟨hA, hB, hC, hD, hABX, hBCX, hCAX⟩
    by_cases hcw : clockwiseSign p.1 p.2.1 p.2.2 = 1
    · have hrel := relation_one hA hB hC hX hD hABX hBCX hCAX
      rw [hcw, mul_one] at hrel
      simp only [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcw))]
      linarith
    · simp only [ite_eq_right_iff.mpr (fun hp' ↦ False.elim (hcw hp'))]
      ring
  have hcyc1 : clockwiseIntegral (fun _ B C ↦ rightSign X B C) =
      clockwiseIntegral (fun A B _ ↦ rightSign X A B) := by
    dsimp only [clockwiseIntegral]
    calc
      (∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then rightSign X B C else 0)
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure)
        = ∫ A, ∫ B, ∫ C, (if clockwiseSign B C A = 1 then rightSign X B C else 0)
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
          congr 1; funext A; congr 1; funext B; congr 1; funext C
          simp only [clockwiseSign_cycle]
      _ = ∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then rightSign X A B else 0)
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
          triple_integral_cycle (f := fun A B C ↦
            if clockwiseSign A B C = 1 then rightSign X A B else 0)
            (integrable_cycle_triple (f := fun A B C ↦
              if clockwiseSign A B C = 1 then rightSign X A B else 0) hI_AB)
  have hcyc2 : clockwiseIntegral (fun A _ C ↦ rightSign X C A) =
      clockwiseIntegral (fun A B _ ↦ rightSign X A B) := by
    dsimp only [clockwiseIntegral]
    calc
      (∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then rightSign X C A else 0)
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure)
        = ∫ A, ∫ B, ∫ C, (if clockwiseSign B C A = 1 then rightSign X C A else 0)
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
          congr 1; funext A; congr 1; funext B; congr 1; funext C
          simp only [clockwiseSign_cycle]
      _ = ∫ A, ∫ B, ∫ C, (if clockwiseSign A B C = 1 then rightSign X B C else 0)
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
          triple_integral_cycle (f := fun A B C ↦
            if clockwiseSign A B C = 1 then rightSign X B C else 0)
            (integrable_cycle_triple (f := fun A B C ↦
              if clockwiseSign A B C = 1 then rightSign X B C else 0) hI_BC)
      _ = _ := hcyc1
  have h2mul : 2 * clockwiseIntegral (fun A B C ↦ inTriangle X A B C) =
      ∫ p : ℂ × ℂ × ℂ,
        (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then 2 * inTriangle X p.1 p.2.1 p.2.2 else 0)
        ∂circleProd3 := by
    rw [clockwiseIntegral,
      triple_integral_eq_prod
        (f := fun A B C ↦ if clockwiseSign A B C = 1 then inTriangle X A B C else 0) hI_in,
      ← integral_const_mul]
    congr 1; funext p; split_ifs <;> ring
  have h12 : Integrable (fun p : ℂ × ℂ × ℂ ↦
      (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.1 p.2.1 else 0) +
      (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.2.1 p.2.2 else 0)) circleProd3 :=
    hI_AB.add hI_BC
  have h123 : Integrable (fun p : ℂ × ℂ × ℂ ↦
      ((if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.1 p.2.1 else 0) +
      (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.2.1 p.2.2 else 0)) +
      (if clockwiseSign p.1 p.2.1 p.2.2 = 1 then rightSign X p.2.2 p.1 else 0)) circleProd3 :=
    h12.add hI_CA
  rw [triangleProb_eq_two_mul_clockwise X, h2mul, integral_congr_ae hae,
    integral_sub h123 hI_one, integral_add h12 hI_CA, integral_add hI_AB hI_BC,
    ← triple_integral_eq_prod
      (f := fun A B C ↦ if clockwiseSign A B C = 1 then rightSign X A B else 0) hI_AB,
    ← triple_integral_eq_prod
      (f := fun A B C ↦ if clockwiseSign A B C = 1 then rightSign X B C else 0) hI_BC,
    ← triple_integral_eq_prod
      (f := fun A B C ↦ if clockwiseSign A B C = 1 then rightSign X C A else 0) hI_CA,
    ← triple_integral_eq_prod
      (f := fun A B C ↦ if clockwiseSign A B C = 1 then (1 : ℝ) else 0) hI_one]
  change clockwiseIntegral (fun A B _ ↦ rightSign X A B) +
      clockwiseIntegral (fun _ B C ↦ rightSign X B C) +
      clockwiseIntegral (fun A _ C ↦ rightSign X C A) -
      clockwiseIntegral (fun _ _ _ ↦ (1 : ℝ)) = _
  rw [hcyc1, hcyc2, clockwiseIntegral_one]
  ring

/-- Extending the domain of the clockwise integral of $\mathcal{R}(X, \overrightarrow{AB})$ to all
triangles via $\widehat{ABC} = \mathcal{R}(C, \overrightarrow{AB})$. -/
theorem clockwise_rightSign_eq_full_integral (X : ℂ) :
    clockwiseIntegral (fun A B _ ↦ rightSign X A B) =
      ∫ A, ∫ B, ∫ C, rightSign X A B * ((1 + rightSign C A B) / 2)
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := by
  unfold clockwiseIntegral
  congr 1; funext A; congr 1; funext B; congr 1; funext C
  rw [← relation_two A B C]
  rcases clockwiseSign_eq_one_or_neg_one A B C with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- The full triple integral of $\mathcal{R}(X, \overrightarrow{AB})$ vanishes by swapping $A$ and
$B$. -/
theorem integral_rightSign_eq_zero (X : ℂ) :
    (∫ A, ∫ B, ∫ _C, rightSign X A B
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) = 0 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hf := integrable_rightSign_AB X
  have hsw : Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.2.1 p.1) circleProd3 := by
    have hBC := integrable_swap_BC_triple (f := fun A B _ ↦ rightSign X A B) hf
    exact integrable_cycle_triple (f := fun A _ C ↦ rightSign X A C) hBC
  have hneg : (∫ A, ∫ B, ∫ _C, rightSign X B A
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      -(∫ A, ∫ B, ∫ _C, rightSign X A B
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) := by
    rw [triple_integral_eq_prod (f := fun A B _ ↦ rightSign X B A) hsw,
      triple_integral_eq_prod (f := fun A B _ ↦ rightSign X A B) hf, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_nondegenerate_sidelines_prod X] with p hp
    exact rightSign_swap hp.2.2.2.2.1
  have heq : (∫ A, ∫ B, ∫ _C, rightSign X B A
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      ∫ A, ∫ B, ∫ _C, rightSign X A B
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
    triple_integral_swap_AB (f := fun A B _ ↦ rightSign X A B) hf
  linarith

private lemma integrable_rightSign_mul_same_edge (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.1 p.2.1 * rightSign p.2.2 p.1 p.2.1)
      circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hm1 : Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.1 p.2.1) :=
    measurable_rightSign_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hm2 : Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign p.2.2 p.1 p.2.1) :=
    measurable_rightSign_uncurry.comp
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul]
  calc
    ‖rightSign X p.1 p.2.1‖ * ‖rightSign p.2.2 p.1 p.2.1‖ ≤ 1 * 1 :=
      mul_le_mul (norm_rightSign_le_one _ _ _) (norm_rightSign_le_one _ _ _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_rightSign_mul_ray (X : ℂ) :
    Integrable (fun p : ℂ × ℂ × ℂ ↦ rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2)
      circleProd3 := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hm1 : Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign p.1 X p.2.2) :=
    measurable_rightSign_uncurry.comp
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  have hm2 : Measurable (fun p : ℂ × ℂ × ℂ ↦ rightSign p.2.1 X p.2.2) :=
    measurable_rightSign_uncurry.comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul]
  calc
    ‖rightSign p.1 X p.2.2‖ * ‖rightSign p.2.1 X p.2.2‖ ≤ 1 * 1 :=
      mul_le_mul (norm_rightSign_le_one _ _ _) (norm_rightSign_le_one _ _ _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- For $X$ in the closed unit disk ($\|X\| \le 1$),
$\int_{ABC} \mathcal{R}(X, \overrightarrow{AB}) \mathcal{R}(C, \overrightarrow{AB}) =
2 P(X) + \int_C \left(\int_A \mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu$. -/
theorem integral_rightSign_mul_eq {X : ℂ} (hX : ‖X‖ ≤ 1) :
    (∫ A, ∫ B, ∫ C, rightSign X A B * rightSign C A B
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) =
      2 * triangleProb X +
        ∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hI_lhs := integrable_rightSign_mul_same_edge X
  have hI_tri := (integrable_inTriangle_prod X).const_mul (2 : ℝ)
  have hI_ray := integrable_rightSign_mul_ray X
  have hae : (fun p : ℂ × ℂ × ℂ ↦ rightSign X p.1 p.2.1 * rightSign p.2.2 p.1 p.2.1)
      =ᵐ[circleProd3]
      fun p : ℂ × ℂ × ℂ ↦
        2 * inTriangle X p.1 p.2.1 p.2.2 + rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2 := by
    filter_upwards [ae_nondegenerate_sidelines_prod X] with p hp
    rcases hp with ⟨hA, hB, hC, hD, hABX, hBCX, hCAX⟩
    have hrel := relation_three hA hB hC hX hD hABX hBCX hCAX
    linarith
  have hray_sq : (∫ p : ℂ × ℂ × ℂ, rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2 ∂circleProd3) =
      ∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure := by
    have hcyc1 := integrable_cycle_triple (f := fun A B C ↦ rightSign A X C * rightSign B X C)
      hI_ray
    have hcyc2 := integrable_cycle_triple (f := fun A B C ↦ rightSign B X A * rightSign C X A)
      hcyc1
    calc
      (∫ p : ℂ × ℂ × ℂ, rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2 ∂circleProd3)
        = ∫ A, ∫ B, ∫ C, rightSign A X C * rightSign B X C
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
          (triple_integral_eq_prod (f := fun A B C ↦ rightSign A X C * rightSign B X C) hI_ray).symm
      _ = ∫ A, ∫ B, ∫ C, rightSign C X B * rightSign A X B
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
          triple_integral_cycle (f := fun A B C ↦ rightSign C X B * rightSign A X B) hI_ray
      _ = ∫ A, ∫ B, ∫ C, rightSign B X A * rightSign C X A
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure :=
          triple_integral_cycle (f := fun A B C ↦ rightSign B X A * rightSign C X A) hcyc2
      _ = ∫ C, ∫ A, ∫ B, rightSign A X C * rightSign B X C
            ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure := rfl
      _ = ∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure := by
          congr 1; funext C
          have hinner : (fun A : ℂ ↦ ∫ B, rightSign A X C * rightSign B X C ∂circleUniformMeasure) =
              fun A : ℂ ↦ rightSign A X C * (∫ B, rightSign B X C ∂circleUniformMeasure) := by
            funext A
            exact integral_const_mul (rightSign A X C) (fun B ↦ rightSign B X C)
          rw [hinner, integral_mul_const, sq]
  calc
    (∫ A, ∫ B, ∫ C, rightSign X A B * rightSign C A B
      ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure)
      = ∫ p : ℂ × ℂ × ℂ, rightSign X p.1 p.2.1 * rightSign p.2.2 p.1 p.2.1 ∂circleProd3 :=
        triple_integral_eq_prod (f := fun A B C ↦ rightSign X A B * rightSign C A B) hI_lhs
    _ = ∫ p : ℂ × ℂ × ℂ,
          (2 * inTriangle X p.1 p.2.1 p.2.2 +
            rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2) ∂circleProd3 :=
        integral_congr_ae hae
    _ = (∫ p : ℂ × ℂ × ℂ, 2 * inTriangle X p.1 p.2.1 p.2.2 ∂circleProd3) +
        (∫ p : ℂ × ℂ × ℂ, rightSign p.1 X p.2.2 * rightSign p.2.1 X p.2.2 ∂circleProd3) :=
        integral_add hI_tri hI_ray
    _ = 2 * triangleProb X +
          ∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure := by
        rw [integral_const_mul, ← triple_integral_eq_prod (integrable_inTriangle_prod X),
          hray_sq]
        rfl

/-- Linear equation for $P(X)$ when $\|X\| \le 1$:
$P(X) = -\frac{1}{2} + \frac{3}{2} \int_C \left(\int_A
\mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu + 3 P(X)$. -/
theorem triangleProb_linear_eq {X : ℂ} (hX : ‖X‖ ≤ 1) :
    triangleProb X =
      -1 / 2 +
        (3 / 2) * (∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure) +
        3 * triangleProb X := by
  have : IsProbabilityMeasure circleUniformMeasure := isProbabilityMeasure_circleUniformMeasure
  have hI_AB := (integrable_rightSign_AB X).const_mul (1 / 2 : ℝ)
  have hI_prod := (integrable_rightSign_mul_same_edge X).const_mul (1 / 2 : ℝ)
  have hsplit : (fun p : ℂ × ℂ × ℂ ↦
      rightSign X p.1 p.2.1 * ((1 + rightSign p.2.2 p.1 p.2.1) / 2)) =
      fun p : ℂ × ℂ × ℂ ↦
        (1 / 2 : ℝ) * rightSign X p.1 p.2.1 +
          (1 / 2 : ℝ) * (rightSign X p.1 p.2.1 * rightSign p.2.2 p.1 p.2.1) := by
    funext p; ring
  have hcw : clockwiseIntegral (fun A B _ ↦ rightSign X A B) =
      (1 / 2 : ℝ) * (∫ A, ∫ B, ∫ C, rightSign X A B * rightSign C A B
        ∂circleUniformMeasure ∂circleUniformMeasure ∂circleUniformMeasure) := by
    rw [clockwise_rightSign_eq_full_integral X]
    have hI_comb : Integrable (fun p : ℂ × ℂ × ℂ ↦
        rightSign X p.1 p.2.1 * ((1 + rightSign p.2.2 p.1 p.2.1) / 2)) circleProd3 := by
      rw [hsplit]
      exact hI_AB.add hI_prod
    rw [triple_integral_eq_prod
        (f := fun A B C ↦ rightSign X A B * ((1 + rightSign C A B) / 2)) hI_comb,
      hsplit, integral_add hI_AB hI_prod, integral_const_mul, integral_const_mul,
      ← triple_integral_eq_prod (f := fun A B _ ↦ rightSign X A B) (integrable_rightSign_AB X),
      ← triple_integral_eq_prod (f := fun A B C ↦ rightSign X A B * rightSign C A B)
        (integrable_rightSign_mul_same_edge X),
      integral_rightSign_eq_zero X]
    ring
  conv_lhs =>
    rw [triangleProb_eq_three_mul_clockwise_rightSign hX, hcw, integral_rightSign_mul_eq hX]
  ring

/-- Reduced integral formula for $P(X)$ when $\|X\| \le 1$:
$P(X) = \frac{1}{4} - \frac{3}{4} \int_C \left(\int_A
\mathcal{R}(A, \overrightarrow{XC})\,d\mu\right)^2 d\mu$. -/
theorem triangleProb_eq_quarter_sub_integral_sq {X : ℂ} (hX : ‖X‖ ≤ 1) :
    triangleProb X =
      1 / 4 -
        (3 / 4) * ∫ C, (∫ A, rightSign A X C ∂circleUniformMeasure) ^ 2 ∂circleUniformMeasure := by
  have hlin := triangleProb_linear_eq hX
  linarith

/-! ### Rotation invariance of `circleUniformMeasure` and `triangleProb` -/

/-- The uniform probability measure on the unit circle is invariant under rotation by any angle
$\theta \in \mathbb{R}$. -/
theorem circleUniformMeasure_map_rot (θ : ℝ) :
    Measure.map (fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z) circleUniformMeasure =
      circleUniformMeasure := by
  have hrot_meas : Measurable (fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z) :=
    measurable_const.mul measurable_id
  have hcomp : (fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z) ∘ circleMap 0 1 =
      fun φ : ℝ ↦ circleMap 0 1 (φ + θ) := by
    funext φ
    simp only [Function.comp_apply, circleMap_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  ext s hs
  rw [Measure.map_apply hrot_meas hs, circleUniformMeasure,
    Measure.map_apply continuous_circleMap_unit.measurable (hrot_meas hs),
    Measure.map_apply continuous_circleMap_unit.measurable hs]
  have hpre : (circleMap 0 1) ⁻¹' ((fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z) ⁻¹' s) =
      (fun φ : ℝ ↦ circleMap 0 1 (φ + θ)) ⁻¹' s := by
    rw [← Set.preimage_comp, hcomp]
  rw [hpre]
  simp only [unitCircleProbMeasure, smul_apply, smul_eq_mul]
  congr 1
  have hmeas_shift : MeasurableSet ((fun φ : ℝ ↦ circleMap 0 1 (φ + θ)) ⁻¹' s) :=
    (continuous_circleMap_unit.measurable.comp (measurable_id.add measurable_const)) hs
  have hmeas_base : MeasurableSet ((circleMap 0 1) ⁻¹' s) :=
    continuous_circleMap_unit.measurable hs
  have hvol_lt : volume.restrict (Ioc 0 (2 * Real.pi)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  have hfin1 : volume.restrict (Ioc 0 (2 * Real.pi)) ((fun φ : ℝ ↦ circleMap 0 1 (φ + θ)) ⁻¹' s) ≠
      ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hvol_lt)
  have hfin2 : volume.restrict (Ioc 0 (2 * Real.pi)) ((circleMap 0 1) ⁻¹' s) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hvol_lt)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let g : ℝ → ℝ := fun φ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (circleMap 0 1 φ)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ
    simp only [g, periodic_circleMap 0 1 φ]
  have h1 : (volume.restrict (Ioc 0 (2 * Real.pi))
      ((fun φ : ℝ ↦ circleMap 0 1 (φ + θ)) ⁻¹' s)).toReal =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ + θ) := by
    rw [intervalIntegral.integral_of_le hpi, ← Measure.real_def,
      ← integral_indicator_one hmeas_shift]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    by_cases h : circleMap 0 1 (φ + θ) ∈ s <;> simp [g, Set.indicator, h]
  have h2 : (volume.restrict (Ioc 0 (2 * Real.pi)) ((circleMap 0 1) ⁻¹' s)).toReal =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    rw [intervalIntegral.integral_of_le hpi, ← Measure.real_def,
      ← integral_indicator_one hmeas_base]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
    by_cases h : circleMap 0 1 φ ∈ s <;> simp [g, Set.indicator, h]
  rw [h1, h2, intervalIntegral.integral_comp_add_right g θ, zero_add]
  simpa [add_comm] using hper.intervalIntegral_add_eq θ 0

/-- Rotation by $\theta$ as a measurable equivalence of $\mathbb{C}$. -/
private noncomputable def rotMeasurableEquiv (θ : ℝ) : ℂ ≃ᵐ ℂ where
  toFun := fun z ↦ Complex.exp (θ * Complex.I) * z
  invFun := fun z ↦ Complex.exp ((-θ : ℝ) * Complex.I) * z
  left_inv := fun z ↦ by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  right_inv := fun z ↦ by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  measurable_toFun := measurable_const.mul measurable_id
  measurable_invFun := measurable_const.mul measurable_id

/-- Rotation invariance of triangle containment `[X ∈ ABC]`. -/
theorem inTriangle_rot (θ : ℝ) (X A B C : ℂ) :
    inTriangle (Complex.exp (θ * Complex.I) * X)
      (Complex.exp (θ * Complex.I) * A)
      (Complex.exp (θ * Complex.I) * B)
      (Complex.exp (θ * Complex.I) * C) = inTriangle X A B C := by
  let u : ℂ := Complex.exp (θ * Complex.I)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  let L : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      map_add' := fun z w ↦ mul_add u z w
      map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
      invFun := fun z ↦ u⁻¹ * z
      left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] }
  have himg : (L.toLinearMap : ℂ → ℂ) '' ({A, B, C} : Set ℂ) = {u * A, u * B, u * C} := by
    ext z
    simp [L]
  have hiff : u * X ∈ convexHull ℝ ({u * A, u * B, u * C} : Set ℂ) ↔
      X ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
    rw [← himg, ← LinearMap.image_convexHull L.toLinearMap]
    constructor
    · rintro ⟨Y, hY, hLY⟩
      have hYX : Y = X := L.injective hLY
      rwa [← hYX]
    · intro hX
      exact ⟨X, hX, rfl⟩
  by_cases hmem : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)
  · rw [inTriangle_of_mem hmem, inTriangle_of_mem (hiff.mpr hmem)]
  · rw [inTriangle_of_notMem hmem, inTriangle_of_notMem (fun h ↦ hmem (hiff.mp h))]

/-- `triangleProb` is invariant under rotation around the origin. -/
theorem triangleProb_rot (θ : ℝ) (X : ℂ) :
    triangleProb (Complex.exp (θ * Complex.I) * X) = triangleProb X := by
  have hstep : ∀ f : ℂ → ℝ,
      (∫ z, f (Complex.exp (θ * Complex.I) * z) ∂circleUniformMeasure) =
        ∫ z, f z ∂circleUniformMeasure := by
    intro f
    have hmap := circleUniformMeasure_map_rot θ
    have heq :=
      MeasureTheory.integral_map_equiv (rotMeasurableEquiv θ) (μ := circleUniformMeasure) f
    change ∫ y, f y ∂Measure.map (fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z)
        circleUniformMeasure =
      ∫ x, f (Complex.exp (θ * Complex.I) * x) ∂circleUniformMeasure at heq
    rw [hmap] at heq
    exact heq.symm
  unfold triangleProb
  rw [← hstep (fun A ↦ ∫ B, ∫ C, inTriangle (Complex.exp (θ * Complex.I) * X) A B C
    ∂circleUniformMeasure ∂circleUniformMeasure)]
  congr 1; funext A
  rw [← hstep (fun B ↦ ∫ C, inTriangle (Complex.exp (θ * Complex.I) * X)
    (Complex.exp (θ * Complex.I) * A) B C ∂circleUniformMeasure)]
  congr 1; funext B
  rw [← hstep (fun C ↦ inTriangle (Complex.exp (θ * Complex.I) * X)
    (Complex.exp (θ * Complex.I) * A) (Complex.exp (θ * Complex.I) * B) C)]
  congr 1; funext C
  exact inTriangle_rot θ X A B C

/-- Radial symmetry of `triangleProb`: $P(X)$ depends only on the radius $\|X\|$. -/
theorem triangleProb_eq_norm (X : ℂ) :
    triangleProb X = triangleProb (‖X‖ : ℂ) := by
  have hrot := triangleProb_rot (-Complex.arg X) X
  have hmul : Complex.exp (((-Complex.arg X : ℝ) : ℂ) * Complex.I) * X = (‖X‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I X]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  rw [hmul] at hrot
  exact hrot.symm

end Papers.arxiv_2601_02929
