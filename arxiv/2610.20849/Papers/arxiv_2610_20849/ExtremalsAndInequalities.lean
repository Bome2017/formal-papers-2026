module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Directional
   Coefficient Inequalities for Strongly Starlike Mappings in Complex Banach Spaces",
   arXiv:2610.20849, https://arxiv.org/abs/2610.20849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20849.SliceReduction
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlikeHankel
public import PaperLib.Analysis.UnivalentFunctions.StarlikeThirdHankel
public import PaperLib.Analysis.UnivalentFunctions.StarlikeFifthCoeff

/-!
# Extremal Mappings and Directional Coefficient Inequalities for Strongly Starlike Maps

Formalizes Sections 4, 5, and 6 (`pra22`–`pra44`) of Das and Sarkar (*Directional Coefficient
Inequalities for Strongly Starlike Mappings in Complex Banach Spaces*, `arXiv:2610.20849`) under
standard Lean axioms:

1. **One-variable ingredients (`pra22`–`pra28`)**: Ma–Minda Fekete–Szegő on Carathéodory
   functions, Cho et al.'s sharp third and second Hankel and Fekete–Szegő bounds on
   $\mathcal{S}^*_\alpha$, Ma–Owa's sharp two-branch fourth coefficient bound, and Ali–Singh's
   two-regime fifth coefficient estimates and separated threshold polynomials.
2. **Explicit Banach-space extremals (`pra42`–`pra44`)**: membership in
   `IsScalarProfileStronglyStarlike`, radial integral representations, and closed-form directional
   coefficients $A_2, A_3, A_4, A_5$ of `symExtremalMapping` ($F_{\mathrm{ext},2}$) and
   `asymExtremalMapping` ($F_{\mathrm{ext},1}$).
3. **Directional coefficient inequalities (`pra29`–`pra41`)**: parameterized three-branch
   Fekete–Szegő inequality $|A_3 - \mu A_2^2|$ (`pra29`–`pra30`), three-branch third-order
   Hankel inequality $|A_2 A_3 - A_4|$ (`pra31`–`pra32`) with threshold continuity and ordering
   (`pra33`), second Hankel $|A_2 A_4 - A_3^2| \le \alpha^2$ (`pra34`–`pra35`), Fekete–Szegő
   $|A_3 - A_2^2| \le \alpha$ (`pra36`–`pra37`), sharp two-branch fourth coefficient bound
   $|A_4|$ (`pra38`–`pra39`), and the two Ali–Singh fifth-coefficient estimates (`pra40`–`pra41`),
   together with all sharp extremal realizations.
-/

public section

namespace Papers.arxiv_2610_20849

open Complex Metric Set PaperLib
open scoped Interval Topology

section PrivateHelpers

private lemma taylorCoeffZero_two_eq (f : ℂ → ℂ) :
    Complex.taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [Complex.taylorCoeffZero_def, Nat.factorial_two]
  norm_num

private lemma directionalCoeff_lifted_of_stronglyStarlike {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsStronglyStarlikeOfOrder α f)
    {u : X} (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) (n : ℕ) :
    directionalCoeff (liftedMapping f T) u T n = Complex.taylorCoeffZero f n :=
  liftedMapping_directionalCoeff_eq hf.isNormalizedAnalytic hu hT n

private lemma mem_ball_of_normingState {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X} {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u)
    {x : X} (hx : x ∈ Metric.ball (0 : X) 1) :
    T x ∈ Metric.ball (0 : ℂ) 1 := by
  have hnormT : ‖T‖ = 1 := (BishopPhelpsBollobas.mem_normingStates_iff.mp hT).1
  rw [mem_ball_zero_iff] at hx ⊢
  calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = ‖x‖ := by rw [hnormT, one_mul]
    _ < 1 := hx

private lemma lifted_radial_integral_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {x : X}
    (hx : x ∈ Metric.ball (0 : X) 1) :
    liftedMapping (Complex.stronglyStarlikeIntegralKernel p α) T x =
      Complex.exp (∫ t in (0 : ℝ)..1,
        T x * dslope (fun w : ℂ ↦ p w ^ (α : ℂ)) 0 ((t : ℂ) * T x)) • x := by
  have hf_ss := Complex.isStronglyStarlikeOfOrder_stronglyStarlikeIntegralKernel hα₀ hα₁ hp
  have hf_norm := hf_ss.isNormalizedAnalytic
  have hz : T x ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_normingState hT hx
  rw [liftedMapping_apply, liftingProfile_apply]
  by_cases hz0 : T x = 0
  · rw [hz0, hf_norm.dslope_zero]
    simp
  · rw [hf_norm.dslope_eq_div hz0,
      Complex.stronglyStarlikeIntegralKernel_eq_radial_integral hp α hz,
      mul_div_cancel_left₀ _ hz0]

private lemma radial_dslope_integral_eq_explicit {p : ℂ → ℂ} (hp0 : p 0 = 1) (α : ℝ) (z : ℂ) :
    (∫ t in (0 : ℝ)..1, z * dslope (fun w : ℂ ↦ p w ^ (α : ℂ)) 0 ((t : ℂ) * z)) =
      ∫ t in (0 : ℝ)..1, (p ((t : ℂ) * z) ^ (α : ℂ) - 1) / (t : ℂ) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  by_cases hz0 : z = 0
  · subst hz0
    simp [hp0]
  · have htz : (t : ℂ) * z ≠ 0 := mul_ne_zero ht0 hz0
    rw [dslope_of_ne _ htz, slope_def_field, sub_zero, hp0, Complex.one_cpow]
    field_simp [ht0, hz0]

private lemma strictMonoOn_aliSinghPolyOne_Ioc :
    StrictMonoOn (fun α : ℝ ↦ 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9)
      (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun α hα ↦ ?_
  rw [interior_Icc] at hα
  have hder :
      HasDerivAt (fun x : ℝ ↦ 228 * x ^ 4 - 194 * x ^ 3 + 2 * x ^ 2 + 39 * x - 9)
        (912 * α ^ 3 - 582 * α ^ 2 + 4 * α + 39) α := by
    exact ((((((hasDerivAt_pow 4 α).const_mul 228).sub
      ((hasDerivAt_pow 3 α).const_mul 194)).add
      ((hasDerivAt_pow 2 α).const_mul 2)).add
      ((hasDerivAt_id α).const_mul 39)).sub_const 9).congr_deriv (by ring)
  rw [hder.deriv]
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  nlinarith [sq_nonneg (α - 5 / 12 : ℝ), sq_nonneg α]

private lemma strictMonoOn_aliSinghPolyTwo_Ioc :
    StrictMonoOn (fun α : ℝ ↦ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9) (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun α _ ↦ ?_
  have hder :
      HasDerivAt (fun x : ℝ ↦ 76 * x ^ 3 - 60 * x ^ 2 + 32 * x - 9)
        (228 * α ^ 2 - 120 * α + 32) α := by
    exact (((((hasDerivAt_pow 3 α).const_mul 76).sub
      ((hasDerivAt_pow 2 α).const_mul 60)).add
      ((hasDerivAt_id α).const_mul 32)).sub_const 9).congr_deriv (by ring)
  rw [hder.deriv]
  nlinarith [sq_nonneg (19 * α - 5 : ℝ)]

end PrivateHelpers

/-! ### Section 4: One-Variable Ingredients (`pra22`–`pra28`) -/

section OneVariableIngredients

/-- **Lemma `pra22` (Ma–Minda, 1992)**: For any normalized Carathéodory function `p` and
`μ : ℂ`, `‖c₂ - μ c₁²‖ ≤ 2 * max 1 ‖2 * μ - 1‖`. -/
theorem oneVar_maMinda_feketeSzego {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (μ : ℂ) :
    ‖Complex.taylorCoeffZero p 2 - μ * Complex.taylorCoeffZero p 1 ^ 2‖ ≤
      2 * max 1 ‖2 * μ - 1‖ := by
  rw [taylorCoeffZero_two_eq, Complex.taylorCoeffZero_one]
  exact hp.norm_feketeSzego_le μ

/-- **Lemma `pra23` (Cho et al., 2017, Theorem 2.1)**: For `0 < α ≤ 1` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`,
`‖a₂ a₃ - a₄‖ ≤ Complex.stronglyStarlikeThirdHankelBound α`. -/
theorem oneVar_cho_thirdHankel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
        Complex.taylorCoeffZero f 4‖ ≤ Complex.stronglyStarlikeThirdHankelBound α :=
  hf.norm_taylorCoeff_two_mul_three_sub_four_le hα₀ hα₁

/-- Sharpness of the first branch of `oneVar_cho_thirdHankel` (`0 < α ≤ Complex.choAlphaZero`). -/
theorem oneVar_cho_thirdHankel_sharp_first {α : ℝ} (hα₀ : 0 < α)
    (hα : α ≤ Complex.choAlphaZero) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
          Complex.taylorCoeffZero f 4‖ = 2 * α / 3 :=
  Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_le_choAlphaZero hα₀ hα

/-- Sharpness of the second branch of `oneVar_cho_thirdHankel`
(`Complex.choAlphaZero < α < (2 + √34) / 10`). -/
theorem oneVar_cho_thirdHankel_sharp_second {α : ℝ} (hα₀ : Complex.choAlphaZero < α)
    (hα₁ : α < (2 + Real.sqrt 34) / 10) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
          Complex.taylorCoeffZero f 4‖ =
        (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) :=
  Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_choAlphaZero_lt hα₀ hα₁

/-- Sharpness of the third branch of `oneVar_cho_thirdHankel`
(`(2 + √34) / 10 ≤ α ≤ 1`). -/
theorem oneVar_cho_thirdHankel_sharp_third {α : ℝ} (hα₀ : (2 + Real.sqrt 34) / 10 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
          Complex.taylorCoeffZero f 4‖ = 2 * α * (10 * α ^ 2 - 1) / 9 :=
  Complex.exists_isStronglyStarlikeOfOrder_thirdHankel_eq_of_break_le hα₀ hα₁

/-- Combined sharpness of `oneVar_cho_thirdHankel` across all `0 < α ≤ 1`. -/
theorem oneVar_cho_thirdHankel_sharp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 -
          Complex.taylorCoeffZero f 4‖ = Complex.stronglyStarlikeThirdHankelBound α :=
  Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_two_mul_three_sub_four_eq hα₀ hα₁

/-- **Lemma `pra24` (Cho et al., 2017, Theorem 2.3)**: For `0 < α ≤ 1` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₂ a₄ - a₃²‖ ≤ α²`. -/
theorem oneVar_cho_secondHankel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
        Complex.taylorCoeffZero f 3 ^ 2‖ ≤ α ^ 2 :=
  hf.norm_taylorCoeff_two_mul_four_sub_sq_le hα₀ hα₁

/-- Sharpness of `oneVar_cho_secondHankel` at `Complex.stronglyStarlikeSymExtremal α`. -/
theorem oneVar_cho_secondHankel_sharp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 4 -
          Complex.taylorCoeffZero f 3 ^ 2‖ = α ^ 2 :=
  ⟨Complex.stronglyStarlikeSymExtremal α,
    Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁,
    Complex.norm_taylorCoeff_two_mul_four_sub_sq_stronglyStarlikeSymExtremal α⟩

/-- **Lemma `pra25` (Cho et al., 2017, Theorem 2.5)**: For `0 < α ≤ 1` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₃ - a₂²‖ ≤ α`. -/
theorem oneVar_cho_feketeSzego {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2‖ ≤ α :=
  hf.norm_taylorCoeff_three_sub_sq_le hα₀ hα₁

/-- Sharpness of `oneVar_cho_feketeSzego` at `Complex.stronglyStarlikeSymExtremal α`. -/
theorem oneVar_cho_feketeSzego_sharp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2‖ = α :=
  ⟨Complex.stronglyStarlikeSymExtremal α,
    Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁,
    Complex.norm_taylorCoeff_three_sub_sq_stronglyStarlikeSymExtremal hα₀.le⟩

/-- **Lemma `pra26` (Ma–Owa, 1993)**: For `0 < α ≤ 1` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₄‖ ≤ Complex.stronglyStarlikeFourthCoeffBound α`. -/
theorem oneVar_maOwa_fourthCoeff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 4‖ ≤ Complex.stronglyStarlikeFourthCoeffBound α :=
  hf.norm_taylorCoeff_four_le hα₀ hα₁

/-- Sharpness of the first branch `2 * α / 3` of `oneVar_maOwa_fourthCoeff`. -/
theorem oneVar_maOwa_fourthCoeff_sharp_first {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ Real.sqrt (2 / 17)) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 4‖ = 2 * α / 3 :=
  Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_four_eq_first hα₀ hα₁

/-- Sharpness of the second branch `2 * α * (1 + 17 * α²) / 9` of `oneVar_maOwa_fourthCoeff`. -/
theorem oneVar_maOwa_fourthCoeff_sharp_second {α : ℝ} (hα₀ : Real.sqrt (2 / 17) ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 4‖ = 2 * α * (1 + 17 * α ^ 2) / 9 := by
  have hpos : 0 < α := (Real.sqrt_pos.mpr (by norm_num)).trans_le hα₀
  exact ⟨Complex.stronglyStarlikeAsymExtremal α,
    Complex.isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hpos hα₁,
    Complex.norm_taylorCoeff_four_stronglyStarlikeAsymExtremal hpos.le⟩

/-- Combined sharpness of `oneVar_maOwa_fourthCoeff` across all `0 < α ≤ 1`. -/
theorem oneVar_maOwa_fourthCoeff_sharp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 4‖ = Complex.stronglyStarlikeFourthCoeffBound α := by
  rw [Complex.stronglyStarlikeFourthCoeffBound_def]
  split_ifs with h
  · exact oneVar_maOwa_fourthCoeff_sharp_first hα₀ h
  · exact oneVar_maOwa_fourthCoeff_sharp_second (not_le.mp h).le hα₁

/-- **Lemma `pra27` (Ali–Singh, 1996, first estimate)**: For `0 < α ≤ 1` satisfying
`228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₅‖ ≤ α / 2`. -/
theorem oneVar_aliSingh_fifthCoeff_first {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hpoly : 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 5‖ ≤ α / 2 :=
  hf.norm_taylorCoeff_five_le_of_poly_nonpos hα₀ hα₁ hpoly

/-- **Lemma `pra27` (Ali–Singh, 1996, second estimate)**: For `0 < α ≤ 1` satisfying
`0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9` and
`f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₅‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem oneVar_aliSingh_fifthCoeff_second {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hpoly : 0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 :=
  hf.norm_taylorCoeff_five_le_of_poly_nonneg hα₀ hα₁ hpoly

/-- Sharpness of `oneVar_aliSingh_fifthCoeff_second` at
`Complex.stronglyStarlikeAsymExtremal α`. -/
theorem oneVar_aliSingh_fifthCoeff_second_sharp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ f : ℂ → ℂ, Complex.IsStronglyStarlikeOfOrder α f ∧
      ‖Complex.taylorCoeffZero f 5‖ = α ^ 2 * (7 + 38 * α ^ 2) / 9 :=
  ⟨Complex.stronglyStarlikeAsymExtremal α,
    Complex.isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hα₀ hα₁,
    Complex.norm_taylorCoeff_five_stronglyStarlikeAsymExtremal hα₀.le⟩

/-- **Remark `pra28` (Ali–Singh threshold polynomials)**: Uniqueness, interval location, sign
characterizations, and strict gap `Complex.aliSinghAlphaOne < Complex.aliSinghAlphaTwo` separating
the two regimes of `oneVar_aliSingh_fifthCoeff_first` and `oneVar_aliSingh_fifthCoeff_second`. -/
theorem oneVar_aliSingh_thresholds :
    Complex.aliSinghAlphaOne ∈ Set.Ioc (0 : ℝ) 1 ∧
      228 * Complex.aliSinghAlphaOne ^ 4 - 194 * Complex.aliSinghAlphaOne ^ 3 +
        2 * Complex.aliSinghAlphaOne ^ 2 + 39 * Complex.aliSinghAlphaOne - 9 = 0 ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 = 0 →
          α = Complex.aliSinghAlphaOne) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0 ↔
          α ≤ Complex.aliSinghAlphaOne) ∧
      (7 / 20 : ℝ) < Complex.aliSinghAlphaOne ∧ Complex.aliSinghAlphaOne < 35017 / 100000 ∧
      Complex.aliSinghAlphaTwo ∈ Set.Ioc (0 : ℝ) 1 ∧
      76 * Complex.aliSinghAlphaTwo ^ 3 - 60 * Complex.aliSinghAlphaTwo ^ 2 +
        32 * Complex.aliSinghAlphaTwo - 9 = 0 ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9 = 0 → α = Complex.aliSinghAlphaTwo) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9 ↔ Complex.aliSinghAlphaTwo ≤ α) ∧
      (442 / 1000 : ℝ) < Complex.aliSinghAlphaTwo ∧ Complex.aliSinghAlphaTwo < 443 / 1000 ∧
      Complex.aliSinghAlphaOne < Complex.aliSinghAlphaTwo := by
  refine ⟨Complex.aliSinghAlphaOne_mem_Ioc, Complex.aliSinghAlphaOne_poly, ?_,
    fun α hα ↦ Complex.aliSinghAlphaOne_le_iff hα, Complex.aliSinghAlphaOne_bounds.1,
    Complex.aliSinghAlphaOne_bounds.2, Complex.aliSinghAlphaTwo_mem_Ioc,
    Complex.aliSinghAlphaTwo_poly, ?_, fun α hα ↦ Complex.aliSinghAlphaTwo_ge_iff hα,
    Complex.aliSinghAlphaTwo_bounds.1, Complex.aliSinghAlphaTwo_bounds.2,
    Complex.aliSinghAlphaOne_lt_aliSinghAlphaTwo⟩
  · intro α hα hroot
    refine strictMonoOn_aliSinghPolyOne_Ioc.injOn ⟨hα.1.le, hα.2⟩
      ⟨Complex.aliSinghAlphaOne_mem_Ioc.1.le, Complex.aliSinghAlphaOne_mem_Ioc.2⟩ ?_
    exact hroot.trans Complex.aliSinghAlphaOne_poly.symm
  · intro α hα hroot
    refine strictMonoOn_aliSinghPolyTwo_Ioc.injOn ⟨hα.1.le, hα.2⟩
      ⟨Complex.aliSinghAlphaTwo_mem_Ioc.1.le, Complex.aliSinghAlphaTwo_mem_Ioc.2⟩ ?_
    exact hroot.trans Complex.aliSinghAlphaTwo_poly.symm

/-- **Remark `pra28` (first estimate, threshold form)**: For `0 < α ≤ Complex.aliSinghAlphaOne`
and `f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₅‖ ≤ α / 2`. -/
theorem oneVar_aliSingh_fifthCoeff_first_of_le {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ Complex.aliSinghAlphaOne) {f : ℂ → ℂ}
    (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 5‖ ≤ α / 2 :=
  hf.norm_taylorCoeff_five_le_of_le_aliSinghAlphaOne hα₀ hα₁

/-- **Remark `pra28` (second estimate, threshold form)**: For `Complex.aliSinghAlphaTwo ≤ α ≤ 1`
and `f ∈ Complex.IsStronglyStarlikeOfOrder α`, `‖a₅‖ ≤ α² (7 + 38 α²) / 9`. -/
theorem oneVar_aliSingh_fifthCoeff_second_of_le {α : ℝ} (hα₀ : Complex.aliSinghAlphaTwo ≤ α)
    (hα₁ : α ≤ 1) {f : ℂ → ℂ} (hf : Complex.IsStronglyStarlikeOfOrder α f) :
    ‖Complex.taylorCoeffZero f 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 :=
  hf.norm_taylorCoeff_five_le_of_aliSinghAlphaTwo_le hα₀ hα₁

end OneVariableIngredients

/-! ### Section 6: Explicit Banach-Space Extremal Mappings (`pra42`–`pra44`) -/

section ExtremalMappings

/-- **Symmetric extremal mapping membership (`pra43`)**: For `0 < α ≤ 1` and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, `symExtremalMapping α T` belongs to
`IsScalarProfileStronglyStarlike α`. -/
theorem symExtremalMapping_isScalarProfileStronglyStarlike {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    IsScalarProfileStronglyStarlike α (symExtremalMapping α T)
      (liftingProfile (Complex.stronglyStarlikeSymExtremal α) T) := by
  rw [symExtremalMapping_def]
  exact liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁
    (Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁) hT

/-- **Symmetric extremal radial integral representation (`pra43`)**: On `Metric.ball (0 : X) 1`,
`symExtremalMapping α T x` equals both the `dslope`-kernel radial integral and the explicit
`(((1 + (t * T x)²) / (1 - (t * T x)²)) ^ α - 1) / t` radial integral. -/
theorem symExtremalMapping_eq_radial_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {x : X}
    (hx : x ∈ Metric.ball (0 : X) 1) :
    symExtremalMapping α T x =
      Complex.exp (∫ t in (0 : ℝ)..1,
        T x * dslope (fun w : ℂ ↦ Complex.stronglyStarlikeSymKernel w ^ (α : ℂ)) 0
          ((t : ℂ) * T x)) • x ∧
    symExtremalMapping α T x =
      Complex.exp (∫ t in (0 : ℝ)..1,
        (((1 + ((t : ℂ) * T x) ^ 2) / (1 - ((t : ℂ) * T x) ^ 2)) ^ (α : ℂ) - 1) /
          (t : ℂ)) • x := by
  have h1 :
      symExtremalMapping α T x =
        Complex.exp (∫ t in (0 : ℝ)..1,
          T x * dslope (fun w : ℂ ↦ Complex.stronglyStarlikeSymKernel w ^ (α : ℂ)) 0
            ((t : ℂ) * T x)) • x := by
    rw [symExtremalMapping_def, Complex.stronglyStarlikeSymExtremal_def]
    exact lifted_radial_integral_eq hα₀ hα₁
      Complex.isNormalizedCaratheodory_stronglyStarlikeSymKernel hT hx
  refine ⟨h1, ?_⟩
  rw [h1, radial_dslope_integral_eq_explicit (by simp [Complex.stronglyStarlikeSymKernel_apply])]
  simp [Complex.stronglyStarlikeSymKernel_apply]

/-- **Symmetric extremal directional coefficients (`pra43`)**: Along `u ∈ Metric.sphere (0 : X) 1`
with `T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, `symExtremalMapping α T` has directional
coefficients `A₂ = 0`, `A₃ = α`, `A₄ = 0`, and `A₅ = α²`. -/
theorem symExtremalMapping_directionalCoeffs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    directionalCoeff (symExtremalMapping α T) u T 2 = 0 ∧
      directionalCoeff (symExtremalMapping α T) u T 3 = (α : ℂ) ∧
      directionalCoeff (symExtremalMapping α T) u T 4 = 0 ∧
      directionalCoeff (symExtremalMapping α T) u T 5 = (α : ℂ) ^ 2 := by
  have hf := Complex.isStronglyStarlikeOfOrder_stronglyStarlikeSymExtremal hα₀ hα₁
  obtain ⟨h2, h3, h4, h5⟩ := Complex.taylorCoeffZero_two_to_five_stronglyStarlikeSymExtremal α
  rw [symExtremalMapping_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 2, h2]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 3, h3]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4, h4]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 5, h5]

/-- **Asymmetric extremal mapping membership (`pra44`)**: For `0 < α ≤ 1` and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, `asymExtremalMapping α T` belongs to
`IsScalarProfileStronglyStarlike α`. -/
theorem asymExtremalMapping_isScalarProfileStronglyStarlike {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    IsScalarProfileStronglyStarlike α (asymExtremalMapping α T)
      (liftingProfile (Complex.stronglyStarlikeAsymExtremal α) T) := by
  rw [asymExtremalMapping_def]
  exact liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁
    (Complex.isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hα₀ hα₁) hT

/-- **Asymmetric extremal radial integral representation (`pra44`)**: On `Metric.ball (0 : X) 1`,
`asymExtremalMapping α T x` equals both the `dslope`-kernel radial integral and the explicit
`(((1 + t * T x) / (1 - t * T x)) ^ α - 1) / t` radial integral. -/
theorem asymExtremalMapping_eq_radial_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {x : X}
    (hx : x ∈ Metric.ball (0 : X) 1) :
    asymExtremalMapping α T x =
      Complex.exp (∫ t in (0 : ℝ)..1,
        T x * dslope (fun w : ℂ ↦ Complex.cayleyCaratheodoryKernel w ^ (α : ℂ)) 0
          ((t : ℂ) * T x)) • x ∧
    asymExtremalMapping α T x =
      Complex.exp (∫ t in (0 : ℝ)..1,
        (((1 + (t : ℂ) * T x) / (1 - (t : ℂ) * T x)) ^ (α : ℂ) - 1) / (t : ℂ)) • x := by
  have h1 :
      asymExtremalMapping α T x =
        Complex.exp (∫ t in (0 : ℝ)..1,
          T x * dslope (fun w : ℂ ↦ Complex.cayleyCaratheodoryKernel w ^ (α : ℂ)) 0
            ((t : ℂ) * T x)) • x := by
    rw [asymExtremalMapping_def, Complex.stronglyStarlikeAsymExtremal_def]
    exact lifted_radial_integral_eq hα₀ hα₁
      Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel hT hx
  refine ⟨h1, ?_⟩
  rw [h1, radial_dslope_integral_eq_explicit Complex.cayleyCaratheodoryKernel_zero]
  simp [Complex.cayleyCaratheodoryKernel_apply]

/-- **Asymmetric extremal directional coefficients (`pra44`)**: Along `u ∈ Metric.sphere (0 : X) 1`
with `T ∈ BishopPhelpsBollobas.normingStates ℂ X u`, `asymExtremalMapping α T` has directional
coefficients `A₂ = 2α`, `A₃ = 3α²`, `A₄ = 2α(1 + 17α²)/9`, and `A₅ = α²(7 + 38α²)/9`. -/
theorem asymExtremalMapping_directionalCoeffs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    directionalCoeff (asymExtremalMapping α T) u T 2 = 2 * (α : ℂ) ∧
      directionalCoeff (asymExtremalMapping α T) u T 3 = 3 * (α : ℂ) ^ 2 ∧
      directionalCoeff (asymExtremalMapping α T) u T 4 =
        2 * (α : ℂ) * (1 + 17 * (α : ℂ) ^ 2) / 9 ∧
      directionalCoeff (asymExtremalMapping α T) u T 5 =
        (α : ℂ) ^ 2 * (7 + 38 * (α : ℂ) ^ 2) / 9 := by
  have hf := Complex.isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hα₀ hα₁
  obtain ⟨h2, h3, h4, h5⟩ := Complex.taylorCoeffZero_two_to_five_stronglyStarlikeAsymExtremal α
  rw [asymExtremalMapping_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 2, h2]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 3, h3]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4, h4]
  · rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 5, h5]

end ExtremalMappings

/-! ### Section 5: Directional Coefficient Inequalities (`pra29`–`pra41`) -/

section DirectionalInequalities

private lemma norm_directional_feketeSzego_le_mul_max {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) (μ : ℝ) :
    ‖directionalCoeff F x₀ T 3 - (μ : ℂ) * directionalCoeff F x₀ T 2 ^ 2‖ ≤
      α * max 1 (α * |4 * μ - 3|) := by
  have hslice := hF.isStronglyStarlikeOfOrder_slice hx₀ hT
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3]
  obtain ⟨hf_norm, hd, p, hp, heq⟩ :=
    (Complex.isStronglyStarlikeOfOrder_iff_exists_caratheodory_cpow hF.pos hF.le_one).mp hslice
  obtain ⟨ha2, ha3, _⟩ :=
    Complex.taylorCoeffZero_two_three_four_of_stronglyStarlike_cpow hf_norm hd hp heq
  let ν : ℂ := ((2 * μ * α - (3 * α - 1) / 2 : ℝ) : ℂ)
  have hid :
      Complex.taylorCoeffZero (sliceFunction F x₀ T) 3 -
          (μ : ℂ) * Complex.taylorCoeffZero (sliceFunction F x₀ T) 2 ^ 2 =
        ((α : ℂ) / 2) *
          (Complex.taylorCoeffZero p 2 - ν * Complex.taylorCoeffZero p 1 ^ 2) := by
    rw [ha2, ha3]
    dsimp only [ν]
    push_cast
    ring
  have hfs := oneVar_maMinda_feketeSzego hp ν
  have h2ν : 2 * ν - 1 = ((α * (4 * μ - 3) : ℝ) : ℂ) := by
    dsimp only [ν]
    push_cast
    ring
  have hα₀ : 0 < α := hF.pos
  rw [h2ν, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hα₀] at hfs
  rw [hid, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hα₀.le,
    Complex.norm_ofNat]
  calc (α / 2) * ‖Complex.taylorCoeffZero p 2 - ν * Complex.taylorCoeffZero p 1 ^ 2‖
      ≤ (α / 2) * (2 * max 1 (α * |4 * μ - 3|)) :=
        mul_le_mul_of_nonneg_left hfs (by positivity)
    _ = α * max 1 (α * |4 * μ - 3|) := by ring

/-- **Theorem `pra29` (`pra30`, parameterized Fekete–Szegő inequality)**: For
`F ∈ IsScalarProfileStronglyStarlike α`, `x₀ ∈ Metric.sphere (0 : X) 1`,
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, and any `μ : ℝ`,
`‖A₃ - μ A₂²‖` satisfies the sharp three-branch bound of `pra30`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) (μ : ℝ) :
    ‖directionalCoeff F x₀ T 3 - (μ : ℂ) * directionalCoeff F x₀ T 2 ^ 2‖ ≤
      if μ ≤ (3 * α - 1) / (4 * α) then α ^ 2 * (3 - 4 * μ)
      else if μ ≤ (3 * α + 1) / (4 * α) then α
      else α ^ 2 * (4 * μ - 3) := by
  have hbase := norm_directional_feketeSzego_le_mul_max hF hx₀ hT μ
  have hα₀ : 0 < α := hF.pos
  have h4α : 0 < 4 * α := by positivity
  split_ifs with h1 h2
  · have hmul : 4 * μ * α ≤ 3 * α - 1 := by linarith [(le_div_iff₀ h4α).mp h1]
    have hneg : α * (4 * μ - 3) ≤ -1 := by linarith
    have habs : α * |4 * μ - 3| = α * (3 - 4 * μ) := by
      rw [abs_of_nonpos (by nlinarith : 4 * μ - 3 ≤ 0)]
      ring
    have hmax : max 1 (α * |4 * μ - 3|) = α * (3 - 4 * μ) := by
      rw [habs, max_eq_right (by linarith)]
    rw [hmax] at hbase
    linarith [show α * (α * (3 - 4 * μ)) = α ^ 2 * (3 - 4 * μ) by ring]
  · have hlo : (3 * α - 1) / (4 * α) ≤ μ := (not_le.mp h1).le
    have hmul_lo : 3 * α - 1 ≤ 4 * μ * α := by linarith [(div_le_iff₀ h4α).mp hlo]
    have hmul_hi : 4 * μ * α ≤ 3 * α + 1 := by linarith [(le_div_iff₀ h4α).mp h2]
    have habs_le : α * |4 * μ - 3| ≤ 1 := by
      rw [← abs_of_pos hα₀, ← abs_mul, abs_le]
      constructor <;> linarith
    rw [max_eq_left habs_le, mul_one] at hbase
    exact hbase
  · have hhi : (3 * α + 1) / (4 * α) ≤ μ := (not_le.mp h2).le
    have hmul : 3 * α + 1 ≤ 4 * μ * α := by linarith [(div_le_iff₀ h4α).mp hhi]
    have hpos : 1 ≤ α * (4 * μ - 3) := by linarith
    have habs : α * |4 * μ - 3| = α * (4 * μ - 3) := by
      rw [abs_of_nonneg (by nlinarith : 0 ≤ 4 * μ - 3)]
    have hmax : max 1 (α * |4 * μ - 3|) = α * (4 * μ - 3) := by
      rw [habs, max_eq_right hpos]
    rw [hmax] at hbase
    linarith [show α * (α * (4 * μ - 3)) = α ^ 2 * (4 * μ - 3) by ring]

/-- First branch of `IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le` (`pra30`):
for `μ ≤ (3 * α - 1) / (4 * α)`, `‖A₃ - μ A₂²‖ ≤ α² (3 - 4 μ)`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le_first {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {μ : ℝ} (hμ : μ ≤ (3 * α - 1) / (4 * α)) :
    ‖directionalCoeff F x₀ T 3 - (μ : ℂ) * directionalCoeff F x₀ T 2 ^ 2‖ ≤
      α ^ 2 * (3 - 4 * μ) := by
  simpa [hμ] using hF.norm_directional_feketeSzego_le hx₀ hT μ

/-- Middle branch of `IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le` (`pra30`):
for `(3 * α - 1) / (4 * α) ≤ μ ≤ (3 * α + 1) / (4 * α)`, `‖A₃ - μ A₂²‖ ≤ α`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le_middle {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {μ : ℝ} (hμ₁ : (3 * α - 1) / (4 * α) ≤ μ) (hμ₂ : μ ≤ (3 * α + 1) / (4 * α)) :
    ‖directionalCoeff F x₀ T 3 - (μ : ℂ) * directionalCoeff F x₀ T 2 ^ 2‖ ≤ α := by
  have hbase := hF.norm_directional_feketeSzego_le hx₀ hT μ
  split_ifs at hbase with hlt
  · have heq : μ = (3 * α - 1) / (4 * α) := le_antisymm hlt hμ₁
    have halg : α ^ 2 * (3 - 4 * μ) = α := by
      rw [heq]; field_simp [hF.pos.ne']; ring
    linarith
  · exact hbase

/-- Third branch of `IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le` (`pra30`):
for `(3 * α + 1) / (4 * α) ≤ μ`, `‖A₃ - μ A₂²‖ ≤ α² (4 μ - 3)`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_feketeSzego_le_third {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀)
    {μ : ℝ} (hμ : (3 * α + 1) / (4 * α) ≤ μ) :
    ‖directionalCoeff F x₀ T 3 - (μ : ℂ) * directionalCoeff F x₀ T 2 ^ 2‖ ≤
      α ^ 2 * (4 * μ - 3) := by
  have hbase := hF.norm_directional_feketeSzego_le hx₀ hT μ
  have hα₀ : 0 < α := hF.pos
  have h4α : 0 < 4 * α := by positivity
  have h1 : ¬ μ ≤ (3 * α - 1) / (4 * α) := by
    intro hle
    have ha : 3 * α + 1 ≤ 4 * μ * α := by linarith [(div_le_iff₀ h4α).mp hμ]
    have hb : 4 * μ * α ≤ 3 * α - 1 := by linarith [(le_div_iff₀ h4α).mp hle]
    linarith
  simp only [h1, ↓reduceIte] at hbase
  split_ifs at hbase with h2
  · have heq : μ = (3 * α + 1) / (4 * α) := le_antisymm h2 hμ
    have halg : α ^ 2 * (4 * μ - 3) = α := by
      rw [heq]; field_simp [hα₀.ne']; ring
    linarith
  · exact hbase

/-- Sharpness of the first branch of `pra30` at `asymExtremalMapping α T`. -/
theorem norm_directional_feketeSzego_asymExtremal_eq_first {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {μ : ℝ}
    (hμ : μ ≤ (3 * α - 1) / (4 * α)) :
    ‖directionalCoeff (asymExtremalMapping α T) u T 3 -
        (μ : ℂ) * directionalCoeff (asymExtremalMapping α T) u T 2 ^ 2‖ =
      α ^ 2 * (3 - 4 * μ) := by
  obtain ⟨h2, h3, _, _⟩ := asymExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  have hval :
      directionalCoeff (asymExtremalMapping α T) u T 3 -
          (μ : ℂ) * directionalCoeff (asymExtremalMapping α T) u T 2 ^ 2 =
        ((α ^ 2 * (3 - 4 * μ) : ℝ) : ℂ) := by
    rw [h2, h3]; push_cast; ring
  have h4α : 0 < 4 * α := by positivity
  have h4μ : 4 * μ * α ≤ 3 * α - 1 := by linarith [(le_div_iff₀ h4α).mp hμ]
  have hnonneg : 0 ≤ α ^ 2 * (3 - 4 * μ) := by nlinarith
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Sharpness of the third branch of `pra30` at `asymExtremalMapping α T`. -/
theorem norm_directional_feketeSzego_asymExtremal_eq_third {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) {μ : ℝ}
    (hμ : (3 * α + 1) / (4 * α) ≤ μ) :
    ‖directionalCoeff (asymExtremalMapping α T) u T 3 -
        (μ : ℂ) * directionalCoeff (asymExtremalMapping α T) u T 2 ^ 2‖ =
      α ^ 2 * (4 * μ - 3) := by
  obtain ⟨h2, h3, _, _⟩ := asymExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  have hval :
      directionalCoeff (asymExtremalMapping α T) u T 3 -
          (μ : ℂ) * directionalCoeff (asymExtremalMapping α T) u T 2 ^ 2 =
        -((α ^ 2 * (4 * μ - 3) : ℝ) : ℂ) := by
    rw [h2, h3]; push_cast; ring
  have h4α : 0 < 4 * α := by positivity
  have h4μ : 3 * α + 1 ≤ 4 * μ * α := by linarith [(div_le_iff₀ h4α).mp hμ]
  have hnonneg : 0 ≤ α ^ 2 * (4 * μ - 3) := by nlinarith
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- Sharpness of the middle branch of `pra30` at `symExtremalMapping α T` (valid for all
`μ : ℝ`). -/
theorem norm_directional_feketeSzego_symExtremal_eq_middle {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) (μ : ℝ) :
    ‖directionalCoeff (symExtremalMapping α T) u T 3 -
        (μ : ℂ) * directionalCoeff (symExtremalMapping α T) u T 2 ^ 2‖ = α := by
  obtain ⟨h2, h3, _, _⟩ := symExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  rw [h2, h3]
  simp [Complex.norm_real, Real.norm_of_nonneg hα₀.le]

/-- **Theorem `pra31` (`pra32`, directional third-order Hankel inequality)**: For
`F ∈ IsScalarProfileStronglyStarlike α`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`,
`‖A₂ A₃ - A₄‖ ≤ Complex.stronglyStarlikeThirdHankelBound α`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_thirdHankel_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 2 * directionalCoeff F x₀ T 3 - directionalCoeff F x₀ T 4‖ ≤
      Complex.stronglyStarlikeThirdHankelBound α := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 4]
  exact oneVar_cho_thirdHankel hF.pos hF.le_one (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Sharpness of the third branch of `pra32` at `asymExtremalMapping α T`. -/
theorem norm_directional_thirdHankel_asymExtremal_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : (2 + Real.sqrt 34) / 10 ≤ α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalCoeff (asymExtremalMapping α T) u T 2 *
          directionalCoeff (asymExtremalMapping α T) u T 3 -
        directionalCoeff (asymExtremalMapping α T) u T 4‖ =
      2 * α * (10 * α ^ 2 - 1) / 9 := by
  have hpos : 0 < α :=
    Complex.choAlphaZero_lt_break.1.trans (Complex.choAlphaZero_lt_break.2.1.trans_le hα₀)
  have hf := Complex.isStronglyStarlikeOfOrder_stronglyStarlikeAsymExtremal hpos hα₁
  rw [asymExtremalMapping_def, directionalCoeff_lifted_of_stronglyStarlike hf hu hT 2,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 3,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4]
  exact Complex.norm_taylorCoeff_two_mul_three_sub_four_stronglyStarlikeAsymExtremal hα₀

/-- Sharpness of the first branch of `pra32` (`0 < α ≤ Complex.choAlphaZero`) via lifting
(`pra18`). -/
theorem exists_directional_thirdHankel_eq_first {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα : α ≤ Complex.choAlphaZero) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 2 * directionalCoeff F u T 3 - directionalCoeff F u T 4‖ =
        2 * α / 3 := by
  have hα₁ : α ≤ 1 := hα.trans Complex.choAlphaZero_mem_Ioo.2.le
  obtain ⟨f, hf, hval⟩ := oneVar_cho_thirdHankel_sharp_first hα₀ hα
  refine ⟨liftedMapping f T, liftingProfile f T,
    liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁ hf hT, ?_⟩
  rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 2,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 3,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4]
  exact hval

/-- Sharpness of the second branch of `pra32` (`Complex.choAlphaZero < α < (2 + √34) / 10`) via
lifting (`pra18`). -/
theorem exists_directional_thirdHankel_eq_second {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : Complex.choAlphaZero < α)
    (hα₁ : α < (2 + Real.sqrt 34) / 10) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 2 * directionalCoeff F u T 3 - directionalCoeff F u T 4‖ =
        (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) := by
  have hpos : 0 < α := Complex.choAlphaZero_lt_break.1.trans hα₀
  have hle1 : α ≤ 1 := (hα₁.trans Complex.choAlphaZero_lt_break.2.2).le
  obtain ⟨f, hf, hval⟩ := oneVar_cho_thirdHankel_sharp_second hα₀ hα₁
  refine ⟨liftedMapping f T, liftingProfile f T,
    liftedMapping_isScalarProfileStronglyStarlike hpos hle1 hf hT, ?_⟩
  rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 2,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 3,
    directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4]
  exact hval

/-- Combined sharpness of `pra32` across all `0 < α ≤ 1`. -/
theorem exists_directional_thirdHankel_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 2 * directionalCoeff F u T 3 - directionalCoeff F u T 4‖ =
        Complex.stronglyStarlikeThirdHankelBound α := by
  rw [Complex.stronglyStarlikeThirdHankelBound_def]
  split_ifs with h1 h2
  · exact exists_directional_thirdHankel_eq_first hα₀ h1 hu hT
  · exact exists_directional_thirdHankel_eq_second (not_le.mp h1) h2 hu hT
  · exact ⟨asymExtremalMapping α T, liftingProfile (Complex.stronglyStarlikeAsymExtremal α) T,
      asymExtremalMapping_isScalarProfileStronglyStarlike hα₀ hα₁ hT,
      norm_directional_thirdHankel_asymExtremal_eq (not_lt.mp h2) hα₁ hu hT⟩

/-- **Remark `pra33` (Threshold continuity and ordering)**: Continuity identities at both
transition points `Complex.choAlphaZero` and `(2 + √34) / 10`, the squared algebraic identity at
`(2 + √34) / 10`, and strict ordering `0 < choAlphaZero < (2 + √34) / 10 < 1`. -/
theorem thirdHankelBound_continuity_and_order :
    2 * Complex.choAlphaZero / 3 =
        (2 * Complex.choAlphaZero * (2 * Complex.choAlphaZero + 1) / 9) *
          Real.sqrt
            (2 * (2 * Complex.choAlphaZero + 1) /
              ((1 - Complex.choAlphaZero) * (5 * Complex.choAlphaZero + 2))) ∧
      (let α := (2 + Real.sqrt 34) / 10
       (2 * α * (2 * α + 1) / 9) * Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) =
         2 * α * (10 * α ^ 2 - 1) / 9 ∧
       (2 * α * (2 * α + 1) / 9) ^ 2 * (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2))) =
         (2 * α * (10 * α ^ 2 - 1) / 9) ^ 2) ∧
      (0 : ℝ) < Complex.choAlphaZero ∧ Complex.choAlphaZero < (2 + Real.sqrt 34) / 10 ∧
      (2 + Real.sqrt 34) / 10 < 1 := by
  refine ⟨Complex.stronglyStarlikeThirdHankelBound_eq_at_choAlphaZero, ⟨?_, ?_⟩,
    Complex.choAlphaZero_lt_break⟩
  · exact Complex.stronglyStarlikeThirdHankelBound_eq_at_break
  · have hbreak := Complex.stronglyStarlikeThirdHankelBound_eq_at_break
    dsimp only at hbreak
    set α := (2 + Real.sqrt 34) / 10
    have hlt : α < 1 := Complex.choAlphaZero_lt_break.2.2
    have hpos : 0 < α := Complex.choAlphaZero_lt_break.1.trans Complex.choAlphaZero_lt_break.2.1
    have hrad_nn : 0 ≤ 2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)) := by
      have h1 : 0 < 1 - α := sub_pos.mpr hlt
      positivity
    calc (2 * α * (2 * α + 1) / 9) ^ 2 * (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))
        = (2 * α * (2 * α + 1) / 9) ^ 2 *
            (Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 := by
            rw [Real.sq_sqrt hrad_nn]
      _ = ((2 * α * (2 * α + 1) / 9) *
            Real.sqrt (2 * (2 * α + 1) / ((1 - α) * (5 * α + 2)))) ^ 2 := by ring
      _ = (2 * α * (10 * α ^ 2 - 1) / 9) ^ 2 := by rw [hbreak]

/-- **Theorem `pra34` (`pra35`, directional second Hankel determinant)**: For
`F ∈ IsScalarProfileStronglyStarlike α`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, `‖A₂ A₄ - A₃²‖ ≤ α²`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_secondHankel_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 2 * directionalCoeff F x₀ T 4 -
        directionalCoeff F x₀ T 3 ^ 2‖ ≤ α ^ 2 := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 4]
  exact oneVar_cho_secondHankel hF.pos hF.le_one (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Sharpness of `pra35` at `symExtremalMapping α T`. -/
theorem norm_directional_secondHankel_symExtremal_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalCoeff (symExtremalMapping α T) u T 2 *
          directionalCoeff (symExtremalMapping α T) u T 4 -
        directionalCoeff (symExtremalMapping α T) u T 3 ^ 2‖ = α ^ 2 := by
  obtain ⟨h2, h3, h4, _⟩ := symExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  rw [h2, h3, h4]
  simp only [zero_mul, zero_sub, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hα₀.le]

/-- **Theorem `pra36` (`pra37`, directional Fekete–Szegő inequality)**: For
`F ∈ IsScalarProfileStronglyStarlike α`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`, `‖A₃ - A₂²‖ ≤ α`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_coeff_three_sub_sq_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 3 - directionalCoeff F x₀ T 2 ^ 2‖ ≤ α := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 2,
    hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 3]
  exact oneVar_cho_feketeSzego hF.pos hF.le_one (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Sharpness of `pra37` at `symExtremalMapping α T`. -/
theorem norm_directional_coeff_three_sub_sq_symExtremal_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalCoeff (symExtremalMapping α T) u T 3 -
        directionalCoeff (symExtremalMapping α T) u T 2 ^ 2‖ = α := by
  simpa using norm_directional_feketeSzego_symExtremal_eq_middle hα₀ hα₁ hu hT 1

/-- **Theorem `pra38` (`pra39`, directional fourth coefficient bound)**: For
`F ∈ IsScalarProfileStronglyStarlike α`, `x₀ ∈ Metric.sphere (0 : X) 1`, and
`T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀`,
`‖A₄‖ ≤ Complex.stronglyStarlikeFourthCoeffBound α`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_fourthCoeff_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 4‖ ≤ Complex.stronglyStarlikeFourthCoeffBound α := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 4]
  exact oneVar_maOwa_fourthCoeff hF.pos hF.le_one (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Sharpness of the second branch of `pra39` at `asymExtremalMapping α T`. -/
theorem norm_directional_fourthCoeff_asymExtremal_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalCoeff (asymExtremalMapping α T) u T 4‖ = 2 * α * (1 + 17 * α ^ 2) / 9 := by
  obtain ⟨_, _, h4, _⟩ := asymExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  have hval :
      directionalCoeff (asymExtremalMapping α T) u T 4 =
        ((2 * α * (1 + 17 * α ^ 2) / 9 : ℝ) : ℂ) := by
    rw [h4]; push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Sharpness of the first branch of `pra39` (`0 < α ≤ √(2/17)`) via lifting (`pra18`). -/
theorem exists_directional_fourthCoeff_eq_first {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ Real.sqrt (2 / 17)) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 4‖ = 2 * α / 3 := by
  have hsq : (Real.sqrt (2 / 17)) ^ 2 = 2 / 17 := Real.sq_sqrt (by norm_num)
  have hle1 : α ≤ 1 := hα₁.trans (by nlinarith [Real.sqrt_nonneg (2 / 17)])
  obtain ⟨f, hf, hval⟩ := oneVar_maOwa_fourthCoeff_sharp_first hα₀ hα₁
  refine ⟨liftedMapping f T, liftingProfile f T,
    liftedMapping_isScalarProfileStronglyStarlike hα₀ hle1 hf hT, ?_⟩
  rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 4]
  exact hval

/-- Combined sharpness of `pra39` across all `0 < α ≤ 1`. -/
theorem exists_directional_fourthCoeff_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 4‖ = Complex.stronglyStarlikeFourthCoeffBound α := by
  rw [Complex.stronglyStarlikeFourthCoeffBound_def]
  split_ifs with h
  · exact exists_directional_fourthCoeff_eq_first hα₀ h hu hT
  · exact ⟨asymExtremalMapping α T, liftingProfile (Complex.stronglyStarlikeAsymExtremal α) T,
      asymExtremalMapping_isScalarProfileStronglyStarlike hα₀ hα₁ hT,
      norm_directional_fourthCoeff_asymExtremal_eq hα₀ hα₁ hu hT⟩

/-- **Theorem `pra38` (`pra40`, small-$\alpha$ directional fifth coefficient bound, threshold
form)**: For `F ∈ IsScalarProfileStronglyStarlike α` with `α ≤ Complex.aliSinghAlphaOne`,
`‖A₅‖ ≤ α / 2`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_fifthCoeff_le_first {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) (hα : α ≤ Complex.aliSinghAlphaOne)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 5‖ ≤ α / 2 := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 5]
  exact (hF.isStronglyStarlikeOfOrder_slice hx₀ hT).norm_taylorCoeff_five_le_of_le_aliSinghAlphaOne
    hF.pos hα

/-- **Theorem `pra38` (`pra40`, polynomial form)**: For `F ∈ IsScalarProfileStronglyStarlike α`
with `228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0`, `‖A₅‖ ≤ α / 2`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_fifthCoeff_le_first_of_poly {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g)
    (hpoly : 228 * α ^ 4 - 194 * α ^ 3 + 2 * α ^ 2 + 39 * α - 9 ≤ 0)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 5‖ ≤ α / 2 := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 5]
  exact oneVar_aliSingh_fifthCoeff_first hF.pos hF.le_one hpoly
    (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Attainment of `α / 2` for `‖A₅‖` via lifting (`pra18`) of the four-fold symmetric extremal map
from `StarlikeFifthCoeff`. -/
theorem exists_directional_fifthCoeff_eq_half {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X} (hu : u ∈ Metric.sphere (0 : X) 1)
    {T : StrongDual ℂ X} (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ∃ F g, IsScalarProfileStronglyStarlike α F g ∧
      ‖directionalCoeff F u T 5‖ = α / 2 := by
  obtain ⟨f, hf, hval⟩ :=
    Complex.exists_isStronglyStarlikeOfOrder_norm_taylorCoeff_five_eq_half hα₀ hα₁
  refine ⟨liftedMapping f T, liftingProfile f T,
    liftedMapping_isScalarProfileStronglyStarlike hα₀ hα₁ hf hT, ?_⟩
  rw [directionalCoeff_lifted_of_stronglyStarlike hf hu hT 5]
  exact hval

/-- **Theorem `pra38` (`pra41`, large-$\alpha$ directional fifth coefficient bound, threshold
form)**: For `F ∈ IsScalarProfileStronglyStarlike α` with `Complex.aliSinghAlphaTwo ≤ α`,
`‖A₅‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_fifthCoeff_le_second {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g) (hα : Complex.aliSinghAlphaTwo ≤ α)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 5]
  exact (hF.isStronglyStarlikeOfOrder_slice hx₀ hT).norm_taylorCoeff_five_le_of_aliSinghAlphaTwo_le
    hα hF.le_one

/-- **Theorem `pra38` (`pra41`, polynomial form)**: For `F ∈ IsScalarProfileStronglyStarlike α`
with `0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9`, `‖A₅‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9`. -/
theorem IsScalarProfileStronglyStarlike.norm_directional_fifthCoeff_le_second_of_poly {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {α : ℝ} {F : X → X} {g : X → ℂ}
    (hF : IsScalarProfileStronglyStarlike α F g)
    (hpoly : 0 ≤ 76 * α ^ 3 - 60 * α ^ 2 + 32 * α - 9)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X x₀) :
    ‖directionalCoeff F x₀ T 5‖ ≤ α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  rw [hF.directionalCoeff_eq_slice_taylorCoeff hx₀ hT 5]
  exact oneVar_aliSingh_fifthCoeff_second hF.pos hF.le_one hpoly
    (hF.isStronglyStarlikeOfOrder_slice hx₀ hT)

/-- Sharpness of `pra41` at `asymExtremalMapping α T`. -/
theorem norm_directional_fifthCoeff_asymExtremal_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : X}
    (hu : u ∈ Metric.sphere (0 : X) 1) {T : StrongDual ℂ X}
    (hT : T ∈ BishopPhelpsBollobas.normingStates ℂ X u) :
    ‖directionalCoeff (asymExtremalMapping α T) u T 5‖ = α ^ 2 * (7 + 38 * α ^ 2) / 9 := by
  obtain ⟨_, _, _, h5⟩ := asymExtremalMapping_directionalCoeffs hα₀ hα₁ hu hT
  have hval :
      directionalCoeff (asymExtremalMapping α T) u T 5 =
        ((α ^ 2 * (7 + 38 * α ^ 2) / 9 : ℝ) : ℂ) := by
    rw [h5]; push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end DirectionalInequalities

end Papers.arxiv_2610_20849
