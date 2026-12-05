module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25745.EuclideanStability
public import Papers.arxiv_2610_25745.EuclideanVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euclidean Uniform Derivative Estimates

Formalizes the uniform first-derivative bound (`Lem: UniformFirstDer`) and uniform
higher-derivative bounds (`Prop: UniformHigherDer`, `eq:eukiuj`, `eq:eukidt`, `eq:euangledt`)
for the Euclidean combinatorial Calabi flow under standard Lean axioms.

## Main declarations

- Constants: `euclidC1`, `euclidC2`, `euclidC1_pos`, `euclidC2_pos`
  (in `Papers.arxiv_2610_25745`).
- Uniform first-derivative bounds (`Lem: UniformFirstDer`): `abs_euclidCurvatureFlowRHS_le`,
  `abs_derivWithinAt_euclidCalabiFlow_le`.
- Flow RHS time-derivative operator and general bounds: `euclidCurvatureFlowRHSTimeDeriv`,
  `euclidCurvatureFlowRHSTimeDeriv_eq_of_two_opp`, `abs_euclidCurvatureTimeDeriv_le`,
  `two_mul_D_cot_mul_pi_D_sq_cot_le_euclidC1`, `abs_euclidTriAngleTimeDeriv_le`,
  `one_div_sin_sq_triAngle_le`.
- Uniform higher-derivative bounds (`Prop: UniformHigherDer`):
  `euclid_higherDer_bounds_of_derivWithinAt`,
  `euclidCurvature_higherDer_bounds_of_solution`, `euclid_higherDer_bounds_of_activeSet`.

## Source correspondence

Section 2.2 (`Lem: UniformFirstDer`, `Prop: UniformHigherDer`, `eq:eukiuj`, `eq:eukidt`,
`eq:euangledt`) of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated
Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

section EuclideanEstimatesSection

variable {V : Type*}

/-! ### 1. Exact Higher-Derivative Constants (`Prop: UniformHigherDer`) -/

/-- Uniform Euclidean curvature time-derivative constant
$C_1(\epsilon, D) = 4 D^2 (D + 2) \pi \cot^2 \epsilon$. -/
noncomputable def euclidC1 (ε : ℝ) (D : ℕ) : ℝ :=
  4 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2

/-- Defining formula for `euclidC1`. -/
theorem euclidC1_def (ε : ℝ) (D : ℕ) :
    euclidC1 ε D = 4 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2 := by rfl

/-- Positivity of `euclidC1 ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem euclidC1_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < euclidC1 ε D := by
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := Real.pi_pos
  rw [euclidC1_def]; positivity

/-- Uniform Euclidean second-derivative constant
$C_2(\epsilon, D) = 2 \pi^2 D^4 (1 + \cot^2 \epsilon) \cot^2 \epsilon +
2 D C_1(\epsilon, D) \cot \epsilon$. -/
noncomputable def euclidC2 (ε : ℝ) (D : ℕ) : ℝ :=
  2 * Real.pi ^ 2 * (D : ℝ) ^ 4 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 +
    2 * (D : ℝ) * euclidC1 ε D * Real.cot ε

/-- Defining formula for `euclidC2`. -/
theorem euclidC2_def (ε : ℝ) (D : ℕ) :
    euclidC2 ε D =
      2 * Real.pi ^ 2 * (D : ℝ) ^ 4 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 +
        2 * (D : ℝ) * euclidC1 ε D * Real.cot ε := by rfl

/-- Positivity of `euclidC2 ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem euclidC2_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < euclidC2 ε D := by
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := Real.pi_pos
  have := euclidC1_pos hε hpi hD
  rw [euclidC2_def]; positivity

/-! ### 2. Uniform First-Derivative Bound (`Lem: UniformFirstDer`) -/

/-- Static uniform first-derivative bound (`Lem: UniformFirstDer`):
`|euclidCurvatureFlowRHS T l₀ u i| ≤ π D^2 cot ε` whenever `u * l₀` is `ε`-nondegenerate. -/
theorem abs_euclidCurvatureFlowRHS_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) {u : V → ℝ}
    (hlu : IsPLMetric T (conformalScale u l₀)) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale u l₀) ε) (i : V) :
    |euclidCurvatureFlowRHS T l₀ u i| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε := by
  let l := conformalScale u l₀
  have hε := hnd.1
  have hpi3 := hT.epsilon_le_pi_div_three hlu hnd
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  rw [euclidCurvatureFlowRHS_def]
  have hbd := hT.abs_finsum_adj_le i
    (fun j ↦ cotanWeight T l i j * (discreteCurvature T l j - discreteCurvature T l i))
    (mul_nonneg hcot_nn (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg D))) fun j hij ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_cotanWeight_le_cot hT hlu hnd hij)
        (discreteCurvature_bounds hT hlu i j).2.2 (abs_nonneg _) hcot_nn
  linarith [show (D : ℝ) * (Real.cot ε * (Real.pi * (D : ℝ))) =
    Real.pi * (D : ℝ) ^ 2 * Real.cot ε by ring]

/-- Dynamic uniform first-derivative bound (`Lem: UniformFirstDer`) along a Euclidean Calabi flow
solution. -/
theorem abs_derivWithinAt_euclidCalabiFlow_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} {u : ℝ → V → ℝ}
    {T_end : ℝ} (hT_end : 0 < T_end) (hu : IsEuclidCalabiFlowSolution T l₀ u T_end)
    {t : ℝ} (ht : t ∈ Icc 0 T_end) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale (u t) l₀) ε) (i : V) :
    |euclidCurvatureFlowRHS T l₀ (u t) i| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε ∧
      |derivWithin (fun s ↦ u s i) (Icc 0 T_end) t| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε := by
  have hle := abs_euclidCurvatureFlowRHS_le hT l₀ (hu.isPLMetric ht) hnd i
  have hder := (hu.hasDerivWithinAt ht i).derivWithin (uniqueDiffOn_Icc hT_end t ht)
  exact ⟨hle, hder ▸ hle⟩

/-! ### 3. RHS Time-Derivative Operator and Pointwise Estimates -/

/-- Time derivative of `euclidCurvatureFlowRHS T l₀ u i` along vertex speeds `u'`
(`Eq: SecondDer`). -/
noncomputable def euclidCurvatureFlowRHSTimeDeriv (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) (u u' : V → ℝ) (i : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    (-(∑ᶠ k : {k : V // IsTriangle T i j.1 k},
        (1 / Real.sin (triAngle (conformalScale u l₀) k.1 i j.1) ^ 2) *
          euclidTriAngleTimeDeriv l₀ u u' k.1 i j.1) *
        (discreteCurvature T (conformalScale u l₀) j.1 -
          discreteCurvature T (conformalScale u l₀) i) +
      (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
        Real.cot (triAngle (conformalScale u l₀) k.1 i j.1)) *
        (euclidCurvatureTimeDeriv T l₀ u u' j.1 - euclidCurvatureTimeDeriv T l₀ u u' i))

/-- Defining formula for `euclidCurvatureFlowRHSTimeDeriv`. -/
theorem euclidCurvatureFlowRHSTimeDeriv_def (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) (u u' : V → ℝ) (i : V) :
    euclidCurvatureFlowRHSTimeDeriv T l₀ u u' i =
      (1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-(∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            (1 / Real.sin (triAngle (conformalScale u l₀) k.1 i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ u u' k.1 i j.1) *
            (discreteCurvature T (conformalScale u l₀) j.1 -
              discreteCurvature T (conformalScale u l₀) i) +
          (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
            Real.cot (triAngle (conformalScale u l₀) k.1 i j.1)) *
            (euclidCurvatureTimeDeriv T l₀ u u' j.1 -
              euclidCurvatureTimeDeriv T l₀ u u' i)) := by
  rfl

/-- Explicit two-opposite-triangle form of `euclidCurvatureFlowRHSTimeDeriv`
(`Eq: SecondDer`). -/
theorem euclidCurvatureFlowRHSTimeDeriv_eq_of_two_opp (T : AbstractSimplicialComplex V)
    (l₀ : V → V → ℝ) (u u' : V → ℝ) {i : V}
    (k₁ k₂ : {j : V // T.oneSkeleton.Adj i j} → V) (hk_ne : ∀ j, k₁ j ≠ k₂ j)
    (hk_opp : ∀ j k, IsTriangle T i j.1 k ↔ k = k₁ j ∨ k = k₂ j) :
    let l := conformalScale u l₀
    let K := fun v ↦ discreteCurvature T l v
    let K' := euclidCurvatureTimeDeriv T l₀ u u'
    euclidCurvatureFlowRHSTimeDeriv T l₀ u u' i =
      (1 / 2 : ℝ) * ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (-((1 / Real.sin (triAngle l (k₁ j) i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ u u' (k₁ j) i j.1 +
            (1 / Real.sin (triAngle l (k₂ j) i j.1) ^ 2) *
              euclidTriAngleTimeDeriv l₀ u u' (k₂ j) i j.1) * (K j.1 - K i) +
          (Real.cot (triAngle l (k₁ j) i j.1) + Real.cot (triAngle l (k₂ j) i j.1)) *
            (K' j.1 - K' i)) := by
  intro l K K'
  rw [euclidCurvatureFlowRHSTimeDeriv_def]
  congr 1
  refine finsum_congr fun j ↦ ?_
  rw [finsum_edge_tri_eq_add_of_two_opp (hk_ne j) (hk_opp j)
      (fun k ↦ (1 / Real.sin (triAngle l k i j.1) ^ 2) *
        euclidTriAngleTimeDeriv l₀ u u' k i j.1),
    finsum_edge_tri_eq_add_of_two_opp (hk_ne j) (hk_opp j)
      (fun k ↦ Real.cot (triAngle l k i j.1))]

/-- General pointwise curvature time-derivative bound:
`|euclidCurvatureTimeDeriv T l₀ u u' i| ≤ 2 D cot ε * M`. -/
theorem abs_euclidCurvatureTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) {u u' : V → ℝ} {i : V}
    (hlu : IsPLMetric T (conformalScale u l₀)) {ε M : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale u l₀) ε)
    (hu'i : |u' i| ≤ M) (hu'j : ∀ j : V, T.oneSkeleton.Adj i j → |u' j| ≤ M) :
    |euclidCurvatureTimeDeriv T l₀ u u' i| ≤ 2 * (D : ℝ) * Real.cot ε * M := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans hu'i
  have hsum_bd := (euclidCurvatureDeriv_bounds hT l₀ hlu hnd).2.2 i
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  rw [euclidCurvatureTimeDeriv_apply, finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_fintype] at hsum_bd
  have h1 : |euclidCurvatureDeriv T l₀ u i i * u' i| ≤
      |euclidCurvatureDeriv T l₀ u i i| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu'i (abs_nonneg _)
  have h2 : |∑ j : {j : V // T.oneSkeleton.Adj i j},
        euclidCurvatureDeriv T l₀ u i j.1 * u' j.1| ≤
      (∑ j : {j : V // T.oneSkeleton.Adj i j}, |euclidCurvatureDeriv T l₀ u i j.1|) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu'j j.1 j.2) (abs_nonneg _)
  linarith [(abs_add_le _ _).trans (add_le_add h1 h2), mul_le_mul_of_nonneg_right hsum_bd hM]

/-- Algebraic comparison `2 D cot ε * (π D^2 cot ε) ≤ euclidC1 ε D`. -/
theorem two_mul_D_cot_mul_pi_D_sq_cot_le_euclidC1 (ε : ℝ) (D : ℕ) :
    2 * (D : ℝ) * Real.cot ε * (Real.pi * (D : ℝ) ^ 2 * Real.cot ε) ≤ euclidC1 ε D := by
  rw [euclidC1_def]
  have := Real.pi_pos.le
  linarith [show 0 ≤ 2 * (D : ℝ) ^ 2 * Real.pi * Real.cot ε ^ 2 * ((D : ℝ) + 4) by positivity,
    show 4 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2 -
        2 * (D : ℝ) * Real.cot ε * (Real.pi * (D : ℝ) ^ 2 * Real.cot ε) =
      2 * (D : ℝ) ^ 2 * Real.pi * Real.cot ε ^ 2 * ((D : ℝ) + 4) by ring]

/-- General pointwise angle time-derivative bound (`eq:euangledt`):
`|euclidTriAngleTimeDeriv l₀ u u' a b c| ≤ 2 cot ε * M`. -/
theorem abs_euclidTriAngleTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (l₀ : V → V → ℝ) {u u' : V → ℝ} {a b c : V}
    (hlu : IsPLMetric T (conformalScale u l₀)) (htri : IsTriangle T a b c) {ε M : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale u l₀) ε)
    (ha : |u' a| ≤ M) (hb : |u' b| ≤ M) (hc : |u' c| ≤ M) :
    |euclidTriAngleTimeDeriv l₀ u u' a b c| ≤ 2 * Real.cot ε * M := by
  let l := conformalScale u l₀
  have hε := hnd.1
  have hpi3 := hT.epsilon_le_pi_div_three hlu hnd
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hcot_c := abs_cot_triAngle_le_cot hlu hnd htri.rot'
  have hcot_b := abs_cot_triAngle_le_cot hlu hnd htri.swap_12
  have hba : |u' b - u' a| ≤ 2 * M := by
    have := abs_sub (u' b) (u' a); linarith
  have hca : |u' c - u' a| ≤ 2 * M := by
    have := abs_sub (u' c) (u' a); linarith
  have ht1 : |(1 / 2 : ℝ) * Real.cot (triAngle l c a b) * (u' b - u' a)| ≤
      Real.cot ε * M := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.cot (triAngle l c a b)| * |u' b - u' a|
        ≤ (1 / 2 : ℝ) * Real.cot ε * (2 * M) := by
          gcongr
      _ = Real.cot ε * M := by ring
  have ht2 : |(1 / 2 : ℝ) * Real.cot (triAngle l b a c) * (u' c - u' a)| ≤
      Real.cot ε * M := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.cot (triAngle l b a c)| * |u' c - u' a|
        ≤ (1 / 2 : ℝ) * Real.cot ε * (2 * M) := by
          gcongr
      _ = Real.cot ε * M := by ring
  rw [euclidTriAngleTimeDeriv_apply]
  linarith [abs_add_le
    ((1 / 2 : ℝ) * Real.cot (triAngle l c a b) * (u' b - u' a))
    ((1 / 2 : ℝ) * Real.cot (triAngle l b a c) * (u' c - u' a))]

/-- Elementary cosecant-squared bound `1 / sin^2(θ_a^{bc}) ≤ 1 + cot^2 ε` on an
`ε`-uniformly nondegenerate PL triangle. -/
theorem one_div_sin_sq_triAngle_le {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hlu : IsPLMetric T l) {ε : ℝ} (hnd : IsUniformlyNondegenerate T l ε)
    {a b c : V} (htri : IsTriangle T a b c) :
    1 / Real.sin (triAngle l a b c) ^ 2 ≤ 1 + Real.cot ε ^ 2 := by
  have hsin : Real.sin (triAngle l a b c) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (triAngle_pos hlu htri) (triAngle_lt_pi hlu htri)).ne'
  have hcot := abs_cot_triAngle_le_cot hlu hnd htri
  have hcot_nn : 0 ≤ Real.cot ε := (abs_nonneg _).trans hcot
  have hcot_sq : Real.cot (triAngle l a b c) ^ 2 ≤ Real.cot ε ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hcot_nn])
  have hid : 1 / Real.sin (triAngle l a b c) ^ 2 = 1 + Real.cot (triAngle l a b c) ^ 2 := by
    rw [Real.cot_eq_cos_div_sin, div_pow, one_add_div (pow_ne_zero 2 hsin),
      Real.sin_sq_add_cos_sq]
  linarith

/-! ### 4. Uniform Higher-Derivative Bounds (`Prop: UniformHigherDer`) -/

/-- General pointwise higher-derivative bounds (`Prop: UniformHigherDer`, `eq:eukidt`,
`eq:euangledt`) along any curve `u` differentiable on the closed $2$-ball of `i` with
`|u' v| ≤ π D^2 cot ε`. -/
theorem euclid_higherDer_bounds_of_derivWithinAt {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hlu : IsPLMetric T (conformalScale (u t₀) l₀)) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale (u t₀) l₀) ε)
    (hu'_bd : ∀ v : V, |u' v| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε)
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ j : V, T.oneSkeleton.Adj i j → ∀ k : V, T.oneSkeleton.Adj j k →
      HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    (HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
        (euclidCurvatureTimeDeriv T l₀ (u t₀) u' i) s t₀ ∧
      |euclidCurvatureTimeDeriv T l₀ (u t₀) u' i| ≤ euclidC1 ε D) ∧
    (∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) j)
        (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j) s t₀ ∧
      |euclidCurvatureTimeDeriv T l₀ (u t₀) u' j| ≤ euclidC1 ε D) ∧
    (∀ a b c : V, IsTriangle T a b c →
      |euclidTriAngleTimeDeriv l₀ (u t₀) u' a b c| ≤
        2 * Real.pi * (D : ℝ) ^ 2 * Real.cot ε ^ 2) ∧
    (HasDerivWithinAt (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i)
        (euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀) u' i) s t₀ ∧
      |euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀) u' i| ≤ euclidC2 ε D) := by
  have hε := hnd.1
  have hpi3 := hT.epsilon_le_pi_div_three hlu hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hC1_nn := (euclidC1_pos hε (by linarith [Real.pi_pos]) hD).le
  have hK'i_der : HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
      (euclidCurvatureTimeDeriv T l₀ (u t₀) u' i) s t₀ :=
    (hasDerivWithinAt_discreteCurvature_conformalScale' hl₀.symm (hT.linkCycle i)
      (isStarAdmissible_of_isPLMetric hl₀ hlu i) hdi hdj).congr_deriv
      (by rw [euclidCurvatureTimeDeriv_apply])
  have hK'i_bd : |euclidCurvatureTimeDeriv T l₀ (u t₀) u' i| ≤ euclidC1 ε D :=
    (abs_euclidCurvatureTimeDeriv_le hT l₀ hlu hnd (hu'_bd i)
      (fun j _ ↦ hu'_bd j)).trans (two_mul_D_cot_mul_pi_D_sq_cot_le_euclidC1 ε D)
  have hK'j : ∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) j)
        (euclidCurvatureTimeDeriv T l₀ (u t₀) u' j) s t₀ ∧
      |euclidCurvatureTimeDeriv T l₀ (u t₀) u' j| ≤ euclidC1 ε D := fun j hij ↦
    ⟨(hasDerivWithinAt_discreteCurvature_conformalScale' hl₀.symm (hT.linkCycle j)
        (isStarAdmissible_of_isPLMetric hl₀ hlu j) (hdj j hij) (hdk j hij)).congr_deriv
        (by rw [euclidCurvatureTimeDeriv_apply]),
      (abs_euclidCurvatureTimeDeriv_le hT l₀ hlu hnd (hu'_bd j)
        (fun k _ ↦ hu'_bd k)).trans (two_mul_D_cot_mul_pi_D_sq_cot_le_euclidC1 ε D)⟩
  have hθ_bd : ∀ a b c : V, IsTriangle T a b c →
      |euclidTriAngleTimeDeriv l₀ (u t₀) u' a b c| ≤
        2 * Real.pi * (D : ℝ) ^ 2 * Real.cot ε ^ 2 := fun a b c htri ↦
    (abs_euclidTriAngleTimeDeriv_le hT l₀ hlu htri hnd
      (hu'_bd a) (hu'_bd b) (hu'_bd c)).trans_eq (by ring)
  have hrhs_der : HasDerivWithinAt (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i)
      (euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀) u' i) s t₀ :=
    (hasDerivWithinAt_euclidCurvatureFlowRHS hT hl₀.symm
      (isStarAdmissible_of_isPLMetric hl₀ hlu i)
      (fun j _ ↦ isStarAdmissible_of_isPLMetric hl₀ hlu j)
      hdi hdj hdk).congr_deriv (by rw [euclidCurvatureFlowRHSTimeDeriv_def])
  let l := conformalScale (u t₀) l₀
  let K := fun v ↦ discreteCurvature T l v
  let K' := euclidCurvatureTimeDeriv T l₀ (u t₀) u'
  let Cterm : ℝ := 4 * Real.pi ^ 2 * (D : ℝ) ^ 3 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 +
    4 * euclidC1 ε D * Real.cot ε
  have hCterm_nn : 0 ≤ Cterm := by
    have := Real.pi_pos; positivity
  have hj_bd : ∀ j : V, T.oneSkeleton.Adj i j →
      |-(∑ᶠ k : {k : V // IsTriangle T i j k},
            (1 / Real.sin (triAngle l k.1 i j) ^ 2) *
              euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j) * (K j - K i) +
          (∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j)) *
            (K' j - K' i)| ≤ Cterm := fun j hij ↦ by
    obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
    have htri1 : IsTriangle T i j k₁ := (hopp k₁).mpr (Or.inl rfl)
    have htri2 : IsTriangle T i j k₂ := (hopp k₂).mpr (Or.inr rfl)
    have hterm_sin : ∀ k : V, IsTriangle T i j k →
        |(1 / Real.sin (triAngle l k i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (u t₀) u' k i j| ≤
          (1 + Real.cot ε ^ 2) * (2 * Real.pi * (D : ℝ) ^ 2 * Real.cot ε ^ 2) := fun k htri ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (one_div_sin_sq_triAngle_le hlu hnd htri.rot')
        (hθ_bd k i j htri.rot') (abs_nonneg _) (by positivity)
    have hsum_sin : |∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 / Real.sin (triAngle l k.1 i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j| ≤
        4 * Real.pi * (D : ℝ) ^ 2 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 := by
      rw [finsum_edge_tri_eq_add_of_two_opp hne hopp
        (fun k ↦ (1 / Real.sin (triAngle l k i j) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (u t₀) u' k i j)]
      linarith [abs_add_le
        ((1 / Real.sin (triAngle l k₁ i j) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (u t₀) u' k₁ i j)
        ((1 / Real.sin (triAngle l k₂ i j) ^ 2) *
          euclidTriAngleTimeDeriv l₀ (u t₀) u' k₂ i j),
        hterm_sin k₁ htri1, hterm_sin k₂ htri2]
    have h1 : |-(∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 / Real.sin (triAngle l k.1 i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j) * (K j - K i)| ≤
        4 * Real.pi ^ 2 * (D : ℝ) ^ 3 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 := by
      rw [neg_mul, abs_neg, abs_mul]
      have hmul := mul_le_mul hsum_sin (discreteCurvature_bounds hT hlu i j).2.2
        (abs_nonneg _) (by have := Real.pi_pos; positivity)
      linarith [show (4 * Real.pi * (D : ℝ) ^ 2 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2) *
          (Real.pi * (D : ℝ)) =
        4 * Real.pi ^ 2 * (D : ℝ) ^ 3 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 by ring]
    have hsum_cot : |∑ᶠ k : {k : V // IsTriangle T i j k},
          Real.cot (triAngle l k.1 i j)| ≤ 2 * Real.cot ε := by
      rw [finsum_edge_tri_eq_add_of_two_opp hne hopp (fun k ↦ Real.cot (triAngle l k i j))]
      linarith [abs_add_le (Real.cot (triAngle l k₁ i j)) (Real.cot (triAngle l k₂ i j)),
        abs_cot_triAngle_le_cot hlu hnd htri1.rot', abs_cot_triAngle_le_cot hlu hnd htri2.rot']
    have h2 : |(∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j)) *
          (K' j - K' i)| ≤ 4 * euclidC1 ε D * Real.cot ε := by
      rw [abs_mul]
      have hK'diff : |K' j - K' i| ≤ 2 * euclidC1 ε D := by
        have := abs_sub (K' j) (K' i)
        linarith [(hK'j j hij).2, hK'i_bd]
      have hmul := mul_le_mul hsum_cot hK'diff (abs_nonneg _) (by positivity)
      linarith [show (2 * Real.cot ε) * (2 * euclidC1 ε D) =
        4 * euclidC1 ε D * Real.cot ε by ring]
    dsimp only [Cterm]
    linarith [abs_add_le
      (-(∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 / Real.sin (triAngle l k.1 i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j) * (K j - K i))
      ((∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j)) * (K' j - K' i))]
  have hsum_adj := hT.abs_finsum_adj_le i (fun j ↦
      -(∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 / Real.sin (triAngle l k.1 i j) ^ 2) *
            euclidTriAngleTimeDeriv l₀ (u t₀) u' k.1 i j) * (K j - K i) +
        (∑ᶠ k : {k : V // IsTriangle T i j k}, Real.cot (triAngle l k.1 i j)) * (K' j - K' i))
    hCterm_nn hj_bd
  have hrhs_bd : |euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀) u' i| ≤ euclidC2 ε D := by
    rw [euclidCurvatureFlowRHSTimeDeriv_def, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), euclidC2_def]
    linarith [show (1 / 2 : ℝ) * ((D : ℝ) * Cterm) =
      2 * Real.pi ^ 2 * (D : ℝ) ^ 4 * (1 + Real.cot ε ^ 2) * Real.cot ε ^ 2 +
        2 * (D : ℝ) * euclidC1 ε D * Real.cot ε by dsimp only [Cterm]; ring]
  exact ⟨⟨hK'i_der, hK'i_bd⟩, hK'j, hθ_bd, ⟨hrhs_der, hrhs_bd⟩⟩

/-- Uniform higher-derivative bounds (`Prop: UniformHigherDer`) along any Euclidean Calabi
flow solution `u` on `[0, T_end]`. -/
theorem euclidCurvature_higherDer_bounds_of_solution {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {u : ℝ → V → ℝ} {T_end : ℝ} (hT_end : 0 < T_end)
    (hu : IsEuclidCalabiFlowSolution T l₀ u T_end) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T_end) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale (u t₀) l₀) ε) (i : V) :
    |derivWithin (fun t ↦ discreteCurvature T (conformalScale (u t) l₀) i)
        (Icc 0 T_end) t₀| ≤ euclidC1 ε D ∧
      HasDerivWithinAt (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀)
          (fun v ↦ euclidCurvatureFlowRHS T l₀ (u t₀) v) i) (Icc 0 T_end) t₀ ∧
      |derivWithin (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (Icc 0 T_end) t₀| ≤ euclidC2 ε D := by
  let u' : V → ℝ := fun v ↦ euclidCurvatureFlowRHS T l₀ (u t₀) v
  have hu'_bd : ∀ v : V, |u' v| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε :=
    fun v ↦ abs_euclidCurvatureFlowRHS_le hT l₀ (hu.isPLMetric ht₀) hnd v
  have hmain := euclid_higherDer_bounds_of_derivWithinAt hT hl₀ (hu.isPLMetric ht₀) hnd hu'_bd
    (hu.hasDerivWithinAt ht₀ i) (fun j _ ↦ hu.hasDerivWithinAt ht₀ j)
    (fun _ _ k _ ↦ hu.hasDerivWithinAt ht₀ k)
  have huniq := uniqueDiffOn_Icc hT_end t₀ ht₀
  have hdu_eq : EqOn (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
      (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i) (Icc 0 T_end) := fun t ht ↦
    (hu.hasDerivWithinAt ht i).derivWithin (uniqueDiffOn_Icc hT_end t ht)
  have hsnd_der := hmain.2.2.2.1.congr hdu_eq (hdu_eq ht₀)
  exact ⟨(hmain.1.1.derivWithin huniq) ▸ hmain.1.2, hsnd_der,
    (hsnd_der.derivWithin huniq) ▸ hmain.2.2.2.2⟩

/-- Finite-system active-set corollary: if `u` solves the Euclidean Calabi flow ODE on `S_act`
across `s` (`UniqueDiffOn ℝ s`) and vanishes outside `S_act`, then every vertex `i : V` has a
second derivative within `s` at `t₀` bounded in absolute value by `euclidC2 ε D`. -/
theorem euclid_higherDer_bounds_of_activeSet {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀)
    {u : ℝ → V → ℝ} {s : Set ℝ} (hs_uniq : UniqueDiffOn ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hlu : IsPLMetric T (conformalScale (u t₀) l₀)) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (conformalScale (u t₀) l₀) ε)
    (S_act : Set V)
    (hact : ∀ v ∈ S_act, ∀ t ∈ s,
      HasDerivWithinAt (fun τ ↦ u τ v) (euclidCurvatureFlowRHS T l₀ (u t) v) s t)
    (hinact : ∀ v ∉ S_act, ∀ t ∈ s, u t v = 0) (i : V) :
    ∃ u''_i : ℝ,
      HasDerivWithinAt (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) u''_i s t₀ ∧
      |derivWithin (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) s t₀| ≤ euclidC2 ε D := by
  classical
  have hε := hnd.1
  have hpi3 := hT.epsilon_le_pi_div_three hlu hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hM1_nn : 0 ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε := by
    have := Real.pi_pos; positivity
  have hC2_nn := (euclidC2_pos hε (by linarith [Real.pi_pos]) hD).le
  let u' : V → ℝ := fun v ↦ if v ∈ S_act then euclidCurvatureFlowRHS T l₀ (u t₀) v else 0
  have hu'_der : ∀ v : V, HasDerivWithinAt (fun t ↦ u t v) (u' v) s t₀ := fun v ↦ by
    by_cases hv : v ∈ S_act
    · simpa [u', hv] using hact v hv t₀ ht₀
    · simpa [u', hv] using (hasDerivWithinAt_const t₀ s (0 : ℝ)).congr
        (fun t ht ↦ hinact v hv t ht) (hinact v hv t₀ ht₀)
  have hu'_bd : ∀ v : V, |u' v| ≤ Real.pi * (D : ℝ) ^ 2 * Real.cot ε := fun v ↦ by
    by_cases hv : v ∈ S_act
    · simpa [u', hv] using abs_euclidCurvatureFlowRHS_le hT l₀ hlu hnd v
    · simpa [u', hv] using hM1_nn
  by_cases hi : i ∈ S_act
  · have hmain := euclid_higherDer_bounds_of_derivWithinAt hT hl₀ hlu hnd hu'_bd
      (hu'_der i) (fun j _ ↦ hu'_der j) (fun _ _ k _ ↦ hu'_der k)
    have hdu_eq : EqOn (fun t ↦ derivWithin (fun τ ↦ u τ i) s t)
        (fun t ↦ euclidCurvatureFlowRHS T l₀ (u t) i) s := fun t ht ↦
      (hact i hi t ht).derivWithin (hs_uniq t ht)
    have hsnd_der := hmain.2.2.2.1.congr hdu_eq (hdu_eq ht₀)
    exact ⟨euclidCurvatureFlowRHSTimeDeriv T l₀ (u t₀) u' i, hsnd_der,
      (hsnd_der.derivWithin (hs_uniq t₀ ht₀)) ▸ hmain.2.2.2.2⟩
  · have hdu_eq : EqOn (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) (fun _ ↦ 0) s := fun t ht ↦
      ((hasDerivWithinAt_const t s (0 : ℝ)).congr (fun τ hτ ↦ hinact i hi τ hτ)
        (hinact i hi t ht)).derivWithin (hs_uniq t ht)
    have hsnd_der : HasDerivWithinAt (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) 0 s t₀ :=
      (hasDerivWithinAt_const t₀ s (0 : ℝ)).congr hdu_eq (hdu_eq ht₀)
    refine ⟨0, hsnd_der, ?_⟩
    rw [hsnd_der.derivWithin (hs_uniq t₀ ht₀), abs_zero]; exact hC2_nn

end EuclideanEstimatesSection

end Papers.arxiv_2610_25745
