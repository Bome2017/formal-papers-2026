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

public import Papers.arxiv_2610_25745.HyperbolicStability
public import Papers.arxiv_2610_25745.HyperbolicVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Time Evolution Identities and Uniform Derivative Estimates

Formalizes the second-order time evolution equations (`Prop:HSecondDer`, `Eq:HSecondDer`,
`Eq:HBt`, `Eq:HKt`, `Eq:HAt`), uniform first-derivative bound (`Lem: HUniformFirstDer`), and
uniform higher-derivative bounds (`Prop: HUniformHigherDer`, `eq:HKt-bound`, `Eq:HAngleDer`,
`eq:HBt-bound`, `eq:HAt-bound`, `Eq:HUniformHigherDer`) under standard Lean axioms.

## Main declarations

- Constants: `hyperCK`, `hyperC2`, `hyperCB`, `hyperCA`, `hyperC3`,
  `hyperCA_eq_two_mul_D_mul_hyperCB` (in `Papers.arxiv_2610_25745`).
- Time derivatives and evolution laws: `hyperTriAngleTimeDeriv`,
  `hyperHalfAngleDiffTimeDeriv`, `hyperEdgeWeightBTimeDeriv`, `hyperAreaWeightATimeDeriv`,
  `hyperCurvatureTimeDeriv`, `hyperCurvatureFlowRHSTimeDeriv`,
  `hasDerivWithinAt_hyperHalfAngleDiff`, `hasDerivWithinAt_hyperEdgeWeightB`,
  `hasDerivWithinAt_hyperAreaWeightA`, `hasDerivWithinAt_hyperCurvature_flow`,
  `hasDerivWithinAt_hyperCurvatureFlowRHS`,
  `IsHyperCalabiFlowSolution.hasDerivWithinAt_hyperCurvatureFlowRHS`.
- Uniform derivative bounds: `abs_hyperCurvatureFlowRHS_le`,
  `abs_derivWithinAt_hyperCalabiFlow_le` (`Lem: HUniformFirstDer`),
  `hyper_higherDer_bounds_of_derivWithinAt`,
  `hyperCurvature_higherDer_bounds_of_solution`, `hyper_higherDer_bounds_of_activeSet`
  (`Prop: HUniformHigherDer`).

## Source correspondence

Section 3.1 (`Prop:HSecondDer`, `Eq:HSecondDer`, `Eq:HBt`, `Eq:HKt`, `Eq:HAt`), Section 3.2
(`Lem: HUniformFirstDer`, `Prop: HUniformHigherDer`, `eq:HKt-bound`, `Eq:HAngleDer`,
`eq:HBt-bound`, `eq:HAt-bound`, `Eq:HUniformHigherDer`), and Section 4
(`eq:calabi-uniqueness-constant`) of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on
Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

section HyperbolicEstimatesSection

variable {V : Type*}

/-! ### 1. Hyperbolic Higher-Derivative Constants and Helpers -/

/-- Uniform curvature time-derivative constant
$\mathcal C_K(\epsilon, D) = 16 D^2 (D + 2) \pi \cot^2 \epsilon$. -/
noncomputable def hyperCK (ε : ℝ) (D : ℕ) : ℝ :=
  16 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2

theorem hyperCK_def (ε : ℝ) (D : ℕ) :
    hyperCK ε D = 16 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2 := by rfl

/-- Positivity of `hyperCK ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperCK_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperCK ε D := by
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := Real.pi_pos
  rw [hyperCK_def]; positivity

/-- Uniform angle time-derivative constant
$\mathcal C_2(\epsilon, D) =
(2 / \sin^2 \epsilon + 1) \mathcal C_1(\epsilon, D) \cot \epsilon$. -/
noncomputable def hyperC2 (ε : ℝ) (D : ℕ) : ℝ :=
  (2 / Real.sin ε ^ 2 + 1) * hyperC1 ε D * Real.cot ε

theorem hyperC2_def (ε : ℝ) (D : ℕ) :
    hyperC2 ε D = (2 / Real.sin ε ^ 2 + 1) * hyperC1 ε D * Real.cot ε := by rfl

/-- Positivity of `hyperC2 ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperC2_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperC2 ε D := by
  have := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have := hyperC1_pos hε hpi hD
  rw [hyperC2_def]; positivity

/-- Uniform edge-weight time-derivative constant
$\mathcal C_B(\epsilon, D) = 2 \mathcal C_1(\epsilon, D) \cot \epsilon +
\frac{3}{2}(1 + \cot^2 \epsilon) \mathcal C_2(\epsilon, D)$. -/
noncomputable def hyperCB (ε : ℝ) (D : ℕ) : ℝ :=
  2 * hyperC1 ε D * Real.cot ε + (3 / 2 : ℝ) * (1 + Real.cot ε ^ 2) * hyperC2 ε D

theorem hyperCB_def (ε : ℝ) (D : ℕ) :
    hyperCB ε D =
      2 * hyperC1 ε D * Real.cot ε + (3 / 2 : ℝ) * (1 + Real.cot ε ^ 2) * hyperC2 ε D := by
  rfl

/-- Positivity of `hyperCB ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperCB_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperCB ε D := by
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have := hyperC1_pos hε hpi hD
  have := hyperC2_pos hε hpi hD
  rw [hyperCB_def]; positivity

/-- Uniform area-weight time-derivative constant
$\mathcal C_A(\epsilon, D) = D [4 \mathcal C_1(\epsilon, D) \cot \epsilon +
3(1 + \cot^2 \epsilon) \mathcal C_2(\epsilon, D)]$. -/
noncomputable def hyperCA (ε : ℝ) (D : ℕ) : ℝ :=
  (D : ℝ) * (4 * hyperC1 ε D * Real.cot ε + 3 * (1 + Real.cot ε ^ 2) * hyperC2 ε D)

theorem hyperCA_def (ε : ℝ) (D : ℕ) :
    hyperCA ε D =
      (D : ℝ) * (4 * hyperC1 ε D * Real.cot ε + 3 * (1 + Real.cot ε ^ 2) * hyperC2 ε D) := by
  rfl

/-- Exact algebraic relation `hyperCA ε D = 2 * D * hyperCB ε D`. -/
theorem hyperCA_eq_two_mul_D_mul_hyperCB (ε : ℝ) (D : ℕ) :
    hyperCA ε D = 2 * (D : ℝ) * hyperCB ε D := by rw [hyperCA_def, hyperCB_def]; ring

/-- Positivity of `hyperCA ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperCA_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperCA ε D := by
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := hyperCB_pos hε hpi hD
  rw [hyperCA_eq_two_mul_D_mul_hyperCB]; positivity

/-- Uniform second-derivative bound constant
$\mathcal C_3(\epsilon, D) = \pi D^2 \mathcal C_B(\epsilon, D) +
4 D \cot \epsilon \cdot \mathcal C_K(\epsilon, D) + (D + 2)\pi \mathcal C_A(\epsilon, D)$. -/
noncomputable def hyperC3 (ε : ℝ) (D : ℕ) : ℝ :=
  Real.pi * (D : ℝ) ^ 2 * hyperCB ε D + 4 * (D : ℝ) * Real.cot ε * hyperCK ε D +
    ((D : ℝ) + 2) * Real.pi * hyperCA ε D

theorem hyperC3_def (ε : ℝ) (D : ℕ) :
    hyperC3 ε D =
      Real.pi * (D : ℝ) ^ 2 * hyperCB ε D + 4 * (D : ℝ) * Real.cot ε * hyperCK ε D +
        ((D : ℝ) + 2) * Real.pi * hyperCA ε D := by rfl

/-- Positivity of `hyperC3 ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperC3_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperC3 ε D := by
  have := cot_pos_of_pos_lt_pi_div_two hε hpi
  have : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have := Real.pi_pos; have := hyperCB_pos hε hpi hD
  have := hyperCK_pos hε hpi hD; have := hyperCA_pos hε hpi hD
  rw [hyperC3_def]; positivity

private lemma one_div_cos_sq_eq_one_add_tan_sq {x : ℝ} (hx : Real.cos x ≠ 0) :
    1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hx), Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    ?_
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp; linarith

private lemma abs_tanh_sq_le_one (x : ℝ) : |Real.tanh x ^ 2| ≤ 1 := by
  have htanh_lt : |Real.tanh x| < 1 := by
    rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
    have hs := Real.sinh_lt_cosh x
    have hsn := Real.sinh_lt_cosh (-x)
    rw [Real.sinh_neg, Real.cosh_neg] at hsn
    exact ⟨(lt_div_iff₀ (Real.cosh_pos _)).mpr (by linarith),
      (div_lt_one (Real.cosh_pos _)).mpr hs⟩
  rw [abs_pow]; nlinarith [abs_nonneg (Real.tanh x)]

private lemma abs_inv_cosh_sq_le_one (x : ℝ) : |1 / Real.cosh x ^ 2| ≤ 1 := by
  have := Real.one_le_cosh x
  rw [abs_of_pos (one_div_pos.mpr (by positivity)), div_le_one (by positivity)]; nlinarith

private lemma abs_inv_two_cosh_sq_le_half (x : ℝ) : |1 / (2 * Real.cosh x ^ 2)| ≤ 1 / 2 := by
  have := Real.one_le_cosh x
  rw [abs_of_pos (one_div_pos.mpr (by positivity)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Every `ε`-uniformly nondegenerate PH metric on an infinite triangulated surface satisfies
`ε < π / 3`. -/
theorem hyper_epsilon_lt_pi_div_three {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d ε) : ε < Real.pi / 3 := by
  obtain ⟨_, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  obtain ⟨a, b, c, htri⟩ := hT.exists_triangle
  linarith [hyperTriAngle_sum_lt_pi hd htri,
    hnd_ang a b c htri, hnd_ang b c a htri.rot, hnd_ang c a b htri.rot']

private lemma finsum_edge_tri_eq_add {T : AbstractSimplicialComplex V} {i j k₁ k₂ : V}
    (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) (f : V → ℝ) :
    (∑ᶠ k : {k : V // IsTriangle T i j k}, f k.1) = f k₁ + f k₂ := by
  classical
  let e : Fin 2 ≃ {k : V // IsTriangle T i j k} :=
    ⟨fun m ↦ if m = 0 then ⟨k₁, (hopp k₁).mpr (Or.inl rfl)⟩ else ⟨k₂, (hopp k₂).mpr (Or.inr rfl)⟩,
     fun k ↦ if k.1 = k₁ then 0 else 1, fun m ↦ by fin_cases m <;> simp [hne.symm],
     fun k ↦ Subtype.ext <| by rcases (hopp k.1).mp k.2 with h | h <;> simp [h, hne.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fin.sum_univ_two]; simp [e]

private lemma d0_symm_of_scale_isPHMetric {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : V → ℝ} (hdu : IsPHMetric T (hyperConformalScale u d₀)) (a b : V) : d₀ a b = d₀ b a := by
  have heq : Real.sinh (hyperConformalScale u d₀ a b / 2) =
      Real.sinh (hyperConformalScale u d₀ b a / 2) := by rw [hdu.symm a b]
  rw [sinh_half_hyperConformalScale, sinh_half_hyperConformalScale, add_comm (u b) (u a)] at heq
  linarith [Real.sinh_strictMono.injective (mul_left_cancel₀ (Real.exp_pos _).ne' heq)]

private lemma d0_pos_of_scale_isPHMetric {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    {u : V → ℝ} (hdu : IsPHMetric T (hyperConformalScale u d₀)) {a b : V}
    (hab : T.oneSkeleton.Adj a b) : 0 < d₀ a b :=
  hyperConformalScale_pos_iff.mp (hdu.pos_of_adj hab)

private lemma isHyperTriAdmissible_of_scale_isPHMetric {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} {u : V → ℝ} (hdu : IsPHMetric T (hyperConformalScale u d₀))
    {a b c : V} (htri : IsTriangle T a b c) :
    IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ a b c) ![u a, u b, u c] := by
  rw [isHyperTriAdmissible_vertexScaling_iff (d0_pos_of_scale_isPHMetric hdu htri.adj_12)
    (d0_pos_of_scale_isPHMetric hdu htri.adj_13) (d0_pos_of_scale_isPHMetric hdu htri.adj_23)]
  exact ⟨by rw [add_comm]; exact hdu.triangle_ineq htri,
    by rw [hdu.symm a b, hdu.symm a c, add_comm]; exact hdu.triangle_ineq htri.rot,
    by rw [hdu.symm a c, hdu.symm b c, add_comm]; exact hdu.triangle_ineq htri.rot'⟩

private lemma cos_hyperHalfAngleDiff_ne_zero {T : AbstractSimplicialComplex V} {d : V → V → ℝ}
    (hd : IsPHMetric T d) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cos (hyperHalfAngleDiff d i j k) ≠ 0 := by
  have := hyperTriAngle_pos hd htri; have := hyperTriAngle_pos hd htri.rot
  have := hyperTriAngle_pos hd htri.rot'; have := hyperTriAngle_sum_lt_pi hd htri
  rw [hyperHalfAngleDiff_def]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

private lemma rotPerm_isHyperTriAdmissible {d₀ : V → V → ℝ} (hd₀ : ∀ a b, d₀ a b = d₀ b a)
    {i j k : V} {u : V → ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ i j k) ![u i, u j, u k]) :
    IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ j k i) ![u j, u k, u i] := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hη : hvsη d₀ i j k ∘ σ = hvsη d₀ j k i := by
    ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2, hvsη_def, hd₀]
  have hu : ![u i, u j, u k] ∘ σ = ![u j, u k, u i] := by
    ext m; fin_cases m <;> simp [hσ0, hσ1, hσ2]
  rw [← hη, ← hu]; exact (isHyperTriAdmissible_perm σ).mpr hadm

private lemma hyperEdgeWeightB_abs_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d ε) {i j : V} (hij : T.oneSkeleton.Adj i j) :
    |hyperEdgeWeightB T d i j| ≤ Real.cot ε := by
  have h := (hyperCurvatureDeriv_bounds hT hd (u := 0)
    (by simpa [hyperConformalScale_zero] using hd)
    (by simpa [hyperConformalScale_zero] using hnd)).1 i j hij
  simpa [hyperConformalScale_zero] using h

private lemma hyperAreaWeightA_abs_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d ε) (i : V) :
    |hyperAreaWeightA T d i| ≤ 2 * (D : ℝ) * Real.cot ε := by
  have h := (hyperCurvatureDeriv_bounds hT hd (u := 0)
    (by simpa [hyperConformalScale_zero] using hd)
    (by simpa [hyperConformalScale_zero] using hnd)).2.1 i
  simpa [hyperConformalScale_zero] using h

private lemma abs_finsum_tan_hyperHalfAngleDiff_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d : V → V → ℝ} (hd : IsPHMetric T d) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d ε) {i j : V} (hij : T.oneSkeleton.Adj i j) :
    |∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)| ≤
      2 * Real.cot ε := by
  obtain ⟨hε, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
  rw [finsum_edge_tri_eq_add hne hopp (fun k ↦ Real.tan (hyperHalfAngleDiff d i j k))]
  have h1 := (hopp k₁).mpr (Or.inl rfl); have h2 := (hopp k₂).mpr (Or.inr rfl)
  have ht1 := abs_tan_hyperHalfAngleDiff_le_cot hd h1 hε
    (hnd_ang _ _ _ h1) (hnd_ang _ _ _ h1.rot) (hnd_ang _ _ _ h1.rot')
  have ht2 := abs_tan_hyperHalfAngleDiff_le_cot hd h2 hε
    (hnd_ang _ _ _ h2) (hnd_ang _ _ _ h2.rot) (hnd_ang _ _ _ h2.rot')
  linarith [abs_add_le (Real.tan (hyperHalfAngleDiff d i j k₁))
    (Real.tan (hyperHalfAngleDiff d i j k₂))]

/-! ### 2. Time Evolution Identities (`Prop:HSecondDer`, `Eq:HBt`, `Eq:HKt`, `Eq:HAt`) -/

/-- First-order time derivative of `hyperTriAngle (hyperConformalScale (u t) d₀) i j k`. -/
noncomputable def hyperTriAngleTimeDeriv (d₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) : ℝ :=
  let d := hyperConformalScale u d₀
  let pij := (1 / (2 * Real.cosh (d i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i j k)
  let pik := (1 / (2 * Real.cosh (d i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i k j)
  (-Real.cosh (d i j) * pij - Real.cosh (d i k) * pik) * u' i + pij * u' j + pik * u' k

theorem hyperTriAngleTimeDeriv_def (d₀ : V → V → ℝ) (u u' : V → ℝ) :
    hyperTriAngleTimeDeriv d₀ u u' = fun i j k ↦
      let d := hyperConformalScale u d₀
      let pij := (1 / (2 * Real.cosh (d i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i j k)
      let pik := (1 / (2 * Real.cosh (d i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i k j)
      (-Real.cosh (d i j) * pij - Real.cosh (d i k) * pik) * u' i + pij * u' j + pik * u' k := by
  rfl

@[simp, grind =]
theorem hyperTriAngleTimeDeriv_apply (d₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) :
    hyperTriAngleTimeDeriv d₀ u u' i j k =
      let d := hyperConformalScale u d₀
      let pij := (1 / (2 * Real.cosh (d i j / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i j k)
      let pik := (1 / (2 * Real.cosh (d i k / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d i k j)
      (-Real.cosh (d i j) * pij - Real.cosh (d i k) * pik) * u' i + pij * u' j + pik * u' k := by
  rfl

/-- First-order time derivative of `hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k`. -/
noncomputable def hyperHalfAngleDiffTimeDeriv (d₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) : ℝ :=
  (hyperTriAngleTimeDeriv d₀ u u' i j k + hyperTriAngleTimeDeriv d₀ u u' j k i -
    hyperTriAngleTimeDeriv d₀ u u' k i j) / 2

theorem hyperHalfAngleDiffTimeDeriv_def (d₀ : V → V → ℝ) (u u' : V → ℝ) :
    hyperHalfAngleDiffTimeDeriv d₀ u u' = fun i j k ↦
      (hyperTriAngleTimeDeriv d₀ u u' i j k + hyperTriAngleTimeDeriv d₀ u u' j k i -
        hyperTriAngleTimeDeriv d₀ u u' k i j) / 2 := by rfl

@[simp, grind =]
theorem hyperHalfAngleDiffTimeDeriv_apply (d₀ : V → V → ℝ) (u u' : V → ℝ) (i j k : V) :
    hyperHalfAngleDiffTimeDeriv d₀ u u' i j k =
      (hyperTriAngleTimeDeriv d₀ u u' i j k + hyperTriAngleTimeDeriv d₀ u u' j k i -
        hyperTriAngleTimeDeriv d₀ u u' k i j) / 2 := by rfl

/-- First-order time derivative of `hyperEdgeWeightB T d i j` (`Eq:HBt`). -/
noncomputable def hyperEdgeWeightBTimeDeriv (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i j : V) : ℝ :=
  -(1 / 2 : ℝ) * (1 / Real.cosh (hyperConformalScale u d₀ i j / 2) ^ 2) *
      Real.tanh (hyperConformalScale u d₀ i j / 2) ^ 2 * (u' i + u' j) *
      (∑ᶠ k : {k : V // IsTriangle T i j k},
        Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j k.1)) +
    (1 / (2 * Real.cosh (hyperConformalScale u d₀ i j / 2) ^ 2)) *
      ∑ᶠ k : {k : V // IsTriangle T i j k},
        (1 + Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j k.1) ^ 2) *
          hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1

theorem hyperEdgeWeightBTimeDeriv_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i j : V) :
    hyperEdgeWeightBTimeDeriv T d₀ u u' i j =
      -(1 / 2 : ℝ) * (1 / Real.cosh (hyperConformalScale u d₀ i j / 2) ^ 2) *
          Real.tanh (hyperConformalScale u d₀ i j / 2) ^ 2 * (u' i + u' j) *
          (∑ᶠ k : {k : V // IsTriangle T i j k},
            Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j k.1)) +
        (1 / (2 * Real.cosh (hyperConformalScale u d₀ i j / 2) ^ 2)) *
          ∑ᶠ k : {k : V // IsTriangle T i j k},
            (1 + Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j k.1) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1 := by rfl

/-- Explicit two-opposite-triangle form of `hyperEdgeWeightBTimeDeriv` (`Eq:HBt`). -/
theorem hyperEdgeWeightBTimeDeriv_eq_of_two_opp (T : AbstractSimplicialComplex V)
    (d₀ : V → V → ℝ) (u u' : V → ℝ) {i j k₁ k₂ : V} (hne : k₁ ≠ k₂)
    (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    let d := hyperConformalScale u d₀
    hyperEdgeWeightBTimeDeriv T d₀ u u' i j =
      -(1 / 2 : ℝ) * (1 / Real.cosh (d i j / 2) ^ 2) * Real.tanh (d i j / 2) ^ 2 *
          (u' i + u' j) *
          (Real.tan (hyperHalfAngleDiff d i j k₁) + Real.tan (hyperHalfAngleDiff d i j k₂)) +
        (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
          ((1 + Real.tan (hyperHalfAngleDiff d i j k₁) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ u u' i j k₁ +
            (1 + Real.tan (hyperHalfAngleDiff d i j k₂) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ u u' i j k₂) := by
  dsimp only
  rw [hyperEdgeWeightBTimeDeriv_def,
    finsum_edge_tri_eq_add hne hopp (fun k ↦ Real.tan (hyperHalfAngleDiff _ i j k)),
    finsum_edge_tri_eq_add hne hopp (fun k ↦
      (1 + Real.tan (hyperHalfAngleDiff _ i j k) ^ 2) *
        hyperHalfAngleDiffTimeDeriv d₀ u u' i j k)]

/-- First-order time derivative of `hyperAreaWeightA T d i` (`Eq:HAt`). -/
noncomputable def hyperAreaWeightATimeDeriv (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) : ℝ :=
  ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
    (Real.tanh (hyperConformalScale u d₀ i j.1 / 2) ^ 2 *
        (1 / Real.cosh (hyperConformalScale u d₀ i j.1 / 2) ^ 2) *
        (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
          Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j.1 k.1)) *
        (u' i + u' j.1) +
      Real.tanh (hyperConformalScale u d₀ i j.1 / 2) ^ 2 *
        ∑ᶠ k : {k : V // IsTriangle T i j.1 k},
          (1 + Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j.1 k.1) ^ 2) *
            hyperHalfAngleDiffTimeDeriv d₀ u u' i j.1 k.1)

theorem hyperAreaWeightATimeDeriv_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) :
    hyperAreaWeightATimeDeriv T d₀ u u' i =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        (Real.tanh (hyperConformalScale u d₀ i j.1 / 2) ^ 2 *
            (1 / Real.cosh (hyperConformalScale u d₀ i j.1 / 2) ^ 2) *
            (∑ᶠ k : {k : V // IsTriangle T i j.1 k},
              Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j.1 k.1)) *
            (u' i + u' j.1) +
          Real.tanh (hyperConformalScale u d₀ i j.1 / 2) ^ 2 *
            ∑ᶠ k : {k : V // IsTriangle T i j.1 k},
              (1 + Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j.1 k.1) ^ 2) *
                hyperHalfAngleDiffTimeDeriv d₀ u u' i j.1 k.1) := by rfl

/-- First-order time derivative `dK_i / dt` along vertex-potential speeds `u'`. -/
noncomputable def hyperCurvatureTimeDeriv (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) : ℝ :=
  hyperCurvatureDeriv T d₀ u i i * u' i +
    ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, hyperCurvatureDeriv T d₀ u i j.1 * u' j.1

theorem hyperCurvatureTimeDeriv_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) :
    hyperCurvatureTimeDeriv T d₀ u u' = fun i ↦
      hyperCurvatureDeriv T d₀ u i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ u i j.1 * u' j.1 := by rfl

@[simp, grind =]
theorem hyperCurvatureTimeDeriv_apply (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) :
    hyperCurvatureTimeDeriv T d₀ u u' i =
      hyperCurvatureDeriv T d₀ u i i * u' i +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ u i j.1 * u' j.1 := by rfl

/-- Time derivative of `hyperCurvatureFlowRHS T d₀ u i` (`Eq:HSecondDer`). -/
noncomputable def hyperCurvatureFlowRHSTimeDeriv (T : AbstractSimplicialComplex V)
    (d₀ : V → V → ℝ) (u u' : V → ℝ) (i : V) : ℝ :=
  (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      hyperEdgeWeightBTimeDeriv T d₀ u u' i j.1 *
        (hyperCurvature T (hyperConformalScale u d₀) j.1 -
          hyperCurvature T (hyperConformalScale u d₀) i)) +
    (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 *
        (hyperCurvatureTimeDeriv T d₀ u u' j.1 - hyperCurvatureTimeDeriv T d₀ u u' i)) -
    hyperAreaWeightATimeDeriv T d₀ u u' i * hyperCurvature T (hyperConformalScale u d₀) i -
    hyperAreaWeightA T (hyperConformalScale u d₀) i * hyperCurvatureTimeDeriv T d₀ u u' i

theorem hyperCurvatureFlowRHSTimeDeriv_def (T : AbstractSimplicialComplex V) (d₀ : V → V → ℝ)
    (u u' : V → ℝ) (i : V) :
    hyperCurvatureFlowRHSTimeDeriv T d₀ u u' i =
      (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperEdgeWeightBTimeDeriv T d₀ u u' i j.1 *
            (hyperCurvature T (hyperConformalScale u d₀) j.1 -
              hyperCurvature T (hyperConformalScale u d₀) i)) +
        (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperEdgeWeightB T (hyperConformalScale u d₀) i j.1 *
            (hyperCurvatureTimeDeriv T d₀ u u' j.1 - hyperCurvatureTimeDeriv T d₀ u u' i)) -
        hyperAreaWeightATimeDeriv T d₀ u u' i * hyperCurvature T (hyperConformalScale u d₀) i -
        hyperAreaWeightA T (hyperConformalScale u d₀) i *
          hyperCurvatureTimeDeriv T d₀ u u' i := by rfl

/-- Derivative of `hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k` along a curve. -/
theorem hasDerivWithinAt_hyperHalfAngleDiff {d₀ : V → V → ℝ}
    (hd₀_symm : ∀ a b, d₀ a b = d₀ b a) {i j k : V} (hij : 0 < d₀ i j) (hik : 0 < d₀ i k)
    (hjk : 0 < d₀ j k) {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hadm : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ i j k) ![u t₀ i, u t₀ j, u t₀ k])
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k)
      (hyperHalfAngleDiffTimeDeriv d₀ (u t₀) u' i j k) s t₀ := by
  have hadm_rot := rotPerm_isHyperTriAdmissible hd₀_symm hadm
  have hadm_rot' := rotPerm_isHyperTriAdmissible hd₀_symm hadm_rot
  have h1 := hasDerivWithinAt_hyperTriAngle_conformalScale hd₀_symm hij hik hjk hadm hdi hdj hdk
  have h2 := hasDerivWithinAt_hyperTriAngle_conformalScale hd₀_symm hjk (hd₀_symm j i ▸ hij)
    (hd₀_symm k i ▸ hik) hadm_rot hdj hdk hdi
  have h3 := hasDerivWithinAt_hyperTriAngle_conformalScale hd₀_symm (hd₀_symm k i ▸ hik)
    (hd₀_symm k j ▸ hjk) hij hadm_rot' hdk hdi hdj
  have hfun : (fun t ↦ hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k) = fun t ↦
      (hyperTriAngle (hyperConformalScale (u t) d₀) i j k +
        hyperTriAngle (hyperConformalScale (u t) d₀) j k i -
        hyperTriAngle (hyperConformalScale (u t) d₀) k i j) / 2 := by
    ext t; rw [hyperHalfAngleDiff_def]
  rw [hfun]
  exact (((h1.add h2).sub h3).div_const 2).congr_deriv
    (by rw [hyperHalfAngleDiffTimeDeriv_apply]; rfl)

private lemma hasDerivWithinAt_inv_two_cosh_sq (d₀ : V → V → ℝ) {i j : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivWithinAt (fun t ↦ 1 / (2 * Real.cosh (hyperConformalScale (u t) d₀ i j / 2) ^ 2))
      (-(1 / 2 : ℝ) * (1 / Real.cosh (d i j / 2) ^ 2) * Real.tanh (d i j / 2) ^ 2 *
        (u' i + u' j)) s t₀ := by
  intro d
  have hhalf := (hasDerivWithinAt_hyperConformalScale d₀ hdi hdj).div_const 2
  have hden := (((Real.hasDerivAt_cosh (d i j / 2)).comp_hasDerivWithinAt t₀ hhalf).pow
    2).const_mul (2 : ℝ)
  have hne : 2 * Real.cosh (d i j / 2) ^ 2 ≠ 0 :=
    (mul_pos two_pos (sq_pos_of_pos (Real.cosh_pos _))).ne'
  refine ((hasDerivWithinAt_const t₀ s (1 : ℝ)).div hden hne).congr_deriv ?_
  have hcpos : 0 < Real.cosh (d i j / 2) := Real.cosh_pos _
  dsimp only [Function.comp_apply, Pi.pow_apply, d]
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp; ring

private lemma hasDerivWithinAt_tanh_sq (d₀ : V → V → ℝ) {i j : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivWithinAt (fun t ↦ Real.tanh (hyperConformalScale (u t) d₀ i j / 2) ^ 2)
      (Real.tanh (d i j / 2) ^ 2 * (1 / Real.cosh (d i j / 2) ^ 2) * (u' i + u' j)) s t₀ := by
  intro d
  have hhalf := (hasDerivWithinAt_hyperConformalScale d₀ hdi hdj).div_const 2
  refine (((hasDerivAt_tanh (d i j / 2)).comp_hasDerivWithinAt t₀ hhalf).pow 2).congr_deriv ?_
  dsimp only [Function.comp_apply, d]; ring

private lemma hasDerivWithinAt_tan_hyperHalfAngleDiff {T : AbstractSimplicialComplex V}
    (d₀ : V → V → ℝ) {i j k : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀)) (htri : IsTriangle T i j k)
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivWithinAt (fun t ↦ Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k))
      ((1 + Real.tan (hyperHalfAngleDiff d i j k) ^ 2) *
        hyperHalfAngleDiffTimeDeriv d₀ (u t₀) u' i j k) s t₀ := by
  intro d
  have hθ := hasDerivWithinAt_hyperHalfAngleDiff (d0_symm_of_scale_isPHMetric hdu)
    (d0_pos_of_scale_isPHMetric hdu htri.adj_12) (d0_pos_of_scale_isPHMetric hdu htri.adj_13)
    (d0_pos_of_scale_isPHMetric hdu htri.adj_23)
    (isHyperTriAdmissible_of_scale_isPHMetric hdu htri) hdi hdj hdk
  have hcos := cos_hyperHalfAngleDiff_ne_zero hdu htri
  refine ((Real.hasDerivAt_tan hcos).comp_hasDerivWithinAt t₀ hθ).congr_deriv ?_
  rw [one_div_cos_sq_eq_one_add_tan_sq hcos]

/-- Time derivative of `hyperEdgeWeightB` along a curve (`Eq:HBt`). -/
theorem hasDerivWithinAt_hyperEdgeWeightB {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i j : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ k : V, IsTriangle T i j k → HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j)
      (hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j) s t₀ := by
  classical
  let _ : Fintype {k : V // IsTriangle T i j k} := (hT.edge_tri_finite i j).fintype
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun (k : {k : V // IsTriangle T i j k}) _ ↦
    hasDerivWithinAt_tan_hyperHalfAngleDiff d₀ hdu k.2 hdi hdj (hdk k.1 k.2)
  have hprod := (hasDerivWithinAt_inv_two_cosh_sq d₀ (i := i) (j := j) hdi hdj).mul hsum
  have hfun : (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j) =
      (fun t ↦ 1 / (2 * Real.cosh (hyperConformalScale (u t) d₀ i j / 2) ^ 2)) *
        (∑ k : {k : V // IsTriangle T i j k},
          fun t ↦ Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j k.1)) := by
    ext t; simp only [Pi.mul_apply, Finset.sum_apply]
    rw [hyperEdgeWeightB_def, finsum_eq_sum_of_fintype]
  rw [hfun]
  refine hprod.congr_deriv ?_
  rw [hyperEdgeWeightBTimeDeriv_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Finset.sum_apply]

/-- Explicit two-opposite-triangle form of `hasDerivWithinAt_hyperEdgeWeightB` (`Eq:HBt`). -/
theorem hasDerivWithinAt_hyperEdgeWeightB_two_opp {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i j k₁ k₂ : V}
    (hne : k₁ ≠ k₂) (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂)
    {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk₁ : HasDerivWithinAt (fun t ↦ u t k₁) (u' k₁) s t₀)
    (hdk₂ : HasDerivWithinAt (fun t ↦ u t k₂) (u' k₂) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    HasDerivWithinAt (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j)
      (-(1 / 2 : ℝ) * (1 / Real.cosh (d i j / 2) ^ 2) * Real.tanh (d i j / 2) ^ 2 *
          (u' i + u' j) *
          (Real.tan (hyperHalfAngleDiff d i j k₁) + Real.tan (hyperHalfAngleDiff d i j k₂)) +
        (1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
          ((1 / Real.cos (hyperHalfAngleDiff d i j k₁) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ (u t₀) u' i j k₁ +
            (1 / Real.cos (hyperHalfAngleDiff d i j k₂) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ (u t₀) u' i j k₂)) s t₀ := by
  intro d
  have hdk : ∀ k : V, IsTriangle T i j k → HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀ :=
    fun k hk ↦ by rcases (hopp k).mp hk with rfl | rfl <;> assumption
  refine (hasDerivWithinAt_hyperEdgeWeightB hT d₀ hdu hdi hdj hdk).congr_deriv ?_
  rw [hyperEdgeWeightBTimeDeriv_eq_of_two_opp T d₀ (u t₀) u' hne hopp,
    one_div_cos_sq_eq_one_add_tan_sq
      (cos_hyperHalfAngleDiff_ne_zero hdu ((hopp k₁).mpr (Or.inl rfl))),
    one_div_cos_sq_eq_one_add_tan_sq
      (cos_hyperHalfAngleDiff_ne_zero hdu ((hopp k₂).mpr (Or.inr rfl)))]

/-- Time derivative of `hyperAreaWeightA` along a curve (`Eq:HAt`). -/
theorem hasDerivWithinAt_hyperAreaWeightA {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperAreaWeightA T (hyperConformalScale (u t) d₀) i)
      (hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i) s t₀ := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  let _ : ∀ j : {j : V // T.oneSkeleton.Adj i j}, Fintype {k : V // IsTriangle T i j.1 k} :=
    fun j ↦ (hT.edge_tri_finite i j.1).fintype
  have hterm : ∀ j : {j : V // T.oneSkeleton.Adj i j},
      HasDerivWithinAt (fun t ↦ Real.tanh (hyperConformalScale (u t) d₀ i j.1 / 2) ^ 2 *
          ∑ k : {k : V // IsTriangle T i j.1 k},
            Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j.1 k.1)) _ s t₀ :=
    fun j ↦ by
      have hsum := HasDerivWithinAt.sum (u := Finset.univ)
        fun (k : {k : V // IsTriangle T i j.1 k}) _ ↦ hasDerivWithinAt_tan_hyperHalfAngleDiff
          d₀ hdu k.2 hdi (hdj j.1 j.2) (hdj k.1 k.2.adj_13)
      have hprod := (hasDerivWithinAt_tanh_sq d₀ (i := i) (j := j.1) hdi (hdj j.1 j.2)).mul hsum
      have hfun : (fun t ↦ Real.tanh (hyperConformalScale (u t) d₀ i j.1 / 2) ^ 2 *
            ∑ k : {k : V // IsTriangle T i j.1 k},
              Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j.1 k.1)) =
          (fun t ↦ Real.tanh (hyperConformalScale (u t) d₀ i j.1 / 2) ^ 2) *
            (∑ k : {k : V // IsTriangle T i j.1 k}, fun t ↦
              Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j.1 k.1)) := by
        ext t; simp only [Pi.mul_apply, Finset.sum_apply]
      rwa [hfun]
  have hfun : (fun t ↦ hyperAreaWeightA T (hyperConformalScale (u t) d₀) i) =
      ∑ j : {j : V // T.oneSkeleton.Adj i j},
        fun t ↦ Real.tanh (hyperConformalScale (u t) d₀ i j.1 / 2) ^ 2 *
          ∑ k : {k : V // IsTriangle T i j.1 k},
            Real.tan (hyperHalfAngleDiff (hyperConformalScale (u t) d₀) i j.1 k.1) := by
    ext t; simp only [Finset.sum_apply]
    rw [hyperAreaWeightA_def, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [finsum_eq_sum_of_fintype]
  rw [hfun]
  refine (HasDerivWithinAt.sum (u := Finset.univ) fun j _ ↦ hterm j).congr_deriv ?_
  rw [hyperAreaWeightATimeDeriv_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_apply, finsum_eq_sum_of_fintype]; ring

private theorem hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    (d₀ : V → V → ℝ) {i : V} {u : ℝ → V → ℝ} {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      (hyperCurvatureTimeDeriv T d₀ (u t₀) u' i) s t₀ := by
  let d₁ := hyperConformalScale (u t₀) d₀
  let v : ℝ → V → ℝ := fun t x ↦ u t x - u t₀ x
  have hv0 : v t₀ = 0 := by ext x; simp [v]
  have hv_scale : ∀ t : ℝ, hyperConformalScale (v t) d₁ = hyperConformalScale (u t) d₀ :=
    fun t ↦ by rw [hyperConformalScale_hyperConformalScale]; congr 1; ext x; simp [v]
  have hadm : IsHyperStarAdmissible T d₁ i (v t₀) := by
    rw [hv0]; exact isHyperStarAdmissible_of_isPHMetric hdu (by simpa using hdu) i
  have hder := hasDerivWithinAt_hyperCurvature_conformalScale' hT hdu hadm
    (hdi.sub_const (u t₀ i)) (fun j hij ↦ (hdj j hij).sub_const (u t₀ j))
  have hfun : (fun t ↦ hyperCurvature T (hyperConformalScale (v t) d₁) i) =
      fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i := by ext t; rw [hv_scale]
  rw [hfun] at hder
  refine hder.congr_deriv ?_
  have hderiv_eq : ∀ a b : V, hyperCurvatureDeriv T d₁ (v t₀) a b =
      hyperCurvatureDeriv T d₀ (u t₀) a b := fun a b ↦ by
    rw [hyperCurvatureDeriv_def, hyperCurvatureDeriv_def, hv_scale t₀]
  rw [hyperCurvatureTimeDeriv_apply, hderiv_eq i i]
  exact congrArg _ (finsum_congr fun j ↦ by rw [hderiv_eq i j.1])

/-- Expanded double-sum form of the hyperbolic curvature evolution equation (`Prop:HSecondDer`,
`Eq:HKt`). -/
theorem hasDerivWithinAt_hyperCurvature_flow {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i : V} {u : ℝ → V → ℝ}
    {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (hyperCurvatureFlowRHS T d₀ (u t₀) i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ u t j) (hyperCurvatureFlowRHS T d₀ (u t₀) j) s t₀) :
    let d := hyperConformalScale (u t₀) d₀
    let K := fun v ↦ hyperCurvature T d v
    HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
      (-(hyperCurvatureDeriv T d₀ (u t₀) i i *
          (hyperCurvatureDeriv T d₀ (u t₀) i i * K i +
            ∑ᶠ k : {k : V // T.oneSkeleton.Adj i k},
              hyperCurvatureDeriv T d₀ (u t₀) i k.1 * K k.1) +
        ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
          hyperCurvatureDeriv T d₀ (u t₀) i j.1 *
            (hyperCurvatureDeriv T d₀ (u t₀) j.1 j.1 * K j.1 +
              ∑ᶠ k : {k : V // T.oneSkeleton.Adj j.1 k},
                hyperCurvatureDeriv T d₀ (u t₀) j.1 k.1 * K k.1))) s t₀ := by
  refine (hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric
    hT d₀ hdu hdi hdj).congr_deriv ?_
  rw [hyperCurvatureTimeDeriv_apply, hyperCurvatureFlowRHS_eq_neg_sum_deriv hT d₀ (u t₀) i]
  have hsum : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperCurvatureDeriv T d₀ (u t₀) i j.1 * hyperCurvatureFlowRHS T d₀ (u t₀) j.1) =
      -∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperCurvatureDeriv T d₀ (u t₀) i j.1 *
          (hyperCurvatureDeriv T d₀ (u t₀) j.1 j.1 *
              hyperCurvature T (hyperConformalScale (u t₀) d₀) j.1 +
            ∑ᶠ k : {k : V // T.oneSkeleton.Adj j.1 k},
              hyperCurvatureDeriv T d₀ (u t₀) j.1 k.1 *
                hyperCurvature T (hyperConformalScale (u t₀) d₀) k.1) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun j ↦ by
      rw [hyperCurvatureFlowRHS_eq_neg_sum_deriv hT d₀ (u t₀) j.1]; ring
  rw [hsum]; dsimp only; ring

/-- Time derivative of `hyperCurvatureFlowRHS T d₀ (u t) i` along a curve (`Eq:HSecondDer`). -/
theorem hasDerivWithinAt_hyperCurvatureFlowRHS {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀))
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ j : V, T.oneSkeleton.Adj i j → ∀ k : V, T.oneSkeleton.Adj j k →
      HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    HasDerivWithinAt (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i)
      (hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i) s t₀ := by
  classical
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  have hK'i := hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric hT d₀ hdu hdi hdj
  have hK'j : ∀ j : {j : V // T.oneSkeleton.Adj i j},
      HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) j.1)
        (hyperCurvatureTimeDeriv T d₀ (u t₀) u' j.1) s t₀ := fun j ↦
    hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric hT d₀ hdu
      (hdj j.1 j.2) (hdk j.1 j.2)
  have hB' : ∀ j : {j : V // T.oneSkeleton.Adj i j},
      HasDerivWithinAt (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j.1)
        (hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j.1) s t₀ := fun j ↦
    hasDerivWithinAt_hyperEdgeWeightB hT d₀ hdu hdi (hdj j.1 j.2) (fun k hk ↦ hdj k hk.adj_13)
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ ↦ (hB' j).mul ((hK'j j).sub hK'i)
  have hsub := hsum.sub ((hasDerivWithinAt_hyperAreaWeightA hT d₀ hdu hdi hdj).mul hK'i)
  have hfun : (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i) =
      (∑ j : {j : V // T.oneSkeleton.Adj i j},
        fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j.1 *
          (hyperCurvature T (hyperConformalScale (u t) d₀) j.1 -
            hyperCurvature T (hyperConformalScale (u t) d₀) i)) -
        fun t ↦ hyperAreaWeightA T (hyperConformalScale (u t) d₀) i *
          hyperCurvature T (hyperConformalScale (u t) d₀) i := by
    ext t; simp only [Pi.sub_apply, Finset.sum_apply]
    rw [hyperCurvatureFlowRHS_def, finsum_eq_sum_of_fintype]
  rw [hfun]
  refine hsub.congr_deriv ?_
  rw [hyperCurvatureFlowRHSTimeDeriv_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  simp only [Pi.sub_apply]; ring

/-- Second time derivative of `u_i` along a hyperbolic Calabi flow solution (`Prop:HSecondDer`,
`Eq:HSecondDer`). -/
theorem IsHyperCalabiFlowSolution.hasDerivWithinAt_hyperCurvatureFlowRHS
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    {d₀ : V → V → ℝ} {u : ℝ → V → ℝ} {T_end : ℝ}
    (hu : IsHyperCalabiFlowSolution T d₀ u T_end) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T_end) (i : V) :
    HasDerivWithinAt (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i)
      (hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀)
        (fun v ↦ hyperCurvatureFlowRHS T d₀ (u t₀) v) i) (Icc 0 T_end) t₀ :=
  Papers.arxiv_2610_25745.hasDerivWithinAt_hyperCurvatureFlowRHS hT d₀
    (hu.isPHMetric ht₀) (hu.hasDerivWithinAt ht₀ i) (fun j _ ↦ hu.hasDerivWithinAt ht₀ j)
    (fun _ _ k _ ↦ hu.hasDerivWithinAt ht₀ k)

/-! ### 3. Uniform First-Derivative Bound (`Lem: HUniformFirstDer`) -/

/-- Static uniform first-derivative bound (`Lem: HUniformFirstDer`):
`|hyperCurvatureFlowRHS T d₀ u i| ≤ hyperC1 ε D` whenever `u * d₀` is `ε`-nondegenerate. -/
theorem abs_hyperCurvatureFlowRHS_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u : V → ℝ}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε) (i : V) :
    |hyperCurvatureFlowRHS T d₀ u i| ≤ hyperC1 ε D := by
  let d := hyperConformalScale u d₀
  have hε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hsum : |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T d i j.1 * (hyperCurvature T d j.1 - hyperCurvature T d i)| ≤
      Real.pi * (D : ℝ) ^ 2 * Real.cot ε := by
    have hbd := hT.abs_finsum_adj_le i
      (fun j ↦ hyperEdgeWeightB T d i j * (hyperCurvature T d j - hyperCurvature T d i))
      (mul_nonneg hcot_nn (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg D))) fun j hij ↦ by
        rw [abs_mul]
        exact mul_le_mul (hyperEdgeWeightB_abs_le hT hdu hnd hij)
          (hyperCurvature_bounds hT hdu i j).2.2 (abs_nonneg _) hcot_nn
    linarith [show (D : ℝ) * (Real.cot ε * (Real.pi * (D : ℝ))) =
      Real.pi * (D : ℝ) ^ 2 * Real.cot ε by ring]
  have hAK : |hyperAreaWeightA T d i * hyperCurvature T d i| ≤
      2 * (D : ℝ) * ((D : ℝ) + 2) * Real.pi * Real.cot ε := by
    rw [abs_mul]
    have hmul := mul_le_mul (hyperAreaWeightA_abs_le hT hdu hnd i)
      (abs_hyperCurvature_le hT hdu i) (abs_nonneg _) (by positivity)
    linarith [show (2 * (D : ℝ) * Real.cot ε) * (((D : ℝ) + 2) * Real.pi) =
      2 * (D : ℝ) * ((D : ℝ) + 2) * Real.pi * Real.cot ε by ring]
  rw [hyperCurvatureFlowRHS_def, hyperC1_def]
  exact (abs_sub _ _).trans (add_le_add hsum hAK)

/-- Dynamic uniform first-derivative bound (`Lem: HUniformFirstDer`) along a solution. -/
theorem abs_derivWithinAt_hyperCalabiFlow_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} {u : ℝ → V → ℝ}
    {T_end : ℝ} (hT_end : 0 < T_end) (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    {t : ℝ} (ht : t ∈ Icc 0 T_end) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale (u t) d₀) ε) (i : V) :
    |hyperCurvatureFlowRHS T d₀ (u t) i| ≤ hyperC1 ε D ∧
      |derivWithin (fun s ↦ u s i) (Icc 0 T_end) t| ≤ hyperC1 ε D := by
  have hle := abs_hyperCurvatureFlowRHS_le hT d₀ (hu.isPHMetric ht) hnd i
  have hder := (hu.hasDerivWithinAt ht i).derivWithin (uniqueDiffOn_Icc hT_end t ht)
  exact ⟨hle, hder ▸ hle⟩

/-! ### 4. Uniform Higher-Derivative Bounds (`Prop: HUniformHigherDer`) -/

/-- General pointwise curvature time-derivative bound:
`|hyperCurvatureTimeDeriv T d₀ u u' i| ≤ 4 D cot(ε) * M`. -/
theorem abs_hyperCurvatureTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u u' : V → ℝ} {i : V}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (hu'i : |u' i| ≤ M) (hu'j : ∀ j : V, T.oneSkeleton.Adj i j → |u' j| ≤ M) :
    |hyperCurvatureTimeDeriv T d₀ u u' i| ≤ 4 * (D : ℝ) * Real.cot ε * M := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans hu'i
  let d₁ := hyperConformalScale u d₀
  have hdu0 : IsPHMetric T (hyperConformalScale 0 d₁) := by rwa [hyperConformalScale_zero]
  have hnd0 : IsPHUniformlyNondegenerate T (hyperConformalScale 0 d₁) ε := by
    rwa [hyperConformalScale_zero]
  have hderiv_eq : ∀ a b : V, hyperCurvatureDeriv T d₁ 0 a b = hyperCurvatureDeriv T d₀ u a b :=
    fun a b ↦ by rw [hyperCurvatureDeriv_def, hyperCurvatureDeriv_def, hyperConformalScale_zero]
  have hsum_eq : (∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₁ 0 i j.1|) =
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ u i j.1| :=
    finsum_congr fun j ↦ by rw [hderiv_eq i j.1]
  have hsum_bd : |hyperCurvatureDeriv T d₀ u i i| +
      ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ u i j.1| ≤
      4 * (D : ℝ) * Real.cot ε := by
    have h0 := (hyperCurvatureDeriv_bounds hT hdu hdu0 hnd0).2.2.2 i
    rwa [hderiv_eq i i, hsum_eq] at h0
  let _ : Fintype {j : V // T.oneSkeleton.Adj i j} := (hT.adj_finite i).fintype
  rw [hyperCurvatureTimeDeriv_apply, finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_fintype] at hsum_bd
  have h1 : |hyperCurvatureDeriv T d₀ u i i * u' i| ≤ |hyperCurvatureDeriv T d₀ u i i| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu'i (abs_nonneg _)
  have h2 : |∑ j : {j : V // T.oneSkeleton.Adj i j}, hyperCurvatureDeriv T d₀ u i j.1 * u' j.1| ≤
      (∑ j : {j : V // T.oneSkeleton.Adj i j}, |hyperCurvatureDeriv T d₀ u i j.1|) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu'j j.1 j.2) (abs_nonneg _)
  linarith [(abs_add_le _ _).trans (add_le_add h1 h2), mul_le_mul_of_nonneg_right hsum_bd hM]

/-- General pointwise angle time-derivative bound (`Eq:HAngleDer`):
`|hyperTriAngleTimeDeriv d₀ u u' a b c| ≤ (2 / sin^2(ε) + 1) * cot(ε) * M`. -/
theorem abs_hyperTriAngleTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u u' : V → ℝ} {a b c : V}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) (htri : IsTriangle T a b c) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (ha : |u' a| ≤ M) (hb : |u' b| ≤ M) (hc : |u' c| ≤ M) :
    |hyperTriAngleTimeDeriv d₀ u u' a b c| ≤ (2 / Real.sin ε ^ 2 + 1) * Real.cot ε * M := by
  let d := hyperConformalScale u d₀
  obtain ⟨hε, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hp_bd : ∀ (x y z : V), IsTriangle T x y z →
      |(1 / (2 * Real.cosh (d x y / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d x y z)| ≤
        (1 / 2 : ℝ) * Real.cot ε := fun x y z hxyz ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_inv_two_cosh_sq_le_half _) (abs_tan_hyperHalfAngleDiff_le_cot hdu hxyz
      hε (hnd_ang _ _ _ hxyz) (hnd_ang _ _ _ hxyz.rot) (hnd_ang _ _ _ hxyz.rot'))
      (abs_nonneg _) (by positivity)
  rw [hyperTriAngleTimeDeriv_apply]; dsimp only
  set pab := (1 / (2 * Real.cosh (d a b / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d a b c)
  set pac := (1 / (2 * Real.cosh (d a c / 2) ^ 2)) * Real.tan (hyperHalfAngleDiff d a c b)
  have hp1 := hp_bd a b c htri; have hp2 := hp_bd a c b htri.swap_23
  have hc1 := cosh_le_two_div_sin_sq_of_angles_ge
    hdu htri hε (hnd_ang _ _ _ htri) (hnd_ang _ _ _ htri.rot) (hnd_ang _ _ _ htri.rot')
  have hc2 := cosh_le_two_div_sin_sq_of_angles_ge hdu htri.swap_23 hε
    (hnd_ang _ _ _ htri.swap_23) (hnd_ang _ _ _ htri.swap_23.rot)
    (hnd_ang _ _ _ htri.swap_23.rot')
  have ht1 : |-Real.cosh (d a b) * pab| ≤ (2 / Real.sin ε ^ 2) * ((1 / 2 : ℝ) * Real.cot ε) := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (Real.cosh_pos _)]
    exact mul_le_mul hc1 hp1 (abs_nonneg _) (by positivity)
  have ht2 : |Real.cosh (d a c) * pac| ≤ (2 / Real.sin ε ^ 2) * ((1 / 2 : ℝ) * Real.cot ε) := by
    rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
    exact mul_le_mul hc2 hp2 (abs_nonneg _) (by positivity)
  have hdiag : |-Real.cosh (d a b) * pab - Real.cosh (d a c) * pac| ≤
      (2 / Real.sin ε ^ 2) * Real.cot ε := by
    linarith [abs_sub (-Real.cosh (d a b) * pab) (Real.cosh (d a c) * pac)]
  have h_a : |(-Real.cosh (d a b) * pab - Real.cosh (d a c) * pac) * u' a| ≤
      (2 / Real.sin ε ^ 2) * Real.cot ε * M := by
    rw [abs_mul]; exact mul_le_mul hdiag ha (abs_nonneg _) (by positivity)
  have h_b : |pab * u' b| ≤ (1 / 2 : ℝ) * Real.cot ε * M := by
    rw [abs_mul]; exact mul_le_mul hp1 hb (abs_nonneg _) (by positivity)
  have h_c : |pac * u' c| ≤ (1 / 2 : ℝ) * Real.cot ε * M := by
    rw [abs_mul]; exact mul_le_mul hp2 hc (abs_nonneg _) (by positivity)
  have htri_all := (abs_add_le _ (pac * u' c)).trans (add_le_add (abs_add_le
    ((-Real.cosh (d a b) * pab - Real.cosh (d a c) * pac) * u' a) (pab * u' b)) le_rfl)
  linarith [show (2 / Real.sin ε ^ 2 + 1) * Real.cot ε * M =
    (2 / Real.sin ε ^ 2) * Real.cot ε * M + (1 / 2 : ℝ) * Real.cot ε * M +
      (1 / 2 : ℝ) * Real.cot ε * M by ring]

/-- General pointwise half-angle combination time-derivative bound. -/
theorem abs_hyperHalfAngleDiffTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u u' : V → ℝ} {a b c : V}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) (htri : IsTriangle T a b c) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (ha : |u' a| ≤ M) (hb : |u' b| ≤ M) (hc : |u' c| ≤ M) :
    |hyperHalfAngleDiffTimeDeriv d₀ u u' a b c| ≤
      (3 / 2 : ℝ) * ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε * M) := by
  have h1 := abs_hyperTriAngleTimeDeriv_le hT d₀ hdu htri hnd ha hb hc
  have h2 := abs_hyperTriAngleTimeDeriv_le hT d₀ hdu htri.rot hnd hb hc ha
  have h3 := abs_hyperTriAngleTimeDeriv_le hT d₀ hdu htri.rot' hnd hc ha hb
  rw [hyperHalfAngleDiffTimeDeriv_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(abs_sub _ (hyperTriAngleTimeDeriv d₀ u u' c a b)).trans
    (add_le_add (abs_add_le (hyperTriAngleTimeDeriv d₀ u u' a b c)
      (hyperTriAngleTimeDeriv d₀ u u' b c a)) le_rfl)]

private lemma abs_finsum_sec_sq_mul_hyperHalfAngleDiffTimeDeriv_le
    {T : AbstractSimplicialComplex V} {D : ℕ} (hT : IsInfiniteSurfaceTriangulation T D)
    (d₀ : V → V → ℝ) {u u' : V → ℝ} {i j : V} (hij : T.oneSkeleton.Adj i j)
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (hi : |u' i| ≤ M) (hj : |u' j| ≤ M) (hk : ∀ k : V, IsTriangle T i j k → |u' k| ≤ M) :
    |∑ᶠ k : {k : V // IsTriangle T i j k},
        (1 + Real.tan (hyperHalfAngleDiff (hyperConformalScale u d₀) i j k.1) ^ 2) *
          hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1| ≤
      3 * (1 + Real.cot ε ^ 2) * ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε) * M := by
  let d := hyperConformalScale u d₀
  obtain ⟨hε, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  obtain ⟨k₁, k₂, hne, hopp⟩ := hT.exists_two_opp hij
  rw [finsum_edge_tri_eq_add hne hopp (fun k ↦
    (1 + Real.tan (hyperHalfAngleDiff d i j k) ^ 2) * hyperHalfAngleDiffTimeDeriv d₀ u u' i j k)]
  have hterm : ∀ k : V, IsTriangle T i j k →
      |(1 + Real.tan (hyperHalfAngleDiff d i j k) ^ 2) *
          hyperHalfAngleDiffTimeDeriv d₀ u u' i j k| ≤
        (1 + Real.cot ε ^ 2) *
          ((3 / 2 : ℝ) * ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε * M)) := fun k htri ↦ by
    have htan := abs_tan_hyperHalfAngleDiff_le_cot hdu htri hε
      (hnd_ang _ _ _ htri) (hnd_ang _ _ _ htri.rot) (hnd_ang _ _ _ htri.rot')
    have htan_sq : Real.tan (hyperHalfAngleDiff d i j k) ^ 2 ≤ Real.cot ε ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hcot_nn])
    have hsec : |1 + Real.tan (hyperHalfAngleDiff d i j k) ^ 2| ≤ 1 + Real.cot ε ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    rw [abs_mul]
    exact mul_le_mul hsec
      (abs_hyperHalfAngleDiffTimeDeriv_le hT d₀ hdu htri hnd hi hj (hk k htri))
      (abs_nonneg _) (by positivity)
  linarith [abs_add_le
    ((1 + Real.tan (hyperHalfAngleDiff d i j k₁) ^ 2) *
      hyperHalfAngleDiffTimeDeriv d₀ u u' i j k₁)
    ((1 + Real.tan (hyperHalfAngleDiff d i j k₂) ^ 2) *
      hyperHalfAngleDiffTimeDeriv d₀ u u' i j k₂),
    hterm k₁ ((hopp k₁).mpr (Or.inl rfl)), hterm k₂ ((hopp k₂).mpr (Or.inr rfl))]

/-- General pointwise edge-weight time-derivative bound (`eq:HBt-bound`). -/
theorem abs_hyperEdgeWeightBTimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u u' : V → ℝ} {i j : V}
    (hij : T.oneSkeleton.Adj i j) (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (hi : |u' i| ≤ M) (hj : |u' j| ≤ M)
    (hk : ∀ k : V, IsTriangle T i j k → |u' k| ≤ M) :
    |hyperEdgeWeightBTimeDeriv T d₀ u u' i j| ≤
      (2 * Real.cot ε + (3 / 2 : ℝ) * (1 + Real.cot ε ^ 2) *
        ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε)) * M := by
  let d := hyperConformalScale u d₀
  have hM : 0 ≤ M := (abs_nonneg _).trans hi
  have hε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have ht1 : |-(1 / 2 : ℝ) * (1 / Real.cosh (d i j / 2) ^ 2) * Real.tanh (d i j / 2) ^ 2 *
        (u' i + u' j) *
        ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)| ≤
      2 * Real.cot ε * M := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |1 / Real.cosh (d i j / 2) ^ 2| * |Real.tanh (d i j / 2) ^ 2| *
          |u' i + u' j| *
          |∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)|
        ≤ (1 / 2 : ℝ) * 1 * 1 * (2 * M) * (2 * Real.cot ε) := by
          gcongr
          · exact abs_inv_cosh_sq_le_one _
          · exact abs_tanh_sq_le_one _
          · exact (abs_add_le _ _).trans (by linarith)
          · exact abs_finsum_tan_hyperHalfAngleDiff_le hT hdu hnd hij
      _ = 2 * Real.cot ε * M := by ring
  have ht2 : |(1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
        ∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 + Real.tan (hyperHalfAngleDiff d i j k.1) ^ 2) *
            hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1| ≤
      (3 / 2 : ℝ) * (1 + Real.cot ε ^ 2) * ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε) * M := by
    rw [abs_mul]
    linarith [mul_le_mul (abs_inv_two_cosh_sq_le_half (d i j / 2))
      (abs_finsum_sec_sq_mul_hyperHalfAngleDiffTimeDeriv_le hT d₀ hij hdu hnd hi hj hk)
      (abs_nonneg _) (by norm_num)]
  rw [hyperEdgeWeightBTimeDeriv_def]
  linarith [abs_add_le
    (-(1 / 2 : ℝ) * (1 / Real.cosh (d i j / 2) ^ 2) * Real.tanh (d i j / 2) ^ 2 * (u' i + u' j) *
      ∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1))
    ((1 / (2 * Real.cosh (d i j / 2) ^ 2)) *
      ∑ᶠ k : {k : V // IsTriangle T i j k},
        (1 + Real.tan (hyperHalfAngleDiff d i j k.1) ^ 2) *
          hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1)]

/-- General pointwise area-weight time-derivative bound (`eq:HAt-bound`). -/
theorem abs_hyperAreaWeightATimeDeriv_le {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u u' : V → ℝ} {i : V}
    (hdu : IsPHMetric T (hyperConformalScale u d₀)) {ε M : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) ε)
    (hi : |u' i| ≤ M) (hj : ∀ j : V, T.oneSkeleton.Adj i j → |u' j| ≤ M) :
    |hyperAreaWeightATimeDeriv T d₀ u u' i| ≤
      (D : ℝ) * (4 * Real.cot ε + 3 * (1 + Real.cot ε ^ 2) *
        ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε)) * M := by
  let d := hyperConformalScale u d₀
  have hM : 0 ≤ M := (abs_nonneg _).trans hi
  have hε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  let Cterm := (4 * Real.cot ε + 3 * (1 + Real.cot ε ^ 2) *
    ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε)) * M
  have hC_nn : 0 ≤ Cterm := by positivity
  rw [hyperAreaWeightATimeDeriv_def]
  have hbd := hT.abs_finsum_adj_le i (fun j ↦
      Real.tanh (d i j / 2) ^ 2 * (1 / Real.cosh (d i j / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)) *
          (u' i + u' j) +
        Real.tanh (d i j / 2) ^ 2 *
          ∑ᶠ k : {k : V // IsTriangle T i j k},
            (1 + Real.tan (hyperHalfAngleDiff d i j k.1) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1) hC_nn fun j hij ↦ by
    have ht1 : |Real.tanh (d i j / 2) ^ 2 * (1 / Real.cosh (d i j / 2) ^ 2) *
          (∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)) *
          (u' i + u' j)| ≤ 4 * Real.cot ε * M := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |Real.tanh (d i j / 2) ^ 2| * |1 / Real.cosh (d i j / 2) ^ 2| *
            |∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)| *
            |u' i + u' j|
          ≤ 1 * 1 * (2 * Real.cot ε) * (2 * M) := by
            gcongr
            · exact abs_tanh_sq_le_one _
            · exact abs_inv_cosh_sq_le_one _
            · exact abs_finsum_tan_hyperHalfAngleDiff_le hT hdu hnd hij
            · exact (abs_add_le _ _).trans (by linarith [hj j hij])
        _ = 4 * Real.cot ε * M := by ring
    have ht2 : |Real.tanh (d i j / 2) ^ 2 *
          ∑ᶠ k : {k : V // IsTriangle T i j k},
            (1 + Real.tan (hyperHalfAngleDiff d i j k.1) ^ 2) *
              hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1| ≤
        3 * (1 + Real.cot ε ^ 2) * ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε) * M := by
      rw [abs_mul]
      linarith [mul_le_mul (abs_tanh_sq_le_one (d i j / 2))
        (abs_finsum_sec_sq_mul_hyperHalfAngleDiffTimeDeriv_le hT d₀ hij hdu hnd
          hi (hj j hij) (fun k hk ↦ hj k hk.adj_13))
        (abs_nonneg _) zero_le_one]
    have hadd := abs_add_le
      (Real.tanh (d i j / 2) ^ 2 * (1 / Real.cosh (d i j / 2) ^ 2) *
        (∑ᶠ k : {k : V // IsTriangle T i j k}, Real.tan (hyperHalfAngleDiff d i j k.1)) *
        (u' i + u' j))
      (Real.tanh (d i j / 2) ^ 2 *
        ∑ᶠ k : {k : V // IsTriangle T i j k},
          (1 + Real.tan (hyperHalfAngleDiff d i j k.1) ^ 2) *
            hyperHalfAngleDiffTimeDeriv d₀ u u' i j k.1)
    dsimp only [Cterm]; linarith
  linarith [show (D : ℝ) * Cterm = (D : ℝ) * (4 * Real.cot ε + 3 * (1 + Real.cot ε ^ 2) *
    ((2 / Real.sin ε ^ 2 + 1) * Real.cot ε)) * M by dsimp only [Cterm]; ring]

private lemma four_mul_D_cot_hyperC1_le_hyperCK (ε : ℝ) (D : ℕ) :
    4 * (D : ℝ) * Real.cot ε * hyperC1 ε D ≤ hyperCK ε D := by
  rw [hyperC1_def, hyperCK_def]
  have := Real.pi_pos.le
  linarith [show 0 ≤ 4 * (D : ℝ) ^ 2 * Real.pi * Real.cot ε ^ 2 * ((D : ℝ) + 4) by positivity,
    show 16 * (D : ℝ) ^ 2 * ((D : ℝ) + 2) * Real.pi * Real.cot ε ^ 2 -
        4 * (D : ℝ) * Real.cot ε *
          (Real.pi * (D : ℝ) ^ 2 * Real.cot ε +
            2 * (D : ℝ) * ((D : ℝ) + 2) * Real.pi * Real.cot ε) =
        4 * (D : ℝ) ^ 2 * Real.pi * Real.cot ε ^ 2 * ((D : ℝ) + 4) by ring]

/-- General pointwise higher-derivative bounds (`Prop: HUniformHigherDer`, `eq:HKt-bound`,
`Eq:HAngleDer`, `eq:HBt-bound`, `eq:HAt-bound`, `Eq:HUniformHigherDer`) along any curve `u`
differentiable on the closed $2$-ball of `i` with `|u' v| ≤ hyperC1 ε D`. -/
theorem hyper_higherDer_bounds_of_derivWithinAt {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {i : V} {u : ℝ → V → ℝ}
    {u' : V → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀)) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale (u t₀) d₀) ε)
    (hu'_bd : ∀ v : V, |u' v| ≤ hyperC1 ε D)
    (hdi : HasDerivWithinAt (fun t ↦ u t i) (u' i) s t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivWithinAt (fun t ↦ u t j) (u' j) s t₀)
    (hdk : ∀ j : V, T.oneSkeleton.Adj i j → ∀ k : V, T.oneSkeleton.Adj j k →
      HasDerivWithinAt (fun t ↦ u t k) (u' k) s t₀) :
    (HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
        (hyperCurvatureTimeDeriv T d₀ (u t₀) u' i) s t₀ ∧
      |hyperCurvatureTimeDeriv T d₀ (u t₀) u' i| ≤ hyperCK ε D) ∧
    (∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) j)
        (hyperCurvatureTimeDeriv T d₀ (u t₀) u' j) s t₀ ∧
      |hyperCurvatureTimeDeriv T d₀ (u t₀) u' j| ≤ hyperCK ε D) ∧
    (∀ a b c : V, IsTriangle T a b c →
      |hyperTriAngleTimeDeriv d₀ (u t₀) u' a b c| ≤ hyperC2 ε D) ∧
    (∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j)
        (hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j) s t₀ ∧
      |hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j| ≤ hyperCB ε D) ∧
    (HasDerivWithinAt (fun t ↦ hyperAreaWeightA T (hyperConformalScale (u t) d₀) i)
        (hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i) s t₀ ∧
      |hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i| ≤ hyperCA ε D) ∧
    (HasDerivWithinAt (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i)
        (hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i) s t₀ ∧
      |hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i| ≤ hyperC3 ε D) := by
  have hε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hCB_nn := (hyperCB_pos hε (by linarith [Real.pi_pos]) hD).le
  have hCK_nn := (hyperCK_pos hε (by linarith [Real.pi_pos]) hD).le
  have hCA_nn := (hyperCA_pos hε (by linarith [Real.pi_pos]) hD).le
  have hcot_nn := (cot_pos_of_pos_lt_pi_div_two hε (by linarith [Real.pi_pos])).le
  have hK'i_der := hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric hT d₀ hdu hdi hdj
  have hK'i_bd : |hyperCurvatureTimeDeriv T d₀ (u t₀) u' i| ≤ hyperCK ε D :=
    (abs_hyperCurvatureTimeDeriv_le hT d₀ hdu hnd (hu'_bd i)
      (fun j _ ↦ hu'_bd j)).trans (four_mul_D_cot_hyperC1_le_hyperCK ε D)
  have hK'j : ∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) j)
        (hyperCurvatureTimeDeriv T d₀ (u t₀) u' j) s t₀ ∧
      |hyperCurvatureTimeDeriv T d₀ (u t₀) u' j| ≤ hyperCK ε D := fun j hij ↦
    ⟨hasDerivWithinAt_hyperCurvature_conformalScale_of_isPHMetric hT d₀ hdu (hdj j hij)
        (hdk j hij),
      (abs_hyperCurvatureTimeDeriv_le hT d₀ hdu hnd (hu'_bd j)
        (fun k _ ↦ hu'_bd k)).trans (four_mul_D_cot_hyperC1_le_hyperCK ε D)⟩
  have hθ_bd : ∀ a b c : V, IsTriangle T a b c →
      |hyperTriAngleTimeDeriv d₀ (u t₀) u' a b c| ≤ hyperC2 ε D := fun a b c htri ↦ by
    rw [hyperC2_def]
    exact (abs_hyperTriAngleTimeDeriv_le hT d₀ hdu htri hnd
      (hu'_bd a) (hu'_bd b) (hu'_bd c)).trans_eq (by ring)
  have hB : ∀ j : V, T.oneSkeleton.Adj i j →
      HasDerivWithinAt (fun t ↦ hyperEdgeWeightB T (hyperConformalScale (u t) d₀) i j)
        (hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j) s t₀ ∧
      |hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j| ≤ hyperCB ε D := fun j hij ↦
    ⟨hasDerivWithinAt_hyperEdgeWeightB hT d₀ hdu hdi (hdj j hij) (fun k hk ↦ hdj k hk.adj_13),
      by rw [hyperCB_def, hyperC2_def]
         exact (abs_hyperEdgeWeightBTimeDeriv_le hT d₀ hij hdu hnd
           (hu'_bd i) (hu'_bd j) (fun k _ ↦ hu'_bd k)).trans_eq (by ring)⟩
  have hA_der := hasDerivWithinAt_hyperAreaWeightA hT d₀ hdu hdi hdj
  have hA_bd : |hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i| ≤ hyperCA ε D := by
    rw [hyperCA_def, hyperC2_def]
    exact (abs_hyperAreaWeightATimeDeriv_le hT d₀ hdu hnd (hu'_bd i)
      (fun j _ ↦ hu'_bd j)).trans_eq (by ring)
  have hrhs_der := hasDerivWithinAt_hyperCurvatureFlowRHS hT d₀ hdu hdi hdj hdk
  let d := hyperConformalScale (u t₀) d₀
  let K := fun v ↦ hyperCurvature T d v
  let K' := hyperCurvatureTimeDeriv T d₀ (u t₀) u'
  have ht1 : |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j.1 * (K j.1 - K i)| ≤
      Real.pi * (D : ℝ) ^ 2 * hyperCB ε D := by
    have hbd := hT.abs_finsum_adj_le i
      (fun j ↦ hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j * (K j - K i))
      (mul_nonneg hCB_nn (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg D))) fun j hij ↦ by
        rw [abs_mul]
        exact mul_le_mul (hB j hij).2 (hyperCurvature_bounds hT hdu i j).2.2
          (abs_nonneg _) hCB_nn
    linarith [show (D : ℝ) * (hyperCB ε D * (Real.pi * (D : ℝ))) =
      Real.pi * (D : ℝ) ^ 2 * hyperCB ε D by ring]
  have ht2 : |∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
        hyperEdgeWeightB T d i j.1 * (K' j.1 - K' i)| ≤
      2 * (D : ℝ) * Real.cot ε * hyperCK ε D := by
    have hbd := hT.abs_finsum_adj_le i (fun j ↦ hyperEdgeWeightB T d i j * (K' j - K' i))
      (mul_nonneg hcot_nn (mul_nonneg zero_le_two hCK_nn)) fun j hij ↦ by
        rw [abs_mul]
        exact mul_le_mul (hyperEdgeWeightB_abs_le hT hdu hnd hij)
          ((abs_sub _ _).trans ((add_le_add (hK'j j hij).2 hK'i_bd).trans_eq (by ring)))
          (abs_nonneg _) hcot_nn
    linarith [show (D : ℝ) * (Real.cot ε * (2 * hyperCK ε D)) =
      2 * (D : ℝ) * Real.cot ε * hyperCK ε D by ring]
  have ht3 : |hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i * K i| ≤
      ((D : ℝ) + 2) * Real.pi * hyperCA ε D := by
    rw [abs_mul]
    have hmul := mul_le_mul hA_bd (abs_hyperCurvature_le hT hdu i) (abs_nonneg _) hCA_nn
    linarith [show hyperCA ε D * (((D : ℝ) + 2) * Real.pi) =
      ((D : ℝ) + 2) * Real.pi * hyperCA ε D by ring]
  have ht4 : |hyperAreaWeightA T d i * K' i| ≤ 2 * (D : ℝ) * Real.cot ε * hyperCK ε D := by
    rw [abs_mul]
    exact mul_le_mul (hyperAreaWeightA_abs_le hT hdu hnd i) hK'i_bd (abs_nonneg _) (by positivity)
  have hrhs_bd : |hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i| ≤ hyperC3 ε D := by
    let S₁ := ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      hyperEdgeWeightBTimeDeriv T d₀ (u t₀) u' i j.1 * (K j.1 - K i)
    let S₂ := ∑ᶠ j : {j : V // T.oneSkeleton.Adj i j},
      hyperEdgeWeightB T d i j.1 * (K' j.1 - K' i)
    let T₃ := hyperAreaWeightATimeDeriv T d₀ (u t₀) u' i * K i
    let T₄ := hyperAreaWeightA T d i * K' i
    have hdef : hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i = S₁ + S₂ - T₃ - T₄ := by rfl
    rw [hdef, hyperC3_def]
    linarith [abs_sub (S₁ + S₂ - T₃) T₄, abs_sub (S₁ + S₂) T₃, abs_add_le S₁ S₂]
  exact ⟨⟨hK'i_der, hK'i_bd⟩, hK'j, hθ_bd, hB, ⟨hA_der, hA_bd⟩, ⟨hrhs_der, hrhs_bd⟩⟩

/-- Uniform higher-derivative bounds (`Prop: HUniformHigherDer`, `Eq:HUniformHigherDer`) along
any hyperbolic Calabi flow solution `u` on `[0, T_end]`. -/
theorem hyperCurvature_higherDer_bounds_of_solution {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) {d₀ : V → V → ℝ} {u : ℝ → V → ℝ}
    {T_end : ℝ} (hT_end : 0 < T_end) (hu : IsHyperCalabiFlowSolution T d₀ u T_end)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T_end) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale (u t₀) d₀) ε) (i : V) :
    |derivWithin (fun t ↦ hyperCurvature T (hyperConformalScale (u t) d₀) i)
        (Icc 0 T_end) t₀| ≤ hyperCK ε D ∧
      HasDerivWithinAt (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀)
          (fun v ↦ hyperCurvatureFlowRHS T d₀ (u t₀) v) i) (Icc 0 T_end) t₀ ∧
      |derivWithin (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
        (Icc 0 T_end) t₀| ≤ hyperC3 ε D := by
  let u' : V → ℝ := fun v ↦ hyperCurvatureFlowRHS T d₀ (u t₀) v
  have hu'_bd : ∀ v : V, |u' v| ≤ hyperC1 ε D :=
    fun v ↦ abs_hyperCurvatureFlowRHS_le hT d₀ (hu.isPHMetric ht₀) hnd v
  have hmain := hyper_higherDer_bounds_of_derivWithinAt hT d₀ (hu.isPHMetric ht₀) hnd hu'_bd
    (hu.hasDerivWithinAt ht₀ i) (fun j _ ↦ hu.hasDerivWithinAt ht₀ j)
    (fun _ _ k _ ↦ hu.hasDerivWithinAt ht₀ k)
  have huniq := uniqueDiffOn_Icc hT_end t₀ ht₀
  have hdu_eq : EqOn (fun t ↦ derivWithin (fun s ↦ u s i) (Icc 0 T_end) t)
      (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i) (Icc 0 T_end) := fun t ht ↦
    (hu.hasDerivWithinAt ht i).derivWithin (uniqueDiffOn_Icc hT_end t ht)
  have hsnd_der := hmain.2.2.2.2.2.1.congr hdu_eq (hdu_eq ht₀)
  exact ⟨(hmain.1.1.derivWithin huniq) ▸ hmain.1.2, hsnd_der,
    (hsnd_der.derivWithin huniq) ▸ hmain.2.2.2.2.2.2⟩

/-- Finite-system active-set corollary: if `u` solves the hyperbolic Calabi flow ODE on `S_act`
across `s` (`UniqueDiffOn ℝ s`) and vanishes outside `S_act`, then every vertex `i : V` has a
second derivative within `s` at `t₀` bounded in absolute value by `hyperC3 ε D`. -/
theorem hyper_higherDer_bounds_of_activeSet {T : AbstractSimplicialComplex V} {D : ℕ}
    (hT : IsInfiniteSurfaceTriangulation T D) (d₀ : V → V → ℝ) {u : ℝ → V → ℝ}
    {s : Set ℝ} (hs_uniq : UniqueDiffOn ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hdu : IsPHMetric T (hyperConformalScale (u t₀) d₀)) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T (hyperConformalScale (u t₀) d₀) ε)
    (S_act : Set V)
    (hact : ∀ v ∈ S_act, ∀ t ∈ s,
      HasDerivWithinAt (fun τ ↦ u τ v) (hyperCurvatureFlowRHS T d₀ (u t) v) s t)
    (hinact : ∀ v ∉ S_act, ∀ t ∈ s, u t v = 0) (i : V) :
    ∃ u''_i : ℝ,
      HasDerivWithinAt (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) u''_i s t₀ ∧
      |derivWithin (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) s t₀| ≤ hyperC3 ε D := by
  classical
  have hε := (isPHUniformlyNondegenerate_iff.mp hnd).1
  have hpi3 := hyper_epsilon_lt_pi_div_three hT hdu hnd
  have hD : 0 < D := by have := hT.three_le_degreeBound; omega
  have hC1_nn := (hyperC1_pos hε (by linarith [Real.pi_pos]) hD).le
  have hC3_nn := (hyperC3_pos hε (by linarith [Real.pi_pos]) hD).le
  let u' : V → ℝ := fun v ↦ if v ∈ S_act then hyperCurvatureFlowRHS T d₀ (u t₀) v else 0
  have hu'_der : ∀ v : V, HasDerivWithinAt (fun t ↦ u t v) (u' v) s t₀ := fun v ↦ by
    by_cases hv : v ∈ S_act
    · simpa [u', hv] using hact v hv t₀ ht₀
    · simpa [u', hv] using (hasDerivWithinAt_const t₀ s (0 : ℝ)).congr
        (fun t ht ↦ hinact v hv t ht) (hinact v hv t₀ ht₀)
  have hu'_bd : ∀ v : V, |u' v| ≤ hyperC1 ε D := fun v ↦ by
    by_cases hv : v ∈ S_act
    · simpa [u', hv] using abs_hyperCurvatureFlowRHS_le hT d₀ hdu hnd v
    · simpa [u', hv] using hC1_nn
  by_cases hi : i ∈ S_act
  · have hmain := hyper_higherDer_bounds_of_derivWithinAt hT d₀ hdu hnd hu'_bd
      (hu'_der i) (fun j _ ↦ hu'_der j) (fun _ _ k _ ↦ hu'_der k)
    have hdu_eq : EqOn (fun t ↦ derivWithin (fun τ ↦ u τ i) s t)
        (fun t ↦ hyperCurvatureFlowRHS T d₀ (u t) i) s := fun t ht ↦
      (hact i hi t ht).derivWithin (hs_uniq t ht)
    have hsnd_der := hmain.2.2.2.2.2.1.congr hdu_eq (hdu_eq ht₀)
    exact ⟨hyperCurvatureFlowRHSTimeDeriv T d₀ (u t₀) u' i, hsnd_der,
      (hsnd_der.derivWithin (hs_uniq t₀ ht₀)) ▸ hmain.2.2.2.2.2.2⟩
  · have hdu_eq : EqOn (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) (fun _ ↦ 0) s := fun t ht ↦
      ((hasDerivWithinAt_const t s (0 : ℝ)).congr (fun τ hτ ↦ hinact i hi τ hτ)
        (hinact i hi t ht)).derivWithin (hs_uniq t ht)
    have hsnd_der : HasDerivWithinAt (fun t ↦ derivWithin (fun τ ↦ u τ i) s t) 0 s t₀ :=
      (hasDerivWithinAt_const t₀ s (0 : ℝ)).congr hdu_eq (hdu_eq ht₀)
    refine ⟨0, hsnd_der, ?_⟩
    rw [hsnd_der.derivWithin (hs_uniq t₀ ht₀), abs_zero]; exact hC3_nn

end HyperbolicEstimatesSection

end Papers.arxiv_2610_25745
