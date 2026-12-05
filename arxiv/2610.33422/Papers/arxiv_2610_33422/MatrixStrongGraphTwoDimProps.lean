module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs
public import Papers.arxiv_2610_33422.MatrixStrongGraphTwoDimDecomp

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNilpotent
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimStrong
import PaperLib.Analysis.Matrix.NumericalRange
import Papers.arxiv_2610_33422.Properties

/-!
# Two-Dimensional Matrix Strong Orthograph Propositions (`arXiv:2610.33422`, Section 4)

This module formalizes Propositions 4.6 and 4.7 of
Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi, *Orthograph related to mutual (strong) numerical radius
orthogonality on operator algebra* (`arXiv:2610.33422`), establishing trace-modulus invariance along
`NI₁`-edges and distance `≤ 2` inside `NI₂`.

## Main declarations

- `Papers.arxiv_2610_33422.prop_3_4_aux`, `Papers.arxiv_2610_33422.prop_3_4`:
  trace-modulus invariance for unit-norm mutually strong numerical radius orthogonal matrices in
  `NI₁`.
- `Papers.arxiv_2610_33422.prop_3_5_aux`, `Papers.arxiv_2610_33422.prop_3_5`: distance at
  most `2` between any two matrices in `NI₂`.

## Source correspondence

- `orthograph-SQH.tex`, Section 4 (lines 720–767):
  - `\label{prop3.4}` (lines 720–743): `prop_3_4_aux`, `prop_3_4`.
  - `\label{prop3.5}` (lines 746–767): `prop_3_5_aux`, `prop_3_5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace Papers.arxiv_2610_33422

/-! ### Trace-Modulus Rigidity in `NI₁` -/

section Prop3_4

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma inner_self_unit {n : ℕ} {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]

private lemma rankOne_maximizer_inner_sq {x y z : EuclideanSpace ℂ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    {α β : ℂ} (hsum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : ‖z‖ = 1)
    (hmax : ‖⟪z, (Matrix.rankOne ℂ x (α • x + β • y)).toEuclideanLin z⟫_ℂ‖ =
      (Matrix.rankOne ℂ x (α • x + β • y)).numericalRadius) :
    ‖⟪x, z⟫_ℂ‖ ^ 2 = (1 + ‖α‖) / 2 := by
  let v := α • x + β • y
  have hv_norm : ‖v‖ = 1 := norm_complex_linComb_eq_one hx hy hxy hsum
  have hinner_vx : ⟪v, x⟫_ℂ = star α := by
    dsimp only [v]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
      inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, Complex.star_def]
  have hw : (Matrix.rankOne ℂ x v).numericalRadius = (1 + ‖α‖) / 2 := by
    rw [← Matrix.numericalRadius_toEuclideanCLM, Matrix.toEuclideanCLM_rankOne,
      ContinuousLinearMap.numericalRadius_rankOne, hx, hv_norm, one_mul, hinner_vx, norm_star]
  have hvz : ⟪v, z⟫_ℂ = star α * ⟪x, z⟫_ℂ + star β * ⟪y, z⟫_ℂ := by
    dsimp only [v]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    rfl
  have hAz : (Matrix.rankOne ℂ x v).toEuclideanLin z = ⟪v, z⟫_ℂ • x := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_rankOne,
      InnerProductSpace.rankOne_apply]
  have hquad : ⟪z, (Matrix.rankOne ℂ x v).toEuclideanLin z⟫_ℂ =
      star ⟪x, z⟫_ℂ * (star α * ⟪x, z⟫_ℂ + star β * ⟪y, z⟫_ℂ) := by
    rw [hAz, inner_smul_right, hvz, ← inner_conj_symm z x, ← Complex.star_def, mul_comm]
  set r₀ : ℝ := ‖⟪x, z⟫_ℂ‖
  set r₁ : ℝ := ‖⟪y, z⟫_ℂ‖
  set a : ℝ := ‖α‖
  set b : ℝ := ‖β‖
  have hr_sum : r₀ ^ 2 + r₁ ^ 2 = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hx hy hxy z
    rwa [hz, one_pow] at h
  have htri : (1 + a) / 2 ≤ a * r₀ ^ 2 + b * r₀ * r₁ := by
    have hle : ‖⟪z, (Matrix.rankOne ℂ x v).toEuclideanLin z⟫_ℂ‖ ≤ r₀ * (a * r₀ + b * r₁) := by
      rw [hquad, norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      simp only [norm_mul, norm_star]
      exact le_rfl
    rw [hmax, hw] at hle
    linarith
  set S₁ : ℝ := a * (r₀ ^ 2 - r₁ ^ 2) + b * (2 * r₀ * r₁)
  set S₂ : ℝ := a * (2 * r₀ * r₁) - b * (r₀ ^ 2 - r₁ ^ 2)
  have hS₁_ge : 1 ≤ S₁ := by
    have hid : S₁ = 2 * (a * r₀ ^ 2 + b * r₀ * r₁) - a := by
      dsimp only [S₁]
      linear_combination -a * hr_sum
    linarith
  have hS_sq : S₁ ^ 2 + S₂ ^ 2 = 1 := by
    dsimp only [S₁, S₂]
    calc (a * (r₀ ^ 2 - r₁ ^ 2) + b * (2 * r₀ * r₁)) ^ 2 +
          (a * (2 * r₀ * r₁) - b * (r₀ ^ 2 - r₁ ^ 2)) ^ 2
        = (a ^ 2 + b ^ 2) * ((r₀ ^ 2 + r₁ ^ 2) ^ 2) := by ring
      _ = 1 := by rw [hsum, hr_sum]; norm_num
  have hS₁_eq : S₁ = 1 := by nlinarith [sq_nonneg (S₁ - 1), sq_nonneg S₂]
  have hS₂_eq : S₂ = 0 := by nlinarith [sq_nonneg S₂]
  have hdiff : r₀ ^ 2 - r₁ ^ 2 = a := by
    have h1 : a * S₁ - b * S₂ = (a ^ 2 + b ^ 2) * (r₀ ^ 2 - r₁ ^ 2) := by
      dsimp only [S₁, S₂]; ring
    rw [hS₁_eq, hS₂_eq, hsum] at h1
    linarith
  linarith

/-- Auxiliary form of `\label{prop3.4}`: if two unit-norm singular matrices `A, B` with
`A ^ 2 ≠ 0` and `B ^ 2 ≠ 0` are mutually strong numerical radius orthogonal, then
`‖Matrix.trace A‖ = ‖Matrix.trace B‖`. -/
theorem prop_3_4_aux {A B : ComplexMat 2}
    (hAnot : ¬ IsUnit A) (hA2 : A ^ 2 ≠ 0) (hBnot : ¬ IsUnit B) (hB2 : B ^ 2 ≠ 0)
    (hAnorm : ‖A‖ = 1) (hBnorm : ‖B‖ = 1)
    (horth : matMutualStrongNumRadiusOrth A B) :
    ‖Matrix.trace A‖ = ‖Matrix.trace B‖ := by
  obtain ⟨α, β, x, y, hx, hy, hxy, hsumA, hA_eq, -⟩ :=
    singular_finTwo_unitNorm_rankOne_decomp hAnot hAnorm
  obtain ⟨lam, gam, u, v, hu, hv, huv, hsumB, hB_eq, -⟩ :=
    singular_finTwo_unitNorm_rankOne_decomp hBnot hBnorm
  have hvA_ne : α • x + β • y ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_complex_linComb_eq_one hx hy hxy hsumA]; exact one_ne_zero)
  have hvB_ne : lam • u + gam • v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_complex_linComb_eq_one hu hv huv hsumB]; exact one_ne_zero)
  rw [matMutualStrongNumRadiusOrth_iff] at horth
  obtain ⟨z, hz, hz_max, hz_ker⟩ :=
    (Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero hA2).mp horth.1
  obtain ⟨w, hw, hw_max, hw_ker⟩ :=
    (Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_ne_zero hB2).mp horth.2
  rw [hB_eq, rankOne_conjTranspose_mulVec_eq_zero_iff hvB_ne] at hz_ker
  rw [hA_eq, rankOne_conjTranspose_mulVec_eq_zero_iff hvA_ne] at hw_ker
  have hxz_sq : ‖⟪x, z⟫_ℂ‖ ^ 2 = (1 + ‖α‖) / 2 := by
    rw [hA_eq] at hz_max
    exact rankOne_maximizer_inner_sq hx hy hxy hsumA hz hz_max
  have huw_sq : ‖⟪u, w⟫_ℂ‖ ^ 2 = (1 + ‖lam‖) / 2 := by
    rw [hB_eq] at hw_max
    exact rankOne_maximizer_inner_sq hu hv huv hsumB hw hw_max
  have hzu_orth : ⟪z, u⟫_ℂ = 0 := inner_eq_zero_symm.mp hz_ker
  have hsum_zu : ‖⟪z, x⟫_ℂ‖ ^ 2 + ‖⟪u, x⟫_ℂ‖ ^ 2 = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hz hu hzu_orth x
    rwa [hx, one_pow] at h
  have hsum_xw : ‖⟪x, u⟫_ℂ‖ ^ 2 + ‖⟪w, u⟫_ℂ‖ ^ 2 = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hx hw hw_ker u
    rwa [hu, one_pow] at h
  have hnorm_eq : ‖α‖ = ‖lam‖ := by
    rw [norm_inner_symm z x] at hsum_zu
    rw [norm_inner_symm x u, norm_inner_symm w u] at hsum_xw
    linarith
  have htrA : ‖Matrix.trace A‖ = ‖α‖ := by
    rw [hA_eq, trace_rankOne, inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
      inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, ← Complex.star_def, norm_star]
  have htrB : ‖Matrix.trace B‖ = ‖lam‖ := by
    rw [hB_eq, trace_rankOne, inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hu,
      inner_eq_zero_symm.mpr huv, mul_one, mul_zero, add_zero, ← Complex.star_def, norm_star]
  rw [htrA, htrB, hnorm_eq]

/-- **Proposition 4.6**: for any `A, B ∈ sphere NI₁`, if `A ⊥⊥_w^s B`, then
`‖Matrix.trace A‖ = ‖Matrix.trace B‖`. -/
theorem prop_3_4 {A B : ComplexMat 2}
    (hA : A ∈ nonInvertibleMatTwoOne ∩ unitSphere (ComplexMat 2))
    (hB : B ∈ nonInvertibleMatTwoOne ∩ unitSphere (ComplexMat 2))
    (horth : matMutualStrongNumRadiusOrth A B) :
    ‖Matrix.trace A‖ = ‖Matrix.trace B‖ :=
  prop_3_4_aux (mem_nonInvertibleMatTwoOne_iff.mp hA.1).1
    (mem_nonInvertibleMatTwoOne_iff.mp hA.1).2
    (mem_nonInvertibleMatTwoOne_iff.mp hB.1).1
    (mem_nonInvertibleMatTwoOne_iff.mp hB.1).2
    (mem_unitSphere_iff.mp hA.2) (mem_unitSphere_iff.mp hB.2) horth

end Prop3_4

/-! ### Distance `≤ 2` in `NI₂` -/

section Prop3_5

private lemma rankOne_nilpotent_mutual_of_lt {p₁ q₁ p₂ q₂ : EuclideanSpace ℂ (Fin 2)}
    (hp₁ : ‖p₁‖ = 1) (hq₁ : ‖q₁‖ = 1) (hpq₁ : ⟪p₁, q₁⟫_ℂ = 0)
    (hp₂ : ‖p₂‖ = 1) (hq₂ : ‖q₂‖ = 1) (hpq₂ : ⟪p₂, q₂⟫_ℂ = 0)
    (hlt1 : ‖⟪p₂, p₁⟫_ℂ‖ < ‖⟪p₂, q₁⟫_ℂ‖) (hlt2 : ‖⟪p₁, p₂⟫_ℂ‖ < ‖⟪p₁, q₂⟫_ℂ‖) :
    matMutualStrongNumRadiusOrth (Matrix.rankOne ℂ p₁ q₁) (Matrix.rankOne ℂ p₂ q₂) := by
  have hp₁_ne : p₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hp₁]; exact one_ne_zero)
  have hq₁_ne : q₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hq₁]; exact one_ne_zero)
  have hp₂_ne : p₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hp₂]; exact one_ne_zero)
  have hq₂_ne : q₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hq₂]; exact one_ne_zero)
  have h12 : Matrix.IsStrongNumericalRadiusOrthogonal
      (Matrix.rankOne ℂ p₁ q₁) (Matrix.rankOne ℂ p₂ q₂) := by
    simpa only [one_smul] using
      ((Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
        one_ne_zero hp₁ hq₁ hpq₁ hp₂_ne hq₂_ne).1 hlt1).1
  have h21 : Matrix.IsStrongNumericalRadiusOrthogonal
      (Matrix.rankOne ℂ p₂ q₂) (Matrix.rankOne ℂ p₁ q₁) := by
    simpa only [one_smul] using
      ((Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
        one_ne_zero hp₂ hq₂ hpq₂ hp₁_ne hq₁_ne).1 hlt2).1
  rw [matMutualStrongNumRadiusOrth_iff]
  exact ⟨h12, h21⟩

private lemma prop_3_5_alg_lt_half {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hε_le : ε ≤ a * b / 3) :
    (Real.sqrt ((1 - ε) / 2) * a + (-Real.sqrt ((1 + ε) / 2)) * b) ^ 2 < 1 / 2 := by
  set lam : ℝ := Real.sqrt ((1 - ε) / 2)
  set sp : ℝ := Real.sqrt ((1 + ε) / 2)
  have hlam_nonneg : 0 ≤ lam := Real.sqrt_nonneg _
  have hsp_nonneg : 0 ≤ sp := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = (1 - ε) / 2 := Real.sq_sqrt (by linarith)
  have hsp_sq : sp ^ 2 = (1 + ε) / 2 := Real.sq_sqrt (by linarith)
  have hsqrt_bnd : 1 - ε ≤ Real.sqrt (1 - ε ^ 2) := by
    have h1 : (1 - ε) ^ 2 ≤ 1 - ε ^ 2 := by
      have h0 : 0 ≤ 2 * ε * (1 - ε) := mul_nonneg (by linarith) (by linarith)
      linarith [sq_nonneg ε]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hlam_sp : lam * sp = Real.sqrt (1 - ε ^ 2) / 2 := by
    have hsq : (lam * sp) ^ 2 = (Real.sqrt (1 - ε ^ 2) / 2) ^ 2 := by
      calc (lam * sp) ^ 2 = lam ^ 2 * sp ^ 2 := by ring
        _ = ((1 - ε) / 2) * ((1 + ε) / 2) := by rw [hlam_sq, hsp_sq]
        _ = (1 - ε ^ 2) / 4 := by ring
        _ = (Real.sqrt (1 - ε ^ 2) / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by nlinarith [sq_nonneg ε])]
            norm_num
    exact (sq_eq_sq₀ (mul_nonneg hlam_nonneg hsp_nonneg) (by positivity)).mp hsq
  have ha1 : a ≤ 1 := by
    have hsq : a ^ 2 ≤ 1 := by linarith [sq_nonneg b]
    nlinarith [sq_nonneg (1 - a)]
  have hb1 : b ≤ 1 := by
    have hsq : b ^ 2 ≤ 1 := by linarith [sq_nonneg a]
    nlinarith [sq_nonneg (1 - b)]
  have hcoeff : b ^ 2 - a ^ 2 + 2 * a * b ≤ 3 := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have hab1 : a * b ≤ 1 := by
      calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb.le zero_le_one
        _ = 1 := one_mul 1
    nlinarith [sq_nonneg a]
  have heps_bnd : ε * (b ^ 2 - a ^ 2 + 2 * a * b) ≤ a * b := by
    calc ε * (b ^ 2 - a ^ 2 + 2 * a * b) ≤ ε * 3 :=
          mul_le_mul_of_nonneg_left hcoeff hε_pos.le
      _ ≤ (a * b / 3) * 3 := mul_le_mul_of_nonneg_right hε_le (by norm_num)
      _ = a * b := by ring
  have hid : 2 * (lam * a + (-sp) * b) ^ 2 =
      a ^ 2 * (1 - ε) + b ^ 2 * (1 + ε) - 2 * a * b * Real.sqrt (1 - ε ^ 2) := by
    have h1 : 2 * (lam * a + (-sp) * b) ^ 2 =
        2 * lam ^ 2 * a ^ 2 + 2 * sp ^ 2 * b ^ 2 - 4 * a * b * (lam * sp) := by ring
    rw [hlam_sq, hsp_sq, hlam_sp] at h1
    linarith
  have hle1 : 2 * (lam * a + (-sp) * b) ^ 2 ≤
      a ^ 2 * (1 - ε) + b ^ 2 * (1 + ε) - 2 * a * b * (1 - ε) := by
    have hmul : 2 * a * b * (1 - ε) ≤ 2 * a * b * Real.sqrt (1 - ε ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_bnd (by positivity)
    linarith
  have hrhs : a ^ 2 * (1 - ε) + b ^ 2 * (1 + ε) - 2 * a * b * (1 - ε) =
      (a ^ 2 + b ^ 2) - 2 * a * b + ε * (b ^ 2 - a ^ 2 + 2 * a * b) := by ring
  have hab_pos : 0 < a * b := mul_pos ha hb
  linarith

/-- Auxiliary form of `\label{prop3.5}`: any two nonzero nilpotent `2 × 2` matrices `A, B` are
either mutually strong numerical radius orthogonal or connected through a third nonzero nilpotent
singular matrix `C`. -/
theorem prop_3_5_aux {A B : ComplexMat 2}
    (hA2 : A ^ 2 = 0) (hB2 : B ^ 2 = 0) (hAne : A ≠ 0) (hBne : B ≠ 0) :
    matMutualStrongNumRadiusOrth A B ∨
      ∃ C : ComplexMat 2, ¬ IsUnit C ∧ C ^ 2 = 0 ∧ C ≠ 0 ∧
        matMutualStrongNumRadiusOrth A C ∧ matMutualStrongNumRadiusOrth C B := by
  obtain ⟨c₁, x, y, hc₁, hx, hy, hxy, hA_eq⟩ := matTwo_sq_eq_zero_rankOne_decomp hAne hA2
  obtain ⟨c₂, u, v, hc₂, hu, hv, huv, hB_eq⟩ := matTwo_sq_eq_zero_rankOne_decomp hBne hB2
  let α : ℂ := ⟪x, u⟫_ℂ
  let β : ℂ := ⟪y, u⟫_ℂ
  have hu_exp : u = α • x + β • y := orthonormal_finTwo_expand hx hy hxy u
  have hab_sum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hx hy hxy u
    rwa [hu, one_pow] at h
  set a : ℝ := ‖α‖
  set b : ℝ := ‖β‖
  let ω₁ : ℂ := if α = 0 then 1 else α / (a : ℂ)
  have hω₁_norm : ‖ω₁‖ = 1 := by
    by_cases hα0 : α = 0
    · simp [ω₁, hα0]
    · have ha_pos : 0 < a := norm_pos_iff.mpr hα0
      simp only [ω₁, hα0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
  let ω₂ : ℂ := if β = 0 then 1 else β / (b : ℂ)
  have hω₂_norm : ‖ω₂‖ = 1 := by
    by_cases hβ0 : β = 0
    · simp [ω₂, hβ0]
    · have hb_pos : 0 < b := norm_pos_iff.mpr hβ0
      simp only [ω₂, hβ0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
  have hω₁_ne : ω₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₁_norm]; exact one_ne_zero)
  have hω₂_ne : ω₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₂_norm]; exact one_ne_zero)
  have hω₁_mul : star ω₁ * ω₁ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω₁_norm]; norm_num
  have hω₁_mul' : ω₁ * star ω₁ = 1 := by rw [mul_comm, hω₁_mul]
  let y' : EuclideanSpace ℂ (Fin 2) := (star ω₁ * ω₂) • y
  have hy'_norm : ‖y'‖ = 1 := by simp [y', norm_smul, hω₁_norm, hω₂_norm, hy]
  have hxy' : ⟪x, y'⟫_ℂ = 0 := by rw [inner_smul_right, hxy, mul_zero]
  let u' : EuclideanSpace ℂ (Fin 2) := star ω₁ • u
  have hu'_eq : u' = (a : ℂ) • x + (b : ℂ) • y' := by
    have hα_eq : star ω₁ * α = (a : ℂ) := by
      by_cases hα0 : α = 0
      · simp [a, hα0]
      · have ha_pos : 0 < a := norm_pos_iff.mpr hα0
        have h1 : α = (a : ℂ) * ω₁ := by
          simp only [ω₁, hα0, ↓reduceIte]
          exact (mul_div_cancel₀ α (Complex.ofReal_ne_zero.mpr ha_pos.ne')).symm
        calc star ω₁ * α = star ω₁ * ((a : ℂ) * ω₁) := by rw [h1]
          _ = (a : ℂ) * (star ω₁ * ω₁) := by ring
          _ = (a : ℂ) := by rw [hω₁_mul, mul_one]
    have hβ_eq : star ω₁ * β = (b : ℂ) * (star ω₁ * ω₂) := by
      by_cases hβ0 : β = 0
      · simp [b, hβ0]
      · have hb_pos : 0 < b := norm_pos_iff.mpr hβ0
        have h2 : β = (b : ℂ) * ω₂ := by
          simp only [ω₂, hβ0, ↓reduceIte]
          exact (mul_div_cancel₀ β (Complex.ofReal_ne_zero.mpr hb_pos.ne')).symm
        calc star ω₁ * β = star ω₁ * ((b : ℂ) * ω₂) := by rw [h2]
          _ = (b : ℂ) * (star ω₁ * ω₂) := by ring
    dsimp only [u', y']
    rw [hu_exp, smul_add, smul_smul, smul_smul, smul_smul, hα_eq, hβ_eq]
  have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, hω₁_norm, hu]
  let v₀ : EuclideanSpace ℂ (Fin 2) := (b : ℂ) • x - (a : ℂ) • y'
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hv₀_eq : v₀ = (b : ℂ) • x + ((-a : ℝ) : ℂ) • y' := by
      dsimp only [v₀]; push_cast; module
    rw [hv₀_eq]
    exact norm_real_linComb_eq_one hx hy'_norm hxy' (by linarith)
  have hu'v₀ : ⟪u', v₀⟫_ℂ = 0 := by
    rw [hu'_eq]
    dsimp only [v₀]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_unit hx, inner_self_unit hy'_norm, hxy', inner_eq_zero_symm.mpr hxy',
      Complex.conj_ofReal, mul_one, mul_zero]
    ring
  have hv_exp : v = ⟪v₀, v⟫_ℂ • v₀ := by
    have h := orthonormal_finTwo_expand hu'_norm hv₀_norm hu'v₀ v
    have hu'v : ⟪u', v⟫_ℂ = 0 := by
      dsimp only [u']
      rw [inner_smul_left, huv, mul_zero]
    rwa [hu'v, zero_smul, zero_add] at h
  have hω₃_norm : ‖⟪v₀, v⟫_ℂ‖ = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hu'_norm hv₀_norm hu'v₀ v
    have hu'v : ⟪u', v⟫_ℂ = 0 := by
      dsimp only [u']
      rw [inner_smul_left, huv, mul_zero]
    rw [hv, one_pow, hu'v, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    exact norm_eq_one_of_sq h
  have hω₃_ne : ⟪v₀, v⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hω₃_norm]; exact one_ne_zero)
  let A' : ComplexMat 2 := Matrix.rankOne ℂ x y'
  let B' : ComplexMat 2 := Matrix.rankOne ℂ u' v₀
  let dA : ℂ := c₁ * (star ω₁ * ω₂)
  let dB : ℂ := c₂ * (ω₁ * star ⟪v₀, v⟫_ℂ)
  have hdA_ne : dA ≠ 0 := mul_ne_zero hc₁ (mul_ne_zero (star_ne_zero.mpr hω₁_ne) hω₂_ne)
  have hdB_ne : dB ≠ 0 := mul_ne_zero hc₂ (mul_ne_zero hω₁_ne (star_ne_zero.mpr hω₃_ne))
  have hA_scale : A = dA • A' := by
    dsimp only [A', dA]
    have hy_eq : y = (ω₁ * star ω₂) • y' := by
      dsimp only [y']
      rw [smul_smul]
      have hsc : ω₁ * star ω₂ * (star ω₁ * ω₂) = 1 := by
        calc ω₁ * star ω₂ * (star ω₁ * ω₂) = (ω₁ * star ω₁) * (ω₂ * star ω₂) := by ring
          _ = 1 * 1 := by
              rw [hω₁_mul', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                hω₂_norm]
              norm_num
          _ = 1 := one_mul 1
      rw [hsc, one_smul]
    calc A = c₁ • Matrix.rankOne ℂ x ((ω₁ * star ω₂) • y') := by rw [← hy_eq]; exact hA_eq
      _ = (c₁ * (star ω₁ * ω₂)) • Matrix.rankOne ℂ x y' := by
          rw [rankOne_smul_right, star_mul', star_star, smul_smul]
  have hB_scale : B = dB • B' := by
    have hu_eq : u = ω₁ • u' := by
      dsimp only [u']; rw [smul_smul, hω₁_mul', one_smul]
    conv_lhs => rw [hB_eq, hu_eq, hv_exp]
    dsimp only [B', dB]
    rw [rankOne_smul_left, rankOne_smul_right, smul_smul, smul_smul]
    congr 1; ring
  have scale_orth : ∀ {M₁ M₂ : ComplexMat 2} {d₁ d₂ : ℂ}, d₁ ≠ 0 → d₂ ≠ 0 →
      matMutualStrongNumRadiusOrth M₁ M₂ →
      matMutualStrongNumRadiusOrth (d₁ • M₁) (d₂ • M₂) := by
    intro M₁ M₂ d₁ d₂ hd₁ hd₂ hM
    rw [matMutualStrongNumRadiusOrth_iff] at hM ⊢
    exact ⟨(Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hd₁).mpr
        ((Matrix.isStrongNumericalRadiusOrthogonal_smul_right_iff hd₂).mpr hM.1),
      (Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hd₂).mpr
        ((Matrix.isStrongNumericalRadiusOrthogonal_smul_right_iff hd₁).mpr hM.2)⟩
  have scale_orth_left : ∀ {M₁ M₂ : ComplexMat 2} {d₁ : ℂ}, d₁ ≠ 0 →
      matMutualStrongNumRadiusOrth M₁ M₂ →
      matMutualStrongNumRadiusOrth (d₁ • M₁) M₂ := fun hd₁ hM ↦ by
    simpa only [one_smul] using scale_orth hd₁ one_ne_zero hM
  have scale_orth_right : ∀ {M₁ M₂ : ComplexMat 2} {d₂ : ℂ}, d₂ ≠ 0 →
      matMutualStrongNumRadiusOrth M₁ M₂ →
      matMutualStrongNumRadiusOrth M₁ (d₂ • M₂) := fun hd₂ hM ↦ by
    simpa only [one_smul] using scale_orth one_ne_zero hd₂ hM
  by_cases ha0 : a = 0
  · left
    have hb1 : b = 1 := by
      rw [ha0, zero_pow (by decide : 2 ≠ 0), zero_add] at hab_sum
      exact norm_eq_one_of_sq hab_sum
    have hu'_y' : u' = y' := by rw [hu'_eq, ha0, hb1]; simp
    have hv₀_x : v₀ = x := by dsimp only [v₀]; rw [ha0, hb1]; simp
    have horth' : matMutualStrongNumRadiusOrth A' B' := by
      refine rankOne_nilpotent_mutual_of_lt hx hy'_norm hxy' hu'_norm hv₀_norm hu'v₀ ?_ ?_
      · rw [hu'_y', inner_eq_zero_symm.mpr hxy', norm_zero, inner_self_unit hy'_norm, norm_one]
        exact zero_lt_one
      · rw [hu'_y', hv₀_x, hxy', norm_zero, inner_self_unit hx, norm_one]
        exact zero_lt_one
    rw [hA_scale, hB_scale]
    exact scale_orth hdA_ne hdB_ne horth'
  · by_cases ha1 : a = 1
    · right
      have hb0 : b = 0 := by
        rw [ha1, one_pow] at hab_sum
        exact sq_eq_zero_iff.mp (by linarith : b ^ 2 = 0)
      have hu'_x : u' = x := by rw [hu'_eq, ha1, hb0]; simp
      have hv₀_y' : v₀ = -y' := by dsimp only [v₀]; rw [ha1, hb0]; simp
      let C := Matrix.rankOne ℂ y' x
      have hCnot : ¬ IsUnit C :=
        rankOne_not_isUnit_finTwo (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
      have hC2 : C ^ 2 = 0 := by
        dsimp only [C]
        rw [sq, Matrix.rankOne_mul_rankOne, hxy', zero_smul]
      have hC_ne : C ≠ 0 := rankOne_ne_zero_of_unit hy'_norm hx
      have hAC' : matMutualStrongNumRadiusOrth A' C := by
        refine rankOne_nilpotent_mutual_of_lt hx hy'_norm hxy' hy'_norm hx
          (inner_eq_zero_symm.mpr hxy') ?_ ?_
        · rw [inner_eq_zero_symm.mpr hxy', norm_zero, inner_self_unit hy'_norm, norm_one]
          exact zero_lt_one
        · rw [hxy', norm_zero, inner_self_unit hx, norm_one]; exact zero_lt_one
      have hCB' : matMutualStrongNumRadiusOrth C B' := by
        refine rankOne_nilpotent_mutual_of_lt hy'_norm hx (inner_eq_zero_symm.mpr hxy')
          hu'_norm hv₀_norm hu'v₀ ?_ ?_
        · rw [hu'_x, hxy', norm_zero, inner_self_unit hx, norm_one]; exact zero_lt_one
        · rw [hu'_x, hv₀_y', inner_neg_right, inner_self_unit hy'_norm, norm_neg, norm_one,
            inner_eq_zero_symm.mpr hxy', norm_zero]
          exact zero_lt_one
      refine ⟨C, hCnot, hC2, hC_ne, ?_, ?_⟩
      · rw [hA_scale]; exact scale_orth_left hdA_ne hAC'
      · rw [hB_scale]; exact scale_orth_right hdB_ne hCB'
    · right
      have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
      have ha_lt1 : a < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg b]) ha1
      have hb_pos : 0 < b := by nlinarith [norm_nonneg β]
      set ε : ℝ := min (1 / 2) (a * b / 3)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_le12 : ε ≤ 1 / 2 := min_le_left _ _
      have hε_lt1 : ε < 1 := by linarith
      have hε_le_ab : ε ≤ a * b / 3 := min_le_right _ _
      set lam : ℝ := Real.sqrt ((1 - ε) / 2)
      set gam : ℝ := -Real.sqrt ((1 + ε) / 2)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
      have hgam_neg : gam < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr (by linarith))
      have hlam_sq : lam ^ 2 = (1 - ε) / 2 := Real.sq_sqrt (by linarith)
      have hgam_sq : gam ^ 2 = (1 + ε) / 2 := by
        dsimp only [gam]; rw [neg_sq, Real.sq_sqrt (by linarith)]
      have hlg_sum : lam ^ 2 + gam ^ 2 = 1 := by linarith
      have hlam_lt_neg_gam : lam < -gam := by
        dsimp only [gam]; rw [neg_neg]
        exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      let z : EuclideanSpace ℂ (Fin 2) := (lam : ℂ) • x + (gam : ℂ) • y'
      let w : EuclideanSpace ℂ (Fin 2) := (gam : ℂ) • x - (lam : ℂ) • y'
      have hz_norm : ‖z‖ = 1 := norm_real_linComb_eq_one hx hy'_norm hxy' hlg_sum
      have hw_norm : ‖w‖ = 1 := by
        have hw_eq : w = (gam : ℂ) • x + ((-lam : ℝ) : ℂ) • y' := by
          dsimp only [w]; push_cast; module
        rw [hw_eq]
        exact norm_real_linComb_eq_one hx hy'_norm hxy' (by linarith)
      have hzw : ⟪z, w⟫_ℂ = 0 := by
        dsimp only [z, w]
        simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_self_unit hx, inner_self_unit hy'_norm, hxy', inner_eq_zero_symm.mpr hxy',
          Complex.conj_ofReal, mul_one, mul_zero]
        ring
      let C := Matrix.rankOne ℂ z w
      have hCnot : ¬ IsUnit C :=
        rankOne_not_isUnit_finTwo (norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero))
      have hC2 : C ^ 2 = 0 := by
        dsimp only [C]
        rw [sq, Matrix.rankOne_mul_rankOne, inner_eq_zero_symm.mpr hzw, zero_smul]
      have hC_ne : C ≠ 0 := rankOne_ne_zero_of_unit hz_norm hw_norm
      have hzx : ⟪z, x⟫_ℂ = (lam : ℂ) := by
        dsimp only [z]
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
          inner_eq_zero_symm.mpr hxy', mul_one, mul_zero, add_zero, Complex.conj_ofReal]
      have hzy : ⟪z, y'⟫_ℂ = (gam : ℂ) := by
        dsimp only [z]
        rw [inner_add_left, inner_smul_left, inner_smul_left, hxy', inner_self_unit hy'_norm,
          mul_zero, zero_add, mul_one, Complex.conj_ofReal]
      have hxw : ⟪x, w⟫_ℂ = (gam : ℂ) := by
        dsimp only [w]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_unit hx, hxy',
          mul_one, mul_zero, sub_zero]
      have hxz : ⟪x, z⟫_ℂ = (lam : ℂ) := by
        dsimp only [z]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_unit hx, hxy',
          mul_one, mul_zero, add_zero]
      have hAC' : matMutualStrongNumRadiusOrth A' C := by
        refine rankOne_nilpotent_mutual_of_lt hx hy'_norm hxy' hz_norm hw_norm hzw ?_ ?_
        · rw [hzx, hzy, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
            Real.norm_of_nonpos hgam_neg.le]
          exact hlam_lt_neg_gam
        · rw [hxz, hxw, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
            Real.norm_of_nonpos hgam_neg.le]
          exact hlam_lt_neg_gam
      have huz_lt_half : (lam * a + gam * b) ^ 2 < 1 / 2 :=
        prop_3_5_alg_lt_half ha_pos hb_pos hab_sum hε_pos hε_lt1 hε_le_ab
      have hCB' : matMutualStrongNumRadiusOrth C B' := by
        have hu'z : ⟪u', z⟫_ℂ = ((lam * a + gam * b : ℝ) : ℂ) := by
          rw [hu'_eq]
          dsimp only [z]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            inner_self_unit hx, inner_self_unit hy'_norm, hxy', inner_eq_zero_symm.mpr hxy',
            Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
          push_cast; ring
        have hsq_u' : ‖⟪u', z⟫_ℂ‖ ^ 2 + ‖⟪u', w⟫_ℂ‖ ^ 2 = 1 := by
          have h := orthonormal_finTwo_norm_sq_sum hz_norm hw_norm hzw u'
          rw [hu'_norm, one_pow, norm_inner_symm z u', norm_inner_symm w u'] at h
          exact h
        have hsq_z : ‖⟪u', z⟫_ℂ‖ ^ 2 + ‖⟪v₀, z⟫_ℂ‖ ^ 2 = 1 := by
          have h := orthonormal_finTwo_norm_sq_sum hu'_norm hv₀_norm hu'v₀ z
          rwa [hz_norm, one_pow] at h
        have hu'z_sq : ‖⟪u', z⟫_ℂ‖ ^ 2 = (lam * a + gam * b) ^ 2 := by
          rw [hu'z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hlt_zw : ‖⟪z, u'⟫_ℂ‖ < ‖⟪z, v₀⟫_ℂ‖ := by
          have hzu'_sq : ‖⟪z, u'⟫_ℂ‖ ^ 2 < ‖⟪z, v₀⟫_ℂ‖ ^ 2 := by
            rw [norm_inner_symm z u', norm_inner_symm z v₀]
            linarith
          exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hzu'_sq
        have hlt_uw : ‖⟪u', z⟫_ℂ‖ < ‖⟪u', w⟫_ℂ‖ := by
          have hu'z_w : ‖⟪u', z⟫_ℂ‖ ^ 2 < ‖⟪u', w⟫_ℂ‖ ^ 2 := by linarith
          exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu'z_w
        exact rankOne_nilpotent_mutual_of_lt hz_norm hw_norm hzw hu'_norm hv₀_norm hu'v₀
          hlt_uw hlt_zw
      refine ⟨C, hCnot, hC2, hC_ne, ?_, ?_⟩
      · rw [hA_scale]; exact scale_orth_left hdA_ne hAC'
      · rw [hB_scale]; exact scale_orth_right hdB_ne hCB'

/-- **Proposition 4.7**: any two matrices `A, B ∈ NI₂` satisfy either
`A ⊥⊥_w^s B` or `A ⊥⊥_w^s C ⊥⊥_w^s B` for some nonzero `C ∈ NI₂`. -/
theorem prop_3_5 {A B : ComplexMat 2}
    (hA : A ∈ nonInvertibleMatTwoTwo) (hB : B ∈ nonInvertibleMatTwoTwo) :
    matMutualStrongNumRadiusOrth A B ∨
      ∃ C ∈ nonInvertibleMatTwoTwo, C ≠ 0 ∧
        matMutualStrongNumRadiusOrth A C ∧ matMutualStrongNumRadiusOrth C B := by
  rw [mem_nonInvertibleMatTwoTwo_iff] at hA hB
  by_cases hAne : A = 0
  · left
    rw [hAne, matMutualStrongNumRadiusOrth_iff]
    exact ⟨Matrix.isStrongNumericalRadiusOrthogonal_zero_left B,
      Matrix.isStrongNumericalRadiusOrthogonal_zero_right B⟩
  · by_cases hBne : B = 0
    · left
      rw [hBne, matMutualStrongNumRadiusOrth_iff]
      exact ⟨Matrix.isStrongNumericalRadiusOrthogonal_zero_right A,
        Matrix.isStrongNumericalRadiusOrthogonal_zero_left A⟩
    · rcases prop_3_5_aux hA.2 hB.2 hAne hBne with h | ⟨C, hCnot, hC2, hCne, hAC, hCB⟩
      · exact Or.inl h
      · exact Or.inr ⟨C, mem_nonInvertibleMatTwoTwo_iff.mpr ⟨hCnot, hC2⟩, hCne, hAC, hCB⟩

end Prop3_5

end Papers.arxiv_2610_33422
