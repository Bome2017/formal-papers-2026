module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Ram Narayan Mohapatra,
   Kasun Tharuka Dewage, "Refined upper bounds for the numerical radius via weighted operator
   means", arXiv:2602.04134, https://arxiv.org/abs/2602.04134v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04134.Basic

/-!
# Weighted Geometric Mean and Spectral-Radius Numerical Radius Inequalities

Formalizes Sections 2 and 3 of Mondal, Mohapatra, and Dewage (`arXiv:2602.04134v2`):
- Definition of the weighted upper-bound functional `Φ_{A,r}(θ)` (`weightedBound`).
- **Theorem 2.1** (`numericalRadius_rpow_le_weightedBound`): parameterized upper
  bound for `w(A) ^ (2 * r)` for `r ≥ 1` and `θ ∈ [0, 1]`.
- **Corollary 2.2** (`numericalRadius_rpow_le_symmetric`): specialization
  at `θ = 1 / 2` recovering the symmetric Bhunia–Paul inequality.
- **Corollary 2.4** (`numericalRadius_rpow_le_opNorm_bound`):
  operator-norm upper bound via `w(T) ≤ ‖T‖`.
- **Proposition 2.5** (`exists_isMinOn_weightedBound`,
  `numericalRadius_rpow_le_inf_weightedBound`): continuity and attainment of the minimum over `θ
  ∈ [0, 1]`
  for invertible `A`, and strict improvement criterion.
- **Proposition 3.1** (`numericalRadius_rpow_le_spectral`),
  **Corollary 3.2** (`numericalRadius_rpow_le_spectral_symmetric`),
  and **Corollary 3.5** (`numericalRadius_rpow_le_opNorm_symmetric_of_normal`): spectral-radius
  formulations under normality of the auxiliary product.
-/

public section

namespace Papers.arxiv_2602_04134

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

section WeightedGeometricMean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The parameterized upper-bound objective
`Φ_{A,r}(θ) = (1/4) ‖|A|^{4rθ} + |A*|^{4r(1-θ)}‖ + (1/2) w(|A|^{2rθ} |A*|^{2r(1-θ)})`. -/
noncomputable def weightedBound (A : H →L[ℂ] H) (r θ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ +
    (1 / 2 : ℝ) *
      ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius

theorem weightedBound_def (A : H →L[ℂ] H) (r θ : ℝ) :
    weightedBound A r θ =
      (1 / 4 : ℝ) * ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) *
          ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius := by
  rw [weightedBound]

/-- The weighted bound `Φ_{A,r}(θ)` is always nonnegative. -/
theorem weightedBound_nonneg (A : H →L[ℂ] H) (r θ : ℝ) : 0 ≤ weightedBound A r θ := by
  rw [weightedBound_def]
  have h1 : 0 ≤ ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ := norm_nonneg _
  have h2 :
      0 ≤ ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius :=
    ContinuousLinearMap.numericalRadius_nonneg _
  linarith

/-- Evaluation of `Φ_{A,r}(θ)` at the symmetric weight `θ = 1 / 2`. -/
theorem weightedBound_half (A : H →L[ℂ] H) (r : ℝ) :
    weightedBound A r (1 / 2) =
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius := by
  rw [weightedBound_def]
  have h1 : 4 * r * (1 / 2 : ℝ) = 2 * r := by ring
  have h2 : 4 * r * (1 - (1 / 2 : ℝ)) = 2 * r := by ring
  have h3 : 2 * r * (1 / 2 : ℝ) = r := by ring
  have h4 : 2 * r * (1 - (1 / 2 : ℝ)) = r := by ring
  rw [h1, h2, h3, h4]

/-- **Theorem 2.1**: For every bounded operator `A : H →L[ℂ] H` on a complex
Hilbert space, `1 ≤ r`, and `θ ∈ [0, 1]`,
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{4rθ} + |A*|^{4r(1-θ)}‖ + (1/2) w(|A|^{2rθ} |A*|^{2r(1-θ)})`. -/
theorem numericalRadius_rpow_le_weightedBound (A : H →L[ℂ] H) {r θ : ℝ}
    (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    A.numericalRadius ^ (2 * r) ≤ weightedBound A r θ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h2r_pos : 0 < 2 * r := by linarith
  by_cases hH : Subsingleton H
  · rw [A.numericalRadius_eq_zero_of_subsingleton, Real.zero_rpow h2r_pos.ne']
    exact weightedBound_nonneg A r θ
  · have hunit_bound : ∀ x : H, ‖x‖ = 1 → ‖⟪x, A x⟫_ℂ‖ ^ (2 * r) ≤ weightedBound A r θ := by
      intro x hx
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
      have hkato := ContinuousLinearMap.norm_inner_sq_le_re_inner_rpow_modulus_mul A hθ x x
      rw [norm_inner_symm (A x) x] at hkato
      have hp1 : 0 ≤ A.modulus ^ (2 * θ) := CFC.rpow_nonneg
      have hp2 : 0 ≤ (A†).modulus ^ (2 * (1 - θ)) := CFC.rpow_nonneg
      have ha_nn : 0 ≤ RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hp1).re_inner_nonneg_right x
      have hb_nn : 0 ≤ RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hp2).re_inner_nonneg_right x
      have hkato' : ‖⟪x, A x⟫_ℂ‖ ^ 2 ≤
          RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ *
            RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ := by
        simpa only [inner_re_symm] using hkato
      have hrpow_r : ‖⟪x, A x⟫_ℂ‖ ^ (2 * r) ≤
          (RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ) ^ r *
            (RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ) ^ r := by
        calc ‖⟪x, A x⟫_ℂ‖ ^ (2 * r)
            = (‖⟪x, A x⟫_ℂ‖ ^ (2 : ℝ)) ^ r :=
              Real.rpow_mul (norm_nonneg ⟪x, A x⟫_ℂ) (2 : ℝ) r
          _ = (‖⟪x, A x⟫_ℂ‖ ^ (2 : ℕ)) ^ r := by rw [Real.rpow_two]
          _ ≤ (RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ *
                RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ) ^ r :=
              Real.rpow_le_rpow (sq_nonneg _) hkato' hr_pos.le
          _ = (RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ) ^ r *
                (RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ) ^ r :=
              Real.mul_rpow ha_nn hb_nn
      have hmc1 := ContinuousLinearMap.re_inner_rpow_le hp1 hr hx
      have hmc2 := ContinuousLinearMap.re_inner_rpow_le hp2 hr hx
      rw [CFC.rpow_rpow_of_exponent_nonneg A.modulus (2 * θ) r (by linarith [hθ.1]) hr_pos.le
        A.modulus_nonneg, show 2 * θ * r = 2 * r * θ by ring] at hmc1
      rw [CFC.rpow_rpow_of_exponent_nonneg (A†).modulus (2 * (1 - θ)) r (by linarith) hr_pos.le
        (A†).modulus_nonneg, show 2 * (1 - θ) * r = 2 * r * (1 - θ) by ring] at hmc2
      set u : H := (A.modulus ^ (2 * r * θ)) x
      set v : H := ((A†).modulus ^ (2 * r * (1 - θ))) x
      have hu_bound : RCLike.re ⟪x, u⟫_ℂ ≤ ‖⟪u, x⟫_ℂ‖ := by
        rw [norm_inner_symm]
        exact RCLike.re_le_norm _
      have hv_bound : RCLike.re ⟪x, v⟫_ℂ ≤ ‖⟪x, v⟫_ℂ‖ := RCLike.re_le_norm _
      have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := ℂ) u v x
      rw [hx, one_pow, mul_one] at hbuz
      have hamgm : ‖u‖ * ‖v‖ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
      have hu_sq : ‖u‖ ^ 2 = RCLike.re ⟪(A.modulus ^ (4 * r * θ)) x, x⟫_ℂ := by
        rw [ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg (by positivity [hθ.1]) x,
          show 2 * (2 * r * θ) = 4 * r * θ by ring]
      have hv_sq : ‖v‖ ^ 2 = RCLike.re ⟪((A†).modulus ^ (4 * r * (1 - θ))) x, x⟫_ℂ := by
        rw [ContinuousLinearMap.norm_rpow_apply_sq (A†).modulus_nonneg (by nlinarith [hθ.2]) x,
          show 2 * (2 * r * (1 - θ)) = 4 * r * (1 - θ) by ring]
      set B : H →L[ℂ] H := A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))
      have hB_le : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖B‖ := by
        rw [hu_sq, hv_sq, ← map_add, ← inner_add_left, ← add_apply]
        refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm (B x) x).trans ?_)
        simpa [hx] using mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg x)
      set C : H →L[ℂ] H := ((A†).modulus ^ (2 * r * (1 - θ))) ∘L (A.modulus ^ (2 * r * θ))
      have hpv : 0 ≤ (A†).modulus ^ (2 * r * (1 - θ)) := CFC.rpow_nonneg
      have hsa_v : IsSelfAdjoint ((A†).modulus ^ (2 * r * (1 - θ))) := hpv.isSelfAdjoint
      have huv_eq : ⟪u, v⟫_ℂ = ⟪C x, x⟫_ℂ := by
        simpa [u, v, C, ContinuousLinearMap.comp_apply] using
          (hsa_v.isSymmetric.apply_clm u x).symm
      have huv_le : ‖⟪u, v⟫_ℂ‖ ≤
          ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius := by
        have hpu : 0 ≤ A.modulus ^ (2 * r * θ) := CFC.rpow_nonneg
        have hsa_u : IsSelfAdjoint (A.modulus ^ (2 * r * θ)) := hpu.isSelfAdjoint
        have hC_adj : C† = (A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))) := by
          simp only [C, ContinuousLinearMap.adjoint_comp, hsa_u.adjoint_eq, hsa_v.adjoint_eq]
        rw [← hC_adj, ContinuousLinearMap.numericalRadius_adjoint, huv_eq, norm_inner_symm]
        simpa [hx] using C.norm_inner_apply_self_le_numericalRadius x
      have ha_nn' : 0 ≤ RCLike.re ⟪x, u⟫_ℂ := by
        have hpu : 0 ≤ A.modulus ^ (2 * r * θ) := CFC.rpow_nonneg
        exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpu).re_inner_nonneg_right x
      have hb_nn' : 0 ≤ RCLike.re ⟪x, v⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hpv).re_inner_nonneg_right x
      have hprod_le : ‖⟪x, A x⟫_ℂ‖ ^ (2 * r) ≤ ‖⟪u, x⟫_ℂ‖ * ‖⟪x, v⟫_ℂ‖ := by
        calc ‖⟪x, A x⟫_ℂ‖ ^ (2 * r)
            ≤ (RCLike.re ⟪x, (A.modulus ^ (2 * θ)) x⟫_ℂ) ^ r *
                (RCLike.re ⟪x, ((A†).modulus ^ (2 * (1 - θ))) x⟫_ℂ) ^ r := hrpow_r
          _ ≤ RCLike.re ⟪x, u⟫_ℂ * RCLike.re ⟪x, v⟫_ℂ :=
              mul_le_mul hmc1 hmc2 (Real.rpow_nonneg hb_nn r) ha_nn'
          _ ≤ ‖⟪u, x⟫_ℂ‖ * ‖⟪x, v⟫_ℂ‖ :=
              mul_le_mul hu_bound hv_bound hb_nn' (norm_nonneg _)
      rw [← norm_mul] at hprod_le
      rw [weightedBound_def]
      linarith
    have hw_le : A.numericalRadius ≤ (weightedBound A r θ) ^ ((2 * r)⁻¹) := by
      rw [ContinuousLinearMap.numericalRadius_le_iff
        (Real.rpow_nonneg (weightedBound_nonneg A r θ) _)]
      intro x hx
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hunit_bound x hx)
        (inv_nonneg.mpr h2r_pos.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ h2r_pos.ne', Real.rpow_one] at h1
    calc A.numericalRadius ^ (2 * r)
        ≤ ((weightedBound A r θ) ^ ((2 * r)⁻¹)) ^ (2 * r) :=
          Real.rpow_le_rpow A.numericalRadius_nonneg hw_le h2r_pos.le
      _ = weightedBound A r θ := by
          rw [← Real.rpow_mul (weightedBound_nonneg A r θ), inv_mul_cancel₀ h2r_pos.ne',
            Real.rpow_one]

/-- **Corollary 2.2**: Setting `θ = 1 / 2` in Theorem 2.1 gives
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) w(|A|^r |A*|^r)`. -/
theorem numericalRadius_rpow_le_symmetric (A : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    A.numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius := by
  rw [← weightedBound_half]
  exact numericalRadius_rpow_le_weightedBound A hr ⟨by norm_num, by norm_num⟩

/-- **Corollary 2.4**: Bounding `w(|A|^{2rθ} |A*|^{2r(1-θ)})` by its
operator norm gives
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{4rθ} + |A*|^{4r(1-θ)}‖ + (1/2) ‖|A|^{2rθ} |A*|^{2r(1-θ)}‖`. -/
theorem numericalRadius_rpow_le_opNorm_bound (A : H →L[ℂ] H) {r θ : ℝ}
    (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    A.numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) * ‖(A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))‖ := by
  have hmain := numericalRadius_rpow_le_weightedBound A hr hθ
  rw [weightedBound_def] at hmain
  have hnorm :=
    ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius_le_opNorm
  linarith

/-- When `A : H →L[ℂ] H` is invertible (`IsUnit A`), the weighted bound `θ ↦ Φ_{A,r}(θ)` is
continuous on `ℝ`. -/
theorem continuous_weightedBound {A : H →L[ℂ] H} (hA : IsUnit A) (r : ℝ) :
    Continuous (weightedBound A r) := by
  have hA_adj : IsUnit (A†) := ContinuousLinearMap.isUnit_adjoint_iff.mpr hA
  have hmod1 : IsStrictlyPositive A.modulus :=
    ContinuousLinearMap.isStrictlyPositive_modulus_of_isInvertible
      (.of_inverse hA.unit.val_inv hA.unit.inv_val)
  have hmod2 : IsStrictlyPositive (A†).modulus :=
    ContinuousLinearMap.isStrictlyPositive_modulus_of_isInvertible
      (.of_inverse hA_adj.unit.val_inv hA_adj.unit.inv_val)
  have hc1 : Continuous fun θ : ℝ ↦ A.modulus ^ (4 * r * θ) :=
    (continuous_rpow_of_isStrictlyPositive hmod1).comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun θ : ℝ ↦ (A†).modulus ^ (4 * r * (1 - θ)) :=
    (continuous_rpow_of_isStrictlyPositive hmod2).comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hc3 : Continuous fun θ : ℝ ↦ A.modulus ^ (2 * r * θ) :=
    (continuous_rpow_of_isStrictlyPositive hmod1).comp (continuous_const.mul continuous_id)
  have hc4 : Continuous fun θ : ℝ ↦ (A†).modulus ^ (2 * r * (1 - θ)) :=
    (continuous_rpow_of_isStrictlyPositive hmod2).comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hc_prod : Continuous fun θ : ℝ ↦
      (A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))) := by
    change Continuous fun θ : ℝ ↦ (A.modulus ^ (2 * r * θ)) * ((A†).modulus ^ (2 * r * (1 - θ)))
    exact hc3.mul hc4
  have hw_fun : weightedBound A r = fun θ : ℝ ↦
      (1 / 4 : ℝ) * ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) *
          ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius :=
    funext (weightedBound_def A r)
  rw [hw_fun]
  exact (continuous_const.mul (hc1.add hc2).norm).add
    (continuous_const.mul (continuous_numericalRadius.comp hc_prod))

/-- **Proposition 2.5 (`\label{prop:optimized-weight}`, Part 1 — attainment of minimum)**:
For invertible `A` and `r ≥ 1`, `Φ_{A,r}` attains its minimum on `[0, 1]`. -/
theorem exists_isMinOn_weightedBound {A : H →L[ℂ] H} (hA : IsUnit A) (r : ℝ) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (weightedBound A r) (Set.Icc 0 1) θ₀ :=
  isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ (continuous_weightedBound hA r).continuousOn

/-- **Proposition 2.5 (`\label{prop:optimized-weight}`, Part 2 — infimum inequality & strict
improvement)**: For invertible `A` and `r ≥ 1`, `Φ_{A,r}` attains its minimum on `[0, 1]`,
`w(A) ^ (2 * r) ≤ sInf (weightedBound A r '' Set.Icc 0 1) ≤ weightedBound A r (1 / 2)`,
and if `weightedBound A r θ₀ < weightedBound A r (1 / 2)` for some `θ₀ ∈ [0, 1]`, then
`sInf (weightedBound A r '' Set.Icc 0 1) < weightedBound A r (1 / 2)`. -/
theorem numericalRadius_rpow_le_inf_weightedBound {A : H →L[ℂ] H} (hA : IsUnit A)
    {r : ℝ} (hr : 1 ≤ r) :
    (∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (weightedBound A r) (Set.Icc 0 1) θ₀) ∧
      A.numericalRadius ^ (2 * r) ≤ sInf (weightedBound A r '' Set.Icc 0 1) ∧
      sInf (weightedBound A r '' Set.Icc 0 1) ≤ weightedBound A r (1 / 2) ∧
      (∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, weightedBound A r θ₀ < weightedBound A r (1 / 2) →
        sInf (weightedBound A r '' Set.Icc 0 1) < weightedBound A r (1 / 2)) := by
  have hne : (weightedBound A r '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨weightedBound A r 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddBelow (weightedBound A r '' Set.Icc (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨θ, -, rfl⟩; exact weightedBound_nonneg A r θ⟩
  refine ⟨exists_isMinOn_weightedBound hA r, ?_, ?_, ?_⟩
  · refine le_csInf hne ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact numericalRadius_rpow_le_weightedBound A hr hθ
  · exact csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  · intro θ₀ hθ₀ hlt
    exact (csInf_le hbdd ⟨θ₀, hθ₀, rfl⟩).trans_lt hlt

end WeightedGeometricMean

section SpectralFormulations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 3.1**: When
`T_{θ,r} = |A|^{2rθ} |A*|^{2r(1-θ)}` is normal,
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{4rθ} + |A*|^{4r(1-θ)}‖ + (1/2) r(|A|^{2rθ} |A*|^{2r(1-θ)})`. -/
theorem numericalRadius_rpow_le_spectral (A : H →L[ℂ] H) {r θ : ℝ}
    (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    [IsStarNormal ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))))] :
    A.numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) *
          (spectralRadius ℂ
            ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))))).toReal := by
  have hmain := numericalRadius_rpow_le_weightedBound A hr hθ
  rw [weightedBound_def] at hmain
  rw [← isStarNormal_toReal_spectralRadius_eq_numericalRadius
    ((A.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))))] at hmain
  exact hmain

/-- **Corollary 3.2**: When `|A|^r |A*|^r` is normal and `r ≥ 1`,
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) r(|A|^r |A*|^r)`. -/
theorem numericalRadius_rpow_le_spectral_symmetric (A : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r)
    [IsStarNormal ((A.modulus ^ r) ∘L ((A†).modulus ^ r))] :
    A.numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * (spectralRadius ℂ ((A.modulus ^ r) ∘L ((A†).modulus ^ r))).toReal := by
  have hsym := numericalRadius_rpow_le_symmetric A hr
  rw [← isStarNormal_toReal_spectralRadius_eq_numericalRadius
    ((A.modulus ^ r) ∘L ((A†).modulus ^ r))] at hsym
  exact hsym

/-- **Corollary 3.5**: When `|A|^r |A*|^r` is normal and `r ≥ 1`,
`w(A) ^ (2 * r) ≤ (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) ‖|A|^r |A*|^r‖`. -/
theorem numericalRadius_rpow_le_opNorm_symmetric_of_normal (A : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r)
    [IsStarNormal ((A.modulus ^ r) ∘L ((A†).modulus ^ r))] :
    A.numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ‖(A.modulus ^ r) ∘L ((A†).modulus ^ r)‖ := by
  have hspec := numericalRadius_rpow_le_spectral_symmetric A hr
  have hr_le : (spectralRadius ℂ ((A.modulus ^ r) ∘L ((A†).modulus ^ r))).toReal ≤
      ‖(A.modulus ^ r) ∘L ((A†).modulus ^ r)‖ :=
    ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).toReal_spectralRadius_le_numericalRadius.trans
      ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius_le_opNorm
  linarith

end SpectralFormulations

end Papers.arxiv_2602_04134
