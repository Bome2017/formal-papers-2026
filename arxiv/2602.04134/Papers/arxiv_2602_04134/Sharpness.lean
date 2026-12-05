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

public import Papers.arxiv_2602_04134.BlockMatrix

/-!
# Sharpness and Equality Cases for Weighted Numerical Radius Inequalities

Formalizes Section 5 of Mondal, Mohapatra, and Dewage (`arXiv:2602.04134v2`):
- **Theorem 5.1** (`numericalRadius_rpow_eq_symmetric_of_isStarNormal`):
  equality in Theorem 2.1 at `θ = 1 / 2` for every normal operator `A` and `r ≥ 1`.
- **Proposition 5.2** (`weightedBound_continuousOn_and_min_chain`):
  continuity of `Φ_{A,r}` on `[0, 1]`, attainment of its minimum, and the comparison chain
  `w(A) ^ (2 * r) ≤ min_{θ ∈ [0, 1]} Φ_{A,r}(θ) ≤ Φ_{A,r}(1 / 2)` for invertible `A`.
- **Proposition 5.3** (`numericalRadius_rpow_eq_spectral_symmetric_of_isStarNormal`): equality
  in Proposition 3.1 at `θ = 1 / 2` for normal `A`.
- Unitary equivalence `w([[0, A], [A, 0]]) = w(A)` (`numericalRadius_offDiagBlockOp_self`) via the
  Hadamard reflection `U = (1 / √2) [[I, I], [I, -I]]`.
- **Proposition 5.4** (`numericalRadius_symmOffDiagBlockOp_rpow_eq_of_isStarNormal`): equality
  in Theorem 4.1 for `T = [[0, A], [A, 0]]` when `A` is
  normal.
-/

public section

namespace Papers.arxiv_2602_04134

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

section EqualityCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator norm of `|A|` equals the operator norm of `A`. -/
theorem opNorm_modulus (A : H →L[ℂ] H) : ‖A.modulus‖ = ‖A‖ :=
  A.norm_modulus

/-- For `t > 0`, `‖|A| ^ t‖ = ‖A‖ ^ t`. -/
theorem opNorm_modulus_rpow (A : H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    ‖A.modulus ^ t‖ = ‖A‖ ^ t := by
  rw [CFC.norm_rpow A.modulus ht A.modulus_nonneg, opNorm_modulus A]

/-- For `t > 0`, `w(|A| ^ t) = ‖A‖ ^ t`. -/
theorem numericalRadius_modulus_rpow (A : H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    (A.modulus ^ t).numericalRadius = ‖A‖ ^ t := by
  have hpos : 0 ≤ A.modulus ^ t := CFC.rpow_nonneg
  have hnorm : IsStarNormal (A.modulus ^ t) := hpos.isSelfAdjoint.isStarNormal
  rw [isStarNormal_numericalRadius_eq_opNorm, opNorm_modulus_rpow A ht]

/-- For `t > 0`, `r(|A| ^ t) = ‖A‖ ^ t`. -/
theorem toReal_spectralRadius_modulus_rpow (A : H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    (spectralRadius ℂ (A.modulus ^ t)).toReal = ‖A‖ ^ t := by
  have hpos : 0 ≤ A.modulus ^ t := CFC.rpow_nonneg
  have hnorm : IsStarNormal (A.modulus ^ t) := hpos.isSelfAdjoint.isStarNormal
  rw [isStarNormal_toReal_spectralRadius_eq_numericalRadius, numericalRadius_modulus_rpow A ht]

/-- For a normal operator `A` and `r > 0`, `|A|^r |A*|^r = |A|^{2r}`. -/
theorem modulus_rpow_mul_modulus_adjoint_rpow_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A]
    {r : ℝ} (hr : 0 < r) :
    (A.modulus ^ r) ∘L ((A†).modulus ^ r) = A.modulus ^ (2 * r) := by
  rw [isStarNormal_modulus_adjoint_eq A, CFC.rpow_eq_cfc_real A.modulus_nonneg,
    CFC.rpow_eq_cfc_real A.modulus_nonneg, ← ContinuousLinearMap.mul_def,
    ← cfc_mul _ _ A.modulus]
  refine cfc_congr fun x hx ↦ ?_
  have hx_nn : 0 ≤ x := spectrum_nonneg_of_nonneg A.modulus_nonneg hx
  rw [← Real.rpow_add_of_nonneg hx_nn hr.le hr.le, two_mul]

/-- **Theorem 5.1**: For every normal operator `A : H →L[ℂ] H` and
`r ≥ 1`, equality holds in Theorem 2.1 at `θ = 1 / 2`:
`w(A) ^ (2 * r) = (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) w(|A|^r |A*|^r)`. -/
theorem numericalRadius_rpow_eq_symmetric_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A]
    {r : ℝ} (hr : 1 ≤ r) :
    A.numericalRadius ^ (2 * r) =
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h2r_pos : 0 < 2 * r := by linarith
  have hsum : (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ =
      (1 / 2 : ℝ) * ‖A‖ ^ (2 * r) := by
    rw [isStarNormal_modulus_adjoint_eq A, ← two_smul ℝ (A.modulus ^ (2 * r)), norm_smul,
      Real.norm_ofNat, opNorm_modulus_rpow A h2r_pos]
    ring
  have hprod : (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius =
      (1 / 2 : ℝ) * ‖A‖ ^ (2 * r) := by
    rw [modulus_rpow_mul_modulus_adjoint_rpow_of_isStarNormal A hr_pos,
      numericalRadius_modulus_rpow A h2r_pos]
  rw [hsum, hprod, isStarNormal_numericalRadius_eq_opNorm A]
  ring

/-- Evaluation of `Φ_{A,r}(1 / 2)` for a normal operator `A` and `r ≥ 1`. -/
theorem weightedBound_half_eq_of_isStarNormal (A : H →L[ℂ] H) [IsStarNormal A]
    {r : ℝ} (hr : 1 ≤ r) :
    weightedBound A r (1 / 2) = A.numericalRadius ^ (2 * r) := by
  rw [weightedBound_half, numericalRadius_rpow_eq_symmetric_of_isStarNormal A hr]

/-- **Proposition 5.2**: For invertible `A` (`IsUnit A`) and `r ≥ 1`,
`Φ_{A,r}` is continuous on `[0, 1]`, attains its minimum on `[0, 1]`, and satisfies
`w(A) ^ (2 * r) ≤ min_{θ ∈ [0, 1]} Φ_{A,r}(θ) ≤ Φ_{A,r}(1 / 2)` with
`Φ_{A,r}(1 / 2) = (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) w(|A|^r |A*|^r)`. -/
theorem weightedBound_continuousOn_and_min_chain {A : H →L[ℂ] H} (hA : IsUnit A)
    {r : ℝ} (hr : 1 ≤ r) :
    ContinuousOn (weightedBound A r) (Set.Icc 0 1) ∧
      (∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (weightedBound A r) (Set.Icc 0 1) θ₀) ∧
      A.numericalRadius ^ (2 * r) ≤ sInf (weightedBound A r '' Set.Icc 0 1) ∧
      sInf (weightedBound A r '' Set.Icc 0 1) ≤ weightedBound A r (1 / 2) ∧
      weightedBound A r (1 / 2) =
        (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
          (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius := by
  obtain ⟨_, h1, h2, _⟩ := numericalRadius_rpow_le_inf_weightedBound hA hr
  exact ⟨(continuous_weightedBound hA r).continuousOn, exists_isMinOn_weightedBound hA r,
    h1, h2, weightedBound_half A r⟩

/-- **Proposition 5.3**: For every normal operator `A : H →L[ℂ] H`
and `r ≥ 1`, equality holds in Proposition 3.1 at `θ = 1 / 2`:
`w(A) ^ (2 * r) = (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) r(|A|^r |A*|^r)`. -/
theorem numericalRadius_rpow_eq_spectral_symmetric_of_isStarNormal (A : H →L[ℂ] H)
    [IsStarNormal A] {r : ℝ} (hr : 1 ≤ r) :
    A.numericalRadius ^ (2 * r) =
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * (spectralRadius ℂ ((A.modulus ^ r) ∘L ((A†).modulus ^ r))).toReal := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h2r_pos : 0 < 2 * r := by linarith
  have hsum : (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ =
      (1 / 2 : ℝ) * ‖A‖ ^ (2 * r) := by
    rw [isStarNormal_modulus_adjoint_eq A, ← two_smul ℝ (A.modulus ^ (2 * r)), norm_smul,
      Real.norm_ofNat, opNorm_modulus_rpow A h2r_pos]
    ring
  have hspec : (1 / 2 : ℝ) * (spectralRadius ℂ ((A.modulus ^ r) ∘L ((A†).modulus ^ r))).toReal =
      (1 / 2 : ℝ) * ‖A‖ ^ (2 * r) := by
    rw [modulus_rpow_mul_modulus_adjoint_rpow_of_isStarNormal A hr_pos,
      toReal_spectralRadius_modulus_rpow A h2r_pos]
  rw [hsum, hspec, isStarNormal_numericalRadius_eq_opNorm A]
  ring

end EqualityCases

section HadamardReflection

private noncomputable def hadamardBlockOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ((Real.sqrt 2)⁻¹ : ℝ) •
    ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) (-1 : H →L[ℂ] H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem hadamardBlockOp_apply (x : WithLp 2 (H × H)) :
    hadamardBlockOp H x =
      ((Real.sqrt 2)⁻¹ : ℝ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) := by
  simp [hadamardBlockOp, sub_eq_add_neg]

private theorem hadamardBlockOp_involutive (x : WithLp 2 (H × H)) :
    hadamardBlockOp H (hadamardBlockOp H x) = x := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  apply WithLp.ofLp_injective 2
  ext
  · simp [hadamardBlockOp_apply, ← mul_smul, h2]
    module
  · simp [hadamardBlockOp_apply, ← mul_smul, h2]
    module

private theorem norm_hadamardBlockOp (x : WithLp 2 (H × H)) :
    ‖hadamardBlockOp H x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hadamardBlockOp_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpar := parallelogram_law_with_norm ℂ x.fst x.snd
  change ((Real.sqrt 2)⁻¹) ^ 2 * (‖x.fst + x.snd‖ ^ 2 + ‖x.fst - x.snd‖ ^ 2) =
    ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
  rw [hsq]
  linarith

private theorem inner_hadamardBlockOp_offDiag (A : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    ⟪hadamardBlockOp H x, offDiagBlockOp A A (hadamardBlockOp H x)⟫_ℂ =
      ⟪x, diagBlockOp A (-A) x⟫_ℂ := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, h2]
    norm_num
  simp [hadamardBlockOp_apply, offDiagBlockOp_apply, diagBlockOp_apply, WithLp.prod_inner_apply]
  simp only [smul_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  linear_combination 2 * (⟪x.fst, A x.fst⟫_ℂ - ⟪x.snd, A x.snd⟫_ℂ) * h2c

/-- The symmetric off-diagonal block operator `T = [[0, A], [A, 0]]` on `WithLp 2 (H × H)` is
unitarily equivalent to `diag(A, -A)` via `U = (1 / √2) [[I, I], [I, -I]]`, hence
`w(T) = w(A)`. -/
theorem numericalRadius_offDiagBlockOp_self (A : H →L[ℂ] H) :
    (offDiagBlockOp A A).numericalRadius = A.numericalRadius := by
  have hdiag : (diagBlockOp A (-A)).numericalRadius = A.numericalRadius := by
    rw [numericalRadius_diagBlockOp]
    have hneg : (-A).numericalRadius = A.numericalRadius := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousLinearMap.numericalRadius_le_iff A.numericalRadius_nonneg]
        intro x hx
        simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x
      · rw [ContinuousLinearMap.numericalRadius_le_iff (-A).numericalRadius_nonneg]
        intro x hx
        simpa [hx] using (-A).norm_inner_apply_self_le_numericalRadius x
    rw [hneg, max_self]
  rw [← hdiag]
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff (diagBlockOp A (-A)).numericalRadius_nonneg]
    intro y hy
    set x : WithLp 2 (H × H) := hadamardBlockOp H y
    have hx_norm : ‖x‖ = 1 := by rw [norm_hadamardBlockOp, hy]
    have hy_eq : hadamardBlockOp H x = y := hadamardBlockOp_involutive y
    have hinner : ⟪y, offDiagBlockOp A A y⟫_ℂ = ⟪x, diagBlockOp A (-A) x⟫_ℂ := by
      rw [← hy_eq, inner_hadamardBlockOp_offDiag]
    rw [hinner]
    simpa [hx_norm] using (diagBlockOp A (-A)).norm_inner_apply_self_le_numericalRadius x
  · rw [ContinuousLinearMap.numericalRadius_le_iff (offDiagBlockOp A A).numericalRadius_nonneg]
    intro x hx
    have hux_norm : ‖hadamardBlockOp H x‖ = 1 := by rw [norm_hadamardBlockOp, hx]
    rw [← inner_hadamardBlockOp_offDiag]
    simpa [hux_norm] using
      (offDiagBlockOp A A).norm_inner_apply_self_le_numericalRadius (hadamardBlockOp H x)

end HadamardReflection

section BlockEquality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Proposition 5.4**: For a normal operator `A : H →L[ℂ] H` and
`r ≥ 1`, `T = [[0, A], [A, 0]]` on `WithLp 2 (H × H)` attains equality in Theorem 4.1 at
`θ = 1 / 2`:
`w(T) ^ (2 * r) = (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) w(|A|^r |A*|^r) = ‖A‖ ^ (2 * r)`. -/
theorem numericalRadius_symmOffDiagBlockOp_rpow_eq_of_isStarNormal (A : H →L[ℂ] H)
    [IsStarNormal A] {r : ℝ} (hr : 1 ≤ r) :
    (offDiagBlockOp A A).numericalRadius ^ (2 * r) =
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius ∧
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius = ‖A‖ ^ (2 * r) := by
  have h1 := numericalRadius_rpow_eq_symmetric_of_isStarNormal A hr
  rw [numericalRadius_offDiagBlockOp_self A]
  refine ⟨h1, ?_⟩
  rw [← h1, isStarNormal_numericalRadius_eq_opNorm A]

end BlockEquality

end Papers.arxiv_2602_04134
