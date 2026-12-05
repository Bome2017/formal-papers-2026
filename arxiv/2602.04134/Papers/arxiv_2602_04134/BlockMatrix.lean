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

public import Papers.arxiv_2602_04134.WeightedBound

/-!
# Off-Diagonal `2 × 2` Operator Matrix Numerical Radius Inequalities

Formalizes Section 4 of Mondal, Mohapatra, and Dewage (`arXiv:2602.04134v2`):
- **Theorem 4.1** (`numericalRadius_offDiagBlockOp_rpow_le`): parameterized
  weighted bound for `w([[0, A], [B, 0]]) ^ (2 * r)` on `WithLp 2 (H × H)`.
- **Corollary 4.2** (`numericalRadius_symmOffDiagBlockOp_rpow_le`):
  specialization to `B = A` and `θ = 1 / 2`.
- **Proposition 4.3** (`numericalRadius_offDiagBlockOp_rpow_le_spectral`) and **Remark 4.4**
  (`block_aux_normal_eq`): spectral-radius formulation when the auxiliary block products
  are normal.
- **Corollary 4.5** (`numericalRadius_offDiagBlockOp_le_half_add_opNorm`): classical bound
  `w([[0, A], [B, 0]]) ≤ (1/2) (‖A‖ + ‖B‖)`.
-/

public section

namespace Papers.arxiv_2602_04134

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal NNReal

section BlockOperatorMatrices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 4.1**: For `A, B : H →L[ℂ] H`, `1 ≤ r`, and `θ ∈ [0, 1]`,
`T = [[0, A], [B, 0]]` on `WithLp 2 (H × H)` satisfies
`w(T) ^ (2 * r) ≤ (1/4) max{‖|B|^{4rθ} + |A*|^{4r(1-θ)}‖, ‖|A|^{4rθ} + |B*|^{4r(1-θ)}‖}`
`+ (1/2) max{w(|B|^{2rθ} |A*|^{2r(1-θ)}), w(|A|^{2rθ} |B*|^{2r(1-θ)})}`. -/
theorem numericalRadius_offDiagBlockOp_rpow_le (A B : H →L[ℂ] H) {r θ : ℝ}
    (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (offDiagBlockOp A B).numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) *
          max ‖B.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖
            ‖A.modulus ^ (4 * r * θ) + (B†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) *
          max ((B.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))).numericalRadius
            ((A.modulus ^ (2 * r * θ)) ∘L ((B†).modulus ^ (2 * r * (1 - θ)))).numericalRadius := by
  have h4θ : 0 ≤ 4 * r * θ := by positivity [hθ.1]
  have h41θ : 0 ≤ 4 * r * (1 - θ) := by nlinarith [hθ.2]
  have h2θ : 0 ≤ 2 * r * θ := by positivity [hθ.1]
  have h21θ : 0 ≤ 2 * r * (1 - θ) := by nlinarith [hθ.2]
  have hmain := numericalRadius_rpow_le_weightedBound (offDiagBlockOp A B) hr hθ
  rw [weightedBound_def] at hmain
  rw [modulus_offDiagBlockOp, modulus_adjoint_offDiagBlockOp,
    rpow_diagBlockOp B.modulus_nonneg A.modulus_nonneg h4θ,
    rpow_diagBlockOp (A†).modulus_nonneg (B†).modulus_nonneg h41θ,
    rpow_diagBlockOp B.modulus_nonneg A.modulus_nonneg h2θ,
    rpow_diagBlockOp (A†).modulus_nonneg (B†).modulus_nonneg h21θ,
    ← diagBlockOp_add, diagBlockOp_comp, opNorm_diagBlockOp, numericalRadius_diagBlockOp] at hmain
  exact hmain

/-- **Corollary 4.2**: For `T = [[0, A], [A, 0]]` on `WithLp 2 (H × H)`
and `1 ≤ r`,
`w(T) ^ (2 * r) ≤ (1/4) ‖|A|^{2r} + |A*|^{2r}‖ + (1/2) w(|A|^r |A*|^r)`. -/
theorem numericalRadius_symmOffDiagBlockOp_rpow_le (A : H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) :
    (offDiagBlockOp A A).numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) * ‖A.modulus ^ (2 * r) + (A†).modulus ^ (2 * r)‖ +
        (1 / 2 : ℝ) * ((A.modulus ^ r) ∘L ((A†).modulus ^ r)).numericalRadius := by
  have h := numericalRadius_offDiagBlockOp_rpow_le A A hr (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 : 4 * r * (1 / 2 : ℝ) = 2 * r := by ring
  have h2 : 4 * r * (1 - (1 / 2 : ℝ)) = 2 * r := by ring
  have h3 : 2 * r * (1 / 2 : ℝ) = r := by ring
  have h4 : 2 * r * (1 - (1 / 2 : ℝ)) = r := by ring
  rw [h1, h2, h3, h4, max_self, max_self] at h
  exact h

/-- **Remark 4.4**: For normal auxiliary operators `S₁` and `S₂`,
`r(S_j) = w(S_j) = ‖S_j‖` (`j = 1, 2`). -/
theorem block_aux_normal_eq (S₁ S₂ : H →L[ℂ] H) [IsStarNormal S₁] [IsStarNormal S₂] :
    ((spectralRadius ℂ S₁).toReal = S₁.numericalRadius ∧ S₁.numericalRadius = ‖S₁‖) ∧
      ((spectralRadius ℂ S₂).toReal = S₂.numericalRadius ∧ S₂.numericalRadius = ‖S₂‖) :=
  ⟨⟨isStarNormal_toReal_spectralRadius_eq_numericalRadius S₁,
      isStarNormal_numericalRadius_eq_opNorm S₁⟩,
    ⟨isStarNormal_toReal_spectralRadius_eq_numericalRadius S₂,
      isStarNormal_numericalRadius_eq_opNorm S₂⟩⟩

/-- **Proposition 4.3**: Under normality of both auxiliary
block products `S₁ = |B|^{2rθ} |A*|^{2r(1-θ)}` and `S₂ = |A|^{2rθ} |B*|^{2r(1-θ)}`,
`w(T) ^ (2 * r) ≤ (1/4) max{‖|B|^{4rθ} + |A*|^{4r(1-θ)}‖, ‖|A|^{4rθ} + |B*|^{4r(1-θ)}‖}`
`+ (1/2) max{r(S₁), r(S₂)}`. -/
theorem numericalRadius_offDiagBlockOp_rpow_le_spectral (A B : H →L[ℂ] H) {r θ : ℝ}
    (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    [IsStarNormal ((B.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))))]
    [IsStarNormal ((A.modulus ^ (2 * r * θ)) ∘L ((B†).modulus ^ (2 * r * (1 - θ))))] :
    (offDiagBlockOp A B).numericalRadius ^ (2 * r) ≤
      (1 / 4 : ℝ) *
          max ‖B.modulus ^ (4 * r * θ) + (A†).modulus ^ (4 * r * (1 - θ))‖
            ‖A.modulus ^ (4 * r * θ) + (B†).modulus ^ (4 * r * (1 - θ))‖ +
        (1 / 2 : ℝ) *
          max (spectralRadius ℂ
                ((B.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ))))).toReal
            (spectralRadius ℂ
                ((A.modulus ^ (2 * r * θ)) ∘L ((B†).modulus ^ (2 * r * (1 - θ))))).toReal := by
  have hblock := numericalRadius_offDiagBlockOp_rpow_le A B hr hθ
  rw [← isStarNormal_toReal_spectralRadius_eq_numericalRadius
        ((B.modulus ^ (2 * r * θ)) ∘L ((A†).modulus ^ (2 * r * (1 - θ)))),
      ← isStarNormal_toReal_spectralRadius_eq_numericalRadius
        ((A.modulus ^ (2 * r * θ)) ∘L ((B†).modulus ^ (2 * r * (1 - θ))))] at hblock
  exact hblock

end BlockOperatorMatrices

section BlockClassical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Corollary 4.5**: For `T = [[0, A], [B, 0]]` on
`WithLp 2 (H × H)`, `w(T) ≤ (1/2) (‖A‖ + ‖B‖)`. -/
theorem numericalRadius_offDiagBlockOp_le_half_add_opNorm (A B : H →L[ℂ] H) :
    (offDiagBlockOp A B).numericalRadius ≤ (1 / 2 : ℝ) * (‖A‖ + ‖B‖) := by
  rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
  intro x hx
  have hsum : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
  have hinner : ⟪x, offDiagBlockOp A B x⟫_ℂ =
      ⟪x.fst, A x.snd⟫_ℂ + ⟪x.snd, B x.fst⟫_ℂ := by
    simp [WithLp.prod_inner_apply]
  have hcross : ‖x.fst‖ * ‖x.snd‖ ≤ (1 / 2 : ℝ) := by
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
  rw [hinner]
  calc ‖⟪x.fst, A x.snd⟫_ℂ + ⟪x.snd, B x.fst⟫_ℂ‖
      ≤ ‖⟪x.fst, A x.snd⟫_ℂ‖ + ‖⟪x.snd, B x.fst⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖x.fst‖ * ‖A x.snd‖ + ‖x.snd‖ * ‖B x.fst‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖x.fst‖ * (‖A‖ * ‖x.snd‖) + ‖x.snd‖ * (‖B‖ * ‖x.fst‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    _ = (‖A‖ + ‖B‖) * (‖x.fst‖ * ‖x.snd‖) := by ring
    _ ≤ (‖A‖ + ‖B‖) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = (1 / 2 : ℝ) * (‖A‖ + ‖B‖) := by ring

end BlockClassical

end Papers.arxiv_2602_04134
