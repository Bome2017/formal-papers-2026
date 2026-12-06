module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08385.AcademicExampleFlatness

/-!
# Academic Example: Example 2 Parameterization Jacobians and Submatrix Ranks

Formalization of Example 2 from Section 4 of Schrotshamer, Kolar, and Schöberl
(`arXiv:2602.08385v1`), including the `8 × 7` parameterization Jacobian matrices, exact Fréchet
derivative bridges onto `academicOrigBackwardRep` and `academicAssocForwardRep`, and all eight
submatrix rank theorems.
All results in this module are proved under standard Lean axioms.

## Main declarations

- **Jet space aliases**: `OrigBackwardJet`, `AssocForwardJet`.
- **Original backward-flat Jacobian**:
  `academicOrigParamJacobian`, `academicOrigJacFxR1`, `academicOrigJacGR1`, `academicOrigJacFxM1`,
  `academicOrigJacFu0`, `rank_academicOrigJacFxR1`, `rank_academicOrigJacGR1`,
  `rank_academicOrigJacFxM1`, `rank_academicOrigJacFu0`, `academicOrigColCLE`,
  `academicOrigParamMap`, `academicOrigParamJacobian_eq_toMatrix_fderiv`,
  `academicOrigJacFxR1_eq_toMatrix_fderiv`, `academicOrigJacGR1_eq_toMatrix_fderiv`,
  `academicOrigJacFxM1_eq_toMatrix_fderiv`, `academicOrigJacFu0_eq_toMatrix_fderiv`,
  `rank_academicOrigRep_jacSlices`.
- **Associated forward-flat Jacobian**:
  `academicAssocParamJacobian`, `academicAssocJacFz0`, `academicAssocJacG0`,
  `academicAssocJacFzR1M1`, `academicAssocJacFvR1`, `rank_academicAssocJacFz0`,
  `rank_academicAssocJacG0`, `rank_academicAssocJacFzR1M1`, `rank_academicAssocJacFvR1`,
  `academicAssocColCLE`, `academicAssocParamMap`, `academicAssocParamJacobian_eq_toMatrix_fderiv`,
  `academicAssocJacFz0_eq_toMatrix_fderiv`, `academicAssocJacG0_eq_toMatrix_fderiv`,
  `academicAssocJacFzR1M1_eq_toMatrix_fderiv`, `academicAssocJacFvR1_eq_toMatrix_fderiv`,
  `rank_academicAssocRep_jacSlices`.

## Source correspondence

- `main.tex` (`arXiv:2602.08385v1`, Section 4):
  - `\label{fig:Jacobian1_ex}`: `academicOrigParamJacobian`, `academicOrigParamMap`, and the four
    rank theorems `rank_academicOrigJac*`.
  - `\label{fig:Jacobian2_ex}` (`main.tex` lines 525–535): `academicAssocParamJacobian`,
    `academicAssocParamMap`, and the four rank theorems `rank_academicAssocJac*`. In
    `\label{fig:Jacobian2_ex}` (`main.tex` line 525), the associated parameterization satisfies
    `F_z = F_x`, `F_v = g(F_x, F_u)`, and `η = F_u`, matching rows `0..3` (`F_z = F_x`), rows
    `4..5` (`F_v = g(F_x, F_u)`), and rows `6..7` (`η = F_u`) verbatim.
-/

public section
namespace Papers.arxiv_2602_08385
open Filter Function Matrix Set Topology

/-! ### 4. Example 2 Jacobian Matrices and Submatrix Ranks -/

section Example2Jacobians

/-- Backward flat-output jet space `y_{[-3,0]}^1 × y_{[-2,0]}^2` for Example 2. -/
abbrev OrigBackwardJet := ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0

/-- Forward flat-output jet space `\hat{y}_{[0,3]}^1 × \hat{y}_{[0,2]}^2` for Example 2. -/
abbrev AssocForwardJet := ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))

private noncomputable def jetCoordCLM {m : ℕ} {A B : Fin m → ℤ} (idx : ShiftIndex m A B) :
    ShiftJet m A B →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := ShiftIndex m A B) (φ := fun _ ↦ ℝ) idx

private noncomputable def shiftRatioDiff {A B : Fin 2 → ℤ}
    (n₁ n₂ d₁ d₂ : ShiftIndex 2 A B) (w : ShiftJet 2 A B) : ShiftJet 2 A B →L[ℝ] ℝ :=
  (1 / (w d₁ + w d₂)) • (jetCoordCLM n₁ - jetCoordCLM n₂) +
    (-(w n₁ - w n₂) / (w d₁ + w d₂) ^ 2) • (jetCoordCLM d₁ + jetCoordCLM d₂)

private noncomputable def shiftRatioSubMulDiff {A B : Fin 2 → ℤ}
    (n₁ n₂ d₁ d₂ : ShiftIndex 2 A B) (w : ShiftJet 2 A B) : ShiftJet 2 A B →L[ℝ] ℝ :=
  (w d₂ / (w d₁ + w d₂)) • jetCoordCLM n₁ + (w d₁ / (w d₁ + w d₂)) • jetCoordCLM n₂ +
    (-(w d₂ * (w n₁ - w n₂)) / (w d₁ + w d₂) ^ 2) • jetCoordCLM d₁ +
    ((w n₁ - w n₂) * w d₁ / (w d₁ + w d₂) ^ 2) • jetCoordCLM d₂

private theorem hasFDerivAt_shiftRatio {A B : Fin 2 → ℤ}
    (n₁ n₂ d₁ d₂ : ShiftIndex 2 A B) {w : ShiftJet 2 A B} (hden : w d₁ + w d₂ ≠ 0) :
    HasFDerivAt (fun w' : ShiftJet 2 A B ↦ (w' n₁ - w' n₂) / (w' d₁ + w' d₂))
      (shiftRatioDiff n₁ n₂ d₁ d₂ w) w := by
  have hn := ((jetCoordCLM n₁).hasFDerivAt (x := w)).sub ((jetCoordCLM n₂).hasFDerivAt (x := w))
  have hd := ((jetCoordCLM d₁).hasFDerivAt (x := w)).add ((jetCoordCLM d₂).hasFDerivAt (x := w))
  have hmul : HasFDerivAt (fun w' : ShiftJet 2 A B ↦ (w' n₁ - w' n₂) * (w' d₁ + w' d₂)⁻¹)
      ((w n₁ - w n₂) • ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (w d₁ + w d₂)⁻¹
        (w d₁ + w d₂)⁻¹).comp (jetCoordCLM d₁ + jetCoordCLM d₂)) +
        (w d₁ + w d₂)⁻¹ • (jetCoordCLM n₁ - jetCoordCLM n₂)) w :=
    hn.mul ((hasFDerivAt_inv' hden).comp w hd)
  simp_rw [← div_eq_mul_inv] at hmul
  refine hmul.congr_fderiv ?_
  ext dw
  simp only [shiftRatioDiff, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, jetCoordCLM,
    ContinuousLinearMap.proj_apply]
  field_simp [hden]; ring

private theorem hasFDerivAt_shiftRatioSubMul {A B : Fin 2 → ℤ}
    (n₁ n₂ d₁ d₂ : ShiftIndex 2 A B) {w : ShiftJet 2 A B} (hden : w d₁ + w d₂ ≠ 0) :
    HasFDerivAt (fun w' : ShiftJet 2 A B ↦
        w' n₁ - ((w' n₁ - w' n₂) / (w' d₁ + w' d₂)) * w' d₁)
      (shiftRatioSubMulDiff n₁ n₂ d₁ d₂ w) w := by
  have hsub := ((jetCoordCLM n₁).hasFDerivAt (x := w)).sub
    ((hasFDerivAt_shiftRatio n₁ n₂ d₁ d₂ hden).mul ((jetCoordCLM d₁).hasFDerivAt (x := w)))
  refine hsub.congr_fderiv ?_
  ext dw
  simp only [shiftRatioSubMulDiff, shiftRatioDiff, add_apply, sub_apply, smul_apply, smul_eq_mul,
    jetCoordCLM, ContinuousLinearMap.proj_apply]
  field_simp [hden]; ring

private theorem toMatrix_pi_basisFun_eq_of_apply {p q : ℕ}
    (L : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) (M : Matrix (Fin q) (Fin p) ℝ)
    (h : ∀ i j, L (Pi.single j 1) i = M i j) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin q))
      (L : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)) = M := by
  ext i j; rw [LinearMap.toMatrix_apply]; simpa using h i j

/-- Extended parameterization Jacobian `\partial_{y_{[-R_1, 0]}} (F_x, F_u, g(F_x, F_u))` of
the backward-flat system, with columns ordered as
`(y^1_{[-3]}, y^2_{[-2]}, y^1_{[-2]}, y^2_{[-1]}, y^1_{[-1]}, y^2_{[0]}, y^1_{[0]})`. -/
noncomputable def academicOrigParamJacobian (y : OrigBackwardJet) : Matrix (Fin 8) (Fin 7) ℝ :=
  let ym3_1 := y ⟨0, -3, by decide⟩; let ym2_2 := y ⟨1, -2, by decide⟩
  let ym2_1 := y ⟨0, -2, by decide⟩; let ym1_2 := y ⟨1, -1, by decide⟩
  let ym1_1 := y ⟨0, -1, by decide⟩; let y0_2 := y ⟨1, 0, by decide⟩
  let y0_1 := y ⟨0, 0, by decide⟩; let d1 := ym1_1 + ym3_1; let d2 := y0_1 + ym2_1
  ![![0, 0, 1, 0, 0, 0, 0],
    ![(-ym1_2 + ym2_2) / d1 ^ 2, -1 / d1, 0, 1 / d1, (-ym1_2 + ym2_2) / d1 ^ 2, 0, 0],
    ![(ym1_2 - ym2_2) * ym1_1 / d1 ^ 2, ym1_1 / d1, 0, ym3_1 / d1,
      -(ym3_1 * (ym1_2 - ym2_2)) / d1 ^ 2, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, (-y0_2 + ym1_2) / d2 ^ 2, -1 / d2, 0, 1 / d2, (-y0_2 + ym1_2) / d2 ^ 2],
    ![0, 0, 1, 0, 0, 0, 0],
    ![(-ym1_2 + ym2_2) / d1 ^ 2, -1 / d1, 0, 1 / d1, (-ym1_2 + ym2_2) / d1 ^ 2, 0, 0]]

/-- Submatrix `\partial_{y_{[-R_1]}} F_x` (rows `0..3`, columns `0..1`). -/
noncomputable def academicOrigJacFxR1 (y : OrigBackwardJet) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicOrigParamJacobian y (i.castAdd 4) (j.castAdd 5)
/-- Submatrix `\partial_{y_{[-R_1]}} g(F_x, F_u)` (rows `6..7`, columns `0..1`). -/
noncomputable def academicOrigJacGR1 (y : OrigBackwardJet) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicOrigParamJacobian y (Fin.natAdd 6 i) (j.castAdd 5)
/-- Submatrix `\partial_{y_{[-1]}} F_x` (rows `0..3`, columns `3..4`). -/
noncomputable def academicOrigJacFxM1 (y : OrigBackwardJet) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicOrigParamJacobian y (i.castAdd 4) ((Fin.natAdd 3 j).castAdd 2)
/-- Submatrix `\partial_{y_{[0]}} F_u` (rows `4..5`, columns `5..6`). -/
noncomputable def academicOrigJacFu0 (y : OrigBackwardJet) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicOrigParamJacobian y ((Fin.natAdd 4 i).castAdd 2) (Fin.natAdd 5 j)

private theorem col_ne_zero_of_entry {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r)
    (j : Fin c) (h : M i j ≠ 0) : M.col j ≠ 0 := fun hc ↦ h (congrFun hc i)

private theorem rank_eq_one_of_col_smul {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ)
    (j₀ j₁ : Fin 2) (hj : j₀ ≠ j₁) {α : ℝ}
    (hcol : ∀ i, M i j₀ = α * M i j₁) (hne : M.col j₁ ≠ 0) : M.rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℝ (Set.range M.col) = ℝ ∙ M.col j₁ := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₁, rfl⟩)))
    rintro _ ⟨j, rfl⟩
    have hcases : j = j₀ ∨ j = j₁ := by
      fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j <;> simp at hj ⊢
    rcases hcases with rfl | rfl
    · rw [show M.col _ = α • M.col j₁ from funext hcol]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_span_singleton_self _
  rw [hspan, finrank_span_singleton hne]

private theorem rank_eq_two_of_tri {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ)
    (j₀ j₁ : Fin 2) (hj : j₀ ≠ j₁) (i₀ i₁ : Fin r)
    (hz : M i₀ j₀ = 0) (hd₀ : M i₀ j₁ ≠ 0) (hd₁ : M i₁ j₀ ≠ 0) : M.rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hr₀ : c 0 * M i₀ 0 + c 1 * M i₀ 1 = 0 := by
    simpa [Fin.sum_univ_two, mul_comm] using congrFun hc i₀
  have hr₁ : c 0 * M i₁ 0 + c 1 * M i₁ 1 = 0 := by
    simpa [Fin.sum_univ_two, mul_comm] using congrFun hc i₁
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  rcases h01 j₀ with rfl | rfl <;> rcases h01 j₁ with rfl | rfl
  · exact absurd rfl hj
  · rw [hz, mul_zero, zero_add] at hr₀
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hr₀).resolve_right hd₀
    rw [hc1, zero_mul, add_zero] at hr₁
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hr₁).resolve_right hd₁
    intro j; fin_cases j <;> assumption
  · rw [hz, mul_zero, add_zero] at hr₀
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hr₀).resolve_right hd₀
    rw [hc0, zero_mul, zero_add] at hr₁
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hr₁).resolve_right hd₁
    intro j; fin_cases j <;> assumption
  · exact absurd rfl hj

/-- `\mathrm{rank}(\partial_{y_{[-R_1]}} F_x) = 1 < 2` in Example 2. -/
theorem rank_academicOrigJacFxR1 (y : OrigBackwardJet)
    (hd1 : y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩ ≠ 0) : (academicOrigJacFxR1 y).rank = 1 := by
  refine rank_eq_one_of_col_smul _ 0 1 (by decide)
    (α := -((-y ⟨1, -1, by decide⟩ + y ⟨1, -2, by decide⟩) /
      (y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩))) ?_
    (col_ne_zero_of_entry _ 1 1 (by
      simpa [academicOrigJacFxR1, academicOrigParamJacobian] using div_ne_zero one_ne_zero hd1))
  have hd1sq : (y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  intro i; dsimp only [academicOrigJacFxR1, academicOrigParamJacobian, Matrix.of_apply]
  fin_cases i <;> [simp; (simp; field_simp [hd1, hd1sq]);
    (simp; field_simp [hd1, hd1sq]; ring); simp]

/-- `\mathrm{rank}(\partial_{y_{[-R_1]}} g(F_x, F_u)) = 1 < 2`. -/
theorem rank_academicOrigJacGR1 (y : OrigBackwardJet)
    (hd1 : y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩ ≠ 0) : (academicOrigJacGR1 y).rank = 1 := by
  refine rank_eq_one_of_col_smul _ 0 1 (by decide)
    (α := -((-y ⟨1, -1, by decide⟩ + y ⟨1, -2, by decide⟩) /
      (y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩))) ?_
    (col_ne_zero_of_entry _ 1 1 (by
      simpa [academicOrigJacGR1, academicOrigParamJacobian] using div_ne_zero one_ne_zero hd1))
  intro i; dsimp only [academicOrigJacGR1, academicOrigParamJacobian, Matrix.of_apply]
  fin_cases i <;> simp; field_simp

/-- `\mathrm{rank}(\partial_{y_{[-1]}} F_x) = 2` in Example 2. -/
theorem rank_academicOrigJacFxM1 (y : OrigBackwardJet)
    (hd1 : y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩ ≠ 0) : (academicOrigJacFxM1 y).rank = 2 :=
  rank_eq_two_of_tri _ 0 1 (by decide) 3 1
    (by simp [academicOrigJacFxM1, academicOrigParamJacobian])
    (by simp [academicOrigJacFxM1, academicOrigParamJacobian])
    (by simpa [academicOrigJacFxM1, academicOrigParamJacobian] using one_div_ne_zero hd1)

/-- `\mathrm{rank}(\partial_{y_{[0]}} F_u) = 2` in Example 2. -/
theorem rank_academicOrigJacFu0 (y : OrigBackwardJet)
    (hd2 : y ⟨0, 0, by decide⟩ + y ⟨0, -2, by decide⟩ ≠ 0) : (academicOrigJacFu0 y).rank = 2 :=
  rank_eq_two_of_tri _ 0 1 (by decide) 0 1 (by simp [academicOrigJacFu0, academicOrigParamJacobian])
    (by simp [academicOrigJacFu0, academicOrigParamJacobian])
    (by simpa [academicOrigJacFu0, academicOrigParamJacobian] using one_div_ne_zero hd2)

private noncomputable def academicOrigFxDiff
    (w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1)) :
    ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![jetCoordCLM ⟨0, -2, by decide⟩,
    shiftRatioDiff ⟨1, -1, by decide⟩ ⟨1, -2, by decide⟩ ⟨0, -1, by decide⟩ ⟨0, -3, by decide⟩ w,
    shiftRatioSubMulDiff ⟨1, -1, by decide⟩ ⟨1, -2, by decide⟩
      ⟨0, -1, by decide⟩ ⟨0, -3, by decide⟩ w,
    jetCoordCLM ⟨0, -1, by decide⟩]

private theorem hasFDerivAt_academicOrigFx
    {w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1)}
    (hden : w ⟨0, -1, by decide⟩ + w ⟨0, -3, by decide⟩ ≠ 0) :
    HasFDerivAt academicOrigFx (academicOrigFxDiff w) w := by
  have hpi : HasFDerivAt
      (fun w' : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) ↦
        ![w' ⟨0, -2, by decide⟩,
          (w' ⟨1, -1, by decide⟩ - w' ⟨1, -2, by decide⟩) /
            (w' ⟨0, -1, by decide⟩ + w' ⟨0, -3, by decide⟩),
          w' ⟨1, -1, by decide⟩ - ((w' ⟨1, -1, by decide⟩ - w' ⟨1, -2, by decide⟩) /
            (w' ⟨0, -1, by decide⟩ + w' ⟨0, -3, by decide⟩)) * w' ⟨0, -1, by decide⟩,
          w' ⟨0, -1, by decide⟩]) (academicOrigFxDiff w) w := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((jetCoordCLM ⟨0, -2, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatio ⟨1, -1, by decide⟩ ⟨1, -2, by decide⟩
        ⟨0, -1, by decide⟩ ⟨0, -3, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatioSubMul ⟨1, -1, by decide⟩ ⟨1, -2, by decide⟩
        ⟨0, -1, by decide⟩ ⟨0, -3, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact ((jetCoordCLM ⟨0, -1, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [academicOrigFx_def]
  exact hpi

private noncomputable def academicOrigFuDiff (w : OrigBackwardJet) :
    OrigBackwardJet →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![jetCoordCLM ⟨0, 0, by decide⟩,
    shiftRatioDiff ⟨1, 0, by decide⟩ ⟨1, -1, by decide⟩ ⟨0, 0, by decide⟩ ⟨0, -2, by decide⟩ w]

private theorem hasFDerivAt_academicOrigFu {w : OrigBackwardJet}
    (hden : w ⟨0, 0, by decide⟩ + w ⟨0, -2, by decide⟩ ≠ 0) :
    HasFDerivAt academicOrigFu (academicOrigFuDiff w) w := by
  have hpi : HasFDerivAt
      (fun w' : OrigBackwardJet ↦
        ![w' ⟨0, 0, by decide⟩,
          (w' ⟨1, 0, by decide⟩ - w' ⟨1, -1, by decide⟩) /
            (w' ⟨0, 0, by decide⟩ + w' ⟨0, -2, by decide⟩)]) (academicOrigFuDiff w) w := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact ((jetCoordCLM ⟨0, 0, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatio ⟨1, 0, by decide⟩ ⟨1, -1, by decide⟩
        ⟨0, 0, by decide⟩ ⟨0, -2, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [academicOrigFu_def]
  exact hpi

/-- Coordinate-reordering equivalence `(Fin 7 → ℝ) ≃L[ℝ] OrigBackwardJet` matching the column
order `(y^1_{[-3]}, y^2_{[-2]}, y^1_{[-2]}, y^2_{[-1]}, y^1_{[-1]}, y^2_{[0]}, y^1_{[0]})`
of `academicOrigParamJacobian`. -/
noncomputable def academicOrigColCLE : (Fin 7 → ℝ) ≃L[ℝ] OrigBackwardJet where
  toFun v idx :=
    if idx.1 = 0 then if idx.2.1 = -3 then v 0 else if idx.2.1 = -2 then v 2
      else if idx.2.1 = -1 then v 4 else v 6
    else if idx.2.1 = -2 then v 1 else if idx.2.1 = -1 then v 3 else v 5
  invFun y := ![y ⟨0, -3, by decide⟩, y ⟨1, -2, by decide⟩, y ⟨0, -2, by decide⟩,
    y ⟨1, -1, by decide⟩, y ⟨0, -1, by decide⟩, y ⟨1, 0, by decide⟩, y ⟨0, 0, by decide⟩]
  map_add' x y := by
    ext idx
    by_cases h0 : idx.1 = 0 <;> by_cases h1 : idx.2.1 = -3 <;>
      by_cases h2 : idx.2.1 = -2 <;> by_cases h3 : idx.2.1 = -1 <;>
      simp [h0, h1, h2, h3]
  map_smul' c x := by
    ext idx
    by_cases h0 : idx.1 = 0 <;> by_cases h1 : idx.2.1 = -3 <;>
      by_cases h2 : idx.2.1 = -2 <;> by_cases h3 : idx.2.1 = -1 <;>
      simp [h0, h1, h2, h3]
  left_inv v := by ext j; fin_cases j <;> simp
  right_inv y := by
    ext ⟨j, s, hs⟩
    rcases hs with ⟨hs1, hs2⟩
    fin_cases j
    · change -((![3, 2] : Fin 2 → ℕ) 0 : ℤ) ≤ s at hs1
      change s ≤ ((0 : Fin 2 → ℕ) 0 : ℤ) at hs2
      norm_num at hs1 hs2
      rcases (by omega : s = -3 ∨ s = -2 ∨ s = -1 ∨ s = 0) with rfl | rfl | rfl | rfl <;> simp
    · change -((![3, 2] : Fin 2 → ℕ) 1 : ℤ) ≤ s at hs1
      change s ≤ ((0 : Fin 2 → ℕ) 1 : ℤ) at hs2
      norm_num at hs1 hs2
      rcases (by omega : s = -2 ∨ s = -1 ∨ s = 0) with rfl | rfl | rfl <;> simp
  continuous_toFun := continuous_pi fun idx ↦ by split_ifs <;> exact continuous_apply _
  continuous_invFun := continuous_pi fun j ↦ by fin_cases j <;> exact continuous_apply _

private noncomputable def origProj :
    OrigBackwardJet →L[ℝ]
      ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) :=
  shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
    change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ)
    omega)

private noncomputable def assocProj :
    AssocForwardJet →L[ℝ]
      ShiftJet 2 (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) :=
  shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega)

private theorem origProj_apply (w : OrigBackwardJet)
    (idx : ShiftIndex 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)) :
    origProj w idx = w ⟨idx.1, idx.2.1, ⟨idx.2.2.1, le_trans idx.2.2.2 (by
      change ((0 : Fin 2 → ℕ) idx.1 : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) idx.1 : ℤ); omega)⟩⟩ :=
  shiftJetProj_apply _ _ w idx.1 idx.2.1 idx.2.2

private theorem assocProj_apply (w : AssocForwardJet)
    (idx : ShiftIndex 2 (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
      (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)) :
    assocProj w idx = w ⟨idx.1, idx.2.1, ⟨idx.2.2.1, le_trans idx.2.2.2 (by dsimp only; omega)⟩⟩ :=
  shiftJetProj_apply _ _ w idx.1 idx.2.1 idx.2.2

/-- Stacked parameterization map `w \mapsto (F_x(w), F_u(w), g(F_x(w), F_u(w)))` of Example 2
for `academicOrigBackwardRep`. -/
noncomputable def academicOrigParamMap (w : OrigBackwardJet) : Fin 8 → ℝ :=
  let fx := academicOrigFx (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
    change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ); omega) w)
  let fu := academicOrigFu w; let g := academicExtendedPlant.g fx fu
  ![fx 0, fx 1, fx 2, fx 3, fu 0, fu 1, g 0, g 1]

private theorem academicOrigParamMap_eq (w : OrigBackwardJet) :
    academicOrigParamMap w =
      ![academicOrigFx (origProj w) 0, academicOrigFx (origProj w) 1,
        academicOrigFx (origProj w) 2, academicOrigFx (origProj w) 3,
        academicOrigFu w 0, academicOrigFu w 1,
        academicOrigFx (origProj w) 0, academicOrigFx (origProj w) 1] := by
  ext i; fin_cases i <;> simp [academicOrigParamMap, origProj, academicExtendedPlant_g,
    academicG_apply]

/-- The explicit `8 × 7` matrix `academicOrigParamJacobian y` equals the true Fréchet derivative
matrix of `academicOrigParamMap` in the basis `academicOrigColCLE` on `academicOrigFlatNbhd c`. -/
theorem academicOrigParamJacobian_eq_toMatrix_fderiv {c : ℝ} {y : OrigBackwardJet}
    (hy : y ∈ academicOrigFlatNbhd c) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 7)) (Pi.basisFun ℝ (Fin 8))
      ((fderiv ℝ academicOrigParamMap y).comp (academicOrigColCLE : (Fin 7 → ℝ) →L[ℝ] _) :
        (Fin 7 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = academicOrigParamJacobian y := by
  rw [mem_academicOrigFlatNbhd_iff] at hy
  have hd1 : y ⟨0, -1, by decide⟩ + y ⟨0, -3, by decide⟩ ≠ 0 :=
    add_ne_zero_of_pos_mul hy.2.2.1 hy.1
  have hd2 : y ⟨0, 0, by decide⟩ + y ⟨0, -2, by decide⟩ ≠ 0 :=
    add_ne_zero_of_pos_mul hy.2.2.2 hy.2.1
  have hd1' : origProj y ⟨0, -1, by decide⟩ + origProj y ⟨0, -3, by decide⟩ ≠ 0 := by
    rw [origProj_apply, origProj_apply]
    exact hd1
  have hfx := (hasFDerivAt_academicOrigFx hd1').comp y origProj.hasFDerivAt
  have hfu := hasFDerivAt_academicOrigFu hd2
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  let q := fun j : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j
  have hderiv : HasFDerivAt academicOrigParamMap
      (ContinuousLinearMap.pi ![(p 0).comp ((academicOrigFxDiff (origProj y)).comp origProj),
        (p 1).comp ((academicOrigFxDiff (origProj y)).comp origProj),
        (p 2).comp ((academicOrigFxDiff (origProj y)).comp origProj),
        (p 3).comp ((academicOrigFxDiff (origProj y)).comp origProj),
        (q 0).comp (academicOrigFuDiff y), (q 1).comp (academicOrigFuDiff y),
        (p 0).comp ((academicOrigFxDiff (origProj y)).comp origProj),
        (p 1).comp ((academicOrigFxDiff (origProj y)).comp origProj)]) y := by
    rw [hasFDerivAt_pi]; intro i
    fin_cases i
    · exact ((p 0).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((p 1).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((p 2).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((p 3).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((q 0).hasFDerivAt.comp y hfu).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((q 1).hasFDerivAt.comp y hfu).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((p 0).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
    · exact ((p 1).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w ↦ by dsimp only; rw [academicOrigParamMap_eq]; rfl)
  rw [hderiv.fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [p, q, academicOrigFxDiff, academicOrigFuDiff, shiftRatioDiff, shiftRatioSubMulDiff,
      jetCoordCLM, academicOrigColCLE, academicOrigParamJacobian, origProj_apply] <;> ring

/-- Exact Fréchet derivative bridge for `\partial_{y_{[-R_1]}} F_x` (`academicOrigJacFxR1`) on
`(academicOrigBackwardRep hc).flatNbhd`. -/
theorem academicOrigJacFxR1_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : OrigBackwardJet}
    (hy : y ∈ (academicOrigBackwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
            change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ); omega) y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = academicOrigJacFxR1 y := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx (origProj y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = academicOrigJacFxR1 y
  rw [academicOrigBackwardRep_flatNbhd, mem_academicOrigFlatNbhd_iff] at hy
  have hd1' : origProj y ⟨0, -1, by decide⟩ + origProj y ⟨0, -3, by decide⟩ ≠ 0 := by
    rw [origProj_apply, origProj_apply]
    exact add_ne_zero_of_pos_mul hy.2.2.1 hy.1
  rw [academicOrigBackwardRep_Fx, (hasFDerivAt_academicOrigFx hd1').fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicOrigFxDiff, shiftRatioDiff, shiftRatioSubMulDiff, jetCoordCLM,
      sliceInject_apply, academicOrigJacFxR1, academicOrigParamJacobian, origProj_apply] <;> ring

/-- Exact Fréchet derivative bridge for `\partial_{y_{[-R_1]}} g(F_x, F_u)` (`academicOrigJacGR1`)
on `(academicOrigBackwardRep hc).flatNbhd`. -/
theorem academicOrigJacGR1_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : OrigBackwardJet}
    (hy : y ∈ (academicOrigBackwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.g
          ((academicOrigBackwardRep (d := d) hc).Fx
            (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w'))
          ((academicOrigBackwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ le_rfl) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = academicOrigJacGR1 y := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.g
          ((academicOrigBackwardRep (d := d) hc).Fx (origProj w'))
          ((academicOrigBackwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ le_rfl) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = academicOrigJacGR1 y
  rw [academicOrigBackwardRep_flatNbhd, mem_academicOrigFlatNbhd_iff] at hy
  simp only [academicOrigBackwardRep_Fx, academicOrigBackwardRep_Fu]
  have hd1' : origProj y ⟨0, -1, by decide⟩ + origProj y ⟨0, -3, by decide⟩ ≠ 0 := by
    rw [origProj_apply, origProj_apply]
    exact add_ne_zero_of_pos_mul hy.2.2.1 hy.1
  have hfx := (hasFDerivAt_academicOrigFx hd1').comp y origProj.hasFDerivAt
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  have hg : HasFDerivAt (fun w' ↦ academicExtendedPlant.g (academicOrigFx (origProj w'))
      (academicOrigFu w'))
      (ContinuousLinearMap.pi
        ![(p 0).comp ((academicOrigFxDiff (origProj y)).comp origProj),
          (p 1).comp ((academicOrigFxDiff (origProj y)).comp origProj)]) y := by
    rw [hasFDerivAt_pi]; intro j; fin_cases j
    · exact ((p 0).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ ↦ by simp [p, academicExtendedPlant_g, academicG_apply])
    · exact ((p 1).hasFDerivAt.comp y hfx).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun _ ↦ by simp [p, academicExtendedPlant_g, academicG_apply])
  rw [hg.fderiv]; refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [p, academicOrigFxDiff, shiftRatioDiff, jetCoordCLM, sliceInject_apply,
      academicOrigJacGR1, academicOrigParamJacobian, origProj_apply] <;> ring

/-- Exact Fréchet derivative bridge for `\partial_{y_{[-1]}} F_x` (`academicOrigJacFxM1`, whose
columns are ordered `(y^2_{[-1]}, y^1_{[-1]})`) on `(academicOrigBackwardRep hc).flatNbhd`. -/
theorem academicOrigJacFxM1_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : OrigBackwardJet}
    (hy : y ∈ (academicOrigBackwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
            change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ); omega) y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun _ ↦ -1)
          (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (academicOrigJacFxM1 y).submatrix (Equiv.refl (Fin 4)) (Equiv.swap 0 1) := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx (origProj y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun _ ↦ -1)
          (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (academicOrigJacFxM1 y).submatrix (Equiv.refl (Fin 4)) (Equiv.swap 0 1)
  rw [academicOrigBackwardRep_flatNbhd, mem_academicOrigFlatNbhd_iff] at hy
  have hd1' : origProj y ⟨0, -1, by decide⟩ + origProj y ⟨0, -3, by decide⟩ ≠ 0 := by
    rw [origProj_apply, origProj_apply]
    exact add_ne_zero_of_pos_mul hy.2.2.1 hy.1
  rw [academicOrigBackwardRep_Fx, (hasFDerivAt_academicOrigFx hd1').fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicOrigFxDiff, shiftRatioDiff, shiftRatioSubMulDiff, jetCoordCLM,
      sliceInject_apply, academicOrigJacFxM1, academicOrigParamJacobian, origProj_apply]; ring

/-- Exact Fréchet derivative bridge for `\partial_{y_{[0]}} F_u` (`academicOrigJacFu0`, whose
columns are ordered `(y^2_{[0]}, y^1_{[0]})`) on `(academicOrigBackwardRep hc).flatNbhd`. -/
theorem academicOrigJacFu0_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : OrigBackwardJet}
    (hy : y ∈ (academicOrigBackwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fu y).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
          0 (fun j ↦ by simp) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      (academicOrigJacFu0 y).submatrix (Equiv.refl (Fin 2)) (Equiv.swap 0 1) := by
  rw [academicOrigBackwardRep_flatNbhd, mem_academicOrigFlatNbhd_iff] at hy
  rw [academicOrigBackwardRep_Fu,
    (hasFDerivAt_academicOrigFu (add_ne_zero_of_pos_mul hy.2.2.2 hy.2.1)).fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicOrigFuDiff, shiftRatioDiff, jetCoordCLM, sliceInject_apply,
      academicOrigJacFu0, academicOrigParamJacobian]; ring

/-- Exact rank identities (`1, 1, 2, 2`) for the true Fréchet derivative slice Jacobians of
`academicOrigBackwardRep hc` throughout `(academicOrigBackwardRep hc).flatNbhd`. -/
theorem rank_academicOrigRep_jacSlices {c d : ℝ} (hc : c ≠ 0) {y : OrigBackwardJet}
    (hy : y ∈ (academicOrigBackwardRep (d := d) hc).flatNbhd) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
            change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ); omega) y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).rank = 1 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.g
          ((academicOrigBackwardRep (d := d) hc).Fx
            (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by omega) w'))
          ((academicOrigBackwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ le_rfl) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).rank = 1 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun j ↦ by
            change ((0 : Fin 2 → ℕ) j : ℤ) - 1 ≤ ((0 : Fin 2 → ℕ) j : ℤ); omega) y)).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) (fun _ ↦ -1)
          (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).rank = 2 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (academicOrigBackwardRep (d := d) hc).Fu y).comp
        (sliceInject (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
          0 (fun j ↦ by simp) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).rank = 2 := by
  have hy' := hy
  rw [academicOrigBackwardRep_flatNbhd, mem_academicOrigFlatNbhd_iff] at hy'
  have hd1 := add_ne_zero_of_pos_mul hy'.2.2.1 hy'.1
  have hd2 := add_ne_zero_of_pos_mul hy'.2.2.2 hy'.2.1
  rw [academicOrigJacFxR1_eq_toMatrix_fderiv hc hy, academicOrigJacGR1_eq_toMatrix_fderiv hc hy,
    academicOrigJacFxM1_eq_toMatrix_fderiv hc hy, academicOrigJacFu0_eq_toMatrix_fderiv hc hy,
    Matrix.rank_submatrix, Matrix.rank_submatrix]
  exact ⟨rank_academicOrigJacFxR1 y hd1, rank_academicOrigJacGR1 y hd1,
    rank_academicOrigJacFxM1 y hd1, rank_academicOrigJacFu0 y hd2⟩

/-- Extended parameterization Jacobian `\partial_{\hat{y}_{[0, R_1]}} (F_z, F_v, \eta)` of
the forward-flat associated system, with rows `(F_z, F_v, \eta)` in
order `0..7` and columns ordered as `(\hat{y}^1_{[0]}, \hat{y}^2_{[0]}, \hat{y}^1_{[1]},
\hat{y}^2_{[1]}, \hat{y}^1_{[2]}, \hat{y}^2_{[2]}, \hat{y}^1_{[3]})`. -/
noncomputable def academicAssocParamJacobian (y : AssocForwardJet) : Matrix (Fin 8) (Fin 7) ℝ :=
  let y0_1 := y ⟨0, 0, by decide⟩; let y0_2 := y ⟨1, 0, by decide⟩; let y1_1 := y ⟨0, 1, by decide⟩
  let y1_2 := y ⟨1, 1, by decide⟩; let y2_1 := y ⟨0, 2, by decide⟩; let y2_2 := y ⟨1, 2, by decide⟩
  let y3_1 := y ⟨0, 3, by decide⟩; let d1 := y0_1 + y2_1; let d2 := y1_1 + y3_1
  ![![0, 0, 1, 0, 0, 0, 0],
    ![(-y0_2 + y1_2) / d1 ^ 2, 1 / d1, 0, -1 / d1, (-y0_2 + y1_2) / d1 ^ 2, 0, 0],
    ![-(y2_1 * (y0_2 - y1_2)) / d1 ^ 2, y2_1 / d1, 0, y0_1 / d1,
      (y0_2 - y1_2) * y0_1 / d1 ^ 2, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, (-y1_2 + y2_2) / d2 ^ 2, 1 / d2, 0, -1 / d2, (-y1_2 + y2_2) / d2 ^ 2],
    ![1, 0, 0, 0, 0, 0, 0],
    ![(-y0_2 + y1_2) / d1 ^ 2, 1 / d1, 0, -1 / d1, (-y0_2 + y1_2) / d1 ^ 2, 0, 0]]

/-- Submatrix `\partial_{\hat{y}_{[0]}} F_z` (rows `0..3`, columns `0..1`). -/
noncomputable def academicAssocJacFz0 (y : AssocForwardJet) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicAssocParamJacobian y (i.castAdd 4) (j.castAdd 5)
/-- Submatrix `\partial_{\hat{y}_{[0]}} \eta` (rows `6..7`, columns `0..1`). -/
noncomputable def academicAssocJacG0 (y : AssocForwardJet) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicAssocParamJacobian y (Fin.natAdd 6 i) (j.castAdd 5)
/-- Submatrix `\partial_{\hat{y}_{[R_1 - 1]}} F_z` (rows `0..3`, columns `3..4`). -/
noncomputable def academicAssocJacFzR1M1 (y : AssocForwardJet) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicAssocParamJacobian y (i.castAdd 4) ((Fin.natAdd 3 j).castAdd 2)
/-- Submatrix `\partial_{\hat{y}_{[R_1]}} F_v` (rows `4..5`, columns `5..6`). -/
noncomputable def academicAssocJacFvR1 (y : AssocForwardJet) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ academicAssocParamJacobian y ((Fin.natAdd 4 i).castAdd 2) (Fin.natAdd 5 j)

/-- `\mathrm{rank}(\partial_{\hat{y}_{[0]}} F_z) = 2` in Example 2. -/
theorem rank_academicAssocJacFz0 (y : AssocForwardJet)
    (hd1 : y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩ ≠ 0) : (academicAssocJacFz0 y).rank = 2 :=
  rank_eq_two_of_tri _ 1 0 (by decide) 3 1
    (by simp [academicAssocJacFz0, academicAssocParamJacobian])
    (by simp [academicAssocJacFz0, academicAssocParamJacobian])
    (by simpa [academicAssocJacFz0, academicAssocParamJacobian] using one_div_ne_zero hd1)

/-- `\mathrm{rank}(\partial_{\hat{y}_{[0]}} \eta) = 2` in Example 2. -/
theorem rank_academicAssocJacG0 (y : AssocForwardJet)
    (hd1 : y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩ ≠ 0) : (academicAssocJacG0 y).rank = 2 :=
  rank_eq_two_of_tri _ 1 0 (by decide) 0 1
    (by simp [academicAssocJacG0, academicAssocParamJacobian])
    (by simp [academicAssocJacG0, academicAssocParamJacobian])
    (by simpa [academicAssocJacG0, academicAssocParamJacobian] using one_div_ne_zero hd1)

/-- `\mathrm{rank}(\partial_{\hat{y}_{[R_1 - 1]}} F_z) = 1 < 2`. -/
theorem rank_academicAssocJacFzR1M1 (y : AssocForwardJet)
    (hd1 : y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩ ≠ 0) :
    (academicAssocJacFzR1M1 y).rank = 1 := by
  refine rank_eq_one_of_col_smul _ 1 0 (by decide) (α := -((-y ⟨1, 0, by decide⟩ +
    y ⟨1, 1, by decide⟩) / (y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩))) ?_
    (col_ne_zero_of_entry _ 1 0 (by
      simpa [academicAssocJacFzR1M1, academicAssocParamJacobian] using div_ne_zero one_ne_zero hd1))
  have hd1sq : (y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  intro i; dsimp only [academicAssocJacFzR1M1, academicAssocParamJacobian, Matrix.of_apply]
  fin_cases i <;> [simp; (simp; field_simp [hd1, hd1sq]);
    (simp; field_simp [hd1, hd1sq]; ring); simp]

/-- `\mathrm{rank}(\partial_{\hat{y}_{[R_1]}} F_v) = 1 < 2`. -/
theorem rank_academicAssocJacFvR1 (y : AssocForwardJet)
    (hd2 : y ⟨0, 1, by decide⟩ + y ⟨0, 3, by decide⟩ ≠ 0) : (academicAssocJacFvR1 y).rank = 1 := by
  refine rank_eq_one_of_col_smul _ 1 0 (by decide) (α := -((-y ⟨1, 1, by decide⟩ +
    y ⟨1, 2, by decide⟩) / (y ⟨0, 1, by decide⟩ + y ⟨0, 3, by decide⟩))) ?_
    (col_ne_zero_of_entry _ 1 0 (by
      simpa [academicAssocJacFvR1, academicAssocParamJacobian] using div_ne_zero one_ne_zero hd2))
  intro i; dsimp only [academicAssocJacFvR1, academicAssocParamJacobian, Matrix.of_apply]
  fin_cases i <;> simp; field_simp

private noncomputable def academicAssocFxDiff
    (w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)) :
    ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![jetCoordCLM ⟨0, 1, by decide⟩,
    shiftRatioDiff ⟨1, 0, by decide⟩ ⟨1, 1, by decide⟩ ⟨0, 0, by decide⟩ ⟨0, 2, by decide⟩ w,
    shiftRatioSubMulDiff ⟨1, 0, by decide⟩ ⟨1, 1, by decide⟩ ⟨0, 0, by decide⟩ ⟨0, 2, by decide⟩ w,
    jetCoordCLM ⟨0, 0, by decide⟩]

private theorem hasFDerivAt_academicAssocFx
    {w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)}
    (hden : w ⟨0, 0, by decide⟩ + w ⟨0, 2, by decide⟩ ≠ 0) :
    HasFDerivAt academicAssocFx (academicAssocFxDiff w) w := by
  have hpi : HasFDerivAt (fun w' : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) ↦
      ![w' ⟨0, 1, by decide⟩,
        (w' ⟨1, 0, by decide⟩ - w' ⟨1, 1, by decide⟩) /
          (w' ⟨0, 0, by decide⟩ + w' ⟨0, 2, by decide⟩),
        w' ⟨1, 0, by decide⟩ - ((w' ⟨1, 0, by decide⟩ - w' ⟨1, 1, by decide⟩) /
          (w' ⟨0, 0, by decide⟩ + w' ⟨0, 2, by decide⟩)) * w' ⟨0, 0, by decide⟩,
        w' ⟨0, 0, by decide⟩]) (academicAssocFxDiff w) w := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ((jetCoordCLM ⟨0, 1, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatio ⟨1, 0, by decide⟩ ⟨1, 1, by decide⟩
        ⟨0, 0, by decide⟩ ⟨0, 2, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatioSubMul ⟨1, 0, by decide⟩ ⟨1, 1, by decide⟩
        ⟨0, 0, by decide⟩ ⟨0, 2, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact ((jetCoordCLM ⟨0, 0, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [academicAssocFx_def]
  exact hpi

private noncomputable def academicAssocFuDiff (w : AssocForwardJet) :
    AssocForwardJet →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![jetCoordCLM ⟨0, 2, by decide⟩,
    shiftRatioDiff ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩ ⟨0, 1, by decide⟩ ⟨0, 3, by decide⟩ w]

private theorem hasFDerivAt_academicAssocFu {w : AssocForwardJet}
    (hden : w ⟨0, 1, by decide⟩ + w ⟨0, 3, by decide⟩ ≠ 0) :
    HasFDerivAt academicAssocFu (academicAssocFuDiff w) w := by
  have hpi : HasFDerivAt (fun w' : AssocForwardJet ↦ ![w' ⟨0, 2, by decide⟩,
      (w' ⟨1, 1, by decide⟩ - w' ⟨1, 2, by decide⟩) /
        (w' ⟨0, 1, by decide⟩ + w' ⟨0, 3, by decide⟩)]) (academicAssocFuDiff w) w := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact ((jetCoordCLM ⟨0, 2, by decide⟩).hasFDerivAt (x := w)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact (hasFDerivAt_shiftRatio ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩
        ⟨0, 1, by decide⟩ ⟨0, 3, by decide⟩ hden).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [academicAssocFu_def]
  exact hpi

/-- Coordinate-reordering equivalence `(Fin 7 → ℝ) ≃L[ℝ] AssocForwardJet` matching the column
order `(\hat{y}^1_{[0]}, \hat{y}^2_{[0]}, \hat{y}^1_{[1]}, \hat{y}^2_{[1]}, \hat{y}^1_{[2]},
\hat{y}^2_{[2]}, \hat{y}^1_{[3]})` of `academicAssocParamJacobian`. -/
noncomputable def academicAssocColCLE : (Fin 7 → ℝ) ≃L[ℝ] AssocForwardJet where
  toFun v idx :=
    if idx.1 = 0 then if idx.2.1 = 0 then v 0 else if idx.2.1 = 1 then v 2
      else if idx.2.1 = 2 then v 4 else v 6
    else if idx.2.1 = 0 then v 1 else if idx.2.1 = 1 then v 3 else v 5
  invFun y := ![y ⟨0, 0, by decide⟩, y ⟨1, 0, by decide⟩, y ⟨0, 1, by decide⟩,
    y ⟨1, 1, by decide⟩, y ⟨0, 2, by decide⟩, y ⟨1, 2, by decide⟩, y ⟨0, 3, by decide⟩]
  map_add' x y := by
    ext idx
    by_cases h0 : idx.1 = 0 <;> by_cases h1 : idx.2.1 = 0 <;>
      by_cases h2 : idx.2.1 = 1 <;> by_cases h3 : idx.2.1 = 2 <;>
      simp [h0, h1, h2, h3]
  map_smul' c x := by
    ext idx
    by_cases h0 : idx.1 = 0 <;> by_cases h1 : idx.2.1 = 0 <;>
      by_cases h2 : idx.2.1 = 1 <;> by_cases h3 : idx.2.1 = 2 <;>
      simp [h0, h1, h2, h3]
  left_inv v := by ext j; fin_cases j <;> simp
  right_inv y := by
    ext ⟨j, s, hs⟩
    rcases hs with ⟨hs1, hs2⟩
    fin_cases j
    · change 0 ≤ s at hs1
      change s ≤ ((![3, 2] : Fin 2 → ℕ) 0 : ℤ) at hs2
      norm_num at hs2
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> simp
    · change 0 ≤ s at hs1
      change s ≤ ((![3, 2] : Fin 2 → ℕ) 1 : ℤ) at hs2
      norm_num at hs2
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> simp
  continuous_toFun := continuous_pi fun idx ↦ by split_ifs <;> exact continuous_apply _
  continuous_invFun := continuous_pi fun j ↦ by fin_cases j <;> exact continuous_apply _

/-- Stacked parameterization map `w \mapsto (F_z(w), F_v(w), \eta(F_z(w), F_v(w)))` of
Example 2 for `academicAssocForwardRep`. -/
noncomputable def academicAssocParamMap (w : AssocForwardJet) : Fin 8 → ℝ :=
  let fz := academicAssocFx (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) w)
  let fv := academicAssocFu w; let η := academicExtendedPlant.associated.g fz fv
  ![fz 0, fz 1, fz 2, fz 3, fv 0, fv 1, η 0, η 1]

private theorem academicAssocParamMap_eq (w : AssocForwardJet) :
    academicAssocParamMap w =
      ![academicAssocFx (assocProj w) 0, academicAssocFx (assocProj w) 1,
        academicAssocFx (assocProj w) 2, academicAssocFx (assocProj w) 3,
        academicAssocFu w 0, academicAssocFu w 1,
        academicAssocFx (assocProj w) 3, academicAssocFx (assocProj w) 1] := by
  ext i; fin_cases i <;> simp [academicAssocParamMap, assocProj,
    academicExtendedPlant_ψu, academicΨu_apply]

private noncomputable def academicAssocParamDiff (y : AssocForwardJet) :
    AssocForwardJet →L[ℝ] (Fin 8 → ℝ) :=
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  let q := fun j : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j
  ContinuousLinearMap.pi ![(p 0).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
    (p 1).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
    (p 2).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
    (p 3).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
    (q 0).comp (academicAssocFuDiff y), (q 1).comp (academicAssocFuDiff y),
    (p 3).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
    (p 1).comp ((academicAssocFxDiff (assocProj y)).comp assocProj)]

private theorem hasFDerivAt_academicAssocParamMap {y : AssocForwardJet}
    (hd1 : y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩ ≠ 0)
    (hd2 : y ⟨0, 1, by decide⟩ + y ⟨0, 3, by decide⟩ ≠ 0) :
    HasFDerivAt academicAssocParamMap (academicAssocParamDiff y) y := by
  have hd1' : assocProj y ⟨0, 0, by decide⟩ + assocProj y ⟨0, 2, by decide⟩ ≠ 0 := by
    rw [assocProj_apply, assocProj_apply]
    exact hd1
  have hfz := (hasFDerivAt_academicAssocFx hd1').comp y assocProj.hasFDerivAt
  have hfv := hasFDerivAt_academicAssocFu hd2
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  let q := fun j : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j
  dsimp only [academicAssocParamDiff]
  rw [hasFDerivAt_pi]; intro i
  fin_cases i
  · exact ((p 0).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((p 1).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((p 2).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((p 3).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((q 0).hasFDerivAt.comp y hfv).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((q 1).hasFDerivAt.comp y hfv).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((p 3).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)
  · exact ((p 1).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w ↦ by dsimp only; rw [academicAssocParamMap_eq]; rfl)

private theorem academicAssocParamDiff_row0 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 0 = academicAssocParamJacobian y 0 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFxDiff, jetCoordCLM,
    academicAssocColCLE, academicAssocParamJacobian, assocProj_apply]

private theorem academicAssocParamDiff_row1 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 1 = academicAssocParamJacobian y 1 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFxDiff, shiftRatioDiff,
    jetCoordCLM, academicAssocColCLE, academicAssocParamJacobian, assocProj_apply] <;> ring

private theorem academicAssocParamDiff_row2 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 2 = academicAssocParamJacobian y 2 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFxDiff, shiftRatioSubMulDiff,
    jetCoordCLM, academicAssocColCLE, academicAssocParamJacobian, assocProj_apply]

private theorem academicAssocParamDiff_row3 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 3 = academicAssocParamJacobian y 3 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFxDiff, jetCoordCLM,
    academicAssocColCLE, academicAssocParamJacobian, assocProj_apply]

private theorem academicAssocParamDiff_row4 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 4 = academicAssocParamJacobian y 4 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFuDiff, jetCoordCLM,
    academicAssocColCLE, academicAssocParamJacobian]

private theorem academicAssocParamDiff_row5 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 5 = academicAssocParamJacobian y 5 j := by
  fin_cases j <;> simp [academicAssocParamDiff, academicAssocFuDiff, shiftRatioDiff,
    jetCoordCLM, academicAssocColCLE, academicAssocParamJacobian] <;> ring

private theorem academicAssocParamDiff_row6 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 6 = academicAssocParamJacobian y 6 j := by
  simpa [academicAssocParamDiff, academicAssocParamJacobian] using
    academicAssocParamDiff_row3 y j

private theorem academicAssocParamDiff_row7 (y : AssocForwardJet) (j : Fin 7) :
    ((academicAssocParamDiff y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _))
      (Pi.single j 1) 7 = academicAssocParamJacobian y 7 j := by
  simpa [academicAssocParamDiff, academicAssocParamJacobian] using
    academicAssocParamDiff_row1 y j

/-- The explicit `8 × 7` matrix `academicAssocParamJacobian y` equals the true Fréchet derivative
matrix of `academicAssocParamMap` in the basis `academicAssocColCLE` on
`academicAssocFlatNbhd c`. -/
theorem academicAssocParamJacobian_eq_toMatrix_fderiv {c : ℝ} {y : AssocForwardJet}
    (hy : y ∈ academicAssocFlatNbhd c) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 7)) (Pi.basisFun ℝ (Fin 8))
      ((fderiv ℝ academicAssocParamMap y).comp (academicAssocColCLE : (Fin 7 → ℝ) →L[ℝ] _) :
        (Fin 7 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = academicAssocParamJacobian y := by
  rw [mem_academicAssocFlatNbhd_iff] at hy
  have hd1 : y ⟨0, 0, by decide⟩ + y ⟨0, 2, by decide⟩ ≠ 0 :=
    add_ne_zero_of_pos_mul hy.1 hy.2.2.1
  have hd2 : y ⟨0, 1, by decide⟩ + y ⟨0, 3, by decide⟩ ≠ 0 :=
    add_ne_zero_of_pos_mul hy.2.1 hy.2.2.2
  rw [(hasFDerivAt_academicAssocParamMap hd1 hd2).fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i
  · exact academicAssocParamDiff_row0 y j
  · exact academicAssocParamDiff_row1 y j
  · exact academicAssocParamDiff_row2 y j
  · exact academicAssocParamDiff_row3 y j
  · exact academicAssocParamDiff_row4 y j
  · exact academicAssocParamDiff_row5 y j
  · exact academicAssocParamDiff_row6 y j
  · exact academicAssocParamDiff_row7 y j

/-- Exact Fréchet derivative bridge for `\partial_{\hat{y}_{[0]}} F_z` (`academicAssocJacFz0`) on
`(academicAssocForwardRep hc).flatNbhd`. -/
theorem academicAssocJacFz0_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : AssocForwardJet}
    (hy : y ∈ (academicAssocForwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) 0
          (fun j ↦ by simp) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = academicAssocJacFz0 y := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx (assocProj y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) 0
          (fun j ↦ by simp) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = academicAssocJacFz0 y
  rw [academicAssocForwardRep_flatNbhd, mem_academicAssocFlatNbhd_iff] at hy
  have hd1' : assocProj y ⟨0, 0, by decide⟩ + assocProj y ⟨0, 2, by decide⟩ ≠ 0 := by
    rw [assocProj_apply, assocProj_apply]
    exact add_ne_zero_of_pos_mul hy.1 hy.2.2.1
  rw [academicAssocForwardRep_Fx, (hasFDerivAt_academicAssocFx hd1').fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicAssocFxDiff, shiftRatioDiff, shiftRatioSubMulDiff, jetCoordCLM,
      sliceInject_apply, academicAssocJacFz0, academicAssocParamJacobian, assocProj_apply]; ring

/-- Exact Fréchet derivative bridge for `\partial_{\hat{y}_{[0]}} \eta` (`academicAssocJacG0`) on
`(academicAssocForwardRep hc).flatNbhd`. -/
theorem academicAssocJacG0_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : AssocForwardJet}
    (hy : y ∈ (academicAssocForwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.associated.g
          ((academicAssocForwardRep (d := d) hc).Fx
            (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) w'))
          ((academicAssocForwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 (fun j ↦ by simp) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = academicAssocJacG0 y := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.associated.g
          ((academicAssocForwardRep (d := d) hc).Fx (assocProj w'))
          ((academicAssocForwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 (fun j ↦ by simp) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = academicAssocJacG0 y
  rw [academicAssocForwardRep_flatNbhd, mem_academicAssocFlatNbhd_iff] at hy
  simp only [academicAssocForwardRep_Fx, academicAssocForwardRep_Fu]
  have hd1' : assocProj y ⟨0, 0, by decide⟩ + assocProj y ⟨0, 2, by decide⟩ ≠ 0 := by
    rw [assocProj_apply, assocProj_apply]
    exact add_ne_zero_of_pos_mul hy.1 hy.2.2.1
  have hfz := (hasFDerivAt_academicAssocFx hd1').comp y assocProj.hasFDerivAt
  let p := fun i : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  have hg : HasFDerivAt
      (fun w' ↦ academicExtendedPlant.associated.g (academicAssocFx (assocProj w'))
        (academicAssocFu w'))
      (ContinuousLinearMap.pi
        ![(p 3).comp ((academicAssocFxDiff (assocProj y)).comp assocProj),
          (p 1).comp ((academicAssocFxDiff (assocProj y)).comp assocProj)]) y := by
    rw [hasFDerivAt_pi]; intro j; fin_cases j
    · exact ((p 3).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w' ↦ by
          change academicExtendedPlant.associated.g (academicAssocFx _) (academicAssocFu w') 0 = _
          rw [associated_g, academicExtendedPlant_ψu, academicΨu_apply]; rfl)
    · exact ((p 1).hasFDerivAt.comp y hfz).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun w' ↦ by
          change academicExtendedPlant.associated.g (academicAssocFx _) (academicAssocFu w') 1 = _
          rw [associated_g, academicExtendedPlant_ψu, academicΨu_apply]; rfl)
  rw [hg.fderiv]; refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [p, academicAssocFxDiff, shiftRatioDiff, jetCoordCLM, sliceInject_apply,
      academicAssocJacG0, academicAssocParamJacobian, assocProj_apply]; ring

/-- Exact Fréchet derivative bridge for `\partial_{\hat{y}_{[R_1 - 1]}} F_z`
(`academicAssocJacFzR1M1`, whose columns are ordered `(\hat{y}^2_{[1]}, \hat{y}^1_{[2]})`) on
`(academicAssocForwardRep hc).flatNbhd`. -/
theorem academicAssocJacFzR1M1_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : AssocForwardJet}
    (hy : y ∈ (academicAssocForwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ by fin_cases j <;> decide) (fun _ ↦ le_rfl)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (academicAssocJacFzR1M1 y).submatrix (Equiv.refl (Fin 4)) (Equiv.swap 0 1) := by
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx (assocProj y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ by fin_cases j <;> decide) (fun _ ↦ le_rfl)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (academicAssocJacFzR1M1 y).submatrix (Equiv.refl (Fin 4)) (Equiv.swap 0 1)
  rw [academicAssocForwardRep_flatNbhd, mem_academicAssocFlatNbhd_iff] at hy
  have hd1' : assocProj y ⟨0, 0, by decide⟩ + assocProj y ⟨0, 2, by decide⟩ ≠ 0 := by
    rw [assocProj_apply, assocProj_apply]
    exact add_ne_zero_of_pos_mul hy.1 hy.2.2.1
  rw [academicAssocForwardRep_Fx, (hasFDerivAt_academicAssocFx hd1').fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicAssocFxDiff, shiftRatioDiff, shiftRatioSubMulDiff, jetCoordCLM,
      sliceInject_apply, academicAssocJacFzR1M1, academicAssocParamJacobian,
      assocProj_apply] <;> ring

/-- Exact Fréchet derivative bridge for `\partial_{\hat{y}_{[R_1]}} F_v` (`academicAssocJacFvR1`,
whose columns are ordered `(\hat{y}^2_{[2]}, \hat{y}^1_{[3]})`) on
`(academicAssocForwardRep hc).flatNbhd`. -/
theorem academicAssocJacFvR1_eq_toMatrix_fderiv {c d : ℝ} (hc : c ≠ 0) {y : AssocForwardJet}
    (hy : y ∈ (academicAssocForwardRep (d := d) hc).flatNbhd) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fu y).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ by simp) (fun _ ↦ le_rfl)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      (academicAssocJacFvR1 y).submatrix (Equiv.refl (Fin 2)) (Equiv.swap 0 1) := by
  rw [academicAssocForwardRep_flatNbhd, mem_academicAssocFlatNbhd_iff] at hy
  rw [academicAssocForwardRep_Fu,
    (hasFDerivAt_academicAssocFu (add_ne_zero_of_pos_mul hy.2.1 hy.2.2.2)).fderiv]
  refine toMatrix_pi_basisFun_eq_of_apply _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [academicAssocFuDiff, shiftRatioDiff, jetCoordCLM, sliceInject_apply,
      academicAssocJacFvR1, academicAssocParamJacobian] <;> ring

/-- Exact rank identities (`2, 2, 1, 1`) for the true Fréchet derivative slice Jacobians of
`academicAssocForwardRep hc` throughout `(academicAssocForwardRep hc).flatNbhd`. -/
theorem rank_academicAssocRep_jacSlices {c d : ℝ} (hc : c ≠ 0) {y : AssocForwardJet}
    (hy : y ∈ (academicAssocForwardRep (d := d) hc).flatNbhd) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) 0
          (fun j ↦ by simp) (fun j ↦ by fin_cases j <;> decide)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).rank = 2 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (fun w' ↦ academicExtendedPlant.associated.g
          ((academicAssocForwardRep (d := d) hc).Fx
            (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) w'))
          ((academicAssocForwardRep (d := d) hc).Fu w')) y).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 (fun j ↦ by simp) (fun j ↦ by simp)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).rank = 2 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 4))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fx
          (shiftJetProj (fun _ ↦ le_rfl) (fun _ ↦ by omega) y)).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)
          (fun j ↦ by fin_cases j <;> decide) (fun _ ↦ le_rfl)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).rank = 1 ∧
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      ((fderiv ℝ (academicAssocForwardRep (d := d) hc).Fu y).comp
        (sliceInject (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ by simp) (fun _ ↦ le_rfl)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).rank = 1 := by
  have hy' := hy
  rw [academicAssocForwardRep_flatNbhd, mem_academicAssocFlatNbhd_iff] at hy'
  have hd1 := add_ne_zero_of_pos_mul hy'.1 hy'.2.2.1
  have hd2 := add_ne_zero_of_pos_mul hy'.2.1 hy'.2.2.2
  rw [academicAssocJacFz0_eq_toMatrix_fderiv hc hy, academicAssocJacG0_eq_toMatrix_fderiv hc hy,
    academicAssocJacFzR1M1_eq_toMatrix_fderiv hc hy, academicAssocJacFvR1_eq_toMatrix_fderiv hc hy,
    Matrix.rank_submatrix, Matrix.rank_submatrix]
  exact ⟨rank_academicAssocJacFz0 y hd1, rank_academicAssocJacG0 y hd1,
    rank_academicAssocJacFzR1M1 y hd1, rank_academicAssocJacFvR1 y hd2⟩

end Example2Jacobians

end Papers.arxiv_2602_08385
