module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.AdditiveSchwarzBridge

/-!
# Hybrid Two-Grid Comparison and Spectral Conditioning

Comparison of the split additive Schwarz operator with the symmetric hybrid two-grid
preconditioner (Lemma 4.11 of Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner
for Cell-Centered Nearly Incompressible Elasticity*, `arXiv:2609.38871`,
`nearly-2g-arxiv.tex`): factorized error and energy identities
for `twoLevelPrecond`, explicit positive equivalence constants `hybridLowerConst` and
`hybridUpperConst` depending only on the number of colors `Nc`, colorwise overlap `C_col`, and
damping parameter `ωs`, finite-color recursion equivalence, the two-sided Rayleigh energy
comparison `hybrid_comparison`, positive definiteness of `B_TL` and `A^{1/2} B_TL A^{1/2}`,
and explicit spectral condition number bounds. The Lamé-parameter-uniform spectral bound is
formalized in `Papers.arxiv-2609.38871.UniformSpectralBound`.

## Main declarations

- **Two-grid error & energy identities**: `twoLevelPrecond_mul_eq`,
  `dotProduct_twoLevelPrecond_mul`.
- **Equivalence constants & finite-color recursion**: `hybridLowerConst`,
  `hybridLowerConst_def`, `hybridUpperConst`, `hybridUpperConst_def`, `hybridLowerConst_pos`,
  `hybridUpperConst_pos`, `finite_color_recursion`.
- **Hybrid comparison & spectral conditioning (Lemma 4.11)**: `hybrid_comparison`,
  `posDef_sqrt_twoLevelPrecond`, `posDef_twoLevelPrecond`,
  `spectralCond_sqrt_twoLevelPrecond_le`, `spectralCond_sqrt_twoLevelPrecond_le_of_decomp`.

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 4.4 (`\label{lem:hybridcomparison}`, `\eqref{eq:color-energy-drop}`–
    `\eqref{eq:hybridrayleigh}`, Lemma 4.11): `twoLevelPrecond_mul_eq`,
    `dotProduct_twoLevelPrecond_mul`, `hybridLowerConst`, `hybridUpperConst`,
    `hybridLowerConst_pos`, `hybridUpperConst_pos`, `finite_color_recursion`,
    `hybrid_comparison`, `posDef_sqrt_twoLevelPrecond`, `posDef_twoLevelPrecond`,
    `spectralCond_sqrt_twoLevelPrecond_le`, `spectralCond_sqrt_twoLevelPrecond_le_of_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_38871

section Helpers

private lemma psd_nonneg {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosSemidef) (u : N → ℝ) : 0 ≤ dotProduct u (M *ᵥ u) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u

private lemma bilin_triangle_sqrt {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosSemidef) (u v : N → ℝ) :
    Real.sqrt (dotProduct (u + v) (M *ᵥ (u + v))) ≤
      Real.sqrt (dotProduct u (M *ᵥ u)) + Real.sqrt (dotProduct v (M *ᵥ v)) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcomm : dotProduct v (M *ᵥ u) = dotProduct u (M *ᵥ v) :=
    (M.isHermitian_iff_isSymm.mp hM.isHermitian).dotProduct_mulVec_comm
  have hquad : ∀ t : ℝ, 0 ≤ dotProduct u (M *ᵥ u) + 2 * t * dotProduct u (M *ᵥ v) +
      t ^ 2 * dotProduct v (M *ᵥ v) := fun t ↦ by
    have h := psd_nonneg hM (u + t • v)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcomm] at h
    linarith
  have hcs : dotProduct u (M *ᵥ v) ≤
      Real.sqrt (dotProduct u (M *ᵥ u)) * Real.sqrt (dotProduct v (M *ᵥ v)) := by
    by_cases hc : dotProduct u (M *ᵥ v) ≤ 0
    · exact hc.trans (by positivity)
    · have hcpos : 0 < dotProduct u (M *ᵥ v) := lt_of_not_ge hc
      by_cases hv : dotProduct v (M *ᵥ v) = 0
      · have h := hquad (-(dotProduct u (M *ᵥ u) + 1) / (2 * dotProduct u (M *ᵥ v)))
        rw [hv, mul_zero, add_zero] at h
        have hmul : 2 * (-(dotProduct u (M *ᵥ u) + 1) / (2 * dotProduct u (M *ᵥ v))) *
            dotProduct u (M *ᵥ v) = -(dotProduct u (M *ᵥ u) + 1) := by field_simp [hcpos.ne']
        linarith
      · have hvpos : 0 < dotProduct v (M *ᵥ v) :=
          lt_of_le_of_ne (psd_nonneg hM v) (Ne.symm hv)
        have hmul := mul_nonneg (hquad (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v))) hvpos.le
        have hid : (dotProduct u (M *ᵥ u) +
            2 * (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v)) * dotProduct u (M *ᵥ v) +
            (-dotProduct u (M *ᵥ v) / dotProduct v (M *ᵥ v)) ^ 2 * dotProduct v (M *ᵥ v)) *
            dotProduct v (M *ᵥ v) =
            dotProduct u (M *ᵥ u) * dotProduct v (M *ᵥ v) - (dotProduct u (M *ᵥ v)) ^ 2 := by
          field_simp [hvpos.ne']; ring
        have hsq : (Real.sqrt (dotProduct u (M *ᵥ u)) * Real.sqrt (dotProduct v (M *ᵥ v))) ^ 2 =
            dotProduct u (M *ᵥ u) * dotProduct v (M *ᵥ v) := by
          rw [mul_pow, Real.sq_sqrt (psd_nonneg hM u), Real.sq_sqrt (psd_nonneg hM v)]
        have hle : (dotProduct u (M *ᵥ v)) ^ 2 ≤
            (Real.sqrt (dotProduct u (M *ᵥ u)) * Real.sqrt (dotProduct v (M *ᵥ v))) ^ 2 := by
          linarith [hmul, hid, hsq]
        have hs_nn : 0 ≤
            Real.sqrt (dotProduct u (M *ᵥ u)) * Real.sqrt (dotProduct v (M *ᵥ v)) := by
          positivity
        nlinarith
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]
  have hsq : (Real.sqrt (dotProduct u (M *ᵥ u)) + Real.sqrt (dotProduct v (M *ᵥ v))) ^ 2 =
      dotProduct u (M *ᵥ u) + 2 * (Real.sqrt (dotProduct u (M *ᵥ u)) *
        Real.sqrt (dotProduct v (M *ᵥ v))) + dotProduct v (M *ᵥ v) := by
    rw [add_sq, Real.sq_sqrt (psd_nonneg hM u), Real.sq_sqrt (psd_nonneg hM v)]; ring
  linarith

private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) :
    dotProduct (M *ᵥ u) y = dotProduct u (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

private lemma energy_sum_le_card_mul_sum_energy {N κ : Type*} [Fintype N] [Fintype κ]
    {A : Matrix N N ℝ} (hA : A.PosSemidef) (f : κ → N → ℝ) :
    dotProduct (∑ j, f j) (A *ᵥ ∑ j, f j) ≤
      (Fintype.card κ : ℝ) * ∑ j, dotProduct (f j) (A *ᵥ f j) := by
  classical
  have hsum : Real.sqrt (dotProduct (∑ j, f j) (A *ᵥ ∑ j, f j)) ≤
      ∑ j : κ, Real.sqrt (dotProduct (f j) (A *ᵥ f j)) := by
    induction (Finset.univ : Finset κ) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (bilin_triangle_sqrt hA (f a) (∑ j ∈ s, f j)).trans (add_le_add (le_refl _) ih)
  have hsq : dotProduct (∑ j, f j) (A *ᵥ ∑ j, f j) ≤
      (∑ j : κ, Real.sqrt (dotProduct (f j) (A *ᵥ f j))) ^ 2 := by
    rw [← Real.sq_sqrt (psd_nonneg hA _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ Real.sqrt (dotProduct (f j) (A *ᵥ f j)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq_sum : ∑ j : κ, (Real.sqrt (dotProduct (f j) (A *ᵥ f j))) ^ 2 =
      ∑ j : κ, dotProduct (f j) (A *ᵥ f j) :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (psd_nonneg hA (f j))
  rw [hsq_sum] at hcs
  exact hsq.trans hcs

private lemma dotProduct_amgCoarseCorrection_mul_self {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq K] {A : Matrix N N ℝ} (hA : A.PosDef) {P : Matrix N K ℝ}
    (hP : Function.Injective P.mulVec) (v : N → ℝ) :
    dotProduct v (A *ᵥ ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)) =
      dotProduct ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)) := by
  classical
  have hAc : IsUnit (Matrix.amgCoarseMatrix Pᴴ A P) :=
    (Matrix.posDef_amgCoarseMatrix hA hP).isUnit
  have hE := Matrix.amgErrorPropagation_mul_self hAc
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.amgErrorPropagation_def] at hE
  set Q := Matrix.amgCoarseCorrection Pᵀ A P * A
  have hQ2 : Q * Q = Q := by
    calc Q * Q = (1 - Q) * (1 - Q) - (1 - Q - Q) := by noncomm_ring
      _ = (1 - Q) - (1 - Q - Q) := by rw [hE]
      _ = Q := by abel
  have hG : (Matrix.amgCoarseMatrix Pᵀ A P)ᵀ = Matrix.amgCoarseMatrix Pᵀ A P := by
    rw [Matrix.amgCoarseMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hsymQ : A * Q = Qᵀ * A := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.amgCoarseCorrection_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hG,
      hA.isHermitian.isSymm.eq]
    simp only [Matrix.mul_assoc]
  calc dotProduct v (A *ᵥ (Q *ᵥ v))
      = dotProduct v (A *ᵥ ((Q * Q) *ᵥ v)) := by rw [hQ2]
    _ = dotProduct v (A *ᵥ (Q *ᵥ (Q *ᵥ v))) := by simp only [Matrix.mulVec_mulVec]
    _ = dotProduct v ((A * Q) *ᵥ (Q *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v ((Qᵀ * A) *ᵥ (Q *ᵥ v)) := by rw [hsymQ]
    _ = dotProduct (Q *ᵥ v) (A *ᵥ (Q *ᵥ v)) := by
        rw [dotProduct_mulVec_left]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma amgCoarseCorrection_mul_energy_le {N K : Type*} [Fintype N]
    [Fintype K] [DecidableEq K] {A : Matrix N N ℝ} (hA : A.PosDef) {P : Matrix N K ℝ}
    (hP : Function.Injective P.mulVec) (v : N → ℝ) :
    dotProduct ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection Pᵀ A P * A) *ᵥ v)) ≤
      dotProduct v (A *ᵥ v) := by
  classical
  have hpy := Matrix.amgErrorPropagation_energy_pythagorean hA.isHermitian
    (Matrix.posDef_amgCoarseMatrix hA hP).isUnit v
  simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial] at hpy
  rw [hpy]
  exact le_add_of_nonneg_left (psd_nonneg hA.posSemidef _)

end Helpers

/-! ### 1. Symmetric Two-Grid Error and Energy Identities -/

section TwoLevelIdentities

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Factorized error identity for the symmetric two-grid preconditioner:
`B_TL * A = 1 - (A⁻¹ * E_Sᵀ * A) * (1 - (P_U + P_Z)) * E_S`. -/
theorem twoLevelPrecond_mul_eq {NU NZ : Type*} [Fintype NU] [DecidableEq NU]
    [Fintype NZ] [DecidableEq NZ] {A : Matrix N N ℝ} (hA : A.PosDef)
    (PU : Matrix N NU ℝ) (PZ : Matrix N NZ ℝ)
    {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) :
    let S := forwardSmoother A H ωs
    let BH := splitCoarsePrecond A PU PZ
    let ES := forwardErrorProp H ωs
    let Pc := Matrix.amgCoarseCorrection PUᵀ A PU * A + Matrix.amgCoarseCorrection PZᵀ A PZ * A
    twoLevelPrecond A S BH * A = 1 - (A⁻¹ * ESᵀ * A) * (1 - Pc) * ES := by
  intro S BH ES Pc
  have hES : 1 - S * A = ES := one_sub_forwardSmoother_mul hA H ωs
  have hESdag : 1 - Sᵀ * A = A⁻¹ * ESᵀ * A := one_sub_transpose_forwardSmoother_mul hA H ωs
  have hPc : BH * A = Pc := splitCoarsePrecond_mul_eq A PU PZ
  rw [twoLevelPrecond_def, symmSmoother_def, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul]
  have h1 : S * A + Sᵀ * A - Sᵀ * A * S * A = 1 - (1 - Sᵀ * A) * (1 - S * A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; abel_nf
  have h2 : (1 - Sᵀ * A) * BH * (1 - A * S) * A = (1 - Sᵀ * A) * Pc * (1 - S * A) := by
    calc (1 - Sᵀ * A) * BH * (1 - A * S) * A
        = (1 - Sᵀ * A) * BH * ((1 - A * S) * A) := by simp only [Matrix.mul_assoc]
      _ = (1 - Sᵀ * A) * BH * (A * (1 - S * A)) := by
          congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = (1 - Sᵀ * A) * (BH * A) * (1 - S * A) := by simp only [Matrix.mul_assoc]
      _ = (1 - Sᵀ * A) * Pc * (1 - S * A) := by rw [hPc]
  rw [h1, h2, hES, hESdag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel_nf

/-- Energy identity for the symmetric two-grid preconditioner:
`(v, A B_TL A v) = (‖v‖_A² - ‖E_S v‖_A²) + ‖P_U (E_S v)‖_A² + ‖P_Z (E_S v)‖_A²`. -/
theorem dotProduct_twoLevelPrecond_mul {NU NZ : Type*} [Fintype NU] [DecidableEq NU]
    [Fintype NZ] [DecidableEq NZ] {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ) (v : N → ℝ) :
    let S := forwardSmoother A H ωs
    let BH := splitCoarsePrecond A PU PZ
    let ES := forwardErrorProp H ωs
    dotProduct v (A *ᵥ ((twoLevelPrecond A S BH * A) *ᵥ v)) =
      (dotProduct v (A *ᵥ v) - dotProduct (ES *ᵥ v) (A *ᵥ (ES *ᵥ v))) +
        dotProduct ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ (ES *ᵥ v))
          (A *ᵥ ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ (ES *ᵥ v))) +
        dotProduct ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ (ES *ᵥ v))
          (A *ᵥ ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ (ES *ᵥ v))) := by
  intro S BH ES
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hid := twoLevelPrecond_mul_eq hA PU PZ H ωs
  dsimp only at hid
  set Pc := Matrix.amgCoarseCorrection PUᵀ A PU * A + Matrix.amgCoarseCorrection PZᵀ A PZ * A
  have hA_mul : A * ((A⁻¹ * ESᵀ * A) * (1 - Pc) * ES) = ESᵀ * (A * (1 - Pc) * ES) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹ _, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
  rw [hid, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, dotProduct_sub,
    Matrix.mulVec_mulVec, hA_mul, ← Matrix.mulVec_mulVec v ESᵀ, ← dotProduct_mulVec_left ES,
    Matrix.mul_assoc A, ← Matrix.mulVec_mulVec v A, ← Matrix.mulVec_mulVec v (1 - Pc),
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, dotProduct_sub,
    Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add,
    dotProduct_amgCoarseCorrection_mul_self hA hPU (ES *ᵥ v),
    dotProduct_amgCoarseCorrection_mul_self hA hPZ (ES *ᵥ v)]
  ring

end TwoLevelIdentities

/-! ### 2. Finite-Color Recursion, Lemma 4.11, and Two-Grid Spectral Conditioning -/

section HybridComparison

/-- Explicit positive lower equivalence constant `c_G(N_c, C_col, ω_s)` comparing the symmetric
hybrid two-grid operator with the split additive Schwarz operator. -/
noncomputable def hybridLowerConst (Nc : ℕ) (C_col ωs : ℝ) : ℝ :=
  let a0 := ωs * (2 - ωs * C_col)
  let Kc := 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc
  let CE := (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col)
  min (((2 * CE + 1) / (4 * CE + 1)) * (a0 / Kc)) (1 / (2 * (4 * CE + 1)))

/-- Definitional expansion of `hybridLowerConst`. -/
theorem hybridLowerConst_def (Nc : ℕ) (C_col ωs : ℝ) :
    hybridLowerConst Nc C_col ωs =
      let a0 := ωs * (2 - ωs * C_col)
      let Kc := 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc
      let CE := (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col)
      min (((2 * CE + 1) / (4 * CE + 1)) * (a0 / Kc)) (1 / (2 * (4 * CE + 1))) := rfl

/-- Explicit positive upper equivalence constant `C_G(N_c, C_col, ω_s)` comparing the symmetric
hybrid two-grid operator with the split additive Schwarz operator. -/
noncomputable def hybridUpperConst (Nc : ℕ) (C_col ωs : ℝ) : ℝ :=
  let b0 := 2 * ωs
  let Kc := 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc
  let CE := (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col)
  max ((1 + 4 * CE) * (b0 * Kc)) 2

/-- Definitional expansion of `hybridUpperConst`. -/
theorem hybridUpperConst_def (Nc : ℕ) (C_col ωs : ℝ) :
    hybridUpperConst Nc C_col ωs =
      let b0 := 2 * ωs
      let Kc := 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc
      let CE := (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col)
      max ((1 + 4 * CE) * (b0 * Kc)) 2 := rfl

/-- Positivity of `hybridLowerConst Nc C_col ωs` whenever `0 < C_col`, `0 < ωs`, and
`ωs * C_col < 2`. -/
theorem hybridLowerConst_pos (Nc : ℕ) {C_col ωs : ℝ} (hC : 0 < C_col) (hω : 0 < ωs)
    (hωC : ωs * C_col < 2) : 0 < hybridLowerConst Nc C_col ωs := by
  rw [hybridLowerConst_def]
  have hsub : 0 < 2 - ωs * C_col := sub_pos.mpr hωC
  have ha0 : 0 < ωs * (2 - ωs * C_col) := mul_pos hω hsub
  have hKc : 0 < 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc := by positivity
  have hCE : 0 ≤ (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col) := by positivity
  exact lt_min (mul_pos (div_pos (by linarith) (by linarith)) (div_pos ha0 hKc))
    (div_pos one_pos (by linarith))

/-- Positivity of `hybridUpperConst Nc C_col ωs`. -/
theorem hybridUpperConst_pos (Nc : ℕ) (C_col ωs : ℝ) : 0 < hybridUpperConst Nc C_col ωs := by
  rw [hybridUpperConst_def]
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

private lemma sum_filter_lt_succ {Nc : ℕ} (f : Fin Nc → ℝ) {m : ℕ} (hm : m < Nc) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m + 1), f l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m), f l + f ⟨m, hm⟩ := by
  classical
  have hs : Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- Finite-color recursion norm equivalence: if nonnegative sequences `x, y : Fin Nc → ℝ`
satisfy `x j ≤ y j + r * ∑_{l < j} x l` and `y j ≤ x j + r * ∑_{l < j} x l`, then
`K_c⁻¹ * ∑ y_j² ≤ ∑ x_j² ≤ K_c * ∑ y_j²` with `K_c = 2 * (1 + 2 * r² * Nc)^Nc`. -/
theorem finite_color_recursion {Nc : ℕ} {x y : Fin Nc → ℝ} {r : ℝ}
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ j : Fin Nc, x j ≤ y j + r * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l)
    (hyx : ∀ j : Fin Nc, y j ≤ x j + r * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l) :
    let Kc := 2 * (1 + 2 * r ^ 2 * (Nc : ℝ)) ^ Nc
    Kc⁻¹ * ∑ j : Fin Nc, (y j) ^ 2 ≤ ∑ j : Fin Nc, (x j) ^ 2 ∧
      ∑ j : Fin Nc, (x j) ^ 2 ≤ Kc * ∑ j : Fin Nc, (y j) ^ 2 := by
  classical
  intro Kc
  let α : ℝ := 1 + 2 * r ^ 2 * (Nc : ℝ)
  have hα_ge : 1 ≤ α := by dsimp only [α]; linarith [show 0 ≤ 2 * r ^ 2 * (Nc : ℝ) by positivity]
  let T : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < k), (x l) ^ 2
  let Y : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < k), (y l) ^ 2
  have hS_sq : ∀ j : Fin Nc,
      (∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l) ^ 2 ≤
        (Nc : ℝ) * T (j : ℕ) := fun j ↦ by
    let s := Finset.univ.filter (fun l : Fin Nc ↦ l < j)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) x
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : (s.card : ℝ) ≤ (Nc : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin Nc)
    have hs_eq : ∑ l ∈ s, (x l) ^ 2 = T (j : ℕ) :=
      Finset.sum_congr (by ext l; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def]) fun _ _ ↦ rfl
    rw [hs_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hT_ind : ∀ k ≤ Nc, T k ≤ 2 * α ^ k * Y k := fun k hk ↦ by
    induction k with
    | zero => simp [T, Y]
    | @succ m ih =>
      have hm : m < Nc := hk
      have hTm := ih hm.le
      have hx_sq : (x ⟨m, hm⟩) ^ 2 ≤ 2 * (y ⟨m, hm⟩) ^ 2 + 2 * r ^ 2 * (Nc : ℝ) * T m := by
        have h1 := pow_le_pow_left₀ (hx ⟨m, hm⟩) (hxy ⟨m, hm⟩) 2
        have h2 : (y ⟨m, hm⟩ + r * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < ⟨m, hm⟩),
            x l) ^ 2 ≤ 2 * (y ⟨m, hm⟩) ^ 2 +
              2 * r ^ 2 * (∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < ⟨m, hm⟩), x l) ^ 2 := by
          have hs := sq_nonneg (y ⟨m, hm⟩ - r * ∑ l ∈ Finset.univ.filter
            (fun l : Fin Nc ↦ l < ⟨m, hm⟩), x l)
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left (hS_sq ⟨m, hm⟩) (by positivity : 0 ≤ 2 * r ^ 2)
        nlinarith
      have hα_step : T (m + 1) ≤ α * T m + 2 * (y ⟨m, hm⟩) ^ 2 := by
        rw [show T (m + 1) = T m + (x ⟨m, hm⟩) ^ 2 from sum_filter_lt_succ (fun l ↦ (x l) ^ 2) hm]
        dsimp only [α]; linarith
      have hYm : 0 ≤ Y m := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hpow_ge : 1 ≤ α ^ (m + 1) := one_le_pow₀ hα_ge
      have hmul : α * T m ≤ 2 * α ^ (m + 1) * Y m := by
        calc α * T m ≤ α * (2 * α ^ m * Y m) :=
              mul_le_mul_of_nonneg_left hTm (le_trans zero_le_one hα_ge)
          _ = 2 * α ^ (m + 1) * Y m := by rw [pow_succ']; ring
      rw [show Y (m + 1) = Y m + (y ⟨m, hm⟩) ^ 2 from sum_filter_lt_succ (fun l ↦ (y l) ^ 2) hm]
      nlinarith [sq_nonneg (y ⟨m, hm⟩)]
  have hT_all : T Nc = ∑ j : Fin Nc, (x j) ^ 2 := Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
  have hY_all : Y Nc = ∑ j : Fin Nc, (y j) ^ 2 := Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
  have hupper : ∑ j : Fin Nc, (x j) ^ 2 ≤ Kc * ∑ j : Fin Nc, (y j) ^ 2 := by
    rw [← hT_all, ← hY_all]; exact hT_ind Nc le_rfl
  have hy_le : ∑ j : Fin Nc, (y j) ^ 2 ≤ Kc * ∑ j : Fin Nc, (x j) ^ 2 := by
    have hy_sq : ∀ j : Fin Nc,
        (y j) ^ 2 ≤ 2 * (x j) ^ 2 + 2 * r ^ 2 * (Nc : ℝ) * ∑ l : Fin Nc, (x l) ^ 2 := fun j ↦ by
      have h1 := pow_le_pow_left₀ (hy j) (hyx j) 2
      have h2 : (x j + r * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l) ^ 2 ≤
          2 * (x j) ^ 2 +
            2 * r ^ 2 * (∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l) ^ 2 := by
        have hs := sq_nonneg (x j - r * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l)
        nlinarith
      have hT_le : T (j : ℕ) ≤ ∑ l : Fin Nc, (x l) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_left ((hS_sq j).trans (mul_le_mul_of_nonneg_left hT_le
        (Nat.cast_nonneg Nc))) (by positivity : 0 ≤ 2 * r ^ 2)
      nlinarith
    have hsum_y : ∑ j : Fin Nc, (y j) ^ 2 ≤
        2 * (1 + r ^ 2 * (Nc : ℝ) ^ 2) * ∑ j : Fin Nc, (x j) ^ 2 := by
      calc ∑ j : Fin Nc, (y j) ^ 2
          ≤ ∑ j : Fin Nc, (2 * (x j) ^ 2 + 2 * r ^ 2 * (Nc : ℝ) * ∑ l : Fin Nc, (x l) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hy_sq j
        _ = 2 * (1 + r ^ 2 * (Nc : ℝ) ^ 2) * ∑ j : Fin Nc, (x j) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
    have hbern : 1 + r ^ 2 * (Nc : ℝ) ^ 2 ≤ α ^ Nc := by
      have hb := one_add_mul_le_pow (by linarith [show 0 ≤ 2 * r ^ 2 * (Nc : ℝ) by positivity] :
        -2 ≤ 2 * r ^ 2 * (Nc : ℝ)) Nc
      nlinarith [sq_nonneg r, sq_nonneg (Nc : ℝ)]
    exact hsum_y.trans (mul_le_mul_of_nonneg_right (by dsimp only [Kc, α]; linarith)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hKc_pos : 0 < Kc := by dsimp only [Kc]; positivity
  have hlower := mul_le_mul_of_nonneg_left hy_le (inv_pos.mpr hKc_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hKc_pos.ne', one_mul] at hlower
  exact ⟨hlower, hupper⟩

section HybridLemmaProof

variable {N NU NZ ι α : Type*} {Mi : ι → Type*}
  [Fintype N] [DecidableEq N] [Fintype NU] [DecidableEq NU]
  [Fintype NZ] [DecidableEq NZ] [Fintype ι] [Fintype α]
  [∀ i, Fintype (Mi i)] [∀ i, DecidableEq (Mi i)]

private def sweepErr {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ)
    (v : N → ℝ) : ℕ → N → ℝ
  | 0 => v
  | k + 1 => if hk : k < Nc then (1 - ωs • H ⟨k, hk⟩) *ᵥ sweepErr H ωs v k
      else sweepErr H ωs v k

private lemma sweepErr_step {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ)
    (v : N → ℝ) {k : ℕ} (hk : k < Nc) :
    sweepErr H ωs v (k + 1) = (1 - ωs • H ⟨k, hk⟩) *ᵥ sweepErr H ωs v k := by
  rw [sweepErr]; split_ifs; rfl

private lemma sweepErr_eq_foldl {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ)
    (v : N → ℝ) (k : ℕ) (hk : k ≤ Nc) :
    sweepErr H ωs v k =
      ((List.finRange Nc).take k).foldl (fun acc j ↦ (1 - ωs • H j) * acc) 1 *ᵥ v := by
  induction k with
  | zero => simp [sweepErr]
  | succ m ih =>
    have hm : m < Nc := hk
    rw [sweepErr_step H ωs v hm, ih hm.le, List.take_succ_eq_append_getElem (by simpa),
      List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mulVec_mulVec]
    simp

private lemma sweepErr_sub_eq_sum {Nc : ℕ} (H : Fin Nc → Matrix N N ℝ) (ωs : ℝ)
    (v : N → ℝ) (k : ℕ) (hk : k ≤ Nc) :
    sweepErr H ωs v k - v =
      - ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < k),
        ωs • (H l *ᵥ sweepErr H ωs v l) := by
  induction k with
  | zero => simp [sweepErr]
  | succ m ih =>
    have hm : m < Nc := hk
    have hfilt : Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < m)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    have hstep : sweepErr H ωs v (m + 1) =
        sweepErr H ωs v m - ωs • (H ⟨m, hm⟩ *ᵥ sweepErr H ωs v m) := by
      rw [sweepErr_step H ωs v hm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hstep, sub_right_comm, ih hm.le]; abel

private lemma sweepErr_diff_bound {A : Matrix N N ℝ} (hA : A.PosDef) {Nc : ℕ}
    (H : Fin Nc → Matrix N N ℝ) {C_col ωs : ℝ} (hC_pos : 0 < C_col) (hω_pos : 0 < ωs)
    (hcolor_lo : ∀ j w, dotProduct w (A *ᵥ (H j *ᵥ w)) ≤ C_col * dotProduct w (A *ᵥ w))
    (hcolor_hi : ∀ j w, dotProduct (H j *ᵥ w) (A *ᵥ (H j *ᵥ w)) ≤
      C_col * dotProduct w (A *ᵥ (H j *ᵥ w)))
    (v : N → ℝ) (j : Fin Nc) :
    Real.sqrt (dotProduct (sweepErr H ωs v j - v) (A *ᵥ (H j *ᵥ (sweepErr H ωs v j - v)))) ≤
      ωs * C_col * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j),
        Real.sqrt (dotProduct (sweepErr H ωs v l) (A *ᵥ (H l *ᵥ sweepErr H ωs v l))) := by
  set s := Finset.univ.filter (fun l : Fin Nc ↦ l < j)
  have hfilt : Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < (j : ℕ)) = s := by
    ext l; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  have hdiff := sweepErr_sub_eq_sum H ωs v j j.isLt.le
  rw [hfilt] at hdiff
  have hneg : dotProduct (sweepErr H ωs v j - v) (A *ᵥ (H j *ᵥ (sweepErr H ωs v j - v))) =
      dotProduct (∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ (H j *ᵥ ∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))) := by
    rw [hdiff, Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have h1 : Real.sqrt (dotProduct (∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ (H j *ᵥ ∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l)))) ≤
      Real.sqrt C_col * Real.sqrt (dotProduct (∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ ∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))) := by
    rw [← Real.sqrt_mul hC_pos.le]
    exact Real.sqrt_le_sqrt (hcolor_lo j _)
  have h2 : Real.sqrt (dotProduct (∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ ∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))) ≤
      ∑ l ∈ s, Real.sqrt (dotProduct (ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ (ωs • (H l *ᵥ sweepErr H ωs v l)))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact (bilin_triangle_sqrt hA.posSemidef _ _).trans (add_le_add (le_refl _) ih)
  have h3 : ∑ l ∈ s, Real.sqrt (dotProduct (ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ (ωs • (H l *ᵥ sweepErr H ωs v l)))) ≤
      ∑ l ∈ s, ωs * Real.sqrt C_col *
        Real.sqrt (dotProduct (sweepErr H ωs v l) (A *ᵥ (H l *ᵥ sweepErr H ωs v l))) :=
    Finset.sum_le_sum fun l _ ↦ by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg ωs), Real.sqrt_sq hω_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_mul hC_pos.le _).symm ▸ Real.sqrt_le_sqrt (hcolor_hi l _)) hω_pos.le
  rw [hneg]
  calc Real.sqrt (dotProduct (∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))
          (A *ᵥ (H j *ᵥ ∑ l ∈ s, ωs • (H l *ᵥ sweepErr H ωs v l))))
      ≤ Real.sqrt C_col * (∑ l ∈ s, ωs * Real.sqrt C_col *
          Real.sqrt (dotProduct (sweepErr H ωs v l) (A *ᵥ (H l *ᵥ sweepErr H ωs v l)))) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.sqrt_nonneg _))
    _ = ωs * C_col * ∑ l ∈ s,
          Real.sqrt (dotProduct (sweepErr H ωs v l) (A *ᵥ (H l *ᵥ sweepErr H ωs v l))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          set t := Real.sqrt (dotProduct (sweepErr H ωs v l) (A *ᵥ (H l *ᵥ sweepErr H ωs v l)))
          calc Real.sqrt C_col * (ωs * Real.sqrt C_col * t)
              = ωs * (Real.sqrt C_col * Real.sqrt C_col) * t := by ring
            _ = ωs * C_col * t := by rw [Real.mul_self_sqrt hC_pos.le]

/-- Comparison of split additive Schwarz and symmetric hybrid two-grid corrections:
`c_G * (v, A P_AS v) ≤ (v, A B_TL A v) ≤ C_G * (v, A P_AS v)`. -/
theorem hybrid_comparison {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hC_pos : 0 < C_col)
    (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    {ωs : ℝ} (hω_pos : 0 < ωs) (hω_lt : ωs * C_col < 2) (v : N → ℝ) :
    let H := colorOp A R color
    let S := forwardSmoother A H ωs
    let BH := splitCoarsePrecond A PU PZ
    let B_TL := twoLevelPrecond A S BH
    let Rt := twoLevelSchwarzRestrict PU PZ R
    let P_AS := Matrix.additiveSchwarzMatrix Rt
      (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A
    hybridLowerConst Nc C_col ωs * dotProduct v (A *ᵥ (P_AS *ᵥ v)) ≤
        dotProduct v (A *ᵥ ((B_TL * A) *ᵥ v)) ∧
      dotProduct v (A *ᵥ ((B_TL * A) *ᵥ v)) ≤
        hybridUpperConst Nc C_col ωs * dotProduct v (A *ᵥ (P_AS *ᵥ v)) := by
  classical
  intro H S BH B_TL Rt P_AS
  have hsym : A.IsSymm := hA.isHermitian.isSymm
  have hcolor_bds := fun j w ↦
    colorOp_energy_bounds hA hA_sum hA_loc_psd hR color inNbr hsupp hcol j w
  have hdrop : ∀ j : Fin Nc,
      ωs * (2 - ωs * C_col) * dotProduct (sweepErr H ωs v j) (A *ᵥ (H j *ᵥ sweepErr H ωs v j)) ≤
        dotProduct (sweepErr H ωs v j) (A *ᵥ sweepErr H ωs v j) -
          dotProduct (sweepErr H ωs v ((j : ℕ) + 1)) (A *ᵥ sweepErr H ωs v ((j : ℕ) + 1)) ∧
      dotProduct (sweepErr H ωs v j) (A *ᵥ sweepErr H ωs v j) -
          dotProduct (sweepErr H ωs v ((j : ℕ) + 1)) (A *ᵥ sweepErr H ωs v ((j : ℕ) + 1)) ≤
        2 * ωs * dotProduct (sweepErr H ωs v j) (A *ᵥ (H j *ᵥ sweepErr H ωs v j)) := fun j ↦ by
    set e := sweepErr H ωs v j; set hw := H j *ᵥ e
    have hsucc : sweepErr H ωs v ((j : ℕ) + 1) = e - ωs • hw := by
      rw [sweepErr_step H ωs v j.isLt, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hcomm : dotProduct hw (A *ᵥ e) = dotProduct e (A *ᵥ hw) := hsym.dotProduct_mulVec_comm
    have heq : dotProduct e (A *ᵥ e) - dotProduct (e - ωs • hw) (A *ᵥ (e - ωs • hw)) =
        2 * ωs * dotProduct e (A *ᵥ hw) - ωs ^ 2 * dotProduct hw (A *ᵥ hw) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm]; ring
    rw [hsucc, heq]
    have hmul := mul_le_mul_of_nonneg_left (hcolor_bds j e).2 (sq_nonneg ωs)
    exact ⟨by nlinarith, by nlinarith [psd_nonneg hA.posSemidef hw]⟩
  let x : Fin Nc → ℝ := fun j ↦
    Real.sqrt (dotProduct (sweepErr H ωs v j) (A *ᵥ (H j *ᵥ sweepErr H ωs v j)))
  let y : Fin Nc → ℝ := fun j ↦ Real.sqrt (dotProduct v (A *ᵥ (H j *ᵥ v)))
  let dS : ℝ := dotProduct v (A *ᵥ v) -
    dotProduct (forwardErrorProp H ωs *ᵥ v) (A *ᵥ (forwardErrorProp H ωs *ᵥ v))
  have hx_sq : ∀ j, (x j) ^ 2 = dotProduct (sweepErr H ωs v j) (A *ᵥ (H j *ᵥ sweepErr H ωs v j)) :=
    fun j ↦ Real.sq_sqrt (hcolor_bds j _).1.1
  have hy_sq : ∀ j, (y j) ^ 2 = dotProduct v (A *ᵥ (H j *ᵥ v)) :=
    fun j ↦ Real.sq_sqrt (hcolor_bds j _).1.1
  have hsweep_nc : sweepErr H ωs v Nc = forwardErrorProp H ωs *ᵥ v := by
    rw [sweepErr_eq_foldl H ωs v Nc le_rfl, List.take_of_length_le (by simp), forwardErrorProp_def]
  have hdS_tele : dS = ∑ j : Fin Nc, (dotProduct (sweepErr H ωs v j) (A *ᵥ sweepErr H ωs v j) -
      dotProduct (sweepErr H ωs v ((j : ℕ) + 1)) (A *ᵥ sweepErr H ωs v ((j : ℕ) + 1))) := by
    have hsum := Finset.sum_range_sub'
      (fun k ↦ dotProduct (sweepErr H ωs v k) (A *ᵥ sweepErr H ωs v k)) Nc
    rw [hsweep_nc, show sweepErr H ωs v 0 = v from rfl] at hsum
    dsimp only [dS]; rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  have hdS_bounds : ωs * (2 - ωs * C_col) * ∑ j : Fin Nc, (x j) ^ 2 ≤ dS ∧
      dS ≤ 2 * ωs * ∑ j : Fin Nc, (x j) ^ 2 := by
    rw [hdS_tele, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ ↦ by rw [hx_sq j]; exact (hdrop j).1,
      Finset.sum_le_sum fun j _ ↦ by rw [hx_sq j]; exact (hdrop j).2⟩
  have hAH_psd : ∀ j : Fin Nc, (A * H j).PosSemidef := fun j ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, hsym.eq,
        ← mul_colorOp_eq_transpose_mul hsym R color j]))
      (fun u ↦ by rw [star_trivial, ← Matrix.mulVec_mulVec]; exact (hcolor_bds j u).1.1)
  have hdiff := fun j ↦ sweepErr_diff_bound hA H hC_pos hω_pos
    (fun l w ↦ (hcolor_bds l w).1.2) (fun l w ↦ (hcolor_bds l w).2) v j
  have hxy : ∀ j : Fin Nc,
      x j ≤ y j + (ωs * C_col) * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l := fun j ↦
    (show x j ≤ y j + Real.sqrt (dotProduct (sweepErr H ωs v j - v)
        (A *ᵥ (H j *ᵥ (sweepErr H ωs v j - v)))) by
      have he : sweepErr H ωs v j = v + (sweepErr H ωs v j - v) := by abel
      simpa only [x, y, ← he, ← Matrix.mulVec_mulVec] using
        bilin_triangle_sqrt (hAH_psd j) v (sweepErr H ωs v j - v)).trans
      (add_le_add (le_refl _) (hdiff j))
  have hyx : ∀ j : Fin Nc,
      y j ≤ x j + (ωs * C_col) * ∑ l ∈ Finset.univ.filter (fun l : Fin Nc ↦ l < j), x l := fun j ↦
    (show y j ≤ x j + Real.sqrt (dotProduct (sweepErr H ωs v j - v)
        (A *ᵥ (H j *ᵥ (sweepErr H ωs v j - v)))) by
      have he : v = sweepErr H ωs v j + (-(sweepErr H ωs v j - v)) := by abel
      have h := bilin_triangle_sqrt (hAH_psd j) (sweepErr H ωs v j) (-(sweepErr H ωs v j - v))
      rw [← he, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h
      simpa only [x, y, ← Matrix.mulVec_mulVec] using h).trans (add_le_add (le_refl _) (hdiff j))
  obtain ⟨hrec_lo, hrec_hi⟩ := finite_color_recursion (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) hxy hyx
  set Kc := 2 * (1 + 2 * (ωs * C_col) ^ 2 * (Nc : ℝ)) ^ Nc
  set a0 := ωs * (2 - ωs * C_col); set b0 := 2 * ωs
  set CE := (Nc : ℝ) * ωs * C_col / (2 - ωs * C_col)
  have hsub_pos : 0 < 2 - ωs * C_col := sub_pos.mpr hω_lt
  have ha0_pos : 0 < a0 := mul_pos hω_pos hsub_pos
  have hCE_nonneg : 0 ≤ CE := by dsimp only [CE]; positivity
  have hsum_y_eq : ∑ j : Fin Nc, (y j) ^ 2 =
      ∑ i : ι, dotProduct ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)
        (A *ᵥ ((Matrix.amgCoarseCorrection (R i) A (R i)ᵀ * A) *ᵥ v)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := color)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hy_sq j, dotProduct_mulVec_colorOp_eq_sum hA hR color j v]
  have hdS_lo : (a0 / Kc) * ∑ j : Fin Nc, (y j) ^ 2 ≤ dS := by
    calc (a0 / Kc) * ∑ j : Fin Nc, (y j) ^ 2 = a0 * (Kc⁻¹ * ∑ j : Fin Nc, (y j) ^ 2) := by ring
      _ ≤ a0 * ∑ j : Fin Nc, (x j) ^ 2 := mul_le_mul_of_nonneg_left hrec_lo ha0_pos.le
      _ ≤ dS := hdS_bounds.1
  have hdS_hi : dS ≤ (b0 * Kc) * ∑ j : Fin Nc, (y j) ^ 2 :=
    hdS_bounds.2.trans ((mul_le_mul_of_nonneg_left hrec_hi (by positivity)).trans_eq (by ring))
  have hdS_err : dotProduct (v - forwardErrorProp H ωs *ᵥ v)
      (A *ᵥ (v - forwardErrorProp H ωs *ᵥ v)) ≤ CE * dS := by
    have hdiff_nc := sweepErr_sub_eq_sum H ωs v Nc le_rfl
    have hfilt_all : Finset.univ.filter (fun l : Fin Nc ↦ (l : ℕ) < Nc) = Finset.univ := by
      ext l; simp
    rw [hsweep_nc, hfilt_all] at hdiff_nc
    have hveq : v - forwardErrorProp H ωs *ᵥ v =
        ∑ l : Fin Nc, ωs • (H l *ᵥ sweepErr H ωs v l) := by
      rw [← neg_sub (forwardErrorProp H ωs *ᵥ v) v, hdiff_nc, neg_neg]
    rw [hveq]
    have hcs_e := energy_sum_le_card_mul_sum_energy hA.posSemidef
      (fun l : Fin Nc ↦ ωs • (H l *ᵥ sweepErr H ωs v l))
    rw [Fintype.card_fin] at hcs_e
    have hterm : ∑ l : Fin Nc, dotProduct (ωs • (H l *ᵥ sweepErr H ωs v l))
        (A *ᵥ (ωs • (H l *ᵥ sweepErr H ωs v l))) ≤ ωs ^ 2 * C_col * ∑ l : Fin Nc, (x l) ^ 2 := by
      calc ∑ l : Fin Nc, dotProduct (ωs • (H l *ᵥ sweepErr H ωs v l))
              (A *ᵥ (ωs • (H l *ᵥ sweepErr H ωs v l)))
          = ∑ l : Fin Nc, ωs ^ 2 * dotProduct (H l *ᵥ sweepErr H ωs v l)
              (A *ᵥ (H l *ᵥ sweepErr H ωs v l)) := Finset.sum_congr rfl fun l _ ↦ by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            ring
        _ ≤ ∑ l : Fin Nc, ωs ^ 2 * (C_col * (x l) ^ 2) := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (by rw [hx_sq l]; exact (hcolor_bds l _).2) (sq_nonneg ωs)
        _ = ωs ^ 2 * C_col * ∑ l : Fin Nc, (x l) ^ 2 := by
            simp only [← mul_assoc, ← Finset.mul_sum]
    have hx_le_dS : ∑ l : Fin Nc, (x l) ^ 2 ≤ a0⁻¹ * dS := by
      have h := mul_le_mul_of_nonneg_left hdS_bounds.1 (inv_pos.mpr ha0_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ ha0_pos.ne', one_mul] at h
    have hCE_eq : (Nc : ℝ) * (ωs ^ 2 * C_col) * a0⁻¹ = CE := by
      dsimp only [a0, CE]; field_simp [hω_pos.ne', hsub_pos.ne']
    calc dotProduct (∑ l : Fin Nc, ωs • (H l *ᵥ sweepErr H ωs v l))
            (A *ᵥ ∑ l : Fin Nc, ωs • (H l *ᵥ sweepErr H ωs v l))
        ≤ (Nc : ℝ) * (ωs ^ 2 * C_col) * ∑ l : Fin Nc, (x l) ^ 2 := by
          have h := hcs_e.trans (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg Nc)); linarith
      _ ≤ (Nc : ℝ) * (ωs ^ 2 * C_col) * (a0⁻¹ * dS) :=
          mul_le_mul_of_nonneg_left hx_le_dS (by positivity)
      _ = CE * dS := by rw [← mul_assoc, hCE_eq]
  let Xc : (N → ℝ) → ℝ := fun w ↦
    dotProduct ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ w)
        (A *ᵥ ((Matrix.amgCoarseCorrection PUᵀ A PU * A) *ᵥ w)) +
      dotProduct ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ w)
        (A *ᵥ ((Matrix.amgCoarseCorrection PZᵀ A PZ * A) *ᵥ w))
  have hXc_nonneg : ∀ w, 0 ≤ Xc w := fun w ↦
    add_nonneg (psd_nonneg hA.posSemidef _) (psd_nonneg hA.posSemidef _)
  have hXc_add : ∀ u w, Xc (u + w) ≤ 2 * Xc u + 2 * Xc w := fun u w ↦ by
    have hP : ∀ P : Matrix N N ℝ, dotProduct (P *ᵥ (u + w)) (A *ᵥ (P *ᵥ (u + w))) ≤
          2 * dotProduct (P *ᵥ u) (A *ᵥ (P *ᵥ u)) + 2 * dotProduct (P *ᵥ w) (A *ᵥ (P *ᵥ w)) := by
      intro P; rw [Matrix.mulVec_add]
      have ht := bilin_triangle_sqrt hA.posSemidef (P *ᵥ u) (P *ᵥ w)
      have hsq : dotProduct (P *ᵥ u + P *ᵥ w) (A *ᵥ (P *ᵥ u + P *ᵥ w)) ≤
          (Real.sqrt (dotProduct (P *ᵥ u) (A *ᵥ (P *ᵥ u))) +
            Real.sqrt (dotProduct (P *ᵥ w) (A *ᵥ (P *ᵥ w)))) ^ 2 := by
        rw [← Real.sq_sqrt (psd_nonneg hA.posSemidef _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
      rw [add_sq, Real.sq_sqrt (psd_nonneg hA.posSemidef _),
        Real.sq_sqrt (psd_nonneg hA.posSemidef _)] at hsq
      nlinarith [sq_nonneg (Real.sqrt (dotProduct (P *ᵥ u) (A *ᵥ (P *ᵥ u))) -
        Real.sqrt (dotProduct (P *ᵥ w) (A *ᵥ (P *ᵥ w)))),
        Real.sq_sqrt (psd_nonneg hA.posSemidef (P *ᵥ u)),
        Real.sq_sqrt (psd_nonneg hA.posSemidef (P *ᵥ w))]
    dsimp only [Xc]
    linarith [hP (Matrix.amgCoarseCorrection PUᵀ A PU * A),
      hP (Matrix.amgCoarseCorrection PZᵀ A PZ * A)]
  have hXc_diff : Xc (v - forwardErrorProp H ωs *ᵥ v) ≤ 2 * CE * dS := by
    have hU := amgCoarseCorrection_mul_energy_le hA hPU (v - forwardErrorProp H ωs *ᵥ v)
    have hZ := amgCoarseCorrection_mul_energy_le hA hPZ (v - forwardErrorProp H ωs *ᵥ v)
    dsimp only [Xc]; linarith
  have hXc_v : Xc v ≤ 2 * Xc (forwardErrorProp H ωs *ᵥ v) + 4 * CE * dS := by
    have hv_eq : v = forwardErrorProp H ωs *ᵥ v + (v - forwardErrorProp H ωs *ᵥ v) := by abel
    conv_lhs => rw [hv_eq]
    linarith [hXc_add (forwardErrorProp H ωs *ᵥ v) (v - forwardErrorProp H ωs *ᵥ v)]
  have hXc_Ev : Xc (forwardErrorProp H ωs *ᵥ v) ≤ 2 * Xc v + 4 * CE * dS := by
    have hEv_eq : forwardErrorProp H ωs *ᵥ v = v + (-(v - forwardErrorProp H ωs *ᵥ v)) := by abel
    have hXc_neg : Xc (-(v - forwardErrorProp H ωs *ᵥ v)) =
        Xc (v - forwardErrorProp H ωs *ᵥ v) := by
      simp only [Xc, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    conv_lhs => rw [hEv_eq]
    linarith [hXc_add v (-(v - forwardErrorProp H ωs *ᵥ v))]
  have hray := dotProduct_twoLevelPrecond_mul hA hPU hPZ H ωs v
  have hBTL_eq : dotProduct v (A *ᵥ ((B_TL * A) *ᵥ v)) = dS + Xc (forwardErrorProp H ωs *ᵥ v) := by
    rw [hray]; dsimp only [dS, Xc]; ring
  have hPAS_eq : dotProduct v (A *ᵥ (P_AS *ᵥ v)) = Xc v + ∑ j : Fin Nc, (y j) ^ 2 := by
    rw [dotProduct_mulVec_twoLevelSchwarzMatrix hA hPU hPZ hR v, hsum_y_eq]
  rw [hBTL_eq, hPAS_eq]
  have hsum_y_nonneg : 0 ≤ ∑ j : Fin Nc, (y j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨?_, ?_⟩
  · let θ : ℝ := 1 / (4 * CE + 1)
    have hθ_pos : 0 < θ := div_pos one_pos (by linarith)
    have hθ_le : θ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have h1 : (θ / 2) * Xc v ≤ Xc (forwardErrorProp H ωs *ᵥ v) + 2 * θ * CE * dS := by
      have hm := mul_le_mul_of_nonneg_left hXc_v (half_pos hθ_pos).le
      have hterm1 : (θ / 2) * (2 * Xc (forwardErrorProp H ωs *ᵥ v)) ≤
          Xc (forwardErrorProp H ωs *ᵥ v) := by
        rw [show (θ / 2) * (2 * Xc (forwardErrorProp H ωs *ᵥ v)) =
          θ * Xc (forwardErrorProp H ωs *ᵥ v) by ring]
        exact mul_le_of_le_one_left (hXc_nonneg _) hθ_le
      linarith
    have hcoef_eq : 1 - 2 * θ * CE = (2 * CE + 1) / (4 * CE + 1) := by
      dsimp only [θ]; field_simp [show (4 * CE + 1) ≠ 0 by linarith]; ring
    have hθ_half : θ / 2 = 1 / (2 * (4 * CE + 1)) := by
      dsimp only [θ]; field_simp [show (4 * CE + 1) ≠ 0 by linarith]
    have hcomb : ((2 * CE + 1) / (4 * CE + 1)) * dS + (1 / (2 * (4 * CE + 1))) * Xc v ≤
        dS + Xc (forwardErrorProp H ωs *ᵥ v) := by rw [← hcoef_eq, ← hθ_half]; linarith
    have hcoef_pos : 0 < (2 * CE + 1) / (4 * CE + 1) := div_pos (by linarith) (by linarith)
    have hd := mul_le_mul_of_nonneg_left hdS_lo hcoef_pos.le
    rw [hybridLowerConst_def]
    calc min (((2 * CE + 1) / (4 * CE + 1)) * (a0 / Kc)) (1 / (2 * (4 * CE + 1))) *
          (Xc v + ∑ j : Fin Nc, (y j) ^ 2)
        ≤ (1 / (2 * (4 * CE + 1))) * Xc v +
          ((2 * CE + 1) / (4 * CE + 1)) * (a0 / Kc) * ∑ j : Fin Nc, (y j) ^ 2 := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (hXc_nonneg v))
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hsum_y_nonneg)
      _ ≤ dS + Xc (forwardErrorProp H ωs *ᵥ v) := by linarith
  · have hup1 : dS + Xc (forwardErrorProp H ωs *ᵥ v) ≤ (1 + 4 * CE) * dS + 2 * Xc v := by linarith
    have hup2 : (1 + 4 * CE) * dS + 2 * Xc v ≤
        2 * Xc v + (1 + 4 * CE) * (b0 * Kc) * ∑ j : Fin Nc, (y j) ^ 2 := by
      have hd := mul_le_mul_of_nonneg_left hdS_hi (by linarith : 0 ≤ 1 + 4 * CE); linarith
    rw [hybridUpperConst_def]
    refine hup1.trans (hup2.trans ?_)
    have h1 := mul_le_mul_of_nonneg_right (le_max_right ((1 + 4 * CE) * (b0 * Kc)) 2) (hXc_nonneg v)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left ((1 + 4 * CE) * (b0 * Kc)) 2) hsum_y_nonneg
    linarith

private lemma dotProduct_sqrt_twoLevel_eq {A : Matrix N N ℝ} (hA : A.PosDef)
    (B_TL : Matrix N N ℝ) (y : N → ℝ) :
    let x := (CFC.sqrt A)⁻¹ *ᵥ y
    dotProduct y ((CFC.sqrt A * B_TL * CFC.sqrt A) *ᵥ y) =
        dotProduct x (A *ᵥ ((B_TL * A) *ᵥ x)) ∧ dotProduct y y = dotProduct x (A *ᵥ x) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  intro x
  have hy : CFC.sqrt A *ᵥ x = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (CFC.sqrt A) hdet, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · calc dotProduct y ((CFC.sqrt A * B_TL * CFC.sqrt A) *ᵥ y)
        = dotProduct (CFC.sqrt A *ᵥ x)
            ((CFC.sqrt A * B_TL * CFC.sqrt A) *ᵥ (CFC.sqrt A *ᵥ x)) := by rw [hy]
      _ = dotProduct x ((CFC.sqrt A)ᵀ *ᵥ
            ((CFC.sqrt A * B_TL * CFC.sqrt A) *ᵥ (CFC.sqrt A *ᵥ x))) := dotProduct_mulVec_left _ _ _
      _ = dotProduct x (((CFC.sqrt A * CFC.sqrt A) * B_TL * (CFC.sqrt A * CFC.sqrt A)) *ᵥ x) := by
          rw [htr]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct x (A *ᵥ ((B_TL * A) *ᵥ x)) := by
          conv_lhs => rw [hsq, Matrix.mul_assoc A B_TL A, ← Matrix.mulVec_mulVec]
  · conv_lhs => rw [← hy, dotProduct_mulVec_left, htr, Matrix.mulVec_mulVec, hsq]

section HybridSpectral

/-- Positive definiteness of the symmetrized hybrid two-grid matrix
`CFC.sqrt A * B_TL * CFC.sqrt A` when `P_AS` has positive lower bound `c_min`. -/
theorem posDef_sqrt_twoLevelPrecond {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hC_pos : 0 < C_col)
    (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    {ωs : ℝ} (hω_pos : 0 < ωs) (hω_lt : ωs * C_col < 2)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hPAS_lo : ∀ v : N → ℝ, c_min * dotProduct v (A *ᵥ v) ≤
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v))) :
    let B_TL := twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
      (splitCoarsePrecond A PU PZ)
    (CFC.sqrt A * B_TL * CFC.sqrt A).PosDef := by
  intro B_TL
  have hsym_A := hA.isHermitian.isSymm
  have hsym_BTL : B_TL.IsSymm :=
    isSymm_twoLevelPrecond hsym_A (isSymm_splitCoarsePrecond hsym_A PU PZ) _
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsym_sqrt : (CFC.sqrt A * B_TL * CFC.sqrt A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, htr, hsym_BTL.eq,
      Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym_sqrt) fun y hy ↦ ?_
  rw [star_trivial]
  have hypos : 0 < dotProduct y y := by
    simpa only [Matrix.one_mulVec, star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hy
  have ⟨h1, h2⟩ := dotProduct_sqrt_twoLevel_eq hA B_TL y
  set x := (CFC.sqrt A)⁻¹ *ᵥ y
  have hhyb := (hybrid_comparison hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos hcol
    hω_pos hω_lt x).1
  have hcG_pos := hybridLowerConst_pos Nc hC_pos hω_pos hω_lt
  have hmul := mul_le_mul_of_nonneg_left (hPAS_lo x) hcG_pos.le
  rw [h1]; rw [← h2] at hmul
  exact lt_of_lt_of_le (mul_pos hcG_pos (mul_pos hc_min hypos)) (hmul.trans hhyb)

/-- Positive definiteness of the symmetric two-grid preconditioner `B_TL` from a positive lower
additive Schwarz bound `c_min > 0`. -/
theorem posDef_twoLevelPrecond {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hC_pos : 0 < C_col)
    (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    {ωs : ℝ} (hω_pos : 0 < ωs) (hω_lt : ωs * C_col < 2)
    {c_min : ℝ} (hc_min : 0 < c_min)
    (hPAS_lo : ∀ v : N → ℝ, c_min * dotProduct v (A *ᵥ v) ≤
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v))) :
    (twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
      (splitCoarsePrecond A PU PZ)).PosDef := by
  classical
  set B_TL := twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
    (splitCoarsePrecond A PU PZ)
  have hSymm := posDef_sqrt_twoLevelPrecond hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp
    hC_pos hcol hω_pos hω_lt hc_min hPAS_lo
  have hunit := Matrix.isUnit_nonsing_inv_iff.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have heq : B_TL = (CFC.sqrt A)⁻¹ᴴ * (CFC.sqrt A * B_TL * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, htr]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [heq]
  exact hSymm.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hunit)

/-- Spectral condition number bound for `CFC.sqrt A * B_TL * CFC.sqrt A`. -/
theorem spectralCond_sqrt_twoLevelPrecond_le [Nonempty N] {A : Matrix N N ℝ} (hA : A.PosDef)
    {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hC_pos : 0 < C_col)
    (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    {ωs : ℝ} (hω_pos : 0 < ωs) (hω_lt : ωs * C_col < 2)
    {c_min c_max : ℝ} (hc_min : 0 < c_min)
    (hPAS_lo : ∀ v : N → ℝ, c_min * dotProduct v (A *ᵥ v) ≤
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v)))
    (hPAS_hi : ∀ v : N → ℝ,
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v)) ≤
      c_max * dotProduct v (A *ᵥ v)) :
    (posDef_sqrt_twoLevelPrecond hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos hcol
      hω_pos hω_lt hc_min hPAS_lo).spectralCond ≤
      (hybridUpperConst Nc C_col ωs * c_max) / (hybridLowerConst Nc C_col ωs * c_min) := by
  set B_TL := twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
    (splitCoarsePrecond A PU PZ)
  have hpd := posDef_sqrt_twoLevelPrecond hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos
    hcol hω_pos hω_lt hc_min hPAS_lo
  have hcG_pos := hybridLowerConst_pos Nc hC_pos hω_pos hω_lt
  have hCG_pos := hybridUpperConst_pos Nc C_col ωs
  refine hpd.spectralCond_le_of_rayleigh_bounds (mul_pos hcG_pos hc_min) (fun y ↦ ?_) (fun y ↦ ?_)
  · have ⟨h1, h2⟩ := dotProduct_sqrt_twoLevel_eq hA B_TL y
    set x := (CFC.sqrt A)⁻¹ *ᵥ y
    have hhyb := (hybrid_comparison hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos hcol
      hω_pos hω_lt x).1
    have hmul := mul_le_mul_of_nonneg_left (hPAS_lo x) hcG_pos.le
    rw [h1, h2]; linarith
  · have ⟨h1, h2⟩ := dotProduct_sqrt_twoLevel_eq hA B_TL y
    set x := (CFC.sqrt A)⁻¹ *ᵥ y
    have hhyb := (hybrid_comparison hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos hcol
      hω_pos hω_lt x).2
    have hmul := mul_le_mul_of_nonneg_left (hPAS_hi x) hCG_pos.le
    rw [h1, h2]; linarith

/-- Spectral condition number bound for `CFC.sqrt A * B_TL * CFC.sqrt A` from a stable two-grid
decomposition with constant `C₀ > 0` and colorwise overlap multiplicity `C_col > 0`. -/
theorem spectralCond_sqrt_twoLevelPrecond_le_of_decomp [Nonempty N] {A : Matrix N N ℝ}
    (hA : A.PosDef) {PU : Matrix N NU ℝ} (hPU : Function.Injective PU.mulVec)
    {PZ : Matrix N NZ ℝ} (hPZ : Function.Injective PZ.mulVec)
    {R : ∀ i : ι, Matrix (Mi i) N ℝ} (hR : ∀ i, Function.Injective (R i)ᵀ.mulVec)
    {A_loc : α → Matrix N N ℝ} (hA_sum : A = ∑ a : α, A_loc a)
    (hA_loc_psd : ∀ a, (A_loc a).PosSemidef)
    {Nc : ℕ} (color : ι → Fin Nc) (inNbr : ι → α → Prop)
    (hsupp : ∀ i a, ¬ inNbr i a → A_loc a * (R i)ᵀ = 0)
    {C_col : ℝ} (hC_pos : 0 < C_col)
    (hcol : ∀ j a, ((Nat.card { i : ι // color i = j ∧ inNbr i a } : ℕ) : ℝ) ≤ C_col)
    {ωs : ℝ} (hω_pos : 0 < ωs) (hω_lt : ωs * C_col < 2)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hstab : ∀ v : N → ℝ, ∃ (wU : NU → ℝ) (wZ : NZ → ℝ) (wi : ∀ i, Mi i → ℝ),
      v = PU *ᵥ wU + PZ *ᵥ wZ + ∑ i, (R i)ᵀ *ᵥ wi i ∧
        dotProduct (PU *ᵥ wU) (A *ᵥ (PU *ᵥ wU)) +
            dotProduct (PZ *ᵥ wZ) (A *ᵥ (PZ *ᵥ wZ)) +
            ∑ i, dotProduct ((R i)ᵀ *ᵥ wi i) (A *ᵥ ((R i)ᵀ *ᵥ wi i)) ≤
          C₀ * dotProduct v (A *ᵥ v)) :
    let B_TL := twoLevelPrecond A (forwardSmoother A (colorOp A R color) ωs)
      (splitCoarsePrecond A PU PZ)
    ∃ hSymm : (CFC.sqrt A * B_TL * CFC.sqrt A).PosDef,
      hSymm.spectralCond ≤
        (hybridUpperConst Nc C_col ωs * (2 + (Nc : ℝ) * C_col)) /
          (hybridLowerConst Nc C_col ωs * C₀⁻¹) := by
  intro B_TL
  have hPAS_lo : ∀ v : N → ℝ, C₀⁻¹ * dotProduct v (A *ᵥ v) ≤
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v)) := fun v ↦
    twoLevelSchwarzMatrix_lower_of_decomp hA hPU hPZ hR hC₀ hstab v
  have hPAS_hi : ∀ v : N → ℝ,
      dotProduct v (A *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
        (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A
          (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A *ᵥ v)) ≤
      (2 + (Nc : ℝ) * C_col) * dotProduct v (A *ᵥ v) := fun v ↦
    twoLevelSchwarzMatrix_energy_le hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hcol v
  exact ⟨posDef_sqrt_twoLevelPrecond hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos hcol
    hω_pos hω_lt (inv_pos.mpr hC₀) hPAS_lo,
    spectralCond_sqrt_twoLevelPrecond_le hA hPU hPZ hR hA_sum hA_loc_psd color inNbr hsupp hC_pos
      hcol hω_pos hω_lt (inv_pos.mpr hC₀) hPAS_lo hPAS_hi⟩

end HybridSpectral

end HybridLemmaProof

end HybridComparison

end Papers.arxiv_2609_38871
