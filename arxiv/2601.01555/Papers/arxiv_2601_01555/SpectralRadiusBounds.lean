module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "More
   inner product bounds with applications", arXiv:2601.01555, https://arxiv.org/abs/2601.01555.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2601_01555.OperatorMatrixBounds

/-!
# Spectral Radius Bounds for Operator Sums and Products

Formalization of the spectral radius bounds in Section 3 of *More inner product bounds with
applications* (`arXiv:2601.01555v1`) by Mohammad Sababheh and Hamid Reza Moradi.

## Main declarations

* `Papers.arxiv_2601_01555.gammaEntry`, `Papers.arxiv_2601_01555.gammaMatrix`, and
  `Papers.arxiv_2601_01555.spectralRadius_sum_comp_le_gamma`: upper bound on
  `spectralRadius ℂ (∑ i, A i ∘L B i)` via Jacobson's spectral radius symmetry and the numerical
  radius of the upper-triangular matrix `gammaMatrix A B`.
* `Papers.arxiv_2601_01555.spectralRadius_comp_add_comp_le_gamma`: two-term specialization
  bounding `spectralRadius ℂ (A₁ ∘L B₁ + A₂ ∘L B₂)`.
* `Papers.arxiv_2601_01555.lambdaEntry`, `Papers.arxiv_2601_01555.lambdaMatrix`, and
  `Papers.arxiv_2601_01555.spectralRadius_sum_comp_le_lambda`: second upper bound on
  `spectralRadius ℂ (∑ i, A i ∘L B i)` replacing `‖B i ∘L A j‖ * ‖B j ∘L A i‖` with
  `(1 / 2) * ‖|B i ∘L A j| ^ 2 + |(A i)† ∘L (B j)†| ^ 2‖`.
* `Papers.arxiv_2601_01555.spectralRadius_comp_add_comp_le_lambda`: two-term specialization of
  the second spectral radius bound.

## Source correspondence

Cites `Inner_w_Mixed.tex` (`arXiv:2601.01555v1`, Section 3):
* `\label{Thm_1_r}`: `Papers.arxiv_2601_01555.spectralRadius_sum_comp_le_gamma`.
* Two-term corollary after `\label{Thm_1_r}`:
  `Papers.arxiv_2601_01555.spectralRadius_comp_add_comp_le_gamma`.
* `\label{Thm_r_2}`: `Papers.arxiv_2601_01555.spectralRadius_sum_comp_le_lambda`.
* Two-term corollary after `\label{Thm_r_2}`:
  `Papers.arxiv_2601_01555.spectralRadius_comp_add_comp_le_lambda`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2601_01555

section Definitions

/-- Entry `(i, j)` of the upper-triangular comparison matrix `gammaMatrix A B` for
`A i : H i →L[ℂ] H₀` and `B i : H₀ →L[ℂ] H i`. -/
def gammaEntry {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (B i ∘L A i).numericalRadius
  else if i < j then
    √(((B i ∘L A j).modulus + Complex.I • ((A i)† ∘L (B j)†).modulus).numericalRadius *
      (((A j)† ∘L (B i)†).modulus + Complex.I • (B j ∘L A i).modulus).numericalRadius +
      ‖B i ∘L A j‖ * ‖B j ∘L A i‖ + (B j ∘L A i ∘L B i ∘L A j).numericalRadius)
  else 0

/-- Definitional unfolding of `gammaEntry`. -/
theorem gammaEntry_def {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    gammaEntry A B i j =
      if i = j then (B i ∘L A i).numericalRadius
      else if i < j then
        √(((B i ∘L A j).modulus + Complex.I • ((A i)† ∘L (B j)†).modulus).numericalRadius *
          (((A j)† ∘L (B i)†).modulus + Complex.I • (B j ∘L A i).modulus).numericalRadius +
          ‖B i ∘L A j‖ * ‖B j ∘L A i‖ + (B j ∘L A i ∘L B i ∘L A j).numericalRadius)
      else 0 :=
  rfl

/-- Diagonal entries of `gammaEntry A B` equal `(B j ∘L A j).numericalRadius`. -/
@[simp]
theorem gammaEntry_diag {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (j : Fin n) :
    gammaEntry A B j j = (B j ∘L A j).numericalRadius := by
  simp only [gammaEntry_def, ↓reduceIte]

/-- All entries of `gammaEntry A B` are nonnegative. -/
theorem gammaEntry_nonneg {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    0 ≤ gammaEntry A B i j := by
  rw [gammaEntry_def]
  split_ifs
  · exact (B i ∘L A i).numericalRadius_nonneg
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Upper-triangular complex comparison matrix `[gammaEntry A B i j]` for
`spectralRadius_sum_comp_le_gamma`. -/
def gammaMatrix {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((gammaEntry A B i j : ℝ) : ℂ)

/-- Definitional unfolding of `gammaMatrix`. -/
theorem gammaMatrix_def {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    gammaMatrix A B = Matrix.of fun i j ↦ ((gammaEntry A B i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `gammaMatrix A B`. -/
@[simp]
theorem gammaMatrix_apply {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    gammaMatrix A B i j = ((gammaEntry A B i j : ℝ) : ℂ) :=
  rfl

/-- Entry `(i, j)` of the upper-triangular comparison matrix `lambdaMatrix A B` for
`A i : H i →L[ℂ] H₀` and `B i : H₀ →L[ℂ] H i`. -/
def lambdaEntry {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) : ℝ :=
  if i = j then (B i ∘L A i).numericalRadius
  else if i < j then
    √(((B i ∘L A j).modulus + Complex.I • ((A i)† ∘L (B j)†).modulus).numericalRadius *
      (((A j)† ∘L (B i)†).modulus + Complex.I • (B j ∘L A i).modulus).numericalRadius +
      (1 / 2 : ℝ) * ‖(B i ∘L A j).modulus ^ 2 + ((A i)† ∘L (B j)†).modulus ^ 2‖ +
      (B j ∘L A i ∘L B i ∘L A j).numericalRadius)
  else 0

/-- Definitional unfolding of `lambdaEntry`. -/
theorem lambdaEntry_def {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    lambdaEntry A B i j =
      if i = j then (B i ∘L A i).numericalRadius
      else if i < j then
        √(((B i ∘L A j).modulus + Complex.I • ((A i)† ∘L (B j)†).modulus).numericalRadius *
          (((A j)† ∘L (B i)†).modulus + Complex.I • (B j ∘L A i).modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖(B i ∘L A j).modulus ^ 2 + ((A i)† ∘L (B j)†).modulus ^ 2‖ +
          (B j ∘L A i ∘L B i ∘L A j).numericalRadius)
      else 0 :=
  rfl

/-- Diagonal entries of `lambdaEntry A B` equal `(B j ∘L A j).numericalRadius`. -/
@[simp]
theorem lambdaEntry_diag {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (j : Fin n) :
    lambdaEntry A B j j = (B j ∘L A j).numericalRadius := by
  simp only [lambdaEntry_def, ↓reduceIte]

/-- All entries of `lambdaEntry A B` are nonnegative. -/
theorem lambdaEntry_nonneg {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    0 ≤ lambdaEntry A B i j := by
  rw [lambdaEntry_def]
  split_ifs
  · exact (B i ∘L A i).numericalRadius_nonneg
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Upper-triangular complex comparison matrix `[lambdaEntry A B i j]` for
`spectralRadius_sum_comp_le_lambda`. -/
def lambdaMatrix {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ((lambdaEntry A B i j : ℝ) : ℂ)

/-- Definitional unfolding of `lambdaMatrix`. -/
theorem lambdaMatrix_def {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    lambdaMatrix A B = Matrix.of fun i j ↦ ((lambdaEntry A B i j : ℝ) : ℂ) :=
  rfl

/-- Entry evaluation of `lambdaMatrix A B`. -/
@[simp]
theorem lambdaMatrix_apply {n : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) (i j : Fin n) :
    lambdaMatrix A B i j = ((lambdaEntry A B i j : ℝ) : ℂ) :=
  rfl

end Definitions

section Helpers

private lemma spectralRadius_comp_le_comp_comm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E →L[ℂ] F) (V : F →L[ℂ] E) :
    spectralRadius ℂ (U ∘L V) ≤ spectralRadius ℂ (V ∘L U) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · have hμ_mem : μ ∈ spectrum ℂ (V ∘L U) := by
      by_contra hnot
      have hspec : ¬ (μ ∈ spectrum ℂ (V ∘L U)) := hnot
      rw [spectrum.mem_iff, not_not] at hspec
      let R : E →L[ℂ] E := ↑(hspec.unit⁻¹)
      have hleft : R * (algebraMap ℂ (E →L[ℂ] E) μ - V ∘L U) = 1 := by
        rw [← hspec.unit_spec]
        exact Units.inv_mul hspec.unit
      have hright : (algebraMap ℂ (E →L[ℂ] E) μ - V ∘L U) * R = 1 := by
        rw [← hspec.unit_spec]
        exact Units.mul_inv hspec.unit
      have hRVU : ∀ x : E, R (V (U x)) = μ • R x - x := by
        intro x
        have h1 := DFunLike.congr_fun hleft x
        simp only [ContinuousLinearMap.mul_def, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub,
          map_smul] at h1
        exact eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm
      have hVUR : ∀ x : E, V (U (R x)) = μ • R x - x := by
        intro x
        have h1 := DFunLike.congr_fun hright x
        simp only [ContinuousLinearMap.mul_def, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self] at h1
        exact eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm
      set W : F →L[ℂ] F := μ⁻¹ • ((1 : F →L[ℂ] F) + U ∘L R ∘L V)
      refine hμ (isUnit_iff_exists.mpr ⟨W, ?_, ?_⟩)
      · ext y
        simp only [ContinuousLinearMap.mul_def, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply, one_apply_eq_self,
          W, map_smul, map_add]
        rw [hVUR (V y), map_sub, map_smul, sub_sub_cancel, sub_add_cancel, smul_smul,
          inv_mul_cancel₀ hμ0, one_smul]
      · ext y
        simp only [ContinuousLinearMap.mul_def, Algebra.algebraMap_eq_smul_one,
          ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply, one_apply_eq_self,
          W, map_sub, map_smul]
        rw [hRVU (V y), map_sub, map_smul, add_sub_cancel, smul_smul, smul_smul,
          mul_inv_cancel₀ hμ0, inv_mul_cancel₀ hμ0, one_smul, one_smul, add_sub_cancel_right]
    exact le_iSup₂ (f := fun x (_ : x ∈ spectrum ℂ (V ∘L U)) ↦ (‖x‖₊ : ℝ≥0∞)) μ hμ_mem

private lemma exists_row_col_opMatrix_factorization {n : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    ∃ (U : PiLp 2 H →L[ℂ] H₀) (V : H₀ →L[ℂ] PiLp 2 H),
      (∑ i : Fin n, A i ∘L B i) = U ∘L V ∧
        opMatrix (fun i j : Fin n ↦ B i ∘L A j) = V ∘L U := by
  have hU_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : PiLp 2 H, ‖∑ i : Fin n, A i (x i)‖ ≤ C * ‖x‖ := by
    refine ⟨∑ i : Fin n, ‖A i‖, Finset.sum_nonneg fun i _ ↦ norm_nonneg _, fun x ↦ ?_⟩
    calc ‖∑ i : Fin n, A i (x i)‖
        ≤ ∑ i : Fin n, ‖A i (x i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖A i‖ * ‖x i‖ := Finset.sum_le_sum fun i _ ↦ (A i).le_opNorm (x i)
      _ ≤ ∑ i : Fin n, ‖A i‖ * ‖x‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
      _ = (∑ i : Fin n, ‖A i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  obtain ⟨CU, _, hCU⟩ := hU_bound
  let Ulin : PiLp 2 H →ₗ[ℂ] H₀ :=
    { toFun := fun x ↦ ∑ i : Fin n, A i (x i)
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  let U : PiLp 2 H →L[ℂ] H₀ := LinearMap.mkContinuous Ulin CU hCU
  have hV_bound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : H₀, ‖(WithLp.toLp 2 fun i : Fin n ↦ B i y : PiLp 2 H)‖ ≤ C * ‖y‖ := by
    refine ⟨√(∑ i : Fin n, ‖B i‖ ^ 2), Real.sqrt_nonneg _, fun y ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin n, ‖B i y‖ ^ 2 ≤ (∑ i : Fin n, ‖B i‖ ^ 2) * ‖y‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B i).le_opNorm y) 2
    calc √(∑ i : Fin n, ‖B i y‖ ^ 2)
        ≤ √((∑ i : Fin n, ‖B i‖ ^ 2) * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(∑ i : Fin n, ‖B i‖ ^ 2) * √(‖y‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (‖y‖ ^ 2)
      _ = √(∑ i : Fin n, ‖B i‖ ^ 2) * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg y)]
  obtain ⟨CV, _, hCV⟩ := hV_bound
  let Vlin : H₀ →ₗ[ℂ] PiLp 2 H :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin n ↦ B i y
      map_add' := fun y₁ y₂ ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ map_add (B i) y₁ y₂
      map_smul' := fun c y ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ map_smul (B i) c y }
  let V : H₀ →L[ℂ] PiLp 2 H := LinearMap.mkContinuous Vlin CV hCV
  refine ⟨U, V, ?_, ?_⟩
  · ext y
    simp [U, Ulin, V, Vlin]
  · ext x i
    simp [U, Ulin, V, Vlin, map_sum]

private lemma alphaMatrix_comp_eq_gammaMatrix {n : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    alphaMatrix (fun i j : Fin n ↦ B i ∘L A j) = gammaMatrix A B := by
  ext i j
  rw [alphaMatrix_apply, gammaMatrix_apply, alphaEntry_def, gammaEntry_def]
  congr 1
  split_ifs with hij hlt
  · subst hij
    rfl
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  · rfl

private lemma betaMatrix_comp_eq_lambdaMatrix {n : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    betaMatrix (fun i j : Fin n ↦ B i ∘L A j) = lambdaMatrix A B := by
  ext i j
  rw [betaMatrix_apply, lambdaMatrix_apply, betaEntry_def, lambdaEntry_def]
  congr 1
  split_ifs with hij hlt
  · subst hij
    rfl
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  · rfl

end Helpers

section MainTheorems

/-- First spectral radius bound for a finite sum of operator products:
`spectralRadius ℂ (∑ i, A i ∘L B i) ≤ ENNReal.ofReal (gammaMatrix A B).numericalRadius`. -/
theorem spectralRadius_sum_comp_le_gamma {n : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    spectralRadius ℂ (∑ i : Fin n, A i ∘L B i) ≤
      ENNReal.ofReal (gammaMatrix A B).numericalRadius := by
  obtain ⟨U, V, hUV, hVU⟩ := exists_row_col_opMatrix_factorization A B
  rw [hUV]
  refine (spectralRadius_comp_le_comp_comm U V).trans ?_
  rw [← hVU]
  refine (opMatrix (fun i j : Fin n ↦ B i ∘L A j)).spectralRadius_le_numericalRadius.trans ?_
  rw [← alphaMatrix_comp_eq_gammaMatrix A B]
  exact ENNReal.ofReal_le_ofReal
    (numericalRadius_opMatrix_le_alpha (fun i j : Fin n ↦ B i ∘L A j))

/-- Two-term spectral radius bound:
`r(A₁ ∘L B₁ + A₂ ∘L B₂) ≤ (1 / 2) * (ω(B₁ ∘L A₁) + ω(B₂ ∘L A₂)) + (1 / 2) * √(...)`. -/
theorem spectralRadius_comp_add_comp_le_gamma {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₁ A₂ B₁ B₂ : H →L[ℂ] H) :
    spectralRadius ℂ (A₁ ∘L B₁ + A₂ ∘L B₂) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ((B₁ ∘L A₁).numericalRadius + (B₂ ∘L A₂).numericalRadius) +
        (1 / 2 : ℝ) * √(((B₁ ∘L A₁).numericalRadius - (B₂ ∘L A₂).numericalRadius) ^ 2 +
          ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
          (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
          ‖B₁ ∘L A₂‖ * ‖B₂ ∘L A₁‖ + (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius)) := by
  let A : Fin 2 → H →L[ℂ] H := ![A₁, A₂]
  let B : Fin 2 → H →L[ℂ] H := ![B₁, B₂]
  have hsum : A₁ ∘L B₁ + A₂ ∘L B₂ = ∑ i : Fin 2, A i ∘L B i := by
    rw [Fin.sum_univ_two]
    rfl
  have h00 : gammaEntry A B 0 0 = (B₁ ∘L A₁).numericalRadius := by
    simp [A, B]
  have h11 : gammaEntry A B 1 1 = (B₂ ∘L A₂).numericalRadius := by
    simp [A, B]
  have h10 : gammaEntry A B 1 0 = 0 := by
    simp [gammaEntry_def]
  set c : ℝ :=
    √(((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
      (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
      ‖B₁ ∘L A₂‖ * ‖B₂ ∘L A₁‖ + (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have h01 : gammaEntry A B 0 1 = c := by
    have hlt : (0 : Fin 2) < 1 := by decide
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [gammaEntry_def, hne, ↓reduceIte, hlt, A, B]
    rfl
  have hmat : gammaMatrix A B =
      matFinTwo ((B₁ ∘L A₁).numericalRadius : ℂ) (c : ℂ) 0 ((B₂ ∘L A₂).numericalRadius : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [gammaMatrix_apply, matFinTwo_apply]
    · exact congrArg ((↑) : ℝ → ℂ) h00
    · exact congrArg ((↑) : ℝ → ℂ) h01
    · exact congrArg ((↑) : ℝ → ℂ) h10
    · exact congrArg ((↑) : ℝ → ℂ) h11
  have hle1 := spectralRadius_sum_comp_le_gamma A B
  rw [← hsum, hmat] at hle1
  have hle2 := numericalRadius_matFinTwo_upperTri_le (B₁ ∘L A₁).numericalRadius_nonneg
    hc_nn (B₂ ∘L A₂).numericalRadius_nonneg
  have hc_sq : c ^ 2 =
      ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
        (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
        ‖B₁ ∘L A₂‖ * ‖B₂ ∘L A₁‖ + (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius := by
    dsimp only [c]
    have h1 :=
      ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius_nonneg
    have h2 :=
      (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius_nonneg
    have h3 := (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius_nonneg
    exact Real.sq_sqrt (by positivity)
  rw [hc_sq] at hle2
  exact hle1.trans (ENNReal.ofReal_le_ofReal (by simpa only [add_assoc] using hle2))

/-- Second spectral radius bound for a finite sum of operator products:
`spectralRadius ℂ (∑ i, A i ∘L B i) ≤ ENNReal.ofReal (lambdaMatrix A B).numericalRadius`. -/
theorem spectralRadius_sum_comp_le_lambda {n : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Fin n → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (A : ∀ i, H i →L[ℂ] H₀) (B : ∀ i, H₀ →L[ℂ] H i) :
    spectralRadius ℂ (∑ i : Fin n, A i ∘L B i) ≤
      ENNReal.ofReal (lambdaMatrix A B).numericalRadius := by
  obtain ⟨U, V, hUV, hVU⟩ := exists_row_col_opMatrix_factorization A B
  rw [hUV]
  refine (spectralRadius_comp_le_comp_comm U V).trans ?_
  rw [← hVU]
  refine (opMatrix (fun i j : Fin n ↦ B i ∘L A j)).spectralRadius_le_numericalRadius.trans ?_
  rw [← betaMatrix_comp_eq_lambdaMatrix A B]
  exact ENNReal.ofReal_le_ofReal
    (numericalRadius_opMatrix_le_beta (fun i j : Fin n ↦ B i ∘L A j))

/-- Second two-term spectral radius bound:
`r(A₁ ∘L B₁ + A₂ ∘L B₂) ≤ (1 / 2) * (ω(B₁ ∘L A₁) + ω(B₂ ∘L A₂)) + (1 / 2) * √(...)`. -/
theorem spectralRadius_comp_add_comp_le_lambda {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₁ A₂ B₁ B₂ : H →L[ℂ] H) :
    spectralRadius ℂ (A₁ ∘L B₁ + A₂ ∘L B₂) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ((B₁ ∘L A₁).numericalRadius + (B₂ ∘L A₂).numericalRadius) +
        (1 / 2 : ℝ) * √(((B₁ ∘L A₁).numericalRadius - (B₂ ∘L A₂).numericalRadius) ^ 2 +
          ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
          (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖(B₁ ∘L A₂).modulus ^ 2 + ((A₁)† ∘L (B₂)†).modulus ^ 2‖ +
          (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius)) := by
  let A : Fin 2 → H →L[ℂ] H := ![A₁, A₂]
  let B : Fin 2 → H →L[ℂ] H := ![B₁, B₂]
  have hsum : A₁ ∘L B₁ + A₂ ∘L B₂ = ∑ i : Fin 2, A i ∘L B i := by
    rw [Fin.sum_univ_two]
    rfl
  have h00 : lambdaEntry A B 0 0 = (B₁ ∘L A₁).numericalRadius := by
    simp [A, B]
  have h11 : lambdaEntry A B 1 1 = (B₂ ∘L A₂).numericalRadius := by
    simp [A, B]
  have h10 : lambdaEntry A B 1 0 = 0 := by
    simp [lambdaEntry_def]
  set c : ℝ :=
    √(((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
      (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
      (1 / 2 : ℝ) * ‖(B₁ ∘L A₂).modulus ^ 2 + ((A₁)† ∘L (B₂)†).modulus ^ 2‖ +
      (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have h01 : lambdaEntry A B 0 1 = c := by
    have hlt : (0 : Fin 2) < 1 := by decide
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [lambdaEntry_def, hne, ↓reduceIte, hlt, A, B]
    rfl
  have hmat : lambdaMatrix A B =
      matFinTwo ((B₁ ∘L A₁).numericalRadius : ℂ) (c : ℂ) 0 ((B₂ ∘L A₂).numericalRadius : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [lambdaMatrix_apply, matFinTwo_apply]
    · exact congrArg ((↑) : ℝ → ℂ) h00
    · exact congrArg ((↑) : ℝ → ℂ) h01
    · exact congrArg ((↑) : ℝ → ℂ) h10
    · exact congrArg ((↑) : ℝ → ℂ) h11
  have hle1 := spectralRadius_sum_comp_le_lambda A B
  rw [← hsum, hmat] at hle1
  have hle2 := numericalRadius_matFinTwo_upperTri_le (B₁ ∘L A₁).numericalRadius_nonneg
    hc_nn (B₂ ∘L A₂).numericalRadius_nonneg
  have hc_sq : c ^ 2 =
      ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius *
        (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius +
        (1 / 2 : ℝ) * ‖(B₁ ∘L A₂).modulus ^ 2 + ((A₁)† ∘L (B₂)†).modulus ^ 2‖ +
        (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius := by
    dsimp only [c]
    have h1 :=
      ((B₁ ∘L A₂).modulus + Complex.I • ((A₁)† ∘L (B₂)†).modulus).numericalRadius_nonneg
    have h2 :=
      (((A₂)† ∘L (B₁)†).modulus + Complex.I • (B₂ ∘L A₁).modulus).numericalRadius_nonneg
    have h3 := (B₂ ∘L A₁ ∘L B₁ ∘L A₂).numericalRadius_nonneg
    exact Real.sq_sqrt (by positivity)
  rw [hc_sq] at hle2
  exact hle1.trans (ENNReal.ofReal_le_ofReal (by simpa only [add_assoc] using hle2))

end MainTheorems

end Papers.arxiv_2601_01555
