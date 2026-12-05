module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Spectral Graph
   Uncertainty Principles via the Graph Fractional Fourier Transform", arXiv:2607.06574 (v1),
   https://arxiv.org/abs/2607.06574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06574.Operators

import PaperLib.Analysis.Matrix.NumericalRange
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sandwiched and Rotated Joint Localization Operators in the GFRFT Domain

Formalizes the sandwiched joint localization operator
$\mathbf{S}^\alpha_{f,g} = (\mathbf{B}^\alpha_g)^{1/2} \mathbf{D}_f (\mathbf{B}^\alpha_g)^{1/2}$,
its Hermitian positive semidefiniteness and spectral norm bound
$\|\mathbf{S}^\alpha_{f,g}\|_2 \le 1$ (Theorem 2), the spectral norm equivalences with
$\mathbf{D}_f^{1/2} \mathbf{B}^\alpha_g \mathbf{D}_f^{1/2}$ (Remark 2), the joint localization
measure $\varkappa^\alpha_{f,g}(\mathbf{x})$ and its multiplicative factorization, and the
rotated joint localization operator
$\mathbf{R}^\alpha_{f,g}(\beta) = \cos\beta\,\mathbf{D}_f + \sin\beta\,\mathbf{B}^\alpha_g$
from *Spectral Graph Uncertainty Principles via the Graph Fractional Fourier Transform*
(`arXiv:2607.06574v1`).

## Main declarations

- `sandwichedJointOp`, `sandwichedJointOp_isHermitian`, `sandwichedJointOp_posSemidef`,
  `sandwichedJointOp_l2_opNorm_le_one`: construction and Theorem 2 properties of
  $\mathbf{S}^\alpha_{f,g}$.
- `sandwichedMaxEig`, `sandwichedMaxEig_eq_l2_opNorm`, `sandwichedMaxEig_mem_Icc`,
  `sandwichedJointOp_l2_opNorm_eq_norm_sq`, `sandwichedJointOp_l2_opNorm_eq_alt_norm_sq`,
  `sandwichedJointOp_l2_opNorm_eq_alt_op`: largest eigenvalue $\sigma_1$ and Remark 2 norm
  equivalences.
- `jointLocMeasure`, `jointLocMeasure_eq_mul`, `jointLocMeasure_le_sandwichedMaxEig`:
  the joint localization measure $\varkappa^\alpha_{f,g}(\mathbf{x})$ and its factorization.
- `rotatedJointOp`, `rotatedJointOp_isHermitian`, `rotatedJointOp_posSemidef`,
  `rotatedJointOp_l2_opNorm_le`, `rotatedJointOp_l2_opNorm_le_sqrt_two`,
  `directionalLocMeasure`, `directionalLocMeasure_eq`: the rotated operator family
  $\mathbf{R}^\alpha_{f,g}(\beta)$ and directional measure
  $\kappa^\alpha_{f,g}(\beta, \mathbf{x})$.

## Source correspondence

- `one-column.tex:322-383` (Theorem 2, Remark 2):
  `sandwichedJointOp`, `sandwichedJointOp_isHermitian`, `sandwichedJointOp_posSemidef`,
  `sandwichedJointOp_l2_opNorm_le_one`, `sandwichedMaxEig`, `sandwichedMaxEig_eq_l2_opNorm`,
  `sandwichedMaxEig_mem_Icc`, `sandwichedJointOp_l2_opNorm_eq_norm_sq`,
  `sandwichedJointOp_l2_opNorm_eq_alt_norm_sq`, `sandwichedJointOp_l2_opNorm_eq_alt_op`,
  `jointLocMeasure`, `jointLocMeasure_eq_mul`, `jointLocMeasure_le_sandwichedMaxEig`.
- `one-column.tex:385-425`:
  `rotatedJointOp`, `rotatedJointOp_isHermitian`, `rotatedJointOp_posSemidef`,
  `rotatedJointOp_l2_opNorm_le`, `rotatedJointOp_l2_opNorm_le_sqrt_two`,
  `directionalLocMeasure`, `directionalLocMeasure_eq`, `directionalLocMeasure_zero`,
  `directionalLocMeasure_pi_div_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2607_06574

section SandwichedOperator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sandwiched joint localization operator
$\mathbf{S}^\alpha_{f,g} := (\mathbf{B}^\alpha_g)^{1/2} \mathbf{D}_f
(\mathbf{B}^\alpha_g)^{1/2}$. -/
def sandwichedJointOp (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : Matrix n n ℂ :=
  specLocSqrt F gHat * vertexLocOp f * specLocSqrt F gHat

/-- Definitional expansion of `sandwichedJointOp`. -/
theorem sandwichedJointOp_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    sandwichedJointOp f F gHat = specLocSqrt F gHat * vertexLocOp f * specLocSqrt F gHat := by rfl

/-- **Theorem 2 (part 1)**: The joint operator $\mathbf{S}^\alpha_{f,g}$ is Hermitian. -/
theorem sandwichedJointOp_isHermitian (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    (sandwichedJointOp f F gHat).IsHermitian := by
  rw [Matrix.IsHermitian, sandwichedJointOp_def, conjTranspose_mul, conjTranspose_mul,
    (specLocSqrt_isHermitian F gHat).eq, (vertexLocOp_isHermitian f).eq, Matrix.mul_assoc]

/-- **Theorem 2 (part 2)**: For `0 ≤ f i`, the joint operator $\mathbf{S}^\alpha_{f,g}$ is
positive semidefinite. -/
theorem sandwichedJointOp_posSemidef {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) (gHat : n → ℝ) :
    (sandwichedJointOp f F gHat).PosSemidef := by
  have hB : (specLocSqrt F gHat)ᴴ = specLocSqrt F gHat := (specLocSqrt_isHermitian F gHat).eq
  have heq :
      sandwichedJointOp f F gHat =
        (specLocSqrt F gHat)ᴴ * vertexLocOp f * specLocSqrt F gHat := by
    rw [hB, sandwichedJointOp_def]
  rw [heq]
  exact (vertexLocOp_posSemidef hf).conjTranspose_mul_mul_same (specLocSqrt F gHat)

/-- Helper bound: for `0 ≤ w i ≤ 1`, the diagonal operator `vertexLocOp w` has spectral norm
`‖vertexLocOp w‖ ≤ 1`. -/
theorem vertexLocOp_l2_opNorm_le_one {w : n → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    ‖vertexLocOp w‖ ≤ 1 := by
  rw [vertexLocOp_def, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hw0 i)]
  exact hw1 i

/-- Helper bound: for unitary `F` and `0 ≤ gHat i ≤ 1`, `‖specLocOp F gHat‖ ≤ 1`. -/
theorem specLocOp_l2_opNorm_le_one {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    ‖specLocOp F gHat‖ ≤ 1 := by
  let u : unitary (Matrix n n ℂ) := ⟨F, hF⟩
  have hspec :
      specLocOp F gHat = (star u : Matrix n n ℂ) * vertexLocOp gHat * (u : Matrix n n ℂ) := by
    simp [specLocOp_def, u, star_eq_conjTranspose]
  rw [hspec, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  exact vertexLocOp_l2_opNorm_le_one hg0 hg1

/-- Norm identity `‖(B^α_g)^{1/2}‖ ^ 2 = ‖B^α_g‖` for unitary `F` and `0 ≤ gHat i`. -/
theorem specLocSqrt_l2_opNorm_sq {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) :
    ‖specLocSqrt F gHat‖ ^ 2 = ‖specLocOp F gHat‖ := by
  have hH : (specLocSqrt F gHat)ᴴ = specLocSqrt F gHat := (specLocSqrt_isHermitian F gHat).eq
  calc
    ‖specLocSqrt F gHat‖ ^ 2 = ‖specLocSqrt F gHat‖ * ‖specLocSqrt F gHat‖ := sq _
    _ = ‖(specLocSqrt F gHat)ᴴ * specLocSqrt F gHat‖ :=
        (l2_opNorm_conjTranspose_mul_self _).symm
    _ = ‖specLocOp F gHat‖ := by rw [hH, specLocSqrt_mul_self hF hg]

/-- **Theorem 2 (part 3)**: For unitary `F` and filters `0 ≤ f i ≤ 1`, `0 ≤ gHat i ≤ 1`
(in particular for normalized filters), the spectral norm satisfies `‖S^α_{f,g}‖ ≤ 1`. -/
theorem sandwichedJointOp_l2_opNorm_le_one {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    ‖sandwichedJointOp f F gHat‖ ≤ 1 := by
  have h1 : ‖sandwichedJointOp f F gHat‖ ≤
      ‖specLocSqrt F gHat‖ ^ 2 * ‖vertexLocOp f‖ := by
    calc
      ‖specLocSqrt F gHat * vertexLocOp f * specLocSqrt F gHat‖
          ≤ ‖specLocSqrt F gHat * vertexLocOp f‖ * ‖specLocSqrt F gHat‖ :=
            l2_opNorm_mul _ _
      _ ≤ (‖specLocSqrt F gHat‖ * ‖vertexLocOp f‖) * ‖specLocSqrt F gHat‖ :=
            mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖specLocSqrt F gHat‖ ^ 2 * ‖vertexLocOp f‖ := by ring
  rw [specLocSqrt_l2_opNorm_sq hF hg0] at h1
  calc
    ‖sandwichedJointOp f F gHat‖ ≤ ‖specLocOp F gHat‖ * ‖vertexLocOp f‖ := h1
    _ ≤ 1 * 1 := mul_le_mul (specLocOp_l2_opNorm_le_one hF hg0 hg1)
        (vertexLocOp_l2_opNorm_le_one hf0 hf1) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The largest eigenvalue $\sigma_1$ of the sandwiched joint localization operator
$\mathbf{S}^\alpha_{f,g}$ on a nonempty finite vertex set `n`. -/
def sandwichedMaxEig [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) : ℝ :=
  (sandwichedJointOp_isHermitian f F gHat).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `sandwichedMaxEig`. -/
theorem sandwichedMaxEig_def [Nonempty n] (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) :
    sandwichedMaxEig f F gHat =
      (sandwichedJointOp_isHermitian f F gHat).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- For `0 ≤ f i`, $\sigma_1 = \|\mathbf{S}^\alpha_{f,g}\|_2$. -/
theorem sandwichedMaxEig_eq_l2_opNorm [Nonempty n] {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) (gHat : n → ℝ) :
    sandwichedMaxEig f F gHat = ‖sandwichedJointOp f F gHat‖ :=
  ((sandwichedJointOp_posSemidef hf F gHat).l2_opNorm_eq_eigenvalues₀_zero).symm

/-- For unitary `F` and `0 ≤ f i ≤ 1`, `0 ≤ gHat i ≤ 1`, $\sigma_1 \in [0, 1]$. -/
theorem sandwichedMaxEig_mem_Icc [Nonempty n] {f : n → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg0 : ∀ i, 0 ≤ gHat i) (hg1 : ∀ i, gHat i ≤ 1) :
    sandwichedMaxEig f F gHat ∈ Set.Icc 0 1 := by
  rw [sandwichedMaxEig_eq_l2_opNorm hf0]
  exact ⟨norm_nonneg _, sandwichedJointOp_l2_opNorm_le_one hf0 hf1 hF hg0 hg1⟩

/-- **Remark 2 (part 1)**: `‖S^α_{f,g}‖ = ‖(B^α_g)^{1/2} D_f^{1/2}‖ ^ 2`. -/
theorem sandwichedJointOp_l2_opNorm_eq_norm_sq {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) (gHat : n → ℝ) :
    ‖sandwichedJointOp f F gHat‖ = ‖specLocSqrt F gHat * vertexLocSqrt f‖ ^ 2 := by
  let T := specLocSqrt F gHat * vertexLocSqrt f
  let S := Tᴴ
  have hTH : Tᴴ = vertexLocSqrt f * specLocSqrt F gHat := by
    rw [conjTranspose_mul, (vertexLocSqrt_isHermitian f).eq, (specLocSqrt_isHermitian F gHat).eq]
  have hS : sandwichedJointOp f F gHat = Sᴴ * S := by
    dsimp [S]
    rw [conjTranspose_conjTranspose]
    calc
      sandwichedJointOp f F gHat
          = specLocSqrt F gHat * (vertexLocSqrt f * vertexLocSqrt f) * specLocSqrt F gHat := by
            rw [sandwichedJointOp_def, vertexLocSqrt_mul_self hf]
      _ = T * Tᴴ := by simp only [T, hTH, Matrix.mul_assoc]
  rw [hS, l2_opNorm_conjTranspose_mul_self]
  dsimp [S]
  rw [l2_opNorm_conjTranspose, sq]

/-- **Remark 2 (part 2)**: `‖S^α_{f,g}‖ = ‖D_f^{1/2} (B^α_g)^{1/2}‖ ^ 2`. -/
theorem sandwichedJointOp_l2_opNorm_eq_alt_norm_sq {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) (gHat : n → ℝ) :
    ‖sandwichedJointOp f F gHat‖ = ‖vertexLocSqrt f * specLocSqrt F gHat‖ ^ 2 := by
  rw [sandwichedJointOp_l2_opNorm_eq_norm_sq hf, ← l2_opNorm_conjTranspose]
  congr 1
  rw [conjTranspose_mul, (vertexLocSqrt_isHermitian f).eq, (specLocSqrt_isHermitian F gHat).eq]

/-- **Remark 2 (part 3)**: `‖S^α_{f,g}‖ = ‖D_f^{1/2} B^α_g D_f^{1/2}‖` when `F` is unitary and
`0 ≤ f i`, `0 ≤ gHat i`. -/
theorem sandwichedJointOp_l2_opNorm_eq_alt_op {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) :
    ‖sandwichedJointOp f F gHat‖ =
      ‖vertexLocSqrt f * specLocOp F gHat * vertexLocSqrt f‖ := by
  let T := specLocSqrt F gHat * vertexLocSqrt f
  have hTH : Tᴴ = vertexLocSqrt f * specLocSqrt F gHat := by
    rw [conjTranspose_mul, (vertexLocSqrt_isHermitian f).eq, (specLocSqrt_isHermitian F gHat).eq]
  have halt : vertexLocSqrt f * specLocOp F gHat * vertexLocSqrt f = Tᴴ * T := by
    calc
      vertexLocSqrt f * specLocOp F gHat * vertexLocSqrt f
          = vertexLocSqrt f * (specLocSqrt F gHat * specLocSqrt F gHat) * vertexLocSqrt f := by
            rw [specLocSqrt_mul_self hF hg]
      _ = Tᴴ * T := by simp only [T, hTH, Matrix.mul_assoc]
  rw [sandwichedJointOp_l2_opNorm_eq_norm_sq hf, halt, l2_opNorm_conjTranspose_mul_self, sq]

/-- The joint localization measure
$\varkappa^\alpha_{f,g}(\mathbf{x}) :=
\frac{\mathbf{x}^{\mathrm{H}} \mathbf{S}^\alpha_{f,g} \mathbf{x}}{\|\mathbf{x}\|_2^2}$. -/
def jointLocMeasure (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (x : EuclideanSpace ℂ n) : ℝ :=
  (⟪x, (sandwichedJointOp f F gHat).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2

/-- Definitional expansion of `jointLocMeasure`. -/
theorem jointLocMeasure_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ)
    (x : EuclideanSpace ℂ n) :
    jointLocMeasure f F gHat x =
      (⟪x, (sandwichedJointOp f F gHat).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2 := by rfl

/-- Norm-squared identity `‖(B^α_g)^{1/2} x‖ ^ 2 = η^α_g(x) * ‖x‖ ^ 2`. -/
theorem norm_specLocSqrt_sq {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) (x : EuclideanSpace ℂ n) :
    ‖(specLocSqrt F gHat).toEuclideanLin x‖ ^ 2 = specLocMeasure F gHat x * ‖x‖ ^ 2 := by
  have hH : (specLocSqrt F gHat)ᴴ = specLocSqrt F gHat := (specLocSqrt_isHermitian F gHat).eq
  have hinner :
      ⟪(specLocSqrt F gHat).toEuclideanLin x, (specLocSqrt F gHat).toEuclideanLin x⟫_ℂ =
        ⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ := by
    have h0 := (specLocSqrt F gHat).inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at h0
    rw [h0, Matrix.mul_one, hH, specLocSqrt_mul_self hF hg]
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    simp [hx0]
  · rw [specLocMeasure_def, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast congrArg Complex.re hinner

/-- Multiplicative factorization $\varkappa^\alpha_{f,g}(\mathbf{x}) =
\zeta_f((\mathbf{B}^\alpha_g)^{1/2}\mathbf{x}) \cdot \eta^\alpha_g(\mathbf{x})$ (`Eq. 16`). -/
theorem jointLocMeasure_eq_mul (f : n → ℝ) {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i) (x : EuclideanSpace ℂ n) :
    jointLocMeasure f F gHat x =
      vertexLocMeasure f ((specLocSqrt F gHat).toEuclideanLin x) * specLocMeasure F gHat x := by
  let y := (specLocSqrt F gHat).toEuclideanLin x
  have hH : (specLocSqrt F gHat)ᴴ = specLocSqrt F gHat := (specLocSqrt_isHermitian F gHat).eq
  have hinner :
      ⟪x, (sandwichedJointOp f F gHat).toEuclideanLin x⟫_ℂ =
        ⟪y, (vertexLocOp f).toEuclideanLin y⟫_ℂ := by
    have h0 := ((specLocSqrt F gHat).inner_toEuclideanLin_toEuclideanLin (vertexLocOp f) x).symm
    rwa [hH, ← sandwichedJointOp_def] at h0
  rw [jointLocMeasure_def, vertexLocMeasure_def, congrArg Complex.re hinner,
    norm_specLocSqrt_sq hF hg x]
  by_cases hy : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hy
    have hspec0 : specLocMeasure F gHat x * ‖x‖ ^ 2 = 0 := by
      simpa [y, hy] using (norm_specLocSqrt_sq hF hg x).symm
    rcases mul_eq_zero.mp hspec0 with hs0 | hx0
    · simp [hy0, hs0]
    · simp [hy0, hx0]
  · have hmul_ne : specLocMeasure F gHat x * ‖x‖ ^ 2 ≠ 0 := by
      rw [← norm_specLocSqrt_sq hF hg x]
      exact pow_ne_zero 2 hy
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · dsimp [y]
      rw [div_mul_eq_mul_div, mul_comm _ (specLocMeasure F gHat x),
        mul_div_mul_left _ _ (left_ne_zero_of_mul hmul_ne)]

/-- For a unit signal `‖x‖ = 1`, `jointLocMeasure f F gHat x ≤ sandwichedMaxEig f F gHat`. -/
theorem jointLocMeasure_le_sandwichedMaxEig [Nonempty n] {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) (gHat : n → ℝ) {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    jointLocMeasure f F gHat x ≤ sandwichedMaxEig f F gHat := by
  rw [jointLocMeasure_def, hx, one_pow, div_one, sandwichedMaxEig_eq_l2_opNorm hf]
  have hmem : ⟪x, (sandwichedJointOp f F gHat).toEuclideanLin x⟫_ℂ ∈
      (sandwichedJointOp f F gHat).numericalRange :=
    Matrix.mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩
  exact (Complex.re_le_norm _).trans (norm_le_l2_opNorm_of_mem_numericalRange hmem)

end SandwichedOperator

/-! ### Rotated Joint Localization Operators -/

section RotatedOperator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rotated joint localization operator
$\mathbf{R}^\alpha_{f,g}(\beta) := \cos\beta\,\mathbf{D}_f + \sin\beta\,\mathbf{B}^\alpha_g$. -/
def rotatedJointOp (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) : Matrix n n ℂ :=
  Real.cos β • vertexLocOp f + Real.sin β • specLocOp F gHat

/-- Definitional expansion of `rotatedJointOp`. -/
theorem rotatedJointOp_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    rotatedJointOp f F gHat β =
      Real.cos β • vertexLocOp f + Real.sin β • specLocOp F gHat := by rfl

/-- The rotated operator $\mathbf{R}^\alpha_{f,g}(\beta)$ is Hermitian for every
$\beta \in \mathbb{R}$. -/
theorem rotatedJointOp_isHermitian (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ) :
    (rotatedJointOp f F gHat β).IsHermitian := by
  have h1 : (Real.cos β • vertexLocOp f).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, (vertexLocOp_isHermitian f).eq]
  have h2 : (Real.sin β • specLocOp F gHat).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, (specLocOp_isHermitian F gHat).eq]
  exact h1.add h2

/-- For $\beta \in [0, \pi/2]$ and nonnegative filters `0 ≤ f i`, `0 ≤ gHat i`, the rotated
operator $\mathbf{R}^\alpha_{f,g}(\beta)$ is positive semidefinite. -/
theorem rotatedJointOp_posSemidef {f : n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (F : Matrix n n ℂ) {gHat : n → ℝ} (hg : ∀ i, 0 ≤ gHat i)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) :
    (rotatedJointOp f F gHat β).PosSemidef := by
  have hcos : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩
  have hsin : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc
    ⟨hβ.1, by linarith [hβ.2, Real.pi_pos]⟩
  exact ((vertexLocOp_posSemidef hf).smul hcos).add ((specLocOp_posSemidef F hg).smul hsin)

/-- Operator norm bound `‖R^α_{f,g}(β)‖ ≤ |cos β| + |sin β|` (`Eq. 19`). -/
theorem rotatedJointOp_l2_opNorm_le {f : n → ℝ} (hf : IsNormalizedFilter f)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : IsNormalizedFilter gHat) (β : ℝ) :
    ‖rotatedJointOp f F gHat β‖ ≤ |Real.cos β| + |Real.sin β| := by
  calc
    ‖Real.cos β • vertexLocOp f + Real.sin β • specLocOp F gHat‖
        ≤ ‖Real.cos β • vertexLocOp f‖ + ‖Real.sin β • specLocOp F gHat‖ := norm_add_le _ _
    _ = |Real.cos β| * ‖vertexLocOp f‖ + |Real.sin β| * ‖specLocOp F gHat‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |Real.cos β| + |Real.sin β| := by
          rw [vertexLocOp_l2_opNorm hf, specLocOp_l2_opNorm hF hg, mul_one, mul_one]

/-- Uniform bound `|cos β| + |sin β| ≤ √2` for all `β ∈ ℝ`. -/
theorem abs_cos_add_abs_sin_le_sqrt_two (β : ℝ) :
    |Real.cos β| + |Real.sin β| ≤ Real.sqrt 2 := by
  have hsq : (|Real.cos β| + |Real.sin β|) ^ 2 ≤ 2 := by
    have htrig : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
    have h2ab : 2 * |Real.cos β| * |Real.sin β| ≤ |Real.cos β| ^ 2 + |Real.sin β| ^ 2 :=
      two_mul_le_add_sq _ _
    calc
      (|Real.cos β| + |Real.sin β|) ^ 2
          = |Real.cos β| ^ 2 + |Real.sin β| ^ 2 + 2 * |Real.cos β| * |Real.sin β| := by ring
      _ ≤ 2 * (|Real.cos β| ^ 2 + |Real.sin β| ^ 2) := by linarith
      _ = 2 := by simp [sq_abs, htrig]
  exact Real.le_sqrt_of_sq_le hsq

/-- Uniform norm bound `‖R^α_{f,g}(β)‖ ≤ √2`. -/
theorem rotatedJointOp_l2_opNorm_le_sqrt_two {f : n → ℝ} (hf : IsNormalizedFilter f)
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    {gHat : n → ℝ} (hg : IsNormalizedFilter gHat) (β : ℝ) :
    ‖rotatedJointOp f F gHat β‖ ≤ Real.sqrt 2 :=
  (rotatedJointOp_l2_opNorm_le hf hF hg β).trans (abs_cos_add_abs_sin_le_sqrt_two β)

/-- The directional joint localization measure
$\kappa^\alpha_{f,g}(\beta, \mathbf{x}) :=
\frac{\mathbf{x}^{\mathrm{H}} \mathbf{R}^\alpha_{f,g}(\beta) \mathbf{x}}{\|\mathbf{x}\|_2^2}$. -/
def directionalLocMeasure (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ)
    (x : EuclideanSpace ℂ n) : ℝ :=
  (⟪x, (rotatedJointOp f F gHat β).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2

/-- Definitional expansion of `directionalLocMeasure`. -/
theorem directionalLocMeasure_def (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ)
    (x : EuclideanSpace ℂ n) :
    directionalLocMeasure f F gHat β x =
      (⟪x, (rotatedJointOp f F gHat β).toEuclideanLin x⟫_ℂ).re / ‖x‖ ^ 2 := by rfl

/-- Linear projection identity $\kappa^\alpha_{f,g}(\beta, \mathbf{x}) =
\cos\beta\,\zeta_f(\mathbf{x}) + \sin\beta\,\eta^\alpha_g(\mathbf{x})$ (`Eq. 20`). -/
theorem directionalLocMeasure_eq (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ) (β : ℝ)
    (x : EuclideanSpace ℂ n) :
    directionalLocMeasure f F gHat β x =
      Real.cos β * vertexLocMeasure f x + Real.sin β * specLocMeasure F gHat x := by
  rw [directionalLocMeasure_def, vertexLocMeasure_def, specLocMeasure_def, rotatedJointOp_def]
  have hinner :
      (⟪x, (Real.cos β • vertexLocOp f + Real.sin β • specLocOp F gHat).toEuclideanLin x⟫_ℂ).re =
        Real.cos β * (⟪x, (vertexLocOp f).toEuclideanLin x⟫_ℂ).re +
          Real.sin β * (⟪x, (specLocOp F gHat).toEuclideanLin x⟫_ℂ).re := by
    rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
    have hsmul (c : ℝ) (M : Matrix n n ℂ) :
        (⟪x, (c • M).toEuclideanLin x⟫_ℂ).re = c * (⟪x, M.toEuclideanLin x⟫_ℂ).re := by
      have h1 : (c • M).toEuclideanLin x = (c : ℂ) • M.toEuclideanLin x := by
        ext i
        simp [toLpLin_apply, smul_mulVec, Complex.real_smul]
      rw [h1, inner_smul_right, Complex.re_ofReal_mul]
    rw [hsmul, hsmul]
  rw [hinner]
  ring

/-- At `β = 0`, `directionalLocMeasure` reduces to `vertexLocMeasure`. -/
@[simp]
theorem directionalLocMeasure_zero (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ)
    (x : EuclideanSpace ℂ n) :
    directionalLocMeasure f F gHat 0 x = vertexLocMeasure f x := by
  simp [directionalLocMeasure_eq]

/-- At `β = π / 2`, `directionalLocMeasure` reduces to `specLocMeasure`. -/
@[simp]
theorem directionalLocMeasure_pi_div_two (f : n → ℝ) (F : Matrix n n ℂ) (gHat : n → ℝ)
    (x : EuclideanSpace ℂ n) :
    directionalLocMeasure f F gHat (Real.pi / 2) x = specLocMeasure F gHat x := by
  simp [directionalLocMeasure_eq]

end RotatedOperator

end Papers.arxiv_2607_06574
