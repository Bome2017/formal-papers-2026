module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Hudoba de Badyn, Tyler Summers,
   "Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes", arXiv:2602.03763 (v1),
   https://arxiv.org/abs/2602.03763, DOI: https://doi.org/10.1109/CDC57313.2025.11312795.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_03763.Defs
public import Papers.arxiv_2602_03763.MatrixSpectralSDP

/-!
# Spectral Optimization and Semidefinite Programs for Weighted Hodge Laplacians

Formalization of Section IV.B (Propositions 8 and 9, `sdp-traceinv` and `sdp-mineig`) of Hudoba de
Badyn and Summers (2026), *Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes*
(`arXiv:2602.03763v1`).

As documented in `README.md#formalization-notes`, for fixed positive `k`-level weights `W_k`,
the symmetrically conjugated weighted Hodge Laplacian
`L̃_k = W_k^{1/2} L_k W_k^{-1/2} = W_k^{-1/2} B_{k+1} W_{k+1} B_{k+1}^T W_k^{-1/2} +
  W_k^{1/2} B_k^T W_{k-1}^{-1} B_k W_k^{1/2}`
is symmetric positive semidefinite, similar to `L_k` (sharing its spectrum, smallest nonzero
eigenvalue, and spectral/`W_k`-adjoint pseudoinverse trace `∑_{λ_i ≠ 0} λ_i⁻¹`, and coinciding
with `L_k` whenever `W_k` is constant), and jointly linear in the **inverse lower weights**
`u = w_{k-1}^{-1}` and **upper weights** `v = w_{k+1}`. On this repaired parameterization, both
spectral objectives are convex/concave and admit exact semidefinite programming formulations.

## Main declarations

- `Papers.arxiv_2602_03763.paramSymmHodgeLaplacian`, `paramSymmHodgeLaplacian_add`,
  `paramSymmHodgeLaplacian_smul`, `posSemidef_paramSymmHodgeLaplacian`,
  `ker_paramSymmHodgeLaplacian_eq`:
  affine parametric symmetric Hodge Laplacian in `(u, v) = (w_{k-1}^{-1}, w_{k+1})`.
- `Papers.arxiv_2602_03763.convexOn_tracePseudoInverse_paramSymmHodge`,
  `sdp_tracePseudoInverse_equiv`, `sdp_tracePseudoInverse_upper_equiv`:
  **Proposition 8** (`sdp-traceinv`, repaired).
- `Papers.arxiv_2602_03763.concaveOn_minNonzeroEigenvalue_paramSymmHodge`,
  `sdp_minNonzeroEigenvalue_equiv`, `sdp_minNonzeroEigenvalue_upper_equiv`:
  **Proposition 9** (`sdp-mineig`, repaired).
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder

namespace Papers.arxiv_2602_03763

section ParametricHodgeSDP

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Parametric symmetrically conjugated Hodge Laplacian in positive degree `k = n + 1`, with fixed
positive `k`-level weights `w_mid`, variable inverse lower weights `u = w_n^{-1}`, and variable
upper weights `v = w_{n+2}`. -/
def paramSymmHodgeLaplacian (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ) :
    Matrix (K.RealizationCell (n + 1)) (K.RealizationCell (n + 1)) ℝ :=
  Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹) * incidenceMatrix K (n + 1) *
      Matrix.diagonal v * (incidenceMatrix K (n + 1))ᵀ *
      Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹) +
    Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c)) * (incidenceMatrix K n)ᵀ *
      Matrix.diagonal u * incidenceMatrix K n *
      Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))

/-- Definitional formula for `paramSymmHodgeLaplacian`. -/
theorem paramSymmHodgeLaplacian_def (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ) :
    paramSymmHodgeLaplacian K n w_mid u v =
      Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹) * incidenceMatrix K (n + 1) *
          Matrix.diagonal v * (incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹) +
        Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c)) * (incidenceMatrix K n)ᵀ *
          Matrix.diagonal u * incidenceMatrix K n *
          Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c)) := rfl

/-- Exact agreement with `symmHodgeLaplacian` when `u = w_n^{-1}` and `v = w_{n+2}`. -/
theorem paramSymmHodgeLaplacian_eq_symmHodgeLaplacian (w : ∀ m : ℕ, K.RealizationCell m → ℝ)
    (n : ℕ) :
    paramSymmHodgeLaplacian K n (w (n + 1)) (fun c ↦ (w n c)⁻¹) (w (n + 2)) =
      symmHodgeLaplacian K w (n + 1) := rfl

/-- Joint additivity of `paramSymmHodgeLaplacian` in `(u, v)`. -/
theorem paramSymmHodgeLaplacian_add (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u₁ u₂ : K.RealizationCell n → ℝ) (v₁ v₂ : K.RealizationCell (n + 2) → ℝ) :
    paramSymmHodgeLaplacian K n w_mid (u₁ + u₂) (v₁ + v₂) =
      paramSymmHodgeLaplacian K n w_mid u₁ v₁ + paramSymmHodgeLaplacian K n w_mid u₂ v₂ := by
  have hv_diag : Matrix.diagonal (v₁ + v₂) = Matrix.diagonal v₁ + Matrix.diagonal v₂ := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have hu_diag : Matrix.diagonal (u₁ + u₂) = Matrix.diagonal u₁ + Matrix.diagonal u₂ := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [paramSymmHodgeLaplacian_def, paramSymmHodgeLaplacian_def, paramSymmHodgeLaplacian_def,
    hv_diag, hu_diag]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- Joint scalar homogeneity of `paramSymmHodgeLaplacian` in `(u, v)`. -/
theorem paramSymmHodgeLaplacian_smul (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (a : ℝ) (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ) :
    paramSymmHodgeLaplacian K n w_mid (a • u) (a • v) =
      a • paramSymmHodgeLaplacian K n w_mid u v := by
  simp only [paramSymmHodgeLaplacian_def, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add]

private lemma posSemidef_transpose_mul_diagonal_mul {m p : Type*} [Fintype m] [Finite p]
    [DecidableEq m] (M : Matrix m p ℝ) (d : m → ℝ) (hd : ∀ c, 0 ≤ d c) :
    (Mᵀ * Matrix.diagonal d * M).PosSemidef := by
  have : Fintype p := Fintype.ofFinite p
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  · rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    have h : (M *ᵥ x) c * (d c * (M *ᵥ x) c) = d c * ((M *ᵥ x) c) ^ 2 := by ring
    rw [h]
    exact mul_nonneg (hd c) (sq_nonneg _)

/-- For nonnegative `(u, v)`, `paramSymmHodgeLaplacian K n w_mid u v` is symmetric positive
semidefinite. -/
theorem posSemidef_paramSymmHodgeLaplacian (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    {u : K.RealizationCell n → ℝ} {v : K.RealizationCell (n + 2) → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) :
    (paramSymmHodgeLaplacian K n w_mid u v).PosSemidef := by
  have h1 :
      (Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹) * incidenceMatrix K (n + 1) *
        Matrix.diagonal v * (incidenceMatrix K (n + 1))ᵀ *
        Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)).PosSemidef := by
    have hM := posSemidef_transpose_mul_diagonal_mul ((incidenceMatrix K (n + 1))ᵀ *
        Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) v hv
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hM
  have h2 :
      (Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c)) * (incidenceMatrix K n)ᵀ *
        Matrix.diagonal u * incidenceMatrix K n *
        Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))).PosSemidef := by
    have hM := posSemidef_transpose_mul_diagonal_mul
        (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) u hu
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hM
  exact h1.add h2

/-- Weight-independence of the harmonic kernel: for any strictly positive `(u, v)`, the kernel of
`paramSymmHodgeLaplacian K n w_mid u v` depends only on `K` and `w_mid`. -/
theorem ker_paramSymmHodgeLaplacian_eq (n : ℕ) {w_mid : K.RealizationCell (n + 1) → ℝ}
    {u : K.RealizationCell n → ℝ} {v : K.RealizationCell (n + 2) → ℝ}
    (hu : ∀ c, 0 < u c) (hv : ∀ c, 0 < v c) (x : K.RealizationCell (n + 1) → ℝ) :
    paramSymmHodgeLaplacian K n w_mid u v *ᵥ x = 0 ↔
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0 := by
  let A := incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))
  let C := (incidenceMatrix K (n + 1))ᵀ * Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)
  have hL : paramSymmHodgeLaplacian K n w_mid u v = Cᵀ * Matrix.diagonal v * C +
      Aᵀ * Matrix.diagonal u * A := by
    simp [paramSymmHodgeLaplacian_def, A, C, Matrix.transpose_mul, Matrix.mul_assoc]
  constructor
  · intro hLx
    have hdot : x ⬝ᵥ (paramSymmHodgeLaplacian K n w_mid u v *ᵥ x) = 0 := by
      rw [hLx, dotProduct_zero]
    rw [hL, Matrix.add_mulVec, dotProduct_add] at hdot
    have hqC : x ⬝ᵥ ((Cᵀ * Matrix.diagonal v * C) *ᵥ x) = ∑ c, v c * ((C *ᵥ x) c) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hqA : x ⬝ᵥ ((Aᵀ * Matrix.diagonal u * A) *ᵥ x) = ∑ c, u c * ((A *ᵥ x) c) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hqC, hqA] at hdot
    have hnnC : 0 ≤ ∑ c, v c * ((C *ᵥ x) c) ^ 2 :=
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (hv c).le (sq_nonneg _)
    have hnnA : 0 ≤ ∑ c, u c * ((A *ᵥ x) c) ^ 2 :=
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (hu c).le (sq_nonneg _)
    have hsumC0 : ∑ c, v c * ((C *ᵥ x) c) ^ 2 = 0 := by linarith
    have hsumA0 : ∑ c, u c * ((A *ᵥ x) c) ^ 2 = 0 := by linarith
    have hAx : A *ᵥ x = 0 := by
      ext c
      have hc := (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ ↦ mul_nonneg (hu d).le (sq_nonneg _))).mp hsumA0 c (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left (hu c).ne')
    have hCx : C *ᵥ x = 0 := by
      ext c
      have hc := (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ ↦ mul_nonneg (hv d).le (sq_nonneg _))).mp hsumC0 c (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left (hv c).ne')
    exact ⟨hAx, hCx⟩
  · rintro ⟨hAx, hCx⟩
    have hAx' : A *ᵥ x = 0 := hAx
    have hCx' : C *ᵥ x = 0 := hCx
    rw [hL, Matrix.add_mulVec, ← Matrix.mulVec_mulVec x (Cᵀ * Matrix.diagonal v) C, hCx',
      Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec x (Aᵀ * Matrix.diagonal u) A, hAx',
      Matrix.mulVec_zero]

private lemma paramSymmHodge_mulVec_eq_zero_of_factors (n : ℕ)
    (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ)
    {x : K.RealizationCell (n + 1) → ℝ}
    (hAx : (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0)
    (hCx : ((incidenceMatrix K (n + 1))ᵀ *
      Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0) :
    paramSymmHodgeLaplacian K n w_mid u v *ᵥ x = 0 := by
  let A := incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))
  let C := (incidenceMatrix K (n + 1))ᵀ * Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)
  have hL : paramSymmHodgeLaplacian K n w_mid u v = Cᵀ * Matrix.diagonal v * C +
      Aᵀ * Matrix.diagonal u * A := by
    simp [paramSymmHodgeLaplacian_def, A, C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hAx' : A *ᵥ x = 0 := hAx
  have hCx' : C *ᵥ x = 0 := hCx
  rw [hL, Matrix.add_mulVec, ← Matrix.mulVec_mulVec x (Cᵀ * Matrix.diagonal v) C, hCx',
    Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec x (Aᵀ * Matrix.diagonal u) A, hAx',
    Matrix.mulVec_zero]

private lemma isOrthonormalKernelBasis_of_posDef_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    {K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ}
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0)
    {u : K.RealizationCell n → ℝ} {v : K.RealizationCell (n + 2) → ℝ}
    (hPos : (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef) :
    IsOrthonormalKernelBasis (paramSymmHodgeLaplacian K n w_mid u v) K_ker := by
  let L := paramSymmHodgeLaplacian K n w_mid u v
  refine ⟨hK_orth, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    obtain ⟨hAx, hCx⟩ := hK_sub x hx
    exact paramSymmHodge_mulVec_eq_zero_of_factors K n w_mid u v hAx hCx
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let x₁ := (K_ker * K_kerᵀ) *ᵥ x
    let x₂ := x - x₁
    have hx₁_mem : x₁ ∈ LinearMap.range K_ker.mulVecLin := ⟨K_kerᵀ *ᵥ x, by
      simp [x₁, Matrix.mulVec_mulVec]⟩
    have hLx₁ : L *ᵥ x₁ = 0 := by
      obtain ⟨hAx, hCx⟩ := hK_sub x₁ hx₁_mem
      exact paramSymmHodge_mulVec_eq_zero_of_factors K n w_mid u v hAx hCx
    have hLx₂ : L *ᵥ x₂ = 0 := by
      dsimp [x₂]
      rw [Matrix.mulVec_sub, hx, hLx₁, sub_zero]
    have hPx₂ : (K_ker * K_kerᵀ) *ᵥ x₂ = 0 := by
      dsimp [x₂, x₁]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, kernelProj_mul_self hK_orth, sub_self]
    have hMx₂ : (L + K_ker * K_kerᵀ) *ᵥ x₂ = 0 := by
      rw [Matrix.add_mulVec, hLx₂, hPx₂, add_zero]
    have hx₂0 : x₂ = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hne
      rw [star_trivial, hMx₂, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hx_eq : x = x₁ := sub_eq_zero.mp hx₂0
    rw [hx_eq]
    exact hx₁_mem

/-- **Proposition 8** (`sdp-traceinv`, joint convexity): for fixed `k`-level weights `w_mid` and
orthonormal harmonic kernel basis `K_ker`, the pseudoinverse trace `tr(L̃_k(u, v)^+)` is jointly
convex in the inverse lower weights `u = w_{k-1}^{-1}` and upper weights `v = w_{k+1}` on the
regularized positive-definite domain. -/
theorem convexOn_tracePseudoInverse_paramSymmHodge {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0) :
    ConvexOn ℝ
      {p : (K.RealizationCell n → ℝ) × (K.RealizationCell (n + 2) → ℝ) |
        (∀ c, 0 ≤ p.1 c) ∧ (∀ c, 0 ≤ p.2 c) ∧
          (paramSymmHodgeLaplacian K n w_mid p.1 p.2 + K_ker * K_kerᵀ).PosDef}
      (fun p ↦ (paramSymmHodgeLaplacian K n w_mid p.1 p.2).hermitianPseudoInverse.trace) := by
  let D := {p : (K.RealizationCell n → ℝ) × (K.RealizationCell (n + 2) → ℝ) |
    (∀ c, 0 ≤ p.1 c) ∧ (∀ c, 0 ≤ p.2 c) ∧
      (paramSymmHodgeLaplacian K n w_mid p.1 p.2 + K_ker * K_kerᵀ).PosDef}
  have hconvD : Convex ℝ D := by
    rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁, hP₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂, hP₂⟩ a b ha hb hab
    refine ⟨fun c ↦ add_nonneg (mul_nonneg ha (hu₁ c)) (mul_nonneg hb (hu₂ c)),
      fun c ↦ add_nonneg (mul_nonneg ha (hv₁ c)) (mul_nonneg hb (hv₂ c)), ?_⟩
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hlin :
        paramSymmHodgeLaplacian K n w_mid (a • u₁ + b • u₂) (a • v₁ + b • v₂) + K_ker * K_kerᵀ =
          a • (paramSymmHodgeLaplacian K n w_mid u₁ v₁ + K_ker * K_kerᵀ) +
            b • (paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ) := by
      rw [paramSymmHodgeLaplacian_add, paramSymmHodgeLaplacian_smul, paramSymmHodgeLaplacian_smul,
        smul_add, smul_add]
      have hK_eq : a • (K_ker * K_kerᵀ) + b • (K_ker * K_kerᵀ) = K_ker * K_kerᵀ := by
        rw [← add_smul, hab, one_smul]
      calc
        a • paramSymmHodgeLaplacian K n w_mid u₁ v₁ +
            b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ
          = a • paramSymmHodgeLaplacian K n w_mid u₁ v₁ +
              b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ +
              (a • (K_ker * K_kerᵀ) + b • (K_ker * K_kerᵀ)) := by rw [hK_eq]
        _ = (a • paramSymmHodgeLaplacian K n w_mid u₁ v₁ + a • (K_ker * K_kerᵀ)) +
              (b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ + b • (K_ker * K_kerᵀ)) := by abel
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_smul, one_smul, zero_add]
      exact hP₂
    · exact (hP₁.smul ha_pos).add_posSemidef (hP₂.posSemidef.smul hb)
  refine ⟨hconvD, ?_⟩
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁, hP₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂, hP₂⟩ a b ha hb hab
  have hmem := hconvD ⟨hu₁, hv₁, hP₁⟩ ⟨hu₂, hv₂, hP₂⟩ ha hb hab
  have hK₁ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hP₁
  have hK₂ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hP₂
  have hK₁₂ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hmem.2.2
  have hmem1 : ∀ c, 0 ≤ (a • u₁ + b • u₂) c := hmem.1
  have hmem2 : ∀ c, 0 ≤ (a • v₁ + b • v₂) c := hmem.2.1
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hK₁₂ ⊢
  rw [trace_hermitianPseudoInverse_eq_sub_card
      (posSemidef_paramSymmHodgeLaplacian K n w_mid hmem1 hmem2) hK₁₂,
    trace_hermitianPseudoInverse_eq_sub_card
      (posSemidef_paramSymmHodgeLaplacian K n w_mid hu₁ hv₁) hK₁,
    trace_hermitianPseudoInverse_eq_sub_card
      (posSemidef_paramSymmHodgeLaplacian K n w_mid hu₂ hv₂) hK₂]
  have hlin :
      paramSymmHodgeLaplacian K n w_mid (a • u₁ + b • u₂) (a • v₁ + b • v₂) + K_ker * K_kerᵀ =
        (1 - b) • (paramSymmHodgeLaplacian K n w_mid u₁ v₁ + K_ker * K_kerᵀ) +
          b • (paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ) := by
    obtain rfl : a = 1 - b := by linarith
    rw [paramSymmHodgeLaplacian_add, paramSymmHodgeLaplacian_smul, paramSymmHodgeLaplacian_smul,
      smul_add, smul_add]
    have hK_eq : (1 - b) • (K_ker * K_kerᵀ) + b • (K_ker * K_kerᵀ) = K_ker * K_kerᵀ := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc
      (1 - b) • paramSymmHodgeLaplacian K n w_mid u₁ v₁ +
          b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ
        = (1 - b) • paramSymmHodgeLaplacian K n w_mid u₁ v₁ +
            b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ +
            ((1 - b) • (K_ker * K_kerᵀ) + b • (K_ker * K_kerᵀ)) := by rw [hK_eq]
      _ = ((1 - b) • paramSymmHodgeLaplacian K n w_mid u₁ v₁ + (1 - b) • (K_ker * K_kerᵀ)) +
            (b • paramSymmHodgeLaplacian K n w_mid u₂ v₂ + b • (K_ker * K_kerᵀ)) := by abel
  have hinv_le :
      ((1 - b) • (paramSymmHodgeLaplacian K n w_mid u₁ v₁ + K_ker * K_kerᵀ) +
        b • (paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ))⁻¹ ≤
        (1 - b) • (paramSymmHodgeLaplacian K n w_mid u₁ v₁ + K_ker * K_kerᵀ)⁻¹ +
          b • (paramSymmHodgeLaplacian K n w_mid u₂ v₂ + K_ker * K_kerᵀ)⁻¹ :=
    hP₁.inv_one_sub_smul_add_smul_le hP₂ ⟨hb, by linarith⟩
  have htr_le := trace_le_trace_of_le hinv_le
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr_le
  rw [hlin]
  obtain rfl : a = 1 - b := by linarith
  simp only [smul_eq_mul]
  linarith

/-- **Proposition 8** (`sdp-traceinv`, exact global SDP equivalence): minimizing `tr(Y)` over
the semidefinite program in `(u, v, Y)` (with inverse lower weights `u ≥ 0, ∑ u = 1`, upper
weights `v ≥ 0, ∑ v = 1`, and the Schur-complement LMI) has the exact same optimal value as
minimizing `tr(L̃_k(u, v)^+) + card κ` over the feasible weights. -/
theorem sdp_tracePseudoInverse_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0) :
    sInf {r : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ)
      (Y : Matrix (K.RealizationCell (n + 1)) (K.RealizationCell (n + 1)) ℝ),
      (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
      (Matrix.fromBlocks
        (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ) 1 1 Y).PosSemidef ∧
      r = Y.trace} =
    sInf {r : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ),
      (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef ∧
      r = (paramSymmHodgeLaplacian K n w_mid u v).hermitianPseudoInverse.trace +
        (Fintype.card κ : ℝ)} := by
  let S₁ := {r : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ)
    (Y : Matrix (K.RealizationCell (n + 1)) (K.RealizationCell (n + 1)) ℝ),
    (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
    (Matrix.fromBlocks
      (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ) 1 1 Y).PosSemidef ∧
    r = Y.trace}
  let S₂ := {r : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ),
    (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef ∧
    r = (paramSymmHodgeLaplacian K n w_mid u v).hermitianPseudoInverse.trace +
      (Fintype.card κ : ℝ)}
  change sInf S₁ = sInf S₂
  by_cases hne₂ : S₂.Nonempty
  · have hbdd₂ : BddBelow S₂ := by
      refine ⟨0, ?_⟩
      rintro r ⟨u, v, hu, hv, -, -, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      rw [trace_hermitianPseudoInverse_eq_sub_card hL hK, sub_add_cancel]
      exact posSemidef_trace_nonneg hPos.inv.posSemidef
    have hsub : S₂ ⊆ S₁ := by
      rintro r ⟨u, v, hu, hv, hsu, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      obtain ⟨Y, hY, htr⟩ := (isLeast_trace_sdp_of_posDef hL hK).1
      exact ⟨u, v, Y, hu, hv, hsu, hsv, hY, htr⟩
    have hne₁ : S₁.Nonempty := hne₂.mono hsub
    have hlb : ∀ r ∈ S₁, sInf S₂ ≤ r := by
      rintro r ⟨u, v, Y, hu, hv, hsu, hsv, hBlock, rfl⟩
      have hPos := posDef_of_posSemidef_fromBlocks_one hBlock
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hle_pt := (isLeast_trace_sdp_of_posDef hL hK).2 ⟨Y, hBlock, rfl⟩
      exact le_trans (csInf_le hbdd₂ ⟨u, v, hu, hv, hsu, hsv, hPos, rfl⟩) hle_pt
    exact le_antisymm (csInf_le_csInf ⟨sInf S₂, hlb⟩ hne₂ hsub) (le_csInf hne₁ hlb)
  · have hne₁ : ¬ S₁.Nonempty := by
      rintro ⟨r, u, v, Y, hu, hv, hsu, hsv, hBlock, -⟩
      exact hne₂ ⟨_, u, v, hu, hv, hsu, hsv, posDef_of_posSemidef_fromBlocks_one hBlock, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₁ hne₂
    rw [hne₁, hne₂]

/-- **Proposition 8** (`sdp-traceinv`, fixed lower weights specialization matching Section V):
for fixed positive lower weights `u₀` (e.g. `u₀ = 1`) and `k`-level weights `w_mid`, minimizing
`tr(L̃_k(u₀, v)^+)` over upper weights `v ≥ 0, ∑ v = 1` equals the Schur-complement SDP. -/
theorem sdp_tracePseudoInverse_upper_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u₀ : K.RealizationCell n → ℝ) (hu₀ : ∀ c, 0 ≤ u₀ c)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0) :
    sInf {r : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ)
      (Y : Matrix (K.RealizationCell (n + 1)) (K.RealizationCell (n + 1)) ℝ),
      (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
      (Matrix.fromBlocks
        (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ) 1 1 Y).PosSemidef ∧
      r = Y.trace} =
    sInf {r : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ),
      (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ).PosDef ∧
      r = (paramSymmHodgeLaplacian K n w_mid u₀ v).hermitianPseudoInverse.trace +
        (Fintype.card κ : ℝ)} := by
  let S₁ := {r : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ)
    (Y : Matrix (K.RealizationCell (n + 1)) (K.RealizationCell (n + 1)) ℝ),
    (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
    (Matrix.fromBlocks
      (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ) 1 1 Y).PosSemidef ∧
    r = Y.trace}
  let S₂ := {r : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ),
    (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ).PosDef ∧
    r = (paramSymmHodgeLaplacian K n w_mid u₀ v).hermitianPseudoInverse.trace +
      (Fintype.card κ : ℝ)}
  change sInf S₁ = sInf S₂
  by_cases hne₂ : S₂.Nonempty
  · have hbdd₂ : BddBelow S₂ := by
      refine ⟨0, ?_⟩
      rintro r ⟨v, hv, -, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      rw [trace_hermitianPseudoInverse_eq_sub_card hL hK, sub_add_cancel]
      exact posSemidef_trace_nonneg hPos.inv.posSemidef
    have hsub : S₂ ⊆ S₁ := by
      rintro r ⟨v, hv, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      obtain ⟨Y, hY, htr⟩ := (isLeast_trace_sdp_of_posDef hL hK).1
      exact ⟨v, Y, hv, hsv, hY, htr⟩
    have hne₁ : S₁.Nonempty := hne₂.mono hsub
    have hlb : ∀ r ∈ S₁, sInf S₂ ≤ r := by
      rintro r ⟨v, Y, hv, hsv, hBlock, rfl⟩
      have hPos := posDef_of_posSemidef_fromBlocks_one hBlock
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hle_pt := (isLeast_trace_sdp_of_posDef hL hK).2 ⟨Y, hBlock, rfl⟩
      exact le_trans (csInf_le hbdd₂ ⟨v, hv, hsv, hPos, rfl⟩) hle_pt
    exact le_antisymm (csInf_le_csInf ⟨sInf S₂, hlb⟩ hne₂ hsub) (le_csInf hne₁ hlb)
  · have hne₁ : ¬ S₁.Nonempty := by
      rintro ⟨r, v, Y, hv, hsv, hBlock, -⟩
      exact hne₂ ⟨_, v, hv, hsv, posDef_of_posSemidef_fromBlocks_one hBlock, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₁ hne₂
    rw [hne₁, hne₂]

private lemma paramSymmHodge_ne_zero_of_nonharmonic {κ : Type*} [Fintype κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    {K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ}
    {x₀ : K.RealizationCell (n + 1) → ℝ} (hx₀ : x₀ ⬝ᵥ x₀ = 1) (hx₀K : K_kerᵀ *ᵥ x₀ = 0)
    {u : K.RealizationCell n → ℝ} {v : K.RealizationCell (n + 2) → ℝ}
    (hPos : (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef) :
    paramSymmHodgeLaplacian K n w_mid u v ≠ 0 := by
  intro h0
  have hx₀ne : x₀ ≠ 0 := by
    intro hz
    rw [hz, dotProduct_zero] at hx₀
    exact zero_ne_one hx₀
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hx₀ne
  rw [star_trivial, h0, zero_add, ← Matrix.mulVec_mulVec, hx₀K, Matrix.mulVec_zero,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Proposition 9** (`sdp-mineig`, joint concavity): for fixed `k`-level weights `w_mid` and
orthonormal harmonic kernel basis `K_ker` with nontrivial non-harmonic complement,
`λ_min^+(L̃_k(u, v))` is jointly concave in `(u, v) = (w_{k-1}^{-1}, w_{k+1})`. -/
theorem concaveOn_minNonzeroEigenvalue_paramSymmHodge {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0)
    (hnonharm : ∃ x₀ : K.RealizationCell (n + 1) → ℝ, x₀ ⬝ᵥ x₀ = 1 ∧ K_kerᵀ *ᵥ x₀ = 0) :
    ConcaveOn ℝ
      {p : (K.RealizationCell n → ℝ) × (K.RealizationCell (n + 2) → ℝ) |
        (∀ c, 0 ≤ p.1 c) ∧ (∀ c, 0 ≤ p.2 c) ∧
          (paramSymmHodgeLaplacian K n w_mid p.1 p.2 + K_ker * K_kerᵀ).PosDef}
      (fun p ↦ minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid p.1 p.2)) := by
  let D := {p : (K.RealizationCell n → ℝ) × (K.RealizationCell (n + 2) → ℝ) |
    (∀ c, 0 ≤ p.1 c) ∧ (∀ c, 0 ≤ p.2 c) ∧
      (paramSymmHodgeLaplacian K n w_mid p.1 p.2 + K_ker * K_kerᵀ).PosDef}
  have hconvD : Convex ℝ D :=
    (convexOn_tracePseudoInverse_paramSymmHodge K n w_mid K_ker hK_orth hK_sub).1
  refine ⟨hconvD, ?_⟩
  rcases hnonharm with ⟨x₀, hx₀, hx₀K⟩
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁, hP₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂, hP₂⟩ a b ha hb hab
  have hmem := hconvD ⟨hu₁, hv₁, hP₁⟩ ⟨hu₂, hv₂, hP₂⟩ ha hb hab
  have hL₁ := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₁ hv₁
  have hL₂ := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₂ hv₂
  have hL₁₂ := posSemidef_paramSymmHodgeLaplacian K n w_mid hmem.1 hmem.2.1
  have hK₁ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hP₁
  have hK₂ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hP₂
  have hK₁₂ := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hmem.2.2
  have hne₁ := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hP₁
  have hne₂ := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hP₂
  have hne₁₂ := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hmem.2.2
  obtain ⟨β₁, hβ₁⟩ := (isGreatest_mineig_sdp_of_posSemidef hL₁ hne₁ hK₁).1
  obtain ⟨β₂, hβ₂⟩ := (isGreatest_mineig_sdp_of_posSemidef hL₂ hne₂ hK₂).1
  have hcomb :
      (paramSymmHodgeLaplacian K n w_mid (a • u₁ + b • u₂) (a • v₁ + b • v₂) +
        (a * β₁ + b * β₂) • (K_ker * K_kerᵀ) -
        (a * minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₁ v₁) +
          b * minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₂ v₂)) •
          (1 : Matrix _ _ ℝ)).PosSemidef := by
    have heq :
        paramSymmHodgeLaplacian K n w_mid (a • u₁ + b • u₂) (a • v₁ + b • v₂) +
          (a * β₁ + b * β₂) • (K_ker * K_kerᵀ) -
          (a * minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₁ v₁) +
            b * minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₂ v₂)) •
            (1 : Matrix _ _ ℝ) =
        a • (paramSymmHodgeLaplacian K n w_mid u₁ v₁ + β₁ • (K_ker * K_kerᵀ) -
              minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₁ v₁) •
                (1 : Matrix _ _ ℝ)) +
          b • (paramSymmHodgeLaplacian K n w_mid u₂ v₂ + β₂ • (K_ker * K_kerᵀ) -
              minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₂ v₂) •
                (1 : Matrix _ _ ℝ)) := by
      rw [paramSymmHodgeLaplacian_add, paramSymmHodgeLaplacian_smul, paramSymmHodgeLaplacian_smul,
        add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul, smul_sub, smul_sub,
        smul_add, smul_add]
      abel
    rw [heq]
    exact (hβ₁.smul ha).add (hβ₂.smul hb)
  have hle := (isGreatest_mineig_sdp_of_posSemidef hL₁₂ hne₁₂ hK₁₂).2 ⟨a * β₁ + b * β₂, hcomb⟩
  simpa [smul_eq_mul] using hle

private lemma posDef_add_kernelProj_of_lmi_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    {K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ}
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0)
    {u : K.RealizationCell n → ℝ} {v : K.RealizationCell (n + 2) → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) {β γ : ℝ} (hγ : 0 < γ)
    (hβ : (paramSymmHodgeLaplacian K n w_mid u v + β • (K_ker * K_kerᵀ) -
      γ • (1 : Matrix _ _ ℝ)).PosSemidef) :
    (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef := by
  let L := paramSymmHodgeLaplacian K n w_mid u v
  have hL : L.PosSemidef := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
  have hP : (K_ker * K_kerᵀ).PosSemidef := kernelProj_posSemidef K_ker
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hL.add hP).1, fun x hx ↦ ?_⟩
  let x₁ := (K_ker * K_kerᵀ) *ᵥ x
  let x₂ := x - x₁
  have hx₁_mem : x₁ ∈ LinearMap.range K_ker.mulVecLin := ⟨K_kerᵀ *ᵥ x, by
    simp [x₁, Matrix.mulVec_mulVec]⟩
  have hLx₁ : L *ᵥ x₁ = 0 := by
    obtain ⟨hAx, hCx⟩ := hK_sub x₁ hx₁_mem
    exact paramSymmHodge_mulVec_eq_zero_of_factors K n w_mid u v hAx hCx
  have hPx₁ : (K_ker * K_kerᵀ) *ᵥ x₁ = x₁ := by
    dsimp [x₁]
    rw [Matrix.mulVec_mulVec, kernelProj_mul_self hK_orth]
  have hPx₂ : (K_ker * K_kerᵀ) *ᵥ x₂ = 0 := by
    dsimp [x₂]
    rw [Matrix.mulVec_sub, hPx₁, sub_self]
  have hx_split : x = x₁ + x₂ := by simp [x₂]
  have hL_symm : Lᵀ = L := by simpa [Matrix.IsHermitian] using hL.1
  have hP_symm : (K_ker * K_kerᵀ)ᵀ = K_ker * K_kerᵀ := by
    simp [Matrix.transpose_mul]
  have hxL : x ⬝ᵥ (L *ᵥ x) = x₂ ⬝ᵥ (L *ᵥ x₂) := by
    conv_lhs => rw [hx_split]
    rw [Matrix.mulVec_add, hLx₁, zero_add, add_dotProduct]
    have hcross : x₁ ⬝ᵥ (L *ᵥ x₂) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← hL_symm, Matrix.vecMul_transpose, hLx₁, zero_dotProduct]
    rw [hcross, zero_add]
  have hxP : x ⬝ᵥ ((K_ker * K_kerᵀ) *ᵥ x) = x₁ ⬝ᵥ x₁ := by
    conv_lhs => rw [hx_split]
    rw [Matrix.mulVec_add, hPx₁, hPx₂, add_zero, add_dotProduct]
    have hcross : x₂ ⬝ᵥ x₁ = 0 := by
      have h0 : x₂ ⬝ᵥ ((K_ker * K_kerᵀ) *ᵥ x₁) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← hP_symm, Matrix.vecMul_transpose, hPx₂, zero_dotProduct]
      simpa [hPx₁] using h0
    rw [hcross, add_zero]
  have hlmi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hβ).2 x₂
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hPx₂, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hlmi
  have hq : x ⬝ᵥ ((L + K_ker * K_kerᵀ) *ᵥ x) = x₂ ⬝ᵥ (L *ᵥ x₂) + x₁ ⬝ᵥ x₁ := by
    rw [Matrix.add_mulVec, dotProduct_add, hxL, hxP]
  have h1nn : 0 ≤ x₁ ⬝ᵥ x₁ := Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (x₁ c)
  have h2nn : 0 ≤ x₂ ⬝ᵥ x₂ := Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (x₂ c)
  have hpos_sum : 0 < γ * (x₂ ⬝ᵥ x₂) + x₁ ⬝ᵥ x₁ := by
    by_cases hx₁0 : x₁ = 0
    · have hx₂0 : x₂ ≠ 0 := by
        intro h2; exact hx (by rw [hx_split, hx₁0, h2, add_zero])
      have h2pos : 0 < x₂ ⬝ᵥ x₂ := by
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hx₂0
        have hcpos : 0 < x₂ c * x₂ c := mul_self_pos.mpr hc
        exact lt_of_lt_of_le hcpos
          (Finset.single_le_sum (fun d _ ↦ mul_self_nonneg (x₂ d)) (Finset.mem_univ c))
      nlinarith
    · have h1pos : 0 < x₁ ⬝ᵥ x₁ := by
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hx₁0
        have hcpos : 0 < x₁ c * x₁ c := mul_self_pos.mpr hc
        exact lt_of_lt_of_le hcpos
          (Finset.single_le_sum (fun d _ ↦ mul_self_nonneg (x₁ d)) (Finset.mem_univ c))
      nlinarith
  simpa [star_trivial] using (by linarith : 0 < x ⬝ᵥ ((L + K_ker * K_kerᵀ) *ᵥ x))

/-- **Proposition 9** (`sdp-mineig`, exact global SDP equivalence): maximizing `γ` over
`(u, v, γ, β)` subject to simplex constraints and `γ I ⪯ L̃_k(u, v) + β K_ker K_kerᵀ` has the
exact same optimal value as maximizing `λ_min^+(L̃_k(u, v))` over the regularized positive-definite
simplex of weights. -/
theorem sdp_minNonzeroEigenvalue_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0)
    (hnonharm : ∃ x₀ : K.RealizationCell (n + 1) → ℝ, x₀ ⬝ᵥ x₀ = 1 ∧ K_kerᵀ *ᵥ x₀ = 0) :
    sSup {γ : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ) (β : ℝ),
      (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u v + β • (K_ker * K_kerᵀ) -
        γ • (1 : Matrix _ _ ℝ)).PosSemidef} =
    sSup {γ : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ),
      (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef ∧
      γ = minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u v)} := by
  rcases hnonharm with ⟨x₀, hx₀, hx₀K⟩
  let S₁ := {γ : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ) (β : ℝ),
    (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u v + β • (K_ker * K_kerᵀ) -
      γ • (1 : Matrix _ _ ℝ)).PosSemidef}
  let S₂ := {γ : ℝ | ∃ (u : K.RealizationCell n → ℝ) (v : K.RealizationCell (n + 2) → ℝ),
    (∀ c, 0 ≤ u c) ∧ (∀ c, 0 ≤ v c) ∧ ∑ c, u c = 1 ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u v + K_ker * K_kerᵀ).PosDef ∧
    γ = minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u v)}
  change sSup S₁ = sSup S₂
  by_cases hne₂ : S₂.Nonempty
  · have hsub : S₂ ⊆ S₁ := by
      rintro γ ⟨u, v, hu, hv, hsu, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
      obtain ⟨β, hβ⟩ := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).1
      exact ⟨u, v, β, hu, hv, hsu, hsv, hβ⟩
    have hbdd₂ : BddAbove S₂ := by
      let A := incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))
      let C := (incidenceMatrix K (n + 1))ᵀ * Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)
      let M : ℝ := (∑ c, ((C *ᵥ x₀) c) ^ 2) + (∑ c, ((A *ᵥ x₀) c) ^ 2)
      refine ⟨M, ?_⟩
      rintro γ ⟨u, v, hu, hv, hsu, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
      obtain ⟨β, hβ⟩ := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).1
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hβ).2 x₀
      have hPx₀ : (K_ker * K_kerᵀ) *ᵥ x₀ = 0 := by
        rw [← Matrix.mulVec_mulVec, hx₀K, Matrix.mulVec_zero]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hPx₀, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hx₀, mul_one] at h2
      have hq : x₀ ⬝ᵥ (paramSymmHodgeLaplacian K n w_mid u v *ᵥ x₀) ≤ M := by
        have hL_eq : paramSymmHodgeLaplacian K n w_mid u v =
            Cᵀ * Matrix.diagonal v * C + Aᵀ * Matrix.diagonal u * A := by
          simp [paramSymmHodgeLaplacian_def, A, C, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hL_eq, Matrix.add_mulVec, dotProduct_add]
        have hqC : x₀ ⬝ᵥ ((Cᵀ * Matrix.diagonal v * C) *ᵥ x₀) =
            ∑ c, v c * ((C *ᵥ x₀) c) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        have hqA : x₀ ⬝ᵥ ((Aᵀ * Matrix.diagonal u * A) *ᵥ x₀) =
            ∑ c, u c * ((A *ᵥ x₀) c) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hqC, hqA]
        have hv1 : ∀ c, v c ≤ 1 := fun c ↦ by
          rw [← hsv]
          exact Finset.single_le_sum (fun d _ ↦ hv d) (Finset.mem_univ c)
        have hu1 : ∀ c, u c ≤ 1 := fun c ↦ by
          rw [← hsu]
          exact Finset.single_le_sum (fun d _ ↦ hu d) (Finset.mem_univ c)
        have hleC : ∑ c, v c * ((C *ᵥ x₀) c) ^ 2 ≤ ∑ c, ((C *ᵥ x₀) c) ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ by nlinarith [hv1 c, sq_nonneg ((C *ᵥ x₀) c)]
        have hleA : ∑ c, u c * ((A *ᵥ x₀) c) ^ 2 ≤ ∑ c, ((A *ᵥ x₀) c) ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ by nlinarith [hu1 c, sq_nonneg ((A *ᵥ x₀) c)]
        dsimp [M]
        linarith
      linarith
    have hsSup₂_nonneg : 0 ≤ sSup S₂ := by
      rcases hne₂ with ⟨γ₀, u₀, v₀, hu₀, hv₀, hsu₀, hsv₀, hPos₀, rfl⟩
      have hL₀ := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv₀
      have hne₀ := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos₀
      exact le_trans (minNonzeroEigenvalue_pos hL₀ hne₀).le
        (le_csSup hbdd₂ ⟨u₀, v₀, hu₀, hv₀, hsu₀, hsv₀, hPos₀, rfl⟩)
    have hne₁ : S₁.Nonempty := hne₂.mono hsub
    have hub : ∀ γ ∈ S₁, γ ≤ sSup S₂ := by
      rintro γ ⟨u, v, β, hu, hv, hsu, hsv, hβ⟩
      by_cases hγ : 0 < γ
      · have hPos := posDef_add_kernelProj_of_lmi_pos K n w_mid hK_orth hK_sub hu hv hγ hβ
        have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu hv
        have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
        have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
        have hle_pt := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).2 ⟨β, hβ⟩
        exact le_trans hle_pt (le_csSup hbdd₂ ⟨u, v, hu, hv, hsu, hsv, hPos, rfl⟩)
      · exact le_trans (not_lt.mp hγ) hsSup₂_nonneg
    exact le_antisymm (csSup_le hne₁ hub) (csSup_le_csSup ⟨sSup S₂, hub⟩ hne₂ hsub)
  · have hle0 : ∀ γ ∈ S₁, γ ≤ 0 := by
      rintro γ ⟨u, v, β, hu, hv, hsu, hsv, hβ⟩
      by_contra hlt
      have hγ : 0 < γ := not_le.mp hlt
      have hPos := posDef_add_kernelProj_of_lmi_pos K n w_mid hK_orth hK_sub hu hv hγ hβ
      exact hne₂ ⟨_, u, v, hu, hv, hsu, hsv, hPos, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₂
    rw [hne₂, Real.sSup_empty]
    by_cases hne₁ : S₁.Nonempty
    · rcases hne₁ with ⟨γ₀, u₀, v₀, β₀, hu₀, hv₀, hsu₀, hsv₀, _⟩
      have h0_mem : (0 : ℝ) ∈ S₁ := by
        refine ⟨u₀, v₀, 0, hu₀, hv₀, hsu₀, hsv₀, ?_⟩
        simpa using posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv₀
      exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hle0) (le_csSup ⟨0, hle0⟩ h0_mem)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]

/-- **Proposition 9** (`sdp-mineig`, fixed lower weights specialization matching Section V):
for fixed lower weights `u₀ ≥ 0` and `k`-level weights `w_mid`, maximizing
`λ_min^+(L̃_k(u₀, v))` over upper weights `v ≥ 0, ∑ v = 1` is equivalent to the SDP
`γ I ⪯ L̃_k(u₀, v) + β K_ker K_kerᵀ`. -/
theorem sdp_minNonzeroEigenvalue_upper_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (w_mid : K.RealizationCell (n + 1) → ℝ)
    (u₀ : K.RealizationCell n → ℝ) (hu₀ : ∀ c, 0 ≤ u₀ c)
    (K_ker : Matrix (K.RealizationCell (n + 1)) κ ℝ)
    (hK_orth : K_kerᵀ * K_ker = 1)
    (hK_sub : ∀ x ∈ LinearMap.range K_ker.mulVecLin,
      (incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))) *ᵥ x = 0 ∧
        ((incidenceMatrix K (n + 1))ᵀ *
          Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)) *ᵥ x = 0)
    (hnonharm : ∃ x₀ : K.RealizationCell (n + 1) → ℝ, x₀ ⬝ᵥ x₀ = 1 ∧ K_kerᵀ *ᵥ x₀ = 0) :
    sSup {γ : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ) (β : ℝ),
      (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u₀ v + β • (K_ker * K_kerᵀ) -
        γ • (1 : Matrix _ _ ℝ)).PosSemidef} =
    sSup {γ : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ),
      (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
      (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ).PosDef ∧
      γ = minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₀ v)} := by
  rcases hnonharm with ⟨x₀, hx₀, hx₀K⟩
  let S₁ := {γ : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ) (β : ℝ),
    (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u₀ v + β • (K_ker * K_kerᵀ) -
      γ • (1 : Matrix _ _ ℝ)).PosSemidef}
  let S₂ := {γ : ℝ | ∃ (v : K.RealizationCell (n + 2) → ℝ),
    (∀ c, 0 ≤ v c) ∧ ∑ c, v c = 1 ∧
    (paramSymmHodgeLaplacian K n w_mid u₀ v + K_ker * K_kerᵀ).PosDef ∧
    γ = minNonzeroEigenvalue (paramSymmHodgeLaplacian K n w_mid u₀ v)}
  change sSup S₁ = sSup S₂
  by_cases hne₂ : S₂.Nonempty
  · have hsub : S₂ ⊆ S₁ := by
      rintro γ ⟨v, hv, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
      obtain ⟨β, hβ⟩ := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).1
      exact ⟨v, β, hv, hsv, hβ⟩
    have hbdd₂ : BddAbove S₂ := by
      let A := incidenceMatrix K n * Matrix.diagonal (fun c ↦ Real.sqrt (w_mid c))
      let C := (incidenceMatrix K (n + 1))ᵀ * Matrix.diagonal (fun c ↦ (Real.sqrt (w_mid c))⁻¹)
      let M : ℝ := (∑ c, ((C *ᵥ x₀) c) ^ 2) + (∑ c, u₀ c * ((A *ᵥ x₀) c) ^ 2)
      refine ⟨M, ?_⟩
      rintro γ ⟨v, hv, hsv, hPos, rfl⟩
      have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
      have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
      have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
      obtain ⟨β, hβ⟩ := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).1
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hβ).2 x₀
      have hPx₀ : (K_ker * K_kerᵀ) *ᵥ x₀ = 0 := by
        rw [← Matrix.mulVec_mulVec, hx₀K, Matrix.mulVec_zero]
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hPx₀, smul_zero, add_zero, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hx₀, mul_one] at h2
      have hq : x₀ ⬝ᵥ (paramSymmHodgeLaplacian K n w_mid u₀ v *ᵥ x₀) ≤ M := by
        have hL_eq : paramSymmHodgeLaplacian K n w_mid u₀ v =
            Cᵀ * Matrix.diagonal v * C + Aᵀ * Matrix.diagonal u₀ * A := by
          simp [paramSymmHodgeLaplacian_def, A, C, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hL_eq, Matrix.add_mulVec, dotProduct_add]
        have hqC : x₀ ⬝ᵥ ((Cᵀ * Matrix.diagonal v * C) *ᵥ x₀) =
            ∑ c, v c * ((C *ᵥ x₀) c) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        have hqA : x₀ ⬝ᵥ ((Aᵀ * Matrix.diagonal u₀ * A) *ᵥ x₀) =
            ∑ c, u₀ c * ((A *ᵥ x₀) c) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hqC, hqA]
        have hv1 : ∀ c, v c ≤ 1 := fun c ↦ by
          rw [← hsv]
          exact Finset.single_le_sum (fun d _ ↦ hv d) (Finset.mem_univ c)
        have hleC : ∑ c, v c * ((C *ᵥ x₀) c) ^ 2 ≤ ∑ c, ((C *ᵥ x₀) c) ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ by nlinarith [hv1 c, sq_nonneg ((C *ᵥ x₀) c)]
        dsimp [M]
        linarith
      linarith
    have hsSup₂_nonneg : 0 ≤ sSup S₂ := by
      rcases hne₂ with ⟨γ₀, v₀, hv₀, hsv₀, hPos₀, rfl⟩
      have hL₀ := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv₀
      have hne₀ := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos₀
      exact le_trans (minNonzeroEigenvalue_pos hL₀ hne₀).le
        (le_csSup hbdd₂ ⟨v₀, hv₀, hsv₀, hPos₀, rfl⟩)
    have hne₁ : S₁.Nonempty := hne₂.mono hsub
    have hub : ∀ γ ∈ S₁, γ ≤ sSup S₂ := by
      rintro γ ⟨v, β, hv, hsv, hβ⟩
      by_cases hγ : 0 < γ
      · have hPos := posDef_add_kernelProj_of_lmi_pos K n w_mid hK_orth hK_sub hu₀ hv hγ hβ
        have hL := posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv
        have hK := isOrthonormalKernelBasis_of_posDef_add K n w_mid hK_orth hK_sub hPos
        have hne := paramSymmHodge_ne_zero_of_nonharmonic K n w_mid hx₀ hx₀K hPos
        have hle_pt := (isGreatest_mineig_sdp_of_posSemidef hL hne hK).2 ⟨β, hβ⟩
        exact le_trans hle_pt (le_csSup hbdd₂ ⟨v, hv, hsv, hPos, rfl⟩)
      · exact le_trans (not_lt.mp hγ) hsSup₂_nonneg
    exact le_antisymm (csSup_le hne₁ hub) (csSup_le_csSup ⟨sSup S₂, hub⟩ hne₂ hsub)
  · have hle0 : ∀ γ ∈ S₁, γ ≤ 0 := by
      rintro γ ⟨v, β, hv, hsv, hβ⟩
      by_contra hlt
      have hγ : 0 < γ := not_le.mp hlt
      have hPos := posDef_add_kernelProj_of_lmi_pos K n w_mid hK_orth hK_sub hu₀ hv hγ hβ
      exact hne₂ ⟨_, v, hv, hsv, hPos, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne₂
    rw [hne₂, Real.sSup_empty]
    by_cases hne₁ : S₁.Nonempty
    · rcases hne₁ with ⟨γ₀, v₀, β₀, hv₀, hsv₀, _⟩
      have h0_mem : (0 : ℝ) ∈ S₁ := by
        refine ⟨v₀, 0, hv₀, hsv₀, ?_⟩
        simpa using posSemidef_paramSymmHodgeLaplacian K n w_mid hu₀ hv₀
      exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hle0) (le_csSup ⟨0, hle0⟩ h0_mem)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]

end ParametricHodgeSDP

end Papers.arxiv_2602_03763
