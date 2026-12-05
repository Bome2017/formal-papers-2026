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

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul

/-!
# Weighted Simplicial Complexes, Boundary Matrices, and Weighted Hodge Laplacians

Core definitions and foundational identities from Sections II and III of Hudoba de Badyn and
Summers (2026), *Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes*
(`arXiv:2602.03763v1`), built directly on `AbstractSimplicialComplex`, `RealizationCell`,
`TauCeti.OrderedSimplicialChain.boundaryCell`, and
`AbstractSimplicialComplex.IsPositiveSimplicialWeight`.

Following `TauCeti.OrderedSimplicialChain.boundary`, the incidence matrix `incidenceMatrix K n`
represents the unweighted boundary operator `B_{n+1} : C_{n+1}(K, ℝ) → C_n(K, ℝ)` mapping
`(n + 1)`-simplices to their `n`-dimensional faces.

## Main declarations

- `Papers.arxiv_2602_03763.incidenceMatrix`: unweighted simplicial incidence matrix `B_{n+1}`,
  with `incidenceMatrix_entries_mem` and `incidenceMatrix_mul_succ` (`B_{n+1} * B_{n+2} = 0`).
- `Papers.arxiv_2602_03763.weightMatrix`, `invWeightMatrix`, `sqrtWeightMatrix`,
  `invSqrtWeightMatrix`, `weightedInner`, `weightedNormSq`: diagonal face-weight matrices `W_k`
  and the cochain inner product `(f, g)_{W_k} = g^T W_k f`.
- `Papers.arxiv_2602_03763.coboundaryMatrix`, `weightedBoundaryMatrix`,
  `weightedInner_coboundaryMatrix_left`, `eq_weightedBoundaryMatrix_of_isAdjoint`:
  Theorem 1 (Theorem 5.11 in Wu–Ren–Wu–Xia 2018), characterizing the weighted boundary operator
  `∂_{n+1} = W_n^{-1} B_{n+1} W_{n+1}` as the adjoint of `∂_{n+1}^† = B_{n+1}^T`.
- `Papers.arxiv_2602_03763.downLaplacian`, `upLaplacian`, `hodgeLaplacianMatrix`:
  Corollary 2 (`cor:lap`), defining `L_k^d`, `L_k^u`, and `L_k = L_k^u + L_k^d`.
- `Papers.arxiv_2602_03763.weightedBoundaryMatrix_mul_succ`, `upLaplacian_mul_downLaplacian`,
  `downLaplacian_mul_upLaplacian`: Lemma 3 (Proposition 2.6 in Wu–Ren–Wu–Xia 2018) and
  annihilation `L_k^u L_k^d = 0 = L_k^d L_k^u`.
- `Papers.arxiv_2602_03763.symmDownLaplacian`, `symmUpLaplacian`, `symmHodgeLaplacian`,
  `symmHodgeLaplacian_eq_conj`, `posSemidef_symmHodgeLaplacian`,
  `symmHodgeLaplacian_mulVec_eq_hodgeLaplacian`: symmetric positive semidefinite conjugate
  `W_k^{1/2} L_k W_k^{-1/2}` and its exact identification with
  `AbstractSimplicialComplex.hodgeLaplacian` under reciprocal weights.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_03763

universe u

section ScopedInstances

variable {ι : Type u} (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

/-- Scoped `Fintype` instance on `K.RealizationCell k` for a finite simplicial complex `K`. -/
scoped instance instFintypeRealizationCell (k : ℕ) : Fintype (K.RealizationCell k) :=
  Fintype.ofFinite (K.RealizationCell k)

end ScopedInstances

section ScopedDecidable

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- Scoped `DecidableEq` instance on `K.RealizationCell k`. -/
scoped instance instDecidableEqRealizationCell (k : ℕ) : DecidableEq (K.RealizationCell k) :=
  Classical.decEq _

end ScopedDecidable

section IncidenceMatrix

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The unweighted simplicial incidence matrix `B_{n+1}` mapping `(n + 1)`-chains to `n`-chains.
Its `(d, c)` entry is the signed face incidence `boundaryCell ℝ c d ∈ {-1, 0, 1}`. -/
def incidenceMatrix (n : ℕ) :
    Matrix (K.RealizationCell n) (K.RealizationCell (n + 1)) ℝ :=
  fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℝ c d

/-- Definitional formula for entries of `incidenceMatrix`. -/
theorem incidenceMatrix_def (n : ℕ) (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) :
    incidenceMatrix K n d c =
      TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℝ c d := rfl

/-- Entry of `B_{n+1}` on the `j`-th codimension-one face of `c` equals `(-1)^j`. -/
@[simp, grind =]
theorem incidenceMatrix_apply_face (n : ℕ) (c : K.RealizationCell (n + 1)) (j : Fin (n + 2)) :
    incidenceMatrix K n (c.face j) c = (-1 : ℝ) ^ (j : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face ℝ c j

/-- Entry of `B_{n+1}` vanishes when `d` is not a face of `c`. -/
theorem incidenceMatrix_apply_of_not_subset {n : ℕ} (c : K.RealizationCell (n + 1))
    (d : K.RealizationCell n) (h : ¬ d.1.1 ⊆ c.1.1) :
    incidenceMatrix K n d c = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ c d h

/-- Every entry of `B_{n+1}` belongs to `{-1, 0, 1}` (Section II.B). -/
theorem incidenceMatrix_entries_mem (n : ℕ) (d : K.RealizationCell n)
    (c : K.RealizationCell (n + 1)) :
    incidenceMatrix K n d c = 0 ∨
      incidenceMatrix K n d c = 1 ∨
      incidenceMatrix K n d c = -1 := by
  by_cases h : ∃ j : Fin (n + 2), c.face j = d
  · obtain ⟨j, rfl⟩ := h
    right
    rw [incidenceMatrix_apply_face]
    rcases Nat.even_or_odd (j : ℕ) with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  · left
    rw [incidenceMatrix_def, TauCeti.OrderedSimplicialChain.boundaryCell_def]
    change Finsupp.applyAddHom (M := ℝ) d _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : c.face j ≠ d := fun hEq ↦ h ⟨j, hEq⟩
    simp [Finsupp.applyAddHom_apply, hne]

/-- Matrix-vector multiplication by `B_{n+1}` agrees with the ordered simplicial boundary map. -/
theorem incidenceMatrix_mulVec_eq_boundary [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    (x : K.RealizationCell (n + 1) → ℝ) (d : K.RealizationCell n) :
    (incidenceMatrix K n *ᵥ x) d =
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n
        (Finsupp.equivFunOnFinite.symm x) d := by
  have hx : Finsupp.equivFunOnFinite.symm x =
      ∑ c : K.RealizationCell (n + 1), Finsupp.single c (x c) := by
    ext c
    change x c = Finsupp.applyAddHom (M := ℝ) c _
    rw [map_sum]
    simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  rw [hx, map_sum]
  change _ = Finsupp.applyAddHom (M := ℝ) d _
  rw [map_sum]
  simp only [mulVec, dotProduct, incidenceMatrix_def, Finsupp.applyAddHom_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show Finsupp.single c (x c) = x c • Finsupp.single c (1 : ℝ) by simp, map_smul,
    Finsupp.smul_apply, smul_eq_mul, TauCeti.OrderedSimplicialChain.boundary_single_one, mul_comm]

/-- Fundamental chain-complex matrix identity `B_{n+1} * B_{n+2} = 0` (Section II.B). -/
@[simp, grind =]
theorem incidenceMatrix_mul_succ [Finite (TauCeti.SetLike.Face K)] (n : ℕ) :
    incidenceMatrix K n * incidenceMatrix K (n + 1) = 0 := by
  ext d c
  change (incidenceMatrix K n *ᵥ (fun e ↦ incidenceMatrix K (n + 1) e c)) d = 0
  rw [incidenceMatrix_mulVec_eq_boundary]
  have hfun :
      Finsupp.equivFunOnFinite.symm (fun e ↦ incidenceMatrix K (n + 1) e c) =
        TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ (n + 1) (Finsupp.single c (1 : ℝ)) := by
    ext e
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one]
    simp [incidenceMatrix_def]
  rw [hfun]
  have h0 := LinearMap.congr_fun
    (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ n) (Finsupp.single c (1 : ℝ))
  simpa [LinearMap.comp_apply] using congrArg (fun f ↦ f d) h0

/-- Transpose chain-complex identity `B_{n+2}^T * B_{n+1}^T = 0`. -/
@[simp, grind =]
theorem incidenceMatrix_transpose_succ_mul [Finite (TauCeti.SetLike.Face K)] (n : ℕ) :
    (incidenceMatrix K (n + 1))ᵀ * (incidenceMatrix K n)ᵀ = 0 := by
  rw [← Matrix.transpose_mul, incidenceMatrix_mul_succ, Matrix.transpose_zero]

end IncidenceMatrix

section WeightsAndInnerProduct

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- Diagonal face-weight matrix `W_k = diag(w_k)` on `k`-simplices. -/
def weightMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal (w k)

/-- Diagonal inverse face-weight matrix `W_k^{-1} = diag(w_k^{-1})` on `k`-simplices. -/
def invWeightMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal fun c ↦ (w k c)⁻¹

/-- Diagonal square-root face-weight matrix `W_k^{1/2} = diag(sqrt(w_k))`. -/
def sqrtWeightMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal fun c ↦ Real.sqrt (w k c)

/-- Diagonal inverse square-root face-weight matrix `W_k^{-1/2} = diag(sqrt(w_k)^{-1})`. -/
def invSqrtWeightMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  Matrix.diagonal fun c ↦ (Real.sqrt (w k c))⁻¹

/-- Definitional formula for `weightMatrix`. -/
theorem weightMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    weightMatrix K w k = Matrix.diagonal (w k) := rfl

/-- Definitional formula for `invWeightMatrix`. -/
theorem invWeightMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    invWeightMatrix K w k = Matrix.diagonal (fun c ↦ (w k c)⁻¹) := rfl

/-- Definitional formula for `sqrtWeightMatrix`. -/
theorem sqrtWeightMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    sqrtWeightMatrix K w k = Matrix.diagonal (fun c ↦ Real.sqrt (w k c)) := rfl

/-- Definitional formula for `invSqrtWeightMatrix`. -/
theorem invSqrtWeightMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    invSqrtWeightMatrix K w k = Matrix.diagonal (fun c ↦ (Real.sqrt (w k c))⁻¹) := rfl

/-- `W_k` is symmetric. -/
@[simp, grind =]
theorem weightMatrix_transpose (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    (weightMatrix K w k)ᵀ = weightMatrix K w k :=
  Matrix.diagonal_transpose _

/-- `W_k^{-1}` is symmetric. -/
@[simp, grind =]
theorem invWeightMatrix_transpose (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    (invWeightMatrix K w k)ᵀ = invWeightMatrix K w k :=
  Matrix.diagonal_transpose _

/-- `W_k^{1/2}` is symmetric. -/
@[simp, grind =]
theorem sqrtWeightMatrix_transpose (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    (sqrtWeightMatrix K w k)ᵀ = sqrtWeightMatrix K w k :=
  Matrix.diagonal_transpose _

/-- `W_k^{-1/2}` is symmetric. -/
@[simp, grind =]
theorem invSqrtWeightMatrix_transpose (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    (invSqrtWeightMatrix K w k)ᵀ = invSqrtWeightMatrix K w k :=
  Matrix.diagonal_transpose _

/-- For unit weights, `weightMatrix` is the identity matrix. -/
@[simp, grind =]
theorem weightMatrix_unitSimplicialWeight (k : ℕ) :
    weightMatrix K K.unitSimplicialWeight k = 1 := by
  ext c d
  simp [weightMatrix_def, Matrix.diagonal, Matrix.one_apply]

/-- For unit weights, `invWeightMatrix` is the identity matrix. -/
@[simp, grind =]
theorem invWeightMatrix_unitSimplicialWeight (k : ℕ) :
    invWeightMatrix K K.unitSimplicialWeight k = 1 := by
  ext c d
  simp [invWeightMatrix_def, Matrix.diagonal, Matrix.one_apply]

variable [Finite (TauCeti.SetLike.Face K)]

/-- `W_k * W_k^{-1} = 1` for strictly positive weights. -/
@[grind =]
theorem weightMatrix_mul_invWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightMatrix K w k * invWeightMatrix K w k = 1 := by
  rw [weightMatrix_def, invWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with c
  exact mul_inv_cancel₀ (hw k c).ne'

/-- `W_k^{-1} * W_k = 1` for strictly positive weights. -/
@[grind =]
theorem invWeightMatrix_mul_weightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invWeightMatrix K w k * weightMatrix K w k = 1 := by
  rw [weightMatrix_def, invWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with c
  exact inv_mul_cancel₀ (hw k c).ne'

/-- `invWeightMatrix K w k` equals the matrix inverse `(weightMatrix K w k)⁻¹`. -/
theorem invWeightMatrix_eq_inv {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invWeightMatrix K w k = (weightMatrix K w k)⁻¹ := by
  symm
  exact Matrix.inv_eq_right_inv (weightMatrix_mul_invWeightMatrix K hw k)

/-- `W_k^{1/2} * W_k^{1/2} = W_k` for strictly positive weights. -/
@[grind =]
theorem sqrtWeightMatrix_mul_self {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    sqrtWeightMatrix K w k * sqrtWeightMatrix K w k = weightMatrix K w k := by
  rw [sqrtWeightMatrix_def, weightMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext c
  exact Real.mul_self_sqrt (hw k c).le

/-- `W_k^{-1/2} * W_k^{-1/2} = W_k^{-1}` for strictly positive weights. -/
@[grind =]
theorem invSqrtWeightMatrix_mul_self {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invSqrtWeightMatrix K w k * invSqrtWeightMatrix K w k = invWeightMatrix K w k := by
  rw [invSqrtWeightMatrix_def, invWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext c
  rw [← mul_inv, Real.mul_self_sqrt (hw k c).le]

/-- `W_k^{1/2} * W_k^{-1/2} = 1` for strictly positive weights. -/
@[grind =]
theorem sqrtWeightMatrix_mul_invSqrtWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    sqrtWeightMatrix K w k * invSqrtWeightMatrix K w k = 1 := by
  rw [sqrtWeightMatrix_def, invSqrtWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with c
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw k c)).ne'

/-- `W_k^{-1/2} * W_k^{1/2} = 1` for strictly positive weights. -/
@[grind =]
theorem invSqrtWeightMatrix_mul_sqrtWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invSqrtWeightMatrix K w k * sqrtWeightMatrix K w k = 1 := by
  rw [sqrtWeightMatrix_def, invSqrtWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with c
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw k c)).ne'

/-- `W_k^{-1/2} * W_k = W_k^{1/2}` for strictly positive weights. -/
@[grind =]
theorem invSqrtWeightMatrix_mul_weightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invSqrtWeightMatrix K w k * weightMatrix K w k = sqrtWeightMatrix K w k := by
  rw [← sqrtWeightMatrix_mul_self K hw k, ← Matrix.mul_assoc,
    invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw k, Matrix.one_mul]

/-- `W_k * W_k^{-1/2} = W_k^{1/2}` for strictly positive weights. -/
@[grind =]
theorem weightMatrix_mul_invSqrtWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    weightMatrix K w k * invSqrtWeightMatrix K w k = sqrtWeightMatrix K w k := by
  rw [← sqrtWeightMatrix_mul_self K hw k, Matrix.mul_assoc,
    sqrtWeightMatrix_mul_invSqrtWeightMatrix K hw k, Matrix.mul_one]

/-- `W_k^{1/2} * W_k^{-1} = W_k^{-1/2}` for strictly positive weights. -/
@[grind =]
theorem sqrtWeightMatrix_mul_invWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    sqrtWeightMatrix K w k * invWeightMatrix K w k = invSqrtWeightMatrix K w k := by
  rw [← invSqrtWeightMatrix_mul_self K hw k, ← Matrix.mul_assoc,
    sqrtWeightMatrix_mul_invSqrtWeightMatrix K hw k, Matrix.one_mul]

/-- `W_k^{-1} * W_k^{1/2} = W_k^{-1/2}` for strictly positive weights. -/
@[grind =]
theorem invWeightMatrix_mul_sqrtWeightMatrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    invWeightMatrix K w k * sqrtWeightMatrix K w k = invSqrtWeightMatrix K w k := by
  rw [← invSqrtWeightMatrix_mul_self K hw k, Matrix.mul_assoc,
    invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw k, Matrix.mul_one]

/-- The weighted cochain inner product `(f, g)_{W_k} = ∑ σ, w(σ) f(σ) g(σ) = g^T W_k f`
(Section II.C, equation for `(f, g)_{C^i}`). -/
def weightedInner (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g : K.RealizationCell k → ℝ) : ℝ :=
  ∑ c : K.RealizationCell k, w k c * f c * g c

/-- Squared weighted norm `‖f‖_{W_k}^2 = (f, f)_{W_k}` induced by the cochain inner product. -/
def weightedNormSq (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f : K.RealizationCell k → ℝ) : ℝ :=
  weightedInner K w k f f

/-- Definitional formula for `weightedInner`. -/
theorem weightedInner_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k f g = ∑ c : K.RealizationCell k, w k c * f c * g c := rfl

/-- Definitional formula for `weightedNormSq`. -/
theorem weightedNormSq_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f : K.RealizationCell k → ℝ) :
    weightedNormSq K w k f = weightedInner K w k f f := rfl

/-- Matrix form of the cochain inner product: `(f, g)_{W_k} = g^T W_k f`. -/
theorem weightedInner_eq_dotProduct (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k f g = dotProduct g (weightMatrix K w k *ᵥ f) := by
  simp only [weightedInner_def, dotProduct, weightMatrix_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Orthonormal-coordinate form: `(f, g)_{W_k} = (W_k^{1/2} f) ⬝ᵥ (W_k^{1/2} g)`. -/
theorem weightedInner_eq_dotProduct_sqrt {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k f g =
      dotProduct (sqrtWeightMatrix K w k *ᵥ f) (sqrtWeightMatrix K w k *ᵥ g) := by
  simp only [weightedInner_def, dotProduct, sqrtWeightMatrix_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsq : Real.sqrt (w k c) * Real.sqrt (w k c) = w k c := Real.mul_self_sqrt (hw k c).le
  calc
    w k c * f c * g c = (Real.sqrt (w k c) * Real.sqrt (w k c)) * f c * g c := by rw [hsq]
    _ = Real.sqrt (w k c) * f c * (Real.sqrt (w k c) * g c) := by ring

/-- Symmetry of `(f, g)_{W_k}`. -/
theorem weightedInner_comm (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k f g = weightedInner K w k g f := by
  simp only [weightedInner_def]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Additivity of `(f, g)_{W_k}` in the first argument. -/
theorem weightedInner_add_left (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f₁ f₂ g : K.RealizationCell k → ℝ) :
    weightedInner K w k (f₁ + f₂) g =
      weightedInner K w k f₁ g + weightedInner K w k f₂ g := by
  simp only [weightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Additivity of `(f, g)_{W_k}` in the second argument. -/
theorem weightedInner_add_right (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g₁ g₂ : K.RealizationCell k → ℝ) :
    weightedInner K w k f (g₁ + g₂) =
      weightedInner K w k f g₁ + weightedInner K w k f g₂ := by
  rw [weightedInner_comm, weightedInner_add_left, weightedInner_comm,
    weightedInner_comm K w k g₂ f]

/-- Linearity under subtraction in the first argument. -/
theorem weightedInner_sub_left (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f₁ f₂ g : K.RealizationCell k → ℝ) :
    weightedInner K w k (f₁ - f₂) g =
      weightedInner K w k f₁ g - weightedInner K w k f₂ g := by
  simp only [weightedInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Scalar homogeneity of `(f, g)_{W_k}` in the first argument. -/
theorem weightedInner_smul_left (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (a : ℝ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k (a • f) g = a * weightedInner K w k f g := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Scalar homogeneity of `(f, g)_{W_k}` in the second argument. -/
theorem weightedInner_smul_right (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (a : ℝ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k f (a • g) = a * weightedInner K w k f g := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- Zero on the left of `(·, ·)_{W_k}`. -/
@[simp, grind =]
theorem weightedInner_zero_left (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (g : K.RealizationCell k → ℝ) : weightedInner K w k 0 g = 0 := by
  simp [weightedInner_def]

/-- Zero on the right of `(·, ·)_{W_k}`. -/
@[simp, grind =]
theorem weightedInner_zero_right (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f : K.RealizationCell k → ℝ) : weightedInner K w k f 0 = 0 := by
  simp [weightedInner_def]

/-- Nonnegativity of the squared weighted norm `‖f‖_{W_k}^2 ≥ 0`. -/
theorem weightedNormSq_nonneg {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f : K.RealizationCell k → ℝ) :
    0 ≤ weightedNormSq K w k f := by
  rw [weightedNormSq_def, weightedInner_def]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have h : w k c * f c * f c = w k c * (f c) ^ 2 := by ring
  rw [h]
  exact mul_nonneg (hw k c).le (sq_nonneg _)

/-- Positive definiteness: `‖f‖_{W_k}^2 = 0 ↔ f = 0`. -/
theorem weightedNormSq_eq_zero_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f : K.RealizationCell k → ℝ) :
    weightedNormSq K w k f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [weightedNormSq_def, weightedInner_def] at h
    have hterm : ∀ c ∈ (Finset.univ : Finset (K.RealizationCell k)),
        0 ≤ w k c * f c * f c := fun c _ ↦ by
      have heq : w k c * f c * f c = w k c * (f c) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg (hw k c).le (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h
    ext c
    have hc := hall c (Finset.mem_univ c)
    have hmul : w k c * (f c * f c) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hw0 | hf0
    · exact absurd hw0 (hw k c).ne'
    · exact mul_self_eq_zero.mp hf0
  · rintro rfl
    simp [weightedNormSq_def]

/-- Expansion of `‖f + g‖_{W_k}^2`. -/
theorem weightedNormSq_add (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (f g : K.RealizationCell k → ℝ) :
    weightedNormSq K w k (f + g) =
      weightedNormSq K w k f + 2 * weightedInner K w k f g + weightedNormSq K w k g := by
  simp only [weightedNormSq_def, weightedInner_add_left, weightedInner_add_right]
  rw [weightedInner_comm K w k g f]
  ring

end WeightsAndInnerProduct

section WeightedOperatorsAndLaplacians

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Matrix representation `B_{n+1}^T` of the weighted coboundary operator `∂_{n+1}^†`
(Theorem 1 / Theorem 5.11 in Wu–Ren–Wu–Xia 2018). -/
def coboundaryMatrix (n : ℕ) :
    Matrix (K.RealizationCell (n + 1)) (K.RealizationCell n) ℝ :=
  (incidenceMatrix K n)ᵀ

/-- Definitional formula for `coboundaryMatrix`. -/
theorem coboundaryMatrix_def (n : ℕ) :
    coboundaryMatrix K n = (incidenceMatrix K n)ᵀ := rfl

variable [Finite (TauCeti.SetLike.Face K)]

/-- Matrix representation `W_n^{-1} B_{n+1} W_{n+1}` of the weighted boundary operator `∂_{n+1}`
(Theorem 1 / Theorem 5.11 in Wu–Ren–Wu–Xia 2018). -/
def weightedBoundaryMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ) :
    Matrix (K.RealizationCell n) (K.RealizationCell (n + 1)) ℝ :=
  invWeightMatrix K w n * incidenceMatrix K n * weightMatrix K w (n + 1)

/-- Definitional formula for `weightedBoundaryMatrix`. -/
theorem weightedBoundaryMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ) :
    weightedBoundaryMatrix K w n =
      invWeightMatrix K w n * incidenceMatrix K n * weightMatrix K w (n + 1) := rfl

/-- **Theorem 1** (Theorem 5.11 in Wu–Ren–Wu–Xia 2018): with respect to the weighted cochain
inner products `(·, ·)_{W_{n+1}}` and `(·, ·)_{W_n}`, the weighted boundary matrix
`∂_{n+1} = W_n^{-1} B_{n+1} W_{n+1}` is the adjoint of `∂_{n+1}^† = B_{n+1}^T`. -/
theorem weightedInner_coboundaryMatrix_left {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (f : K.RealizationCell n → ℝ) (g : K.RealizationCell (n + 1) → ℝ) :
    weightedInner K w (n + 1) (coboundaryMatrix K n *ᵥ f) g =
      weightedInner K w n f (weightedBoundaryMatrix K w n *ᵥ g) := by
  simp only [weightedInner_def, coboundaryMatrix_def, weightedBoundaryMatrix_def,
    invWeightMatrix_def, weightMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    ∑ c, w (n + 1) c * (∑ d, incidenceMatrix K n d c * f d) * g c
        = ∑ c, ∑ d, w (n + 1) c * incidenceMatrix K n d c * f d * g c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ d, ∑ c, w (n + 1) c * incidenceMatrix K n d c * f d * g c := Finset.sum_comm
    _ = ∑ d, w n d * f d * ((w n d)⁻¹ * ∑ c, incidenceMatrix K n d c * (w (n + 1) c * g c)) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hne : w n d ≠ 0 := (hw n d).ne'
            calc
              w (n + 1) c * incidenceMatrix K n d c * f d * g c
                  = (w n d * (w n d)⁻¹) * (w (n + 1) c * incidenceMatrix K n d c * f d * g c) := by
                      rw [mul_inv_cancel₀ hne, one_mul]
              _ = w n d * f d * ((w n d)⁻¹ * (incidenceMatrix K n d c * (w (n + 1) c * g c))) := by
                      ring

/-- Uniqueness of the adjoint matrix representation in Theorem 1: any matrix `M` satisfying
`(B_{n+1}^T f, g)_{W_{n+1}} = (f, M g)_{W_n}` for all `f, g` equals
`W_n^{-1} B_{n+1} W_{n+1}`. -/
theorem eq_weightedBoundaryMatrix_of_isAdjoint {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (M : Matrix (K.RealizationCell n) (K.RealizationCell (n + 1)) ℝ)
    (hM : ∀ (f : K.RealizationCell n → ℝ) (g : K.RealizationCell (n + 1) → ℝ),
      weightedInner K w (n + 1) (coboundaryMatrix K n *ᵥ f) g =
        weightedInner K w n f (M *ᵥ g)) :
    M = weightedBoundaryMatrix K w n := by
  ext d c
  have h := (hM (Pi.single d 1) (Pi.single c 1)).symm.trans
    (weightedInner_coboundaryMatrix_left K hw n (Pi.single d 1) (Pi.single c 1))
  simp only [weightedInner_def, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Matrix.col_apply] at h
  exact mul_left_cancel₀ (hw n d).ne' h

/-- **Lemma 3** (Proposition 2.6 in Wu–Ren–Wu–Xia 2018): the weighted boundary operators satisfy
`∂_{n+1} ∂_{n+2} = 0`. -/
@[grind =]
theorem weightedBoundaryMatrix_mul_succ {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    weightedBoundaryMatrix K w n * weightedBoundaryMatrix K w (n + 1) = 0 := by
  rw [weightedBoundaryMatrix_def, weightedBoundaryMatrix_def]
  calc
    invWeightMatrix K w n * incidenceMatrix K n * weightMatrix K w (n + 1) *
        (invWeightMatrix K w (n + 1) * incidenceMatrix K (n + 1) * weightMatrix K w (n + 2))
      = invWeightMatrix K w n * incidenceMatrix K n *
          (weightMatrix K w (n + 1) * invWeightMatrix K w (n + 1)) *
          incidenceMatrix K (n + 1) * weightMatrix K w (n + 2) := by
          simp only [Matrix.mul_assoc]
    _ = invWeightMatrix K w n * (incidenceMatrix K n * incidenceMatrix K (n + 1)) *
          weightMatrix K w (n + 2) := by
          rw [weightMatrix_mul_invWeightMatrix K hw (n + 1), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [incidenceMatrix_mul_succ K n, Matrix.mul_zero, Matrix.zero_mul]

/-- Dual chain-complex identity for the coboundary matrices: `∂_{n+2}^† ∂_{n+1}^† = 0`. -/
@[simp, grind =]
theorem coboundaryMatrix_succ_mul (n : ℕ) :
    coboundaryMatrix K (n + 1) * coboundaryMatrix K n = 0 :=
  incidenceMatrix_transpose_succ_mul K n

/-- The `k`-th weighted down Laplacian `L_k^d` (`0` for `k = 0`, and
`∂_k^† ∂_k = B_k^T W_{k-1}^{-1} B_k W_k` for `k ≥ 1`; Corollary 2, `cor:lap`). -/
def downLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    (k : ℕ) → Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | n + 1 => coboundaryMatrix K n * weightedBoundaryMatrix K w n

/-- The `k`-th weighted up Laplacian `L_k^u = ∂_{k+1} ∂_{k+1}^†`
(`= W_k^{-1} B_{k+1} W_{k+1} B_{k+1}^T`; Corollary 2, `cor:lap`). -/
def upLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  weightedBoundaryMatrix K w k * coboundaryMatrix K k

/-- The `k`-th weighted Hodge Laplacian `L_k = L_k^u + L_k^d` (Corollary 2, `cor:lap`). -/
def hodgeLaplacianMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  upLaplacian K w k + downLaplacian K w k

/-- In degree `0`, the down Laplacian vanishes: `L_0^d = 0`. -/
@[simp, grind =]
theorem downLaplacian_zero (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    downLaplacian K w 0 = 0 := rfl

/-- Definitional formula for the down Laplacian in positive degree:
`L_{n+1}^d = ∂_{n+1}^† ∂_{n+1}`. -/
theorem downLaplacian_succ_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ) :
    downLaplacian K w (n + 1) = coboundaryMatrix K n * weightedBoundaryMatrix K w n := rfl

/-- Definitional formula for the up Laplacian: `L_k^u = ∂_{k+1} ∂_{k+1}^†`. -/
theorem upLaplacian_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    upLaplacian K w k = weightedBoundaryMatrix K w k * coboundaryMatrix K k := rfl

/-- **Corollary 2** (`cor:lap`, down part in positive degree):
`L_{n+1}^d = B_{n+1}^T W_n^{-1} B_{n+1} W_{n+1}`. -/
theorem downLaplacian_succ_eq (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ) :
    downLaplacian K w (n + 1) =
      (incidenceMatrix K n)ᵀ * invWeightMatrix K w n *
        incidenceMatrix K n * weightMatrix K w (n + 1) := by
  simp only [downLaplacian_succ_def, coboundaryMatrix_def, weightedBoundaryMatrix_def,
    Matrix.mul_assoc]

/-- **Corollary 2** (`cor:lap`, up part): `L_k^u = W_k^{-1} B_{k+1} W_{k+1} B_{k+1}^T`. -/
theorem upLaplacian_eq (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    upLaplacian K w k =
      invWeightMatrix K w k * incidenceMatrix K k *
        weightMatrix K w (k + 1) * (incidenceMatrix K k)ᵀ := by
  simp only [upLaplacian_def, coboundaryMatrix_def, weightedBoundaryMatrix_def, Matrix.mul_assoc]

/-- **Corollary 2** (`cor:lap`, full Hodge Laplacian): `L_k = L_k^u + L_k^d`. -/
theorem hodgeLaplacianMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    hodgeLaplacianMatrix K w k = upLaplacian K w k + downLaplacian K w k := rfl

/-- In degree `0`, the weighted Hodge Laplacian reduces to `L_0 = W_0^{-1} B_1 W_1 B_1^T`. -/
theorem hodgeLaplacianMatrix_zero (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    hodgeLaplacianMatrix K w 0 =
      invWeightMatrix K w 0 * incidenceMatrix K 0 *
        weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ := by
  rw [hodgeLaplacianMatrix_def, downLaplacian_zero, add_zero, upLaplacian_eq]

/-- When `K` has no `(k + 1)`-simplices (e.g. at top dimension `k = dim K`), `L_k^u = 0`. -/
theorem upLaplacian_eq_zero_of_isEmpty (w : ∀ n : ℕ, K.RealizationCell n → ℝ) {k : ℕ}
    (h : IsEmpty (K.RealizationCell (k + 1))) :
    upLaplacian K w k = 0 := by
  rw [upLaplacian_eq]
  ext c d
  simp [Matrix.mul_apply]

/-- When `K` has no `(k + 1)`-simplices, `L_k = L_k^d`. -/
theorem hodgeLaplacianMatrix_eq_down_of_isEmpty (w : ∀ n : ℕ, K.RealizationCell n → ℝ) {k : ℕ}
    (h : IsEmpty (K.RealizationCell (k + 1))) :
    hodgeLaplacianMatrix K w k = downLaplacian K w k := by
  rw [hodgeLaplacianMatrix_def, upLaplacian_eq_zero_of_isEmpty K w h, zero_add]

/-- Unweighted specialization (Section II.B): `L_{n+1}^d = B_{n+1}^T B_{n+1}` for unit weights. -/
theorem downLaplacian_succ_unitSimplicialWeight (n : ℕ) :
    downLaplacian K K.unitSimplicialWeight (n + 1) =
      (incidenceMatrix K n)ᵀ * incidenceMatrix K n := by
  rw [downLaplacian_succ_eq, invWeightMatrix_unitSimplicialWeight,
    weightMatrix_unitSimplicialWeight, Matrix.mul_one, Matrix.mul_one]

/-- Unweighted specialization (Section II.B): `L_k^u = B_{k+1} B_{k+1}^T` for unit weights. -/
theorem upLaplacian_unitSimplicialWeight (k : ℕ) :
    upLaplacian K K.unitSimplicialWeight k =
      incidenceMatrix K k * (incidenceMatrix K k)ᵀ := by
  rw [upLaplacian_eq, invWeightMatrix_unitSimplicialWeight,
    weightMatrix_unitSimplicialWeight, Matrix.one_mul, Matrix.mul_one]

/-- Unweighted Hodge Laplacian formula `L_{n+1} = B_{n+2} B_{n+2}^T + B_{n+1}^T B_{n+1}`. -/
theorem hodgeLaplacianMatrix_succ_unitSimplicialWeight (n : ℕ) :
    hodgeLaplacianMatrix K K.unitSimplicialWeight (n + 1) =
      incidenceMatrix K (n + 1) * (incidenceMatrix K (n + 1))ᵀ +
        (incidenceMatrix K n)ᵀ * incidenceMatrix K n := by
  rw [hodgeLaplacianMatrix_def, upLaplacian_unitSimplicialWeight,
    downLaplacian_succ_unitSimplicialWeight]

/-- Mutual annihilation `L_k^u * L_k^d = 0`. -/
@[simp, grind =]
theorem upLaplacian_mul_downLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    upLaplacian K w k * downLaplacian K w k = 0 := by
  cases k with
  | zero => simp
  | succ n =>
    rw [upLaplacian, downLaplacian]
    calc
      weightedBoundaryMatrix K w (n + 1) * coboundaryMatrix K (n + 1) *
          (coboundaryMatrix K n * weightedBoundaryMatrix K w n)
        = weightedBoundaryMatrix K w (n + 1) *
            (coboundaryMatrix K (n + 1) * coboundaryMatrix K n) *
            weightedBoundaryMatrix K w n := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [coboundaryMatrix_succ_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- Mutual annihilation `L_k^d * L_k^u = 0`. -/
@[grind =]
theorem downLaplacian_mul_upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    downLaplacian K w k * upLaplacian K w k = 0 := by
  cases k with
  | zero => simp
  | succ n =>
    rw [downLaplacian, upLaplacian]
    calc
      coboundaryMatrix K n * weightedBoundaryMatrix K w n *
          (weightedBoundaryMatrix K w (n + 1) * coboundaryMatrix K (n + 1))
        = coboundaryMatrix K n *
            (weightedBoundaryMatrix K w n * weightedBoundaryMatrix K w (n + 1)) *
            coboundaryMatrix K (n + 1) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [weightedBoundaryMatrix_mul_succ K hw n, Matrix.mul_zero, Matrix.zero_mul]

/-- Quadratic form of the down Laplacian in positive degree:
`(L_{n+1}^d f, g)_{W_{n+1}} = (∂_{n+1} f, ∂_{n+1} g)_{W_n}`. -/
theorem weightedInner_downLaplacian_succ_left {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (f g : K.RealizationCell (n + 1) → ℝ) :
    weightedInner K w (n + 1) (downLaplacian K w (n + 1) *ᵥ f) g =
      weightedInner K w n (weightedBoundaryMatrix K w n *ᵥ f)
        (weightedBoundaryMatrix K w n *ᵥ g) := by
  rw [downLaplacian, ← Matrix.mulVec_mulVec]
  exact weightedInner_coboundaryMatrix_left K hw n _ g

/-- Self-adjointness of `L_k^d` in `(·, ·)_{W_k}`. -/
theorem weightedInner_downLaplacian_symm {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k (downLaplacian K w k *ᵥ f) g =
      weightedInner K w k f (downLaplacian K w k *ᵥ g) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [weightedInner_downLaplacian_succ_left K hw n f g,
      weightedInner_comm K w n, ← weightedInner_downLaplacian_succ_left K hw n g f,
      weightedInner_comm K w (n + 1)]

/-- Quadratic form of the up Laplacian in `(·, ·)_{W_k}`:
`(L_k^u f, g)_{W_k} = (∂_{k+1}^† f, ∂_{k+1}^† g)_{W_{k+1}}`. -/
theorem weightedInner_upLaplacian_left {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k (upLaplacian K w k *ᵥ f) g =
      weightedInner K w (k + 1) (coboundaryMatrix K k *ᵥ f) (coboundaryMatrix K k *ᵥ g) := by
  rw [upLaplacian, ← Matrix.mulVec_mulVec, weightedInner_comm]
  rw [← weightedInner_coboundaryMatrix_left K hw k g (coboundaryMatrix K k *ᵥ f)]
  rw [weightedInner_comm]

/-- Self-adjointness of `L_k^u` in `(·, ·)_{W_k}`. -/
theorem weightedInner_upLaplacian_symm {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k (upLaplacian K w k *ᵥ f) g =
      weightedInner K w k f (upLaplacian K w k *ᵥ g) := by
  rw [weightedInner_upLaplacian_left K hw k f g,
    weightedInner_comm K w (k + 1), ← weightedInner_upLaplacian_left K hw k g f,
    weightedInner_comm K w k]

/-- Self-adjointness of `L_k` in `(·, ·)_{W_k}`. -/
theorem weightedInner_hodgeLaplacian_symm {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (f g : K.RealizationCell k → ℝ) :
    weightedInner K w k (hodgeLaplacianMatrix K w k *ᵥ f) g =
      weightedInner K w k f (hodgeLaplacianMatrix K w k *ᵥ g) := by
  rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec, weightedInner_add_left,
    weightedInner_upLaplacian_symm K hw k f g, weightedInner_downLaplacian_symm K hw k f g,
    ← weightedInner_add_right, ← Matrix.add_mulVec]

/-- Energy identity in degree `0`: `(L_0 f, f)_{W_0} = ‖∂_1^† f‖_{W_1}^2`. -/
theorem weightedInner_hodgeLaplacian_zero_self {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (f : K.RealizationCell 0 → ℝ) :
    weightedInner K w 0 (hodgeLaplacianMatrix K w 0 *ᵥ f) f =
      weightedNormSq K w 1 (coboundaryMatrix K 0 *ᵥ f) := by
  rw [hodgeLaplacianMatrix_def, downLaplacian_zero, add_zero,
    weightedInner_upLaplacian_left K hw 0 f f, weightedNormSq_def]

/-- Energy identity in positive degree:
`(L_{n+1} f, f)_{W_{n+1}} = ‖∂_{n+2}^† f‖_{W_{n+2}}^2 + ‖∂_{n+1} f‖_{W_n}^2`. -/
theorem weightedInner_hodgeLaplacian_succ_self {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (f : K.RealizationCell (n + 1) → ℝ) :
    weightedInner K w (n + 1) (hodgeLaplacianMatrix K w (n + 1) *ᵥ f) f =
      weightedNormSq K w (n + 2) (coboundaryMatrix K (n + 1) *ᵥ f) +
        weightedNormSq K w n (weightedBoundaryMatrix K w n *ᵥ f) := by
  rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec, weightedInner_add_left,
    weightedInner_upLaplacian_left K hw (n + 1) f f,
    weightedInner_downLaplacian_succ_left K hw n f f,
    weightedNormSq_def, weightedNormSq_def]

end WeightedOperatorsAndLaplacians

section SymmetricConjugateAndHodgeBridge

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

/-- Reciprocal simplicial weight `w⁻¹(σ) = w(σ)⁻¹`, translating between the paper's cochain weight
convention (`(f, g) = g^T W f`) and Eckmann's `AbstractSimplicialComplex.hodgeLaplacian`. -/
def invSimplicialWeight (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    ∀ n : ℕ, K.RealizationCell n → ℝ :=
  fun n c ↦ (w n c)⁻¹

/-- Definitional formula for `invSimplicialWeight`. -/
@[simp, grind =]
theorem invSimplicialWeight_apply (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ)
    (c : K.RealizationCell n) : invSimplicialWeight K w n c = (w n c)⁻¹ := rfl

/-- The reciprocal of a strictly positive simplicial weight is strictly positive. -/
theorem isPositiveSimplicialWeight_invSimplicialWeight {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) :
    K.IsPositiveSimplicialWeight (invSimplicialWeight K w) :=
  fun n c ↦ inv_pos.mpr (hw n c)

variable [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]

/-- Symmetrically conjugated weighted down Laplacian `L̃_k^d = W_k^{1/2} L_k^d W_k^{-1/2}`. -/
def symmDownLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    (k : ℕ) → Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | n + 1 =>
      sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invWeightMatrix K w n *
        incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)

/-- Symmetrically conjugated weighted up Laplacian `L̃_k^u = W_k^{1/2} L_k^u W_k^{-1/2}`. -/
def symmUpLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  invSqrtWeightMatrix K w k * incidenceMatrix K k * weightMatrix K w (k + 1) *
    (incidenceMatrix K k)ᵀ * invSqrtWeightMatrix K w k

/-- Symmetrically conjugated weighted Hodge Laplacian
`L̃_k = L̃_k^u + L̃_k^d = W_k^{1/2} L_k W_k^{-1/2}`. -/
def symmHodgeLaplacian (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  symmUpLaplacian K w k + symmDownLaplacian K w k

/-- In degree `0`, `symmDownLaplacian K w 0 = 0`. -/
@[simp, grind =]
theorem symmDownLaplacian_zero (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    symmDownLaplacian K w 0 = 0 := rfl

/-- Similarity identity `L̃_k^d = W_k^{1/2} L_k^d W_k^{-1/2}`. -/
theorem symmDownLaplacian_eq_conj {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    symmDownLaplacian K w k =
      sqrtWeightMatrix K w k * downLaplacian K w k * invSqrtWeightMatrix K w k := by
  cases k with
  | zero => simp
  | succ n =>
    rw [symmDownLaplacian, downLaplacian_succ_eq]
    simp only [Matrix.mul_assoc, weightMatrix_mul_invSqrtWeightMatrix K hw (n + 1)]

/-- Similarity identity `L̃_k^u = W_k^{1/2} L_k^u W_k^{-1/2}`. -/
theorem symmUpLaplacian_eq_conj {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    symmUpLaplacian K w k =
      sqrtWeightMatrix K w k * upLaplacian K w k * invSqrtWeightMatrix K w k := by
  rw [symmUpLaplacian, upLaplacian_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sqrtWeightMatrix K w k) (invWeightMatrix K w k),
    sqrtWeightMatrix_mul_invWeightMatrix K hw k]

/-- Similarity identity `L̃_k = W_k^{1/2} L_k W_k^{-1/2}`. -/
theorem symmHodgeLaplacian_eq_conj {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    symmHodgeLaplacian K w k =
      sqrtWeightMatrix K w k * hodgeLaplacianMatrix K w k * invSqrtWeightMatrix K w k := by
  rw [symmHodgeLaplacian, symmUpLaplacian_eq_conj K hw k, symmDownLaplacian_eq_conj K hw k,
    hodgeLaplacianMatrix_def, Matrix.mul_add, Matrix.add_mul]

/-- Inverse similarity identity `L_k = W_k^{-1/2} L̃_k W_k^{1/2}`. -/
theorem hodgeLaplacianMatrix_eq_conj_symm {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    hodgeLaplacianMatrix K w k =
      invSqrtWeightMatrix K w k * symmHodgeLaplacian K w k * sqrtWeightMatrix K w k := by
  rw [symmHodgeLaplacian_eq_conj K hw k]
  simp only [Matrix.mul_assoc]
  rw [invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw k, Matrix.mul_one,
    ← Matrix.mul_assoc (invSqrtWeightMatrix K w k),
    invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw k, Matrix.one_mul]

/-- When `W_k` is constant (`w k c = a` for all `c`), `L̃_k = L_k` identically. -/
theorem symmHodgeLaplacian_eq_hodgeLaplacianMatrix_of_const {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) {a : ℝ} (ha : ∀ c, w k c = a) :
    symmHodgeLaplacian K w k = hodgeLaplacianMatrix K w k := by
  rw [symmHodgeLaplacian_eq_conj K hw k]
  by_cases hne : IsEmpty (K.RealizationCell k)
  · ext c; exact hne.elim c
  · obtain ⟨c₀⟩ := not_isEmpty_iff.mp hne
    have hapos : 0 < a := ha c₀ ▸ hw k c₀
    have hsqrt : sqrtWeightMatrix K w k = Real.sqrt a • (1 : Matrix _ _ ℝ) := by
      ext c d
      simp [sqrtWeightMatrix_def, ha c, Matrix.diagonal, Matrix.one_apply]
    have hinv : invSqrtWeightMatrix K w k = (Real.sqrt a)⁻¹ • (1 : Matrix _ _ ℝ) := by
      ext c d
      simp [invSqrtWeightMatrix_def, ha c, Matrix.diagonal, Matrix.one_apply]
    rw [hsqrt, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hapos).ne', one_smul]

/-- Factorized Gram form of `L̃_{n+1}^d = A^T A` for `A = W_n^{-1/2} B_{n+1} W_{n+1}^{1/2}`. -/
theorem symmDownLaplacian_succ_eq_transpose_mul {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    symmDownLaplacian K w (n + 1) =
      (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1))ᵀ *
        (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, sqrtWeightMatrix_transpose,
    invSqrtWeightMatrix_transpose, symmDownLaplacian]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (invSqrtWeightMatrix K w n) (invSqrtWeightMatrix K w n),
    invSqrtWeightMatrix_mul_self K hw n]

/-- Factorized Gram form of `L̃_k^u = C^T C` for `C = W_{k+1}^{1/2} B_{k+1}^T W_k^{-1/2}`. -/
theorem symmUpLaplacian_eq_transpose_mul {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    symmUpLaplacian K w k =
      (sqrtWeightMatrix K w (k + 1) * (incidenceMatrix K k)ᵀ * invSqrtWeightMatrix K w k)ᵀ *
        (sqrtWeightMatrix K w (k + 1) * (incidenceMatrix K k)ᵀ * invSqrtWeightMatrix K w k) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, invSqrtWeightMatrix_transpose,
    Matrix.transpose_transpose, sqrtWeightMatrix_transpose, symmUpLaplacian]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sqrtWeightMatrix K w (k + 1)) (sqrtWeightMatrix K w (k + 1)),
    sqrtWeightMatrix_mul_self K hw (k + 1)]

private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  let := Fintype.ofFinite n
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)

/-- `L̃_k^d` is symmetric positive semidefinite. -/
theorem posSemidef_symmDownLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (symmDownLaplacian K w k).PosSemidef := by
  cases k with
  | zero => exact Matrix.PosSemidef.zero
  | succ n =>
    rw [symmDownLaplacian_succ_eq_transpose_mul K hw n]
    exact posSemidef_transpose_mul_self _

/-- `L̃_k^u` is symmetric positive semidefinite. -/
theorem posSemidef_symmUpLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (symmUpLaplacian K w k).PosSemidef := by
  rw [symmUpLaplacian_eq_transpose_mul K hw k]
  exact posSemidef_transpose_mul_self _

/-- `L̃_k` is symmetric positive semidefinite. -/
theorem posSemidef_symmHodgeLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (symmHodgeLaplacian K w k).PosSemidef :=
  (posSemidef_symmUpLaplacian K hw k).add (posSemidef_symmDownLaplacian K hw k)

/-- `L̃_k` is Hermitian (symmetric). -/
theorem isHermitian_symmHodgeLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (symmHodgeLaplacian K w k).IsHermitian :=
  (posSemidef_symmHodgeLaplacian K hw k).isHermitian

private lemma weightedBoundary_apply_eq_matrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (x : K.HilbertChain (n + 1))
    (d : K.RealizationCell n) :
    K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n x d =
      ((invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)) *ᵥ
        (fun c ↦ x c)) d := by
  have hwe :
      K.weightScaleEquiv (isPositiveSimplicialWeight_invSimplicialWeight K hw) n
          (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n x) d =
        TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n
          (K.weightScaleEquiv (isPositiveSimplicialWeight_invSimplicialWeight K hw) (n + 1) x) d :=
    congrArg (fun f ↦ f d)
      (K.weightScaleEquiv_weightedBoundary
        (isPositiveSimplicialWeight_invSimplicialWeight K hw) n x)
  rw [K.weightScaleEquiv_apply] at hwe
  have hsqrt_inv : ∀ m (c : K.RealizationCell m),
      (Real.sqrt (invSimplicialWeight K w m c))⁻¹ = Real.sqrt (w m c) := fun m c ↦ by
    rw [invSimplicialWeight_apply, Real.sqrt_inv, inv_inv]
  rw [hsqrt_inv n d] at hwe
  have hscale :
      K.weightScaleEquiv (isPositiveSimplicialWeight_invSimplicialWeight K hw) (n + 1) x =
        Finsupp.equivFunOnFinite.symm (fun c ↦ Real.sqrt (w (n + 1) c) * x c) := by
    ext c
    simp [K.weightScaleEquiv_apply]
  rw [hscale, ← incidenceMatrix_mulVec_eq_boundary K n] at hwe
  have hpos : Real.sqrt (w n d) ≠ 0 := (Real.sqrt_pos.mpr (hw n d)).ne'
  have hmul :
      K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n x d =
        (Real.sqrt (w n d))⁻¹ *
          (incidenceMatrix K n *ᵥ fun c ↦ Real.sqrt (w (n + 1) c) * x c) d := by
    apply mul_left_cancel₀ hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, hwe]
  rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    invSqrtWeightMatrix_def, sqrtWeightMatrix_def, Matrix.mulVec_diagonal]
  congr 2
  ext c
  simp [Matrix.mulVec_diagonal]

private lemma adjoint_weightedBoundary_apply_eq_matrix {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (y : K.HilbertChain n)
    (c : K.RealizationCell (n + 1)) :
    ContinuousLinearMap.adjoint
        (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) y c =
      ((sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n) *ᵥ
        (fun d ↦ y d)) c := by
  let e : K.HilbertChain (n + 1) := K.hilbertBasis (n + 1) c
  have h1 :
      ContinuousLinearMap.adjoint
          (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) y c =
        ⟪K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e, y⟫_ℝ := by
    rw [← K.inner_hilbertBasis_left (n + 1) c, ContinuousLinearMap.adjoint_inner_right]
  rw [h1]
  have hlp :
      ∀ (u v : K.HilbertChain n), ⟪u, v⟫_ℝ = ∑ d : K.RealizationCell n, u d * v d := by
    intro u v
    rw [lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [mul_comm]
  rw [hlp]
  have he : ∀ d : K.RealizationCell n,
      K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e d =
        (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)) d c := by
    intro d
    rw [weightedBoundary_apply_eq_matrix K hw n e d]
    have hfun : (fun c' ↦ e c') = Pi.single c (1 : ℝ) := by
      ext c'
      by_cases h : c' = c
      · subst h; simp [e]
      · simp [e, h]
    rw [hfun, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  simp_rw [he]
  have htrans :
      sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n =
        (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sqrtWeightMatrix_transpose,
      invSqrtWeightMatrix_transpose, Matrix.mul_assoc]
  rw [htrans]
  simp [Matrix.mulVec, dotProduct]

/-- Exact operator bridge: for every `k`, the matrix
`symmHodgeLaplacian K w k = W_k^{1/2} L_k W_k^{-1/2}` coincides pointwise with the canonical
`AbstractSimplicialComplex.hodgeLaplacian` from
`PaperLib.AlgebraicTopology.SimplicialComplex.Hodge` under the reciprocal weights `w⁻¹`. -/
theorem symmHodgeLaplacian_mulVec_eq_hodgeLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (x : K.HilbertChain k)
    (c : K.RealizationCell k) :
    (symmHodgeLaplacian K w k *ᵥ fun d ↦ x d) c =
      K.hodgeLaplacian (isPositiveSimplicialWeight_invSimplicialWeight K hw) k x c := by
  have hup :
      (symmUpLaplacian K w k *ᵥ fun d ↦ x d) c =
        (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k
          (ContinuousLinearMap.adjoint
            (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k) x)) c := by
    rw [weightedBoundary_apply_eq_matrix K hw k]
    have hfun :
        (fun e ↦ ContinuousLinearMap.adjoint
            (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k) x e) =
          (sqrtWeightMatrix K w (k + 1) * (incidenceMatrix K k)ᵀ * invSqrtWeightMatrix K w k) *ᵥ
            (fun d ↦ x d) := by
      ext e
      exact adjoint_weightedBoundary_apply_eq_matrix K hw k x e
    rw [hfun, Matrix.mulVec_mulVec]
    congr 2
    rw [symmUpLaplacian_eq_transpose_mul K hw k, Matrix.transpose_mul, Matrix.transpose_mul,
      invSqrtWeightMatrix_transpose, Matrix.transpose_transpose, sqrtWeightMatrix_transpose]
    simp only [Matrix.mul_assoc]
  cases k with
  | zero =>
    rw [K.hodgeLaplacian_zero, ContinuousLinearMap.comp_apply, symmHodgeLaplacian,
      symmDownLaplacian_zero, add_zero]
    exact hup
  | succ n =>
    rw [K.hodgeLaplacian_succ, add_apply, lp.coeFn_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, symmHodgeLaplacian,
      Matrix.add_mulVec, Pi.add_apply, hup]
    congr 1
    rw [adjoint_weightedBoundary_apply_eq_matrix K hw n]
    have hfun :
        (fun d ↦ K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n x d) =
          (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)) *ᵥ
            (fun e ↦ x e) := by
      ext d
      exact weightedBoundary_apply_eq_matrix K hw n x d
    rw [hfun, Matrix.mulVec_mulVec]
    congr 2
    rw [symmDownLaplacian_succ_eq_transpose_mul K hw n, Matrix.transpose_mul, Matrix.transpose_mul,
      sqrtWeightMatrix_transpose, invSqrtWeightMatrix_transpose]
    simp only [Matrix.mul_assoc]

end SymmetricConjugateAndHodgeBridge

end Papers.arxiv_2602_03763
