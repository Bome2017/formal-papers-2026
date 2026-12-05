module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Weighted Discrete Cochain Hodge Laplacians and Betti-Number Preservation

Formalization of Sections 3 (Definitions 3.1 and 3.3, Remark 3.4) and 4 (Lemma 4.3, Propositions
4.4 and 4.5, Remark 4.6) of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`), developing simplicial boundary/coboundary matrices, real
simplicial cohomology, general positive definite cochain metrics, weighted coboundary adjoints,
the weighted discrete Hodge decomposition, and Betti-number preservation for cochain Laplacians.

## Main declarations

- **Boundary, coboundary, and cohomology**: `boundaryMatrix`, `outBoundaryMatrix`,
  `coboundaryMatrix`, `outCoboundaryMatrix`, `coboundary`, `outCoboundary`, `SimplicialCohomology`,
  `finrank_simplicialCohomology_eq_bettiNumber`.
- **Weighted cochain metrics and adjoints (Definitions 3.1, 3.3; Remark 3.4; Lemma 4.3)**:
  `cochainInner`, `diagMetricMatrix`, `cochainAdjointMatrix`, `cochainLaplacianMatrix`,
  `diagCochainAdjointMatrix`, `diagCochainLaplacianMatrix`, `cochainInner_coboundary_eq_adjoint`,
  `cochainAdjointMatrix_unique`.
- **Weighted Hodge theory (Propositions 4.4, 4.5; Remark 4.6)**:
  `cochainLaplacianMatrix_isWeightedSelfAdjoint`, `cochainLaplacianMatrix_weightedPosSemidef`,
  `cochainOrthogonal`, `ker_outCochainAdjointMatrix_eq_cochainOrthogonal`,
  `ker_cochainLaplacianMatrix_eq_ker_coboundary_inf_orthogonal`, `cochainHodge_pairwise_ortho`,
  `sup_cochainHodge_subspaces_eq_top`, `harmonicCochainEquivCohomology`,
  `finrank_ker_cochainLaplacianMatrix_eq_bettiNumber`,
  `finrank_ker_diagCochainLaplacianMatrix_eq_bettiNumber`.

## Source correspondence

- `paper_hodge_star.tex`, Sections 3 and 4 (Definitions 3.1, 3.3; Remarks 3.4, 4.6; Lemma 4.3;
  Propositions 4.4, 4.5).
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_18692

open AbstractSimplicialComplex

section BoundaryCoboundaryCohomology

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Signed simplicial boundary matrix `\partial_{k+1} : C_{k+1}(K) \to C_k(K)` in the ordered
simplex cell basis. -/
def boundaryMatrix (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  Matrix.of fun σ τ ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ τ σ

/-- Definitional entry formula for `boundaryMatrix`. -/
@[simp, grind =]
theorem boundaryMatrix_apply (k : ℕ) (σ : K.RealizationCell k)
    (τ : K.RealizationCell (k + 1)) :
    boundaryMatrix K k σ τ = TauCeti.OrderedSimplicialChain.boundaryCell ℝ τ σ := rfl

/-- Outgoing signed boundary matrix `\partial_k : C_k(K) \to C_{k-1}(K)` (`0` in degree `0`,
`\partial_k` in degree `k \ge 1`). -/
def outBoundaryMatrix :
    (k : ℕ) → Matrix (K.OrderedPrevCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | k + 1 => boundaryMatrix K k

/-- In degree `0`, `outBoundaryMatrix` vanishes. -/
@[simp, grind =]
theorem outBoundaryMatrix_zero : outBoundaryMatrix K 0 = 0 := rfl

/-- In degree `k + 1`, `outBoundaryMatrix` equals `boundaryMatrix K k`. -/
@[simp, grind =]
theorem outBoundaryMatrix_succ (k : ℕ) :
    outBoundaryMatrix K (k + 1) = boundaryMatrix K k := rfl

/-- Coboundary matrix `d_k = \partial_{k+1}^T : C^k(K) \to C^{k+1}(K)`. -/
def coboundaryMatrix (k : ℕ) :
    Matrix (K.RealizationCell (k + 1)) (K.RealizationCell k) ℝ :=
  (boundaryMatrix K k)ᵀ

/-- Definitional equation for `coboundaryMatrix`. -/
theorem coboundaryMatrix_def (k : ℕ) :
    coboundaryMatrix K k = (boundaryMatrix K k)ᵀ := rfl

/-- The transpose of `coboundaryMatrix K k` recovers `boundaryMatrix K k`. -/
@[simp]
theorem coboundaryMatrix_transpose (k : ℕ) :
    (coboundaryMatrix K k)ᵀ = boundaryMatrix K k :=
  Matrix.transpose_transpose _

/-- Entry formula for `coboundaryMatrix`: `(d_k)_{\tau,\sigma} = (\partial_{k+1})_{\sigma,\tau}`. -/
@[simp, grind =]
theorem coboundaryMatrix_apply (k : ℕ) (τ : K.RealizationCell (k + 1))
    (σ : K.RealizationCell k) :
    coboundaryMatrix K k τ σ = boundaryMatrix K k σ τ := rfl

/-- Incoming coboundary matrix `d_{k-1} = \partial_k^T : C^{k-1}(K) \to C^k(K)` (`0` in degree `0`,
`d_m` in degree `m + 1`). -/
def outCoboundaryMatrix (k : ℕ) :
    Matrix (K.RealizationCell k) (K.OrderedPrevCell k) ℝ :=
  (outBoundaryMatrix K k)ᵀ

/-- In degree `0`, `outCoboundaryMatrix` vanishes. -/
@[simp, grind =]
theorem outCoboundaryMatrix_zero : outCoboundaryMatrix K 0 = 0 := rfl

/-- In degree `k + 1`, `outCoboundaryMatrix` equals `coboundaryMatrix K k`. -/
@[simp, grind =]
theorem outCoboundaryMatrix_succ (k : ℕ) :
    outCoboundaryMatrix K (k + 1) = coboundaryMatrix K k := rfl

/-- Coordinate-free simplicial coboundary operator `d_k : C^k(K) \to C^{k+1}(K)` defined without
finiteness hypotheses by `(d_k \alpha)(\tau) = \sum_j (-1)^j \alpha(\tau.face j)`. -/
def coboundary (k : ℕ) :
    (K.RealizationCell k → ℝ) →ₗ[ℝ] (K.RealizationCell (k + 1) → ℝ) where
  toFun α τ := ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * α (τ.face j)
  map_add' α β := by
    ext τ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r α := by
    ext τ
    simp [Finset.mul_sum, mul_left_comm]

/-- Evaluation of `coboundary K k` at a cell `\tau`. -/
@[simp, grind =]
theorem coboundary_apply (k : ℕ) (α : K.RealizationCell k → ℝ)
    (τ : K.RealizationCell (k + 1)) :
    coboundary K k α τ = ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * α (τ.face j) := rfl

/-- Incoming coboundary linear map `d_{k-1} : C^{k-1}(K) \to C^k(K)` (`0` at degree `0`,
`coboundary K m` at degree `m + 1`). -/
def outCoboundary :
    (k : ℕ) → (K.OrderedPrevCell k → ℝ) →ₗ[ℝ] (K.RealizationCell k → ℝ)
  | 0 => 0
  | k + 1 => coboundary K k

/-- In degree `0`, `outCoboundary` vanishes. -/
@[simp, grind =]
theorem outCoboundary_zero : outCoboundary K 0 = 0 := rfl

/-- In degree `k + 1`, `outCoboundary` equals `coboundary K k`. -/
@[simp, grind =]
theorem outCoboundary_succ (k : ℕ) : outCoboundary K (k + 1) = coboundary K k := rfl

/-- Coboundary complex identity `d_{k+1} \circ d_k = 0` on cochains. -/
@[simp]
theorem coboundary_comp_coboundary (k : ℕ) :
    (coboundary K (k + 1)).comp (coboundary K k) = 0 := by
  ext α μ
  simp only [LinearMap.coe_comp, Function.comp_apply, coboundary_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ α ((μ.face i).face j)) fun i j hij ↦ congrArg α (by
        simpa [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] using
          (RealizationCell.face_face μ i.castSucc j).symm)

/-- Incoming coboundary composed with outgoing coboundary vanishes in every degree `k`. -/
@[simp]
theorem coboundary_comp_outCoboundary (k : ℕ) :
    (coboundary K k).comp (outCoboundary K k) = 0 := by
  cases k with
  | zero => simp
  | succ m => exact coboundary_comp_coboundary K m

/-- Every coboundary lies in `\ker d_k`. -/
theorem range_outCoboundary_le_ker_coboundary (k : ℕ) :
    LinearMap.range (outCoboundary K k) ≤ LinearMap.ker (coboundary K k) :=
  LinearMap.range_le_ker_iff.mpr (coboundary_comp_outCoboundary K k)

/-- Concrete `k`-th real simplicial cohomology
`H^k(K; \mathbb{R}) = \ker d_k / \mathrm{im} d_{k-1}`. -/
abbrev SimplicialCohomology (k : ℕ) : Type _ :=
  LinearMap.ker (coboundary K k) ⧸
    (LinearMap.range (outCoboundary K k)).comap (LinearMap.ker (coboundary K k)).subtype

/-- Entrywise pairing between a cochain `\alpha` and the boundary of a cell `\tau`. -/
private theorem sum_boundaryCell_mul {k : ℕ} [Fintype (K.RealizationCell k)]
    (τ : K.RealizationCell (k + 1)) (α : K.RealizationCell k → ℝ) :
    ∑ σ : K.RealizationCell k, TauCeti.OrderedSimplicialChain.boundaryCell ℝ τ σ * α σ =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * α (τ.face j) := by
  classical
  have hzero : ∀ σ ∈ (Finset.univ : Finset (K.RealizationCell k)),
      σ ∉ Finset.univ.image τ.face →
      TauCeti.OrderedSimplicialChain.boundaryCell ℝ τ σ * α σ = 0 := by
    intro σ _ hσ
    have hnot : ¬ σ.1.1 ⊆ τ.1.1 := by
      intro hsub
      obtain ⟨j, rfl⟩ := (τ.exists_face_eq_iff_subset σ).mpr hsub
      exact hσ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ τ σ hnot,
      zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ.face)) hzero,
    Finset.sum_image (fun i _ j _ hij ↦ τ.face_injective hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]

/-- Matrix-vector multiplication by `coboundaryMatrix K k` coincides with `coboundary K k`. -/
theorem coboundaryMatrix_mulVec_eq {k : ℕ} [Fintype (K.RealizationCell k)]
    (α : K.RealizationCell k → ℝ) :
    coboundaryMatrix K k *ᵥ α = coboundary K k α := by
  ext τ
  simp only [Matrix.mulVec, dotProduct, coboundaryMatrix_apply, boundaryMatrix_apply,
    coboundary_apply]
  exact sum_boundaryCell_mul K τ α

/-- `outCoboundaryMatrix K k *ᵥ α` coincides with `outCoboundary K k α`. -/
theorem outCoboundaryMatrix_mulVec_eq {k : ℕ} [Fintype (K.OrderedPrevCell k)]
    (α : K.OrderedPrevCell k → ℝ) :
    outCoboundaryMatrix K k *ᵥ α = outCoboundary K k α := by
  cases k with
  | zero => ext σ; simp
  | succ m =>
    let _ : Fintype (K.RealizationCell m) := ‹Fintype (K.OrderedPrevCell (m + 1))›
    exact coboundaryMatrix_mulVec_eq K α

section FiniteMatrixRelations

variable [Finite (TauCeti.SetLike.Face K)]

/-- Multiplication by `boundaryMatrix K k` agrees with `TauCeti.OrderedSimplicialChain.boundary`
under `Finsupp.equivFunOnFinite`. -/
theorem boundaryMatrix_mulVec_eq {k : ℕ} [Fintype (K.RealizationCell (k + 1))]
    (x : K.RealizationCell (k + 1) → ℝ) (σ : K.RealizationCell k) :
    (boundaryMatrix K k *ᵥ x) σ =
      TauCeti.OrderedSimplicialChain.boundary ℝ k
        (Finsupp.equivFunOnFinite.symm x) σ := by
  classical
  have hx : Finsupp.equivFunOnFinite.symm x =
      ∑ τ : K.RealizationCell (k + 1), x τ • Finsupp.single τ (1 : ℝ) := by
    ext τ
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.finsetSum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hx, map_sum, Finsupp.finsetSum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, boundaryMatrix_apply, mul_comm]

/-- Simplicial matrix identity `\partial_{k+1} \partial_{k+2} = 0`. -/
theorem boundaryMatrix_mul_boundaryMatrix {k : ℕ} [Fintype (K.RealizationCell (k + 1))] :
    boundaryMatrix K k * boundaryMatrix K (k + 1) = 0 := by
  let := Fintype.ofFinite (K.RealizationCell (k + 2))
  ext σ μ
  have hsingle : (boundaryMatrix K k * boundaryMatrix K (k + 1)) σ μ =
      (boundaryMatrix K k *ᵥ ((boundaryMatrix K (k + 1)) *ᵥ Pi.single μ 1)) σ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hsingle, boundaryMatrix_mulVec_eq K ((boundaryMatrix K (k + 1)) *ᵥ Pi.single μ 1) σ]
  have hmem : ∀ z : K.RealizationCell (k + 2) → ℝ,
      Finsupp.equivFunOnFinite.symm ((boundaryMatrix K (k + 1)) *ᵥ z) =
        TauCeti.OrderedSimplicialChain.boundary ℝ (k + 1)
          (Finsupp.equivFunOnFinite.symm z) := fun z ↦ by
    ext τ
    simpa only [Finsupp.coe_equivFunOnFinite_symm] using boundaryMatrix_mulVec_eq K z τ
  rw [hmem, ← LinearMap.comp_apply, TauCeti.OrderedSimplicialChain.boundary_boundary]
  rfl

/-- Outgoing simplicial matrix identity `\partial_k \partial_{k+1} = 0`. -/
theorem outBoundaryMatrix_mul_boundaryMatrix (k : ℕ) [Fintype (K.RealizationCell k)] :
    outBoundaryMatrix K k * boundaryMatrix K k = 0 := by
  cases k with
  | zero => simp
  | succ m => exact boundaryMatrix_mul_boundaryMatrix K

/-- Coboundary matrix identity `d_{k+1} d_k = 0`. -/
theorem coboundaryMatrix_mul_coboundaryMatrix (k : ℕ) [Fintype (K.RealizationCell (k + 1))] :
    coboundaryMatrix K (k + 1) * coboundaryMatrix K k = 0 := by
  rw [coboundaryMatrix, coboundaryMatrix, ← Matrix.transpose_mul,
    boundaryMatrix_mul_boundaryMatrix K, Matrix.transpose_zero]

/-- Coboundary matrix identity `d_k d_{k-1} = 0`. -/
theorem coboundaryMatrix_mul_outCoboundaryMatrix (k : ℕ) [Fintype (K.RealizationCell k)] :
    coboundaryMatrix K k * outCoboundaryMatrix K k = 0 := by
  cases k with
  | zero => simp
  | succ m => exact coboundaryMatrix_mul_coboundaryMatrix K m

private theorem finrank_range_coboundary_eq_boundary (k : ℕ) :
    Module.finrank ℝ (LinearMap.range (coboundary K k)) =
      Module.finrank ℝ
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k)) := by
  classical
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let eFin : (K.RealizationCell k → ℝ) ≃ₗ[ℝ] (K.RealizationCell k →₀ ℝ) :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (K.RealizationCell k)).symm
  let eFinp := Finsupp.linearEquivFunOnFinite ℝ ℝ (K.RealizationCell (k + 1))
  have h1 : LinearMap.range (coboundary K k) = LinearMap.range (coboundaryMatrix K k).mulVecLin :=
    congrArg LinearMap.range (LinearMap.ext fun α ↦ (coboundaryMatrix_mulVec_eq K α).symm)
  have h2 : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k) =
      (LinearMap.range (boundaryMatrix K k).mulVecLin).map eFin.toLinearMap := by
    ext u
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨boundaryMatrix K k *ᵥ eFinp v, ⟨eFinp v, rfl⟩, ?_⟩
      ext σ
      change (boundaryMatrix K k *ᵥ eFinp v) σ = _
      rw [boundaryMatrix_mulVec_eq K, show Finsupp.equivFunOnFinite.symm (eFinp v) = v by
        ext; rfl]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
      ext σ
      change (TauCeti.OrderedSimplicialChain.boundary ℝ k (Finsupp.equivFunOnFinite.symm x)) σ =
        (boundaryMatrix K k *ᵥ x) σ
      rw [← boundaryMatrix_mulVec_eq K x σ]
  have heq := (Submodule.equivMapOfInjective eFin.toLinearMap eFin.injective
    (LinearMap.range (boundaryMatrix K k).mulVecLin)).finrank_eq
  rw [h1, h2, ← heq]
  change (coboundaryMatrix K k).rank = (boundaryMatrix K k).rank
  rw [coboundaryMatrix, Matrix.rank_transpose]

private theorem finrank_range_outCoboundary_eq (k : ℕ) :
    Module.finrank ℝ (LinearMap.range (outCoboundary K k)) =
      Module.finrank ℝ (LinearMap.range (K.orderedOutBoundary ℝ k)) := by
  cases k with
  | zero =>
    rw [outCoboundary_zero, orderedOutBoundary_zero, LinearMap.range_zero, LinearMap.range_zero]
    simp
  | succ m =>
    rw [outCoboundary_succ, orderedOutBoundary_succ]
    exact finrank_range_coboundary_eq_boundary K m

private theorem finrank_quotient_comap_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] {Z B : Submodule ℝ V} (hBZ : B ≤ Z) :
    Module.finrank ℝ (Z ⧸ B.comap Z.subtype) + Module.finrank ℝ B = Module.finrank ℝ Z := by
  have heB : B.comap Z.subtype ≃ₗ[ℝ] B :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective Z) _).trans
      (LinearEquiv.ofEq _ B (by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hBZ]))
  simpa [heB.finrank_eq] using Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)

/-- Duality of Betti numbers: over `\mathbb{R}`, the `k`-th simplicial cohomology
dimension equals the `k`-th simplicial Betti number `\dim H^k(K; \mathbb{R}) = \beta_k(K)`. -/
theorem finrank_simplicialCohomology_eq_bettiNumber (k : ℕ) :
    Module.finrank ℝ (SimplicialCohomology K k) = K.bettiNumber ℝ k := by
  let := Fintype.ofFinite (K.RealizationCell k)
  have hcohom := finrank_quotient_comap_add (range_outCoboundary_le_ker_coboundary K k)
  have hhom := finrank_quotient_comap_add (K.boundary_le_ker_orderedOutBoundary ℝ k)
  have hrn_c := LinearMap.finrank_range_add_finrank_ker (coboundary K k)
  have hrn_h := LinearMap.finrank_range_add_finrank_ker (K.orderedOutBoundary ℝ k)
  have hcochain_dim : Module.finrank ℝ (K.RealizationCell k → ℝ) = K.faceCount k := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, K.natCard_realizationCell_eq_faceCount]
  have hchain_dim : Module.finrank ℝ (K.RealizationCell k →₀ ℝ) = K.faceCount k :=
    K.finrank_orderedSimplicialChain ℝ k
  rw [hcochain_dim] at hrn_c
  rw [hchain_dim] at hrn_h
  have h1 := finrank_range_coboundary_eq_boundary K k
  have h2 := finrank_range_outCoboundary_eq K k
  change Module.finrank ℝ (SimplicialCohomology K k) =
    Module.finrank ℝ (LinearMap.ker (K.orderedOutBoundary ℝ k) ⧸
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℝ k)).comap
        (LinearMap.ker (K.orderedOutBoundary ℝ k)).subtype)
  dsimp only [SimplicialCohomology]
  omega

end FiniteMatrixRelations

end BoundaryCoboundaryCohomology

section WeightedCochainHodge

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Cochain inner product `\langle \alpha, \beta \rangle_M = \alpha^T M \beta` induced by `M`. -/
def cochainInner {n : Type*} [Fintype n] (M : Matrix n n ℝ) (α β : n → ℝ) : ℝ :=
  α ⬝ᵥ (M *ᵥ β)

/-- Definitional formula for `cochainInner`. -/
@[simp, grind =]
theorem cochainInner_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (α β : n → ℝ) :
    cochainInner M α β = α ⬝ᵥ (M *ᵥ β) := rfl

/-- Symmetry of `cochainInner M` when `M` is symmetric (`M.IsHermitian`). -/
theorem cochainInner_comm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (α β : n → ℝ) : cochainInner M α β = cochainInner M β α := by
  simp only [cochainInner_def]
  rw [← Matrix.dotProduct_transpose_mulVec, show Mᵀ = M from hM.eq]

/-- Linearity in the right slot of `cochainInner`. -/
theorem cochainInner_add_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (α β γ : n → ℝ) :
    cochainInner M α (β + γ) = cochainInner M α β + cochainInner M α γ := by
  simp only [cochainInner_def, Matrix.mulVec_add, dotProduct_add]

/-- Positive definiteness of `cochainInner M` when `M.PosDef`. -/
theorem cochainInner_pos {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef)
    {α : n → ℝ} (hα : α ≠ 0) : 0 < cochainInner M α α := by
  simpa only [cochainInner_def, star_trivial] using hM.dotProduct_mulVec_pos hα

/-- Positive semidefiniteness of `cochainInner M` when `M.PosSemidef`. -/
theorem cochainInner_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (α : n → ℝ) : 0 ≤ cochainInner M α α := by
  simpa only [cochainInner_def, star_trivial] using hM.dotProduct_mulVec_nonneg α

/-- If `M.PosDef` and `cochainInner M α α = 0`, then `α = 0`. -/
theorem eq_zero_of_cochainInner_self_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) {α : n → ℝ} (h0 : cochainInner M α α = 0) : α = 0 := by
  by_contra hne; exact absurd h0 (cochainInner_pos hM hne).ne'

/-- Diagonal cochain metric matrix `W_k = \mathrm{diag}\{w_k(\sigma)\}` associated with a weight
family `w`. -/
def diagMetricMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ := by
  classical
  exact Matrix.diagonal (w k)

omit [Finite (TauCeti.SetLike.Face K)] in
/-- Diagonal matrix equality for `diagMetricMatrix`. -/
theorem diagMetricMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [DecidableEq (K.RealizationCell k)] :
    diagMetricMatrix K w k = Matrix.diagonal (w k) := by dsimp [diagMetricMatrix]; congr!

/-- If every weight `w k \sigma > 0`, `diagMetricMatrix K w k` is positive definite. -/
theorem posDef_diagMetricMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ)
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) : (diagMetricMatrix K w k).PosDef := by
  classical
  let := Fintype.ofFinite (K.RealizationCell k)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, diagMetricMatrix,
      Matrix.diagonal_transpose]
  · obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hx
    have hsum : star x ⬝ᵥ (diagMetricMatrix K w k *ᵥ x) = ∑ τ, w k τ * x τ ^ 2 := by
      simp [dotProduct, diagMetricMatrix, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [hsum]
    exact Finset.sum_pos' (fun τ _ ↦ mul_nonneg (hw k τ).le (sq_nonneg _))
      ⟨σ, Finset.mem_univ σ, mul_pos (hw k σ) (sq_pos_of_ne_zero hσ)⟩

/-- Weighted coboundary adjoint matrix `\delta_{k+1}^M = M_k^{-1} d_k^T M_{k+1}`. -/
def cochainAdjointMatrix (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ)
    (k : ℕ) : Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := Classical.decEq (K.RealizationCell k)
  (M k)⁻¹ * (coboundaryMatrix K k)ᵀ * M (k + 1)

/-- Previous-degree metric matrix `M_{k-1}` on `K.OrderedPrevCell k` (empty `0 × 0` matrix on
`PEmpty` at degree `0`, and `M m` at degree `m + 1`). -/
def prevMetricMatrix (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) :
    (k : ℕ) → Matrix (K.OrderedPrevCell k) (K.OrderedPrevCell k) ℝ
  | 0 => Matrix.of fun (i _ : PEmpty) ↦ PEmpty.elim i
  | k + 1 => M k

omit [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] in
/-- Degree-successor simplification for `prevMetricMatrix`. -/
@[simp, grind =]
theorem prevMetricMatrix_succ (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ)
    (k : ℕ) : prevMetricMatrix K M (k + 1) = M k := rfl

omit [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] in
/-- Positive definiteness passes to `prevMetricMatrix`. -/
theorem posDef_prevMetricMatrix
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ k, (M k).PosDef) (k : ℕ) : (prevMetricMatrix K M k).PosDef := by
  cases k with
  | zero =>
    refine ⟨?_, fun x hx ↦ absurd (Finsupp.ext fun i ↦ PEmpty.elim i) hx⟩
    ext i; exact PEmpty.elim i
  | succ m => exact hM m

omit [LinearOrder ι] in
/-- Finiteness of `K.OrderedPrevCell k` when `K` has finitely many faces. -/
theorem finite_orderedPrevCell (k : ℕ) : Finite (K.OrderedPrevCell k) := by
  cases k with
  | zero => exact inferInstanceAs (Finite PEmpty)
  | succ m => exact inferInstanceAs (Finite (K.RealizationCell m))

/-- Outgoing weighted coboundary adjoint matrix `\delta_k^M` (`0` at degree `0`,
`\delta_{m+1}^M` at degree `m + 1`). -/
def outCochainAdjointMatrix (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) :
    (k : ℕ) → Matrix (K.OrderedPrevCell k) (K.RealizationCell k) ℝ
  | 0 => 0
  | k + 1 => cochainAdjointMatrix K M k

/-- In degree `0`, `outCochainAdjointMatrix` vanishes. -/
@[simp, grind =]
theorem outCochainAdjointMatrix_zero
    (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) :
    outCochainAdjointMatrix K M 0 = 0 := rfl

/-- In degree `k + 1`, `outCochainAdjointMatrix` equals `cochainAdjointMatrix K M k`. -/
@[simp, grind =]
theorem outCochainAdjointMatrix_succ
    (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) (k : ℕ) :
    outCochainAdjointMatrix K M (k + 1) = cochainAdjointMatrix K M k := rfl

/-- Weighted discrete Hodge Laplacian `\Delta_k^M = \delta_{k+1}^M d_k + d_{k-1} \delta_k^M` for
an arbitrary cochain metric family `M`. -/
def cochainLaplacianMatrix
    (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  cochainAdjointMatrix K M k * coboundaryMatrix K k +
    outCoboundaryMatrix K k * outCochainAdjointMatrix K M k

/-- Expanded matrix formula for `cochainAdjointMatrix`. -/
theorem cochainAdjointMatrix_eq
    (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ)
    (k : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    [DecidableEq (K.RealizationCell k)] :
    cochainAdjointMatrix K M k = (M k)⁻¹ * (coboundaryMatrix K k)ᵀ * M (k + 1) := by
  dsimp [cochainAdjointMatrix]; congr!

/-- Expanded matrix formula for `cochainLaplacianMatrix`. -/
theorem cochainLaplacianMatrix_eq
    (M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ)
    (k : ℕ) [Fintype (K.RealizationCell (k + 1))] [Fintype (K.OrderedPrevCell k)] :
    cochainLaplacianMatrix K M k =
      cochainAdjointMatrix K M k * coboundaryMatrix K k +
        outCoboundaryMatrix K k * outCochainAdjointMatrix K M k := by
  dsimp [cochainLaplacianMatrix]; congr!

/-- Specialization of `cochainAdjointMatrix` to positive diagonal Hodge star matrices
`W_k = \mathrm{diag}\{w_k(\sigma)\}`. -/
abbrev diagCochainAdjointMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  cochainAdjointMatrix K (diagMetricMatrix K w) k

/-- Specialization of `cochainLaplacianMatrix` to positive diagonal Hodge star matrices
`W_k = \mathrm{diag}\{w_k(\sigma)\}`. -/
abbrev diagCochainLaplacianMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  cochainLaplacianMatrix K (diagMetricMatrix K w) k

private theorem mul_nonsing_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (hM.det_pos.ne').isUnit

/-- Weighted adjoint identity: with respect to the inner products `\langle \cdot, \cdot \rangle_M`,
the adjoint of `d_k = coboundaryMatrix K k` is `\delta_{k+1}^M = M_k^{-1} d_k^T M_{k+1}`. -/
theorem cochainInner_coboundary_eq_adjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} {k : ℕ}
    (hMk : (M k).PosDef) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    (α : K.RealizationCell k → ℝ) (β : K.RealizationCell (k + 1) → ℝ) :
    cochainInner (M (k + 1)) (coboundaryMatrix K k *ᵥ α) β =
      cochainInner (M k) α (cochainAdjointMatrix K M k *ᵥ β) := by
  classical
  have hm_inv : M k * (M k)⁻¹ = 1 := mul_nonsing_inv_of_posDef hMk
  rw [cochainAdjointMatrix_eq K M k]
  simp only [cochainInner_def]
  calc (coboundaryMatrix K k *ᵥ α) ⬝ᵥ (M (k + 1) *ᵥ β)
      = (M (k + 1) *ᵥ β) ⬝ᵥ (coboundaryMatrix K k *ᵥ α) := dotProduct_comm _ _
    _ = ((coboundaryMatrix K k)ᵀ *ᵥ (M (k + 1) *ᵥ β)) ⬝ᵥ α := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = α ⬝ᵥ ((coboundaryMatrix K k)ᵀ *ᵥ (M (k + 1) *ᵥ β)) := dotProduct_comm _ _
    _ = α ⬝ᵥ ((M k * (M k)⁻¹) *ᵥ ((coboundaryMatrix K k)ᵀ *ᵥ (M (k + 1) *ᵥ β))) := by
        rw [hm_inv, Matrix.one_mulVec]
    _ = α ⬝ᵥ (M k *ᵥ (((M k)⁻¹ * (coboundaryMatrix K k)ᵀ * M (k + 1)) *ᵥ β)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Degree-indexed adjoint identity for `outCoboundaryMatrix K k` and
`outCochainAdjointMatrix K M k`. -/
theorem cochainInner_outCoboundary_eq_adjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.OrderedPrevCell k)] [Fintype (K.RealizationCell k)]
    (α : K.OrderedPrevCell k → ℝ) (β : K.RealizationCell k → ℝ) :
    cochainInner (M k) (outCoboundaryMatrix K k *ᵥ α) β =
      cochainInner (prevMetricMatrix K M k) α (outCochainAdjointMatrix K M k *ᵥ β) := by
  cases k with
  | zero => simp [cochainInner_def, outCoboundaryMatrix_zero, outCochainAdjointMatrix]
  | succ m =>
    let _ : Fintype (K.RealizationCell m) := ‹Fintype (K.OrderedPrevCell (m + 1))›
    exact cochainInner_coboundary_eq_adjoint K (hM m) α β

/-- Uniqueness of the weighted adjoint: any linear map `T` satisfying
`\langle d_k \alpha, \beta \rangle_{k+1, M} = \langle \alpha, T \beta \rangle_{k, M}` equals
`\delta_{k+1}^M`. -/
theorem cochainAdjointMatrix_unique
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} {k : ℕ}
    (hMk : (M k).PosDef) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    (T : (K.RealizationCell (k + 1) → ℝ) →ₗ[ℝ] (K.RealizationCell k → ℝ))
    (hT : ∀ α β, cochainInner (M (k + 1)) (coboundaryMatrix K k *ᵥ α) β =
      cochainInner (M k) α (T β))
    (β : K.RealizationCell (k + 1) → ℝ) :
    T β = cochainAdjointMatrix K M k *ᵥ β := by
  let δ := cochainAdjointMatrix K M k *ᵥ β
  have horth : cochainInner (M k) (T β - δ) (T β - δ) = 0 := by
    have hdiff :=
      (hT (T β - δ) β).symm.trans (cochainInner_coboundary_eq_adjoint K hMk (T β - δ) β)
    simp only [cochainInner_def, Matrix.mulVec_sub, dotProduct_sub] at hdiff ⊢; linarith
  exact sub_eq_zero.mp (eq_zero_of_cochainInner_self_eq_zero hMk horth)

/-- Positive diagonal specialization of the weighted adjoint identity. -/
theorem cochainInner_coboundary_eq_diagAdjoint
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    (α : K.RealizationCell k → ℝ) (β : K.RealizationCell (k + 1) → ℝ) :
    cochainInner (diagMetricMatrix K w (k + 1)) (coboundaryMatrix K k *ᵥ α) β =
      cochainInner (diagMetricMatrix K w k) α (diagCochainAdjointMatrix K w k *ᵥ β) :=
  cochainInner_coboundary_eq_adjoint K (posDef_diagMetricMatrix K w hw k) α β

/-- Bilinear expansion of the weighted cochain Laplacian:
`\langle \Delta_k^M \alpha, \beta \rangle_{k, M} =
\langle d_k \alpha, d_k \beta \rangle_{k+1, M} +
\langle \delta_k^M \alpha, \delta_k^M \beta \rangle_{k-1, M}`. -/
theorem cochainInner_cochainLaplacianMatrix
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    [Fintype (K.OrderedPrevCell k)] (α β : K.RealizationCell k → ℝ) :
    cochainInner (M k) (cochainLaplacianMatrix K M k *ᵥ α) β =
      cochainInner (M (k + 1)) (coboundaryMatrix K k *ᵥ α) (coboundaryMatrix K k *ᵥ β) +
        cochainInner (prevMetricMatrix K M k)
          (outCochainAdjointMatrix K M k *ᵥ α) (outCochainAdjointMatrix K M k *ᵥ β) := by
  have hMk : (M k).PosDef := hM k
  have hMkp : (M (k + 1)).PosDef := hM (k + 1)
  have hmul : cochainLaplacianMatrix K M k *ᵥ α =
      cochainAdjointMatrix K M k *ᵥ (coboundaryMatrix K k *ᵥ α) +
        outCoboundaryMatrix K k *ᵥ (outCochainAdjointMatrix K M k *ᵥ α) := by
    rw [cochainLaplacianMatrix_eq K, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, cochainInner_comm hMk.isHermitian, cochainInner_add_right,
    cochainInner_comm hMk.isHermitian, cochainInner_comm hMk.isHermitian β]
  have t1 : cochainInner (M k) (cochainAdjointMatrix K M k *ᵥ (coboundaryMatrix K k *ᵥ α)) β =
      cochainInner (M (k + 1)) (coboundaryMatrix K k *ᵥ α) (coboundaryMatrix K k *ᵥ β) := by
    rw [cochainInner_comm hMk.isHermitian, ← cochainInner_coboundary_eq_adjoint K hMk β,
      cochainInner_comm hMkp.isHermitian]
  have t2 : cochainInner (M k)
        (outCoboundaryMatrix K k *ᵥ (outCochainAdjointMatrix K M k *ᵥ α)) β =
      cochainInner (prevMetricMatrix K M k)
        (outCochainAdjointMatrix K M k *ᵥ α) (outCochainAdjointMatrix K M k *ᵥ β) :=
    cochainInner_outCoboundary_eq_adjoint K hM k _ β
  rw [t1, t2]

/-- Weighted self-adjointness: `\Delta_k^M` is self-adjoint with respect to
`\langle \cdot, \cdot \rangle_{k, M}` for any positive definite metrics `M`. -/
theorem cochainLaplacianMatrix_isWeightedSelfAdjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] (α β : K.RealizationCell k → ℝ) :
    cochainInner (M k) (cochainLaplacianMatrix K M k *ᵥ α) β =
      cochainInner (M k) α (cochainLaplacianMatrix K M k *ᵥ β) := by
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  rw [cochainInner_cochainLaplacianMatrix K hM k α β, cochainInner_comm (hM k).isHermitian α,
    cochainInner_cochainLaplacianMatrix K hM k β α, cochainInner_comm (hM (k + 1)).isHermitian,
    cochainInner_comm (posDef_prevMetricMatrix K hM k).isHermitian]

/-- Matrix criterion for weighted self-adjointness: `M_k \Delta_k^M` is symmetric. -/
theorem isSymm_metric_mul_cochainLaplacianMatrix
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    (M k * cochainLaplacianMatrix K M k).IsSymm := by
  classical
  ext σ τ; rw [Matrix.transpose_apply]
  have hsa := cochainLaplacianMatrix_isWeightedSelfAdjoint K hM k (Pi.single τ 1) (Pi.single σ 1)
  have h1 : cochainInner (M k) (cochainLaplacianMatrix K M k *ᵥ Pi.single τ 1) (Pi.single σ 1) =
      (M k * cochainLaplacianMatrix K M k) σ τ := by
    rw [cochainInner_comm (hM k).isHermitian, cochainInner_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one]
    simp [dotProduct, Matrix.col_apply, Pi.single_apply]
  have h2 : cochainInner (M k) (Pi.single τ 1) (cochainLaplacianMatrix K M k *ᵥ Pi.single σ 1) =
      (M k * cochainLaplacianMatrix K M k) τ σ := by
    rw [cochainInner_def, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    simp [dotProduct, Matrix.col_apply, Pi.single_apply]
  rw [h1, h2] at hsa; exact hsa.symm

/-- Weighted positive semidefiniteness: `\langle \Delta_k^M \alpha, \alpha \rangle_{k, M} \ge 0`
for all `\alpha \in C^k(K)`. -/
theorem cochainLaplacianMatrix_weightedPosSemidef
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] (α : K.RealizationCell k → ℝ) :
    0 ≤ cochainInner (M k) (cochainLaplacianMatrix K M k *ᵥ α) α := by
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  rw [cochainInner_cochainLaplacianMatrix K hM k α α]
  exact add_nonneg (cochainInner_nonneg (hM (k + 1)).posSemidef _)
    (cochainInner_nonneg (posDef_prevMetricMatrix K hM k).posSemidef _)

/-- Weighted self-adjointness and positive semidefiniteness specialized to positive diagonal
weights `w`. -/
theorem diagCochainLaplacianMatrix_isWeightedSelfAdjoint_and_posSemidef
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    (∀ α β : K.RealizationCell k → ℝ,
      cochainInner (diagMetricMatrix K w k) (diagCochainLaplacianMatrix K w k *ᵥ α) β =
        cochainInner (diagMetricMatrix K w k) α (diagCochainLaplacianMatrix K w k *ᵥ β)) ∧
    (∀ α : K.RealizationCell k → ℝ,
      0 ≤ cochainInner (diagMetricMatrix K w k) (diagCochainLaplacianMatrix K w k *ᵥ α) α) :=
  ⟨cochainLaplacianMatrix_isWeightedSelfAdjoint K (posDef_diagMetricMatrix K w hw) k,
    cochainLaplacianMatrix_weightedPosSemidef K (posDef_diagMetricMatrix K w hw) k⟩

/-- Harmonic characterization: `\Delta_k^M \alpha = 0` iff `d_k \alpha = 0` and
`\delta_k^M \alpha = 0`. -/
theorem mulVec_cochainLaplacianMatrix_eq_zero_iff
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] (α : K.RealizationCell k → ℝ) :
    cochainLaplacianMatrix K M k *ᵥ α = 0 ↔
      coboundary K k α = 0 ∧ outCochainAdjointMatrix K M k *ᵥ α = 0 := by
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  have hMkp : (M (k + 1)).PosDef := hM (k + 1)
  have hMprev : (prevMetricMatrix K M k).PosDef := posDef_prevMetricMatrix K hM k
  rw [← coboundaryMatrix_mulVec_eq K α]
  constructor
  · intro hzero
    have hinn : cochainInner (M k) (cochainLaplacianMatrix K M k *ᵥ α) α = 0 := by
      simp [cochainInner_def, hzero]
    rw [cochainInner_cochainLaplacianMatrix K hM k α α] at hinn
    have hn1 := cochainInner_nonneg hMkp.posSemidef (coboundaryMatrix K k *ᵥ α)
    have hn2 := cochainInner_nonneg hMprev.posSemidef (outCochainAdjointMatrix K M k *ᵥ α)
    exact ⟨eq_zero_of_cochainInner_self_eq_zero hMkp (by linarith),
      eq_zero_of_cochainInner_self_eq_zero hMprev (by linarith)⟩
  · rintro ⟨hd, hδ⟩
    rw [cochainLaplacianMatrix_eq K, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hd, hδ, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- The `M`-orthogonal complement `S^{\perp_M} = \{ \alpha : \forall \beta \in S, \langle \beta,
\alpha \rangle_M = 0 \}` of a subspace `S \le (n \to \mathbb{R})`. -/
def cochainOrthogonal {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (S : Submodule ℝ (n → ℝ)) : Submodule ℝ (n → ℝ) where
  carrier := {α | ∀ β ∈ S, cochainInner M β α = 0}
  zero_mem' _ _ := by simp [cochainInner_def]
  add_mem' hx hy β hβ := by rw [cochainInner_add_right, hx β hβ, hy β hβ, add_zero]
  smul_mem' r α hα β hβ := by
    have h0 : β ⬝ᵥ (M *ᵥ α) = 0 := hα β hβ
    simp [cochainInner_def, Matrix.mulVec_smul, dotProduct_smul, h0]

/-- Membership characterization for `cochainOrthogonal`. -/
@[simp, grind =]
theorem mem_cochainOrthogonal_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    {S : Submodule ℝ (n → ℝ)} {α : n → ℝ} :
    α ∈ cochainOrthogonal M S ↔ ∀ β ∈ S, cochainInner M β α = 0 := Iff.rfl

/-- Any subspace is disjoint from its `cochainOrthogonal` complement when `M.PosDef`. -/
theorem disjoint_cochainOrthogonal {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef)
    (S : Submodule ℝ (n → ℝ)) : Disjoint S (cochainOrthogonal M S) := by
  rw [Submodule.disjoint_def]
  exact fun x hx hx_orth ↦ eq_zero_of_cochainInner_self_eq_zero hM (hx_orth x hx)

/-- Kernel of the outgoing weighted adjoint equals the `M`-orthogonal complement of coboundaries:
`\ker \delta_k^M = (\mathrm{im} d_{k-1})^{\perp_M}`. -/
theorem ker_outCochainAdjointMatrix_eq_cochainOrthogonal
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin =
      cochainOrthogonal (M k) (LinearMap.range (outCoboundary K k)) := by
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  ext α
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_cochainOrthogonal_iff]
  constructor
  · rintro hα β ⟨x, rfl⟩
    rw [← outCoboundaryMatrix_mulVec_eq K x,
      cochainInner_outCoboundary_eq_adjoint K hM k x α, hα]
    simp [cochainInner_def]
  · intro hα
    have h0 : cochainInner (prevMetricMatrix K M k)
        (outCochainAdjointMatrix K M k *ᵥ α) (outCochainAdjointMatrix K M k *ᵥ α) = 0 := by
      rw [← cochainInner_outCoboundary_eq_adjoint K hM k _ α, outCoboundaryMatrix_mulVec_eq K]
      exact hα _ ⟨_, rfl⟩
    exact eq_zero_of_cochainInner_self_eq_zero (posDef_prevMetricMatrix K hM k) h0

/-- Harmonic cochain characterization:
`\ker \Delta_k^M = \ker d_k \cap (\mathrm{im} d_{k-1})^{\perp_M}`. -/
theorem ker_cochainLaplacianMatrix_eq_ker_coboundary_inf_orthogonal
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin =
      LinearMap.ker (coboundary K k) ⊓
        cochainOrthogonal (M k) (LinearMap.range (outCoboundary K k)) := by
  rw [← ker_outCochainAdjointMatrix_eq_cochainOrthogonal K hM k]
  ext α; exact mulVec_cochainLaplacianMatrix_eq_zero_iff K hM k α

private theorem finrank_range_coboundary_eq_cochainAdjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (m : ℕ) [Fintype (K.RealizationCell (m + 1))] :
    Module.finrank ℝ (LinearMap.range (coboundary K m)) =
      Module.finrank ℝ (LinearMap.range (cochainAdjointMatrix K M m).mulVecLin) := by
  classical
  let := Fintype.ofFinite (K.RealizationCell m)
  have hsub1 : LinearMap.range (coboundary K m) =
      LinearMap.range (coboundaryMatrix K m).mulVecLin :=
    congrArg LinearMap.range (LinearMap.ext fun x ↦ (coboundaryMatrix_mulVec_eq K x).symm)
  rw [hsub1]
  change (coboundaryMatrix K m).rank = (cochainAdjointMatrix K M m).rank
  have hinv_u : IsUnit (M m)⁻¹ :=
    Units.isUnit ⟨(M m)⁻¹, M m,
      Matrix.nonsing_inv_mul _ ((hM m).det_pos.ne').isUnit, mul_nonsing_inv_of_posDef (hM m)⟩
  have hMp_u : IsUnit (M (m + 1)) := by
    rw [Matrix.isUnit_iff_isUnit_det]; exact ((hM (m + 1)).det_pos.ne').isUnit
  rw [cochainAdjointMatrix_eq K M m,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hMp_u),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv_u),
    Matrix.rank_transpose]

private theorem isCompl_range_outCoboundary_ker_outCochainAdjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ} (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    IsCompl (LinearMap.range (outCoboundary K k))
      (LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin) := by
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  have hdisj : Disjoint (LinearMap.range (outCoboundary K k))
      (LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin) := by
    rw [ker_outCochainAdjointMatrix_eq_cochainOrthogonal K hM k]
    exact disjoint_cochainOrthogonal (hM k) _
  have hrank : Module.finrank ℝ (LinearMap.range (outCoboundary K k)) =
      Module.finrank ℝ (LinearMap.range (outCochainAdjointMatrix K M k).mulVecLin) := by
    cases k with
    | zero =>
      rw [outCoboundary_zero, outCochainAdjointMatrix, Matrix.mulVecLin_zero,
        LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]
    | succ m =>
      rw [outCoboundary_succ, outCochainAdjointMatrix]
      exact finrank_range_coboundary_eq_cochainAdjoint K hM m
  have hrn := LinearMap.finrank_range_add_finrank_ker (outCochainAdjointMatrix K M k).mulVecLin
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (outCoboundary K k))
    (LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have htop : LinearMap.range (outCoboundary K k) ⊔
      LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  exact IsCompl.of_eq hdisj.eq_bot htop

/-- Weighted orthogonal cycle splitting: `\ker d_k = \mathrm{im} d_{k-1} \sqcup \ker \Delta_k^M`. -/
theorem ker_coboundary_eq_sup_range_outCoboundary_ker_laplacian
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef) (k : ℕ) [Fintype (K.RealizationCell k)] :
    LinearMap.ker (coboundary K k) =
      LinearMap.range (outCoboundary K k) ⊔
        LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin := by
  have hcomp := isCompl_range_outCoboundary_ker_outCochainAdjoint K hM k
  have hH_eq : LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin =
      LinearMap.ker (coboundary K k) ⊓
        LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin := by
    ext α; exact mulVec_cochainLaplacianMatrix_eq_zero_iff K hM k α
  refine le_antisymm (fun z hz ↦ ?_)
    (sup_le (range_outCoboundary_le_ker_coboundary K k)
      (show LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin ≤
        LinearMap.ker (coboundary K k) from hH_eq ▸ inf_le_left))
  have hsplit : z ∈ LinearMap.range (outCoboundary K k) ⊔
      LinearMap.ker (outCochainAdjointMatrix K M k).mulVecLin :=
    hcomp.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨b, hb, h, hh, rfl⟩ := Submodule.mem_sup.mp hsplit
  have hhZ : h ∈ LinearMap.ker (coboundary K k) := by
    simpa using (LinearMap.ker (coboundary K k)).sub_mem hz
      (range_outCoboundary_le_ker_coboundary K k hb)
  exact Submodule.add_mem_sup hb (hH_eq ▸ ⟨hhZ, hh⟩)

/-- Image of the weighted adjoint coincides with the `M`-orthogonal complement of `\ker d_k`:
`(\ker d_k)^{\perp_M} = \mathrm{im} \delta_{k+1}^M`. -/
theorem cochainOrthogonal_ker_coboundary_eq_range_cochainAdjoint
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))] :
    cochainOrthogonal (M k) (LinearMap.ker (coboundary K k)) =
      LinearMap.range (cochainAdjointMatrix K M k).mulVecLin := by
  have hle : LinearMap.range (cochainAdjointMatrix K M k).mulVecLin ≤
      cochainOrthogonal (M k) (LinearMap.ker (coboundary K k)) := by
    rintro _ ⟨y, rfl⟩ α hα
    rw [Matrix.mulVecLin_apply, ← cochainInner_coboundary_eq_adjoint K (hM k) α y,
      coboundaryMatrix_mulVec_eq K α, LinearMap.mem_ker.mp hα]
    simp [cochainInner_def]
  have hle_fin := Submodule.finrank_mono hle
  have hdisj := disjoint_cochainOrthogonal (hM k) (LinearMap.ker (coboundary K k))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (coboundary K k))
    (cochainOrthogonal (M k) (LinearMap.ker (coboundary K k)))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  have htop_le := Submodule.finrank_le
    (LinearMap.ker (coboundary K k) ⊔
      cochainOrthogonal (M k) (LinearMap.ker (coboundary K k)))
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary K k)
  have hrk := finrank_range_coboundary_eq_cochainAdjoint K hM k
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Pairwise `cochainInner (M k)`-orthogonality of `\mathrm{im} d_{k-1}`,
`\ker \Delta_k^M`, and `\mathrm{im} \delta_{k+1}^M`. -/
theorem cochainHodge_pairwise_ortho
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))] :
    (∀ b ∈ LinearMap.range (outCoboundary K k),
      ∀ h ∈ LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin,
      cochainInner (M k) b h = 0) ∧
    (∀ h ∈ LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin,
      ∀ v ∈ LinearMap.range (cochainAdjointMatrix K M k).mulVecLin,
      cochainInner (M k) h v = 0) ∧
    (∀ b ∈ LinearMap.range (outCoboundary K k),
      ∀ v ∈ LinearMap.range (cochainAdjointMatrix K M k).mulVecLin,
      cochainInner (M k) b v = 0) := by
  have hV := cochainOrthogonal_ker_coboundary_eq_range_cochainAdjoint K hM k
  have hH := ker_cochainLaplacianMatrix_eq_ker_coboundary_inf_orthogonal K hM k
  refine ⟨fun b hb h hh ↦ (mem_cochainOrthogonal_iff.mp (hH ▸ hh).2) b hb,
    fun h hh v hv ↦ (mem_cochainOrthogonal_iff.mp (hV ▸ hv)) h (hH ▸ hh).1,
    fun b hb v hv ↦
      (mem_cochainOrthogonal_iff.mp (hV ▸ hv)) b (range_outCoboundary_le_ker_coboundary K k hb)⟩

/-- Three-way orthogonal cochain Hodge decomposition:
`C^k(K) = \mathrm{im} d_{k-1} \oplus \ker \Delta_k^M \oplus \mathrm{im} \delta_{k+1}^M`. -/
theorem sup_cochainHodge_subspaces_eq_top
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef)
    (k : ℕ) [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))] :
    LinearMap.range (outCoboundary K k) ⊔
      LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin ⊔
      LinearMap.range (cochainAdjointMatrix K M k).mulVecLin = ⊤ := by
  rw [← ker_coboundary_eq_sup_range_outCoboundary_ker_laplacian K hM k,
    ← cochainOrthogonal_ker_coboundary_eq_range_cochainAdjoint K hM k]
  have hdisj := disjoint_cochainOrthogonal (hM k) (LinearMap.ker (coboundary K k))
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary K k)
  have hV_fin : Module.finrank ℝ
      (cochainOrthogonal (M k) (LinearMap.ker (coboundary K k))) =
      Module.finrank ℝ (LinearMap.range (coboundary K k)) := by
    rw [cochainOrthogonal_ker_coboundary_eq_range_cochainAdjoint K hM k]
    exact (finrank_range_coboundary_eq_cochainAdjoint K hM k).symm
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (coboundary K k))
    (cochainOrthogonal (M k) (LinearMap.ker (coboundary K k)))
  rw [hdisj.eq_bot, finrank_bot, add_zero, hV_fin] at hsup
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- Linear isomorphism `\ker \Delta_k^M \simeq_{\mathbb{R}} H^k(K; \mathbb{R})` between
`M`-harmonic cochains and real simplicial cohomology. -/
def harmonicCochainEquivCohomology
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef) (k : ℕ) [Fintype (K.RealizationCell k)] :
    LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin ≃ₗ[ℝ] SimplicialCohomology K k :=
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let H := LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin
  let Z := LinearMap.ker (coboundary K k)
  let Bsub := (LinearMap.range (outCoboundary K k)).comap Z.subtype
  have hH_le_Z : H ≤ Z := by
    dsimp only [H, Z]; rw [ker_cochainLaplacianMatrix_eq_ker_coboundary_inf_orthogonal K hM k]
    exact inf_le_left
  let toQ : H →ₗ[ℝ] Z ⧸ Bsub := Bsub.mkQ.comp (Submodule.inclusion hH_le_Z)
  have hker : LinearMap.ker toQ = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨α, hα⟩ hq
    rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.inclusion_apply] at hq
    have horth := (cochainHodge_pairwise_ortho K hM k).1 α hq α hα
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp (eq_zero_of_cochainInner_self_eq_zero (hM k) horth))
  have hsurj : LinearMap.range toQ = ⊤ := by
    rw [eq_top_iff]; rintro q _
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective Bsub q
    have hsplit : z ∈ LinearMap.range (outCoboundary K k) ⊔ H := by
      dsimp only [H]
      exact (ker_coboundary_eq_sup_range_outCoboundary_ker_laplacian K hM k) ▸ hz
    obtain ⟨b, hb, h, hh, rfl⟩ := Submodule.mem_sup.mp hsplit
    refine ⟨⟨h, hh⟩, ?_⟩
    rw [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.inclusion_apply]
    change h - (b + h) ∈ LinearMap.range (outCoboundary K k)
    rw [show h - (b + h) = -b by abel]
    exact Submodule.neg_mem _ hb
  LinearEquiv.ofBijective toQ ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩

/-- Cohomology dimension of harmonic cochains: `\dim \ker \Delta_k^M = \dim H^k(K; \mathbb{R})`
for any symmetric positive definite cochain metrics `M`. -/
theorem finrank_ker_cochainLaplacianMatrix_eq_cohomology
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef) (k : ℕ) [Fintype (K.RealizationCell k)] :
    Module.finrank ℝ (LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin) =
      Module.finrank ℝ (SimplicialCohomology K k) :=
  (harmonicCochainEquivCohomology K hM k).finrank_eq

/-- Betti-number preservation for cochain Laplacians: `\dim \ker \Delta_k^M = \beta_k(K)` is
independent of the positive definite metric family `M`. -/
theorem finrank_ker_cochainLaplacianMatrix_eq_bettiNumber
    {M : ∀ k : ℕ, Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ}
    (hM : ∀ j, (M j).PosDef) (k : ℕ) [Fintype (K.RealizationCell k)] :
    Module.finrank ℝ (LinearMap.ker (cochainLaplacianMatrix K M k).mulVecLin) =
      K.bettiNumber ℝ k :=
  (finrank_ker_cochainLaplacianMatrix_eq_cohomology K hM k).trans
    (finrank_simplicialCohomology_eq_bettiNumber K k)

/-- Betti-number preservation for positive diagonal cochain Hodge stars: for any positive weight
family `w`, `\dim \ker \Delta_k^W = \beta_k(K)`. -/
theorem finrank_ker_diagCochainLaplacianMatrix_eq_bettiNumber
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    (k : ℕ) [Fintype (K.RealizationCell k)] :
    Module.finrank ℝ (LinearMap.ker (diagCochainLaplacianMatrix K w k).mulVecLin) =
      K.bettiNumber ℝ k :=
  finrank_ker_cochainLaplacianMatrix_eq_bettiNumber K (posDef_diagMetricMatrix K w hw) k

end WeightedCochainHodge

end Papers.arxiv_2607_18692
