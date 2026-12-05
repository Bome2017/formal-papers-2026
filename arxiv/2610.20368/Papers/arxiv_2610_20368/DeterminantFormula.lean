module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_20368.ExcisedGraph
public import Papers.arxiv_2610_20368.SiblingNewton
public import Papers.arxiv_2610_20368.YoungDiagrams
public import TauCeti.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Kemp–Ramgoolam Determinant Formula, Block Factorization, and Vandermonde Products

Formalizes $\mathcal{N} = W \mathcal{N}'$ (`eq:NPfactor`, `eq:detNblocks`), Theorem 2.2
(`thm:newtondet`, `eq:diagonalproduct`) over any commutative ring via generic eigenvalue
specialization, Theorem 2.11 (`thm:KR`, `eq:KRdet`, `eq:KRdetY`) with permutation signs
(`sec:exponents`) and invertibility (`sec:monomial-basis`), Corollary 3.3 (`cor:vdm`,
`eq:KRdetVdm`), and Remark 3.4 (`rem:vdm`) under standard Lean axioms.

## Main declarations
- `DegeneracyGraph.{blockSiblingNewtonMatrix, newtonBlockReducedMatrix,
  newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul, det_newtonEvalMatrix_eq_prod_excised}`
- `DegeneracyGraph.{det_newtonEvalMatrix, det_monomialEvalMatrix_eq_prod_diag}`
- `DegeneracyGraph.{det_monomialEvalMatrix, det_monomialEvalMatrix_eq_prod_overlap,
  det_monomialEvalMatrix_reindex_col, isUnit_monomialEvalMatrix, det_monomialEvalMatrix_ne_zero}`
- `DegeneracyGraph.{siblingVdm, det_monomialEvalMatrix_eq_prod_siblingVdm,
  det_monomialEvalMatrix_eq_finprod_siblingVdm}`
- `uniformTwoLayerGraph`, `tensorEigenvalues`, `tensorFinalNodeEquiv`,
  `monomialEvalMatrix_uniformTwoLayerGraph_eq_kronecker`,
  `det_monomialEvalMatrix_uniformTwoLayerGraph`

## Source correspondence
`arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Theorems `thm:newtondet` and `thm:KR`,
Sections `sec:exponents` and `sec:monomial-basis`, `eq:KRdetY`, Corollary `cor:vdm`, and Remark
`rem:vdm`. Errata: None.
-/

public section
namespace Papers.arxiv_2610_20368
open scoped Matrix Kronecker

/-- Generic polynomial ring $\mathbb{Z}[X_{i, u}]$ for universal eigenvalue specialization. -/
abbrev GenericEigenRing {L : ℕ} (Γ : DegeneracyGraph L) : Type :=
  MvPolynomial (Σ i : Fin L, Γ.Node i.succ) ℤ

namespace DegeneracyGraph

/-! ### Block sibling Newton factorization $\mathcal{N} = W \mathcal{N}'$ -/

section BlockFactorization
variable {L : ℕ} (Γ : DegeneracyGraph L)
variable {R : Type*} [CommRing R]

private theorem lastLayerIdx_eq (hL1 : 1 ≤ L) : lastLayerIdx hL1 = ⟨L - 1, by omega⟩ :=
  Fin.ext (val_lastLayerIdx hL1)
/-- Over a field $F$, layerwise distinct sibling eigenvalues ensure unit sibling differences. -/
theorem isUnit_sub_siblingEigenvalues_of_injOn {F : Type*} [Field F] (hL1 : 1 ≤ L)
    (x : Γ.Eigenvalues F) (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc),
      Set.InjOn (x i) (Γ.children i u)) (q : Γ.Node (lastLayerIdx hL1).castSucc)
    ⦃k m : Fin (Γ.siblingCard hL1 q)⦄ (hkm : k < m) :
    IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k) :=
  isUnit_sub_of_injective (Γ.injective_siblingEigenvalues hL1 x q (hx (lastLayerIdx hL1) q)) hkm
/-- Block diagonal matrix $W = \mathrm{diag}_{q \in V_{L-1}} W_q$ on $V_L$ (`eq:NPfactor`). -/
noncomputable def blockSiblingNewtonMatrix (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R) :
    Matrix Γ.FinalNode Γ.FinalNode R :=
  Matrix.reindex (Γ.finalNodeEquivSigmaSibling hL1).symm (Γ.finalNodeEquivSigmaSibling hL1).symm
    (Matrix.blockDiagonal' fun q ↦ Γ.siblingNewtonMatrix hL1 x q)
theorem blockSiblingNewtonMatrix_def (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R) :
    Γ.blockSiblingNewtonMatrix hL1 x = Matrix.reindex (Γ.finalNodeEquivSigmaSibling hL1).symm
      (Γ.finalNodeEquivSigmaSibling hL1).symm (Matrix.blockDiagonal' fun q ↦
        Γ.siblingNewtonMatrix hL1 x q) := by rfl
@[simp] theorem blockSiblingNewtonMatrix_apply (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (T₁ T₂ : Γ.FinalNode) : Γ.blockSiblingNewtonMatrix hL1 x T₁ T₂ = Matrix.blockDiagonal'
      (fun q ↦ Γ.siblingNewtonMatrix hL1 x q) (Γ.finalNodeEquivSigmaSibling hL1 T₁)
      (Γ.finalNodeEquivSigmaSibling hL1 T₂) := by rfl
/-- Reduced matrix $\mathcal{N}'$ holding sibling Newton coefficients of $\mathcal{N}$
(`eq:NPfactor`). -/
noncomputable def newtonBlockReducedMatrix (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k)) :
    Matrix Γ.FinalNode Γ.FinalNode R := let σ₁ := Γ.finalNodeEquivSigmaSibling hL1
  fun r c ↦ Γ.siblingNewtonCoeff hL1 x (σ₁ r).1 (hξ (σ₁ r).1)
    (fun T' ↦ Γ.newtonEvalMatrix x hL1 T' c) (σ₁ r).2
theorem newtonBlockReducedMatrix_def (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k)) :
    Γ.newtonBlockReducedMatrix hL1 x hξ = let σ₁ := Γ.finalNodeEquivSigmaSibling hL1
      fun r c ↦ Γ.siblingNewtonCoeff hL1 x (σ₁ r).1 (hξ (σ₁ r).1)
        (fun T' ↦ Γ.newtonEvalMatrix x hL1 T' c) (σ₁ r).2 := by rfl
@[simp] theorem newtonBlockReducedMatrix_apply (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k))
    (r c : Γ.FinalNode) : Γ.newtonBlockReducedMatrix hL1 x hξ r c =
      Γ.siblingNewtonCoeff hL1 x (Γ.finalNodeEquivSigmaSibling hL1 r).1
        (hξ (Γ.finalNodeEquivSigmaSibling hL1 r).1) (fun T' ↦ Γ.newtonEvalMatrix x hL1 T' c)
        (Γ.finalNodeEquivSigmaSibling hL1 r).2 := by rfl
private theorem siblingNewtonCoeff_eq_cast (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k))
    {q₁ q₂ : Γ.Node (lastLayerIdx hL1).castSucc} (hq : q₁ = q₂) (f : Γ.FinalNode → R)
    (d₁ : Fin (Γ.siblingCard hL1 q₁)) (d₂ : Fin (Γ.siblingCard hL1 q₂)) (hd : d₁.1 = d₂.1) :
    Γ.siblingNewtonCoeff hL1 x q₁ (hξ q₁) f d₁ =
      Γ.siblingNewtonCoeff hL1 x q₂ (hξ q₂) f d₂ := by subst hq; exact congrArg _ (Fin.ext hd)
private theorem newtonBlockReducedMatrix_siblingNodes (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k))
    (q : Γ.Node (lastLayerIdx hL1).castSucc) (d : Fin (Γ.siblingCard hL1 q)) (c : Γ.FinalNode) :
    Γ.newtonBlockReducedMatrix hL1 x hξ (Γ.siblingNodes hL1 q d) c =
      Γ.siblingNewtonCoeff hL1 x q (hξ q) (fun T' ↦ Γ.newtonEvalMatrix x hL1 T' c) d := by
  have hA : Γ.finalNodeEquivSigmaSibling hL1 (Γ.siblingNodes hL1 q d) = ⟨q, d⟩ := by
    rw [← Γ.finalNodeEquivSigmaSibling_symm_apply hL1 q d, Equiv.apply_symm_apply]
  rw [newtonBlockReducedMatrix_apply]; exact Γ.siblingNewtonCoeff_eq_cast hL1 x hξ
    (congrArg Sigma.fst hA) _ _ d (congrArg (fun p : Σ u, Fin (Γ.siblingCard hL1 u) ↦ p.2.1) hA)
/-- **Matrix factorization** $\mathcal{N} = W \mathcal{N}'$ (`eq:NPfactor`). -/
theorem newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL1).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL1 q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL1 x q m - Γ.siblingEigenvalues hL1 x q k)) :
    Γ.newtonEvalMatrix x hL1 = Γ.blockSiblingNewtonMatrix hL1 x *
      Γ.newtonBlockReducedMatrix hL1 x hξ := by
  let σ₁ := Γ.finalNodeEquivSigmaSibling hL1; ext T_row T_col; rw [Matrix.mul_apply]
  rcases hrow : σ₁ T_row with ⟨q, k⟩
  have hTrow : T_row = Γ.siblingNodes hL1 q k := (σ₁.symm_apply_apply T_row).symm.trans
    ((congrArg σ₁.symm hrow).trans (Γ.finalNodeEquivSigmaSibling_symm_apply hL1 q k))
  rw [show (∑ T', Γ.blockSiblingNewtonMatrix hL1 x T_row T' * Γ.newtonBlockReducedMatrix hL1 x hξ
        T' T_col) = ∑ p, Matrix.blockDiagonal' (fun u ↦ Γ.siblingNewtonMatrix hL1 x u) ⟨q, k⟩ p *
        Γ.newtonBlockReducedMatrix hL1 x hξ (σ₁.symm p) T_col from Fintype.sum_equiv σ₁ _ _
      fun _ ↦ by rw [blockSiblingNewtonMatrix_apply, hrow, σ₁.symm_apply_apply],
    Fintype.sum_sigma, Finset.sum_eq_single q (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm, zero_mul]) (fun h ↦ by simp at h),
    ← Finset.sum_subset (Finset.subset_univ (Finset.Iic k))]
  · symm; refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans
      ((Γ.sum_Iic_siblingNewtonMatrix_mul_siblingNewtonCoeff hL1 x q (hξ q)
        (fun T ↦ Γ.newtonEvalMatrix x hL1 T T_col) k).trans
        (congrArg (fun T ↦ Γ.newtonEvalMatrix x hL1 T T_col) hTrow.symm))
    rw [show Γ.newtonBlockReducedMatrix hL1 x hξ (σ₁.symm ⟨q, d⟩) T_col = Γ.siblingNewtonCoeff hL1
      x q (hξ q) (fun T' ↦ Γ.newtonEvalMatrix x hL1 T' T_col) d by
        rw [Γ.finalNodeEquivSigmaSibling_symm_apply, Γ.newtonBlockReducedMatrix_siblingNodes],
      Matrix.blockDiagonal'_apply_eq]
  · exact fun _ _ hd ↦ by rw [Matrix.blockDiagonal'_apply_eq, siblingNewtonMatrix_def,
      newtonVandermondeMatrix_eq_zero_of_lt _ (not_le.mp (Finset.mem_Iic.not.mp hd)), zero_mul]
/-- Determinant of the block sibling Newton matrix $W$ (`eq:fact2`, `eq:detNblocks`). -/
theorem det_blockSiblingNewtonMatrix (hL1 : 1 ≤ L) (x : Γ.Eigenvalues R) :
    (Γ.blockSiblingNewtonMatrix hL1 x).det = ∏ q : Γ.Node (lastLayerIdx hL1).castSucc,
      ∏ b ∈ Γ.children (lastLayerIdx hL1) q, ∏ b' ∈ (Γ.children (lastLayerIdx hL1) q).filter
        (b < ·), (x (lastLayerIdx hL1) b' - x (lastLayerIdx hL1) b) := by
  rw [blockSiblingNewtonMatrix_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun q _ ↦ Γ.det_siblingNewtonMatrix hL1 x q
private theorem ancestor_castNode_eq {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂) (T : Γ.FinalNode) :
    Γ.ancestor T i₁ = Γ.castNode h.symm (Γ.ancestor T i₂) := by cases h; rfl
private theorem ordRank_children_eq_of_idx {i₁ i₂ : Fin L} (h : i₁ = i₂) (T : Γ.FinalNode) :
    ordRank (Γ.children i₁ (Γ.ancestor T i₁.castSucc)) (Γ.ancestor T i₁.succ) =
      ordRank (Γ.children i₂ (Γ.ancestor T i₂.castSucc)) (Γ.ancestor T i₂.succ) := by cases h; rfl
private theorem newtonBlockReducedMatrix_finalNodeOfExcised_eq (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k)) (d d' : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (hd' : (d' : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q_exc : (Γ.excisedGraph hL2 d hd).FinalNode)
    (q'_exc : (Γ.excisedGraph hL2 d' hd').FinalNode) :
    let q_raw := Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q_exc
    let q₀ : Γ.Node (lastLayerIdx (by omega)).castSucc :=
      Γ.castNode (congrArg Fin.castSucc (lastLayerIdx_eq (by omega)).symm) q_raw
    let h_poly : Polynomial R := Polynomial.C (MvPolynomial.eval (Γ.penultimateEvalPoint x q_raw)
        ((Γ.excisedGraph hL2 d' hd').graphNewtonPoly (Γ.excisedEigenvalues hL2 d' hd' x)
          (by omega) q'_exc)) * ∏ w ∈ Γ.earlierFinalSiblings (by omega)
        (Γ.finalNodeOfExcised hL2 d' hd' q'_exc), (Polynomial.X - Polynomial.C (x ⟨L - 1,
          by omega⟩ w))
    ∃ d₀ : Fin (Γ.siblingCard (by omega) q₀), d₀.1 = (d : ℕ) - 1 ∧
      Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q_exc)
        (Γ.finalNodeOfExcised hL2 d' hd' q'_exc) = newtonCoeffVec (Γ.siblingEigenvalues
          (by omega) x q₀) (hξ q₀) (fun k ↦ h_poly.eval (Γ.siblingEigenvalues (by omega) x q₀ k))
          d₀ := by
  intro q_raw q₀ h_poly; let σ₁ := Γ.finalNodeEquivSigmaSibling (by omega : 1 ≤ L)
  let T_row := Γ.finalNodeOfExcised hL2 d hd q_exc; rcases hrow : σ₁ T_row with ⟨q₁, d₁⟩
  have hTrow : T_row = Γ.siblingNodes (by omega) q₁ d₁ := (σ₁.symm_apply_apply T_row).symm.trans
    ((congrArg σ₁.symm hrow).trans (Γ.finalNodeEquivSigmaSibling_symm_apply (by omega) q₁ d₁))
  have hq : q₁ = q₀ := by rw [← Γ.ancestor_siblingNodes_castSucc (by omega) q₁ d₁, ← hTrow,
    Γ.ancestor_castNode_eq (congrArg Fin.castSucc (lastLayerIdx_eq (by omega))) T_row,
    Γ.ancestor_penultimate_castSucc_finalNodeOfExcised]
  have hd_val : d₁.1 = (d : ℕ) - 1 := by
    have hv := congrArg ((↑) : ℕ+ → ℕ) (Γ.penultimateRank_finalNodeOfExcised hL2 d hd q_exc)
    have h2 := Γ.ordRank_children_eq_of_idx (lastLayerIdx_eq (by omega)) T_row
    nth_rw 1 2 [hTrow] at h2
    rw [Γ.ancestor_siblingNodes_castSucc, Γ.ancestor_siblingNodes_succ, ordRank_orderEmbOfFin] at h2
    dsimp only [T_row] at h2; rw [penultimateRank_def, Nat.succPNat_coe] at hv; omega
  let d₀ : Fin (Γ.siblingCard (by omega) q₀) := ⟨d₁.1, hq ▸ d₁.2⟩; refine ⟨d₀, hd_val, ?_⟩
  rw [newtonBlockReducedMatrix_apply, hrow, Γ.siblingNewtonCoeff_eq_cast (by omega) x hξ hq _
    d₁ d₀ rfl, siblingNewtonCoeff_apply]; congr 1; ext k
  rw [Function.comp_apply, newtonEvalMatrix_apply]; let T' := Γ.siblingNodes (by omega) q₀ k
  have hanc : Γ.ancestor T' (⟨L - 1, by omega⟩ : Fin L).castSucc = q_raw := Fin.ext (by
    rw [Γ.ancestor_castNode_eq (congrArg Fin.castSucc (lastLayerIdx_eq (by omega)).symm) T',
      Γ.ancestor_siblingNodes_castSucc]; rfl)
  rw [Γ.evalAtNode_graphNewtonPoly_eq_eval_sibling x hL2 hd'
    (Γ.ancestor_penultimate_castSucc_finalNodeOfExcised hL2 d' hd' q'_exc).symm
    (Γ.penultimateRank_finalNodeOfExcised hL2 d' hd' q'_exc) q_raw
    (hanc ▸ Γ.ancestor_succ_mem_children T' ⟨L - 1, by omega⟩)]; congr 1
  rw [show ∀ {i₁ i₂ : Fin L} (h : i₁ = i₂) (u : Γ.Node i₂.succ), x i₂ u = x i₁ (Γ.castNode
      (congrArg Fin.succ h.symm) u) by rintro i₁ _ rfl _; rfl, ← Γ.ancestor_castNode_eq
    (congrArg Fin.succ (lastLayerIdx_eq (by omega))) T', Γ.ancestor_siblingNodes_succ,
    siblingEigenvalues_apply]; exact lastLayerIdx_eq (by omega)
/-- Above-diagonal block entries of the reindexed $\mathcal{N}'$ vanish when $d' < d$
(`lem:degree`, `eq:detNblocks`). -/
theorem newtonBlockReducedMatrix_reindex_eq_zero_of_lt (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    {p₁ p₂ : Σ d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)},
      (Γ.excisedGraph hL2 d.1 d.2).FinalNode} (hlt : (p₂.1.1 : ℕ) < (p₁.1.1 : ℕ)) :
    Matrix.reindex (Γ.finalNodeEquivExcisedSigma hL2) (Γ.finalNodeEquivExcisedSigma hL2)
      (Γ.newtonBlockReducedMatrix (by omega) x hξ) p₁ p₂ = 0 := by
  rcases p₁ with ⟨⟨d, hd⟩, q_exc⟩; rcases p₂ with ⟨⟨d', hd'⟩, q'_exc⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finalNodeEquivExcisedSigma_symm_apply]
  obtain ⟨_, _, hEq⟩ :=
    Γ.newtonBlockReducedMatrix_finalNodeOfExcised_eq hL2 x hξ d d' hd hd' q_exc q'_exc
  rw [hEq]; exact newtonCoeffVec_eq_zero_of_lt _ (hξ _) (e := (d' : ℕ) - 1)
    (by have := d.pos; have := d'.pos; dsimp only at hlt; omega) (fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Γ.natDegree_C_mul_siblingProd_le x (by omega)
        (Γ.penultimateRank_finalNodeOfExcised hL2 d' hd' q'_exc) _).trans_lt hi)) fun _ _ ↦ rfl
/-- Reindexed by `finalNodeEquivExcisedSigma`, $\mathcal{N}'$ is block triangular
(`eq:detNblocks`). -/
theorem blockTriangular_newtonBlockReducedMatrix_reindex (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k)) :
    (Matrix.reindex (Γ.finalNodeEquivExcisedSigma hL2) (Γ.finalNodeEquivExcisedSigma hL2)
      (Γ.newtonBlockReducedMatrix (by omega) x hξ)).BlockTriangular (fun p ↦ (p.1.1 : ℕ)) :=
  fun _ _ hlt ↦ Γ.newtonBlockReducedMatrix_reindex_eq_zero_of_lt hL2 x hξ hlt
private theorem excisedGraph_layerCard_congr (hL2 : 2 ≤ L) {d₁ d₂ : ℕ+}
    (hd₁ : (d₁ : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (hd₂ : (d₂ : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (h : d₁ = d₂) :
    (Γ.excisedGraph hL2 d₁ hd₁).layerCard (Fin.last (L - 1)) =
      (Γ.excisedGraph hL2 d₂ hd₂).layerCard (Fin.last (L - 1)) := by subst h; rfl
/-- Equivalence identifying the $d$-th diagonal block index type with
`(Γ.excisedGraph ...).FinalNode`. -/
def excisedBlockEquiv (hL2 : 2 ≤ L)
    (d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)}) :
    { p : Σ u : {u : ℕ+ // (u : ℕ) ≤ Γ.maxPenultimateChildren (by omega)},
        (Γ.excisedGraph hL2 u.1 u.2).FinalNode // (p.1.1 : ℕ) = (d.1 : ℕ) } ≃
      (Γ.excisedGraph hL2 d.1 d.2).FinalNode where
  toFun p := Fin.cast (Γ.excisedGraph_layerCard_congr hL2 p.1.1.2 d.2
    (PNat.coe_injective p.2)) p.1.2
  invFun q := ⟨⟨d, q⟩, rfl⟩
  left_inv p := Subtype.ext (Sigma.ext (Subtype.ext (PNat.coe_injective p.2).symm)
    ((Fin.heq_ext_iff (Γ.excisedGraph_layerCard_congr hL2 d.2 p.1.1.2
      (PNat.coe_injective p.2).symm)).mpr rfl))
  right_inv _ := rfl
@[simp] theorem excisedBlockEquiv_symm_apply (hL2 : 2 ≤ L)
    (d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)})
    (q : (Γ.excisedGraph hL2 d.1 d.2).FinalNode) :
    (Γ.excisedBlockEquiv hL2 d).symm q = ⟨⟨d, q⟩, rfl⟩ := by rfl
/-- Diagonal block $d$ of the reindexed $\mathcal{N}'$ coincides with the Newton evaluation matrix
of $\Gamma_{[d]}$ (`eq:detNblocks`). -/
theorem newtonBlockReducedMatrix_reindex_toSquareBlock (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (d : {d : ℕ+ // (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)}) :
    Matrix.reindex (Γ.excisedBlockEquiv hL2 d) (Γ.excisedBlockEquiv hL2 d) ((Matrix.reindex
        (Γ.finalNodeEquivExcisedSigma hL2) (Γ.finalNodeEquivExcisedSigma hL2)
        (Γ.newtonBlockReducedMatrix (by omega) x hξ)).toSquareBlock (fun p ↦ (p.1.1 : ℕ))
        (d.1 : ℕ)) = (Γ.excisedGraph hL2 d.1 d.2).newtonEvalMatrix
      (Γ.excisedEigenvalues hL2 d.1 d.2 x) (by omega) := by
  ext q_exc q'_exc; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.toSquareBlock_def, Matrix.of_apply, excisedBlockEquiv_symm_apply,
    finalNodeEquivExcisedSigma_symm_apply]
  obtain ⟨_, hd₀, hEq⟩ :=
    Γ.newtonBlockReducedMatrix_finalNodeOfExcised_eq hL2 x hξ d.1 d.1 d.2 d.2 q_exc q'_exc
  rw [hEq, newtonCoeffVec_eq_coeff _ (hξ _) hd₀ (fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Γ.natDegree_C_mul_siblingProd_le x (by omega)
        (Γ.penultimateRank_finalNodeOfExcised hL2 d.1 d.2 q'_exc) _).trans_lt hi)) fun _ _ ↦ rfl,
    Γ.coeff_C_mul_siblingProd x (by omega) (Γ.penultimateRank_finalNodeOfExcised hL2 d.1 d.2
      q'_exc) _, Γ.eval_penultimateEvalPoint_graphNewtonPoly_eq_newtonEvalMatrix]
private theorem finalNodeOfExcised_cast (hL2 : 2 ≤ L) {d₁ d₂ : ℕ+}
    (hd₁ : (d₁ : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (hd₂ : (d₂ : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (h : d₁ = d₂)
    (q : (Γ.excisedGraph hL2 d₁ hd₁).FinalNode) : Γ.finalNodeOfExcised hL2 d₂ hd₂ (Fin.cast
      (Γ.excisedGraph_layerCard_congr hL2 hd₁ hd₂ h) q) = Γ.finalNodeOfExcised hL2 d₁ hd₁ q := by
  subst h; rfl
private theorem val_excisedFinalOfNode_finalNodeOfExcised (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q : (Γ.excisedGraph hL2 d hd).FinalNode) :
    (Γ.excisedFinalOfNode hL2 (Γ.finalNodeOfExcised hL2 d hd q)).1 = q.1 := by
  have hS := (Γ.finalNodeEquivExcisedSigma hL2).apply_symm_apply ⟨⟨d, hd⟩, q⟩
  rw [Γ.finalNodeEquivExcisedSigma_symm_apply, Γ.finalNodeEquivExcisedSigma_apply] at hS
  exact congrArg (fun p : Σ u : {u : ℕ+ // _}, (Γ.excisedGraph hL2 u.1 u.2).FinalNode ↦ p.2.1) hS
private def penultimateFiberEquiv (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) :
    {T : Γ.FinalNode // Γ.penultimateRank (by omega) T = d} ≃
      (Γ.excisedGraph hL2 d hd).FinalNode where
  toFun T := Fin.cast (Γ.excisedGraph_layerCard_congr hL2
    (Γ.penultimateRank_le_maxPenultimateChildren _ T.1) hd T.2) (Γ.excisedFinalOfNode hL2 T.1)
  invFun q := ⟨Γ.finalNodeOfExcised hL2 d hd q, Γ.penultimateRank_finalNodeOfExcised hL2 d hd q⟩
  left_inv T := Subtype.ext (by dsimp only; rw [Γ.finalNodeOfExcised_cast hL2 _ hd T.2,
    Γ.finalNodeOfExcised_excisedFinalOfNode])
  right_inv q := Fin.ext (Γ.val_excisedFinalOfNode_finalNodeOfExcised hL2 d hd q)
/-- **Recursive determinant identity** (`eq:detNblocks`) when sibling differences are units. -/
theorem det_newtonEvalMatrix_eq_prod_excised (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k)) :
    (Γ.newtonEvalMatrix x (by omega)).det = (∏ d ∈ (Finset.Icc (1 : ℕ+)
        (⟨Γ.maxPenultimateChildren (by omega), Γ.one_le_maxPenultimateChildren (by omega)⟩ :
          ℕ+)).attach, let hd := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp d.2).2
        ((Γ.excisedGraph hL2 d.1 hd).newtonEvalMatrix
          (Γ.excisedEigenvalues hL2 d.1 hd x) (by omega)).det) *
      ∏ q : Γ.Node (lastLayerIdx (by omega)).castSucc,
        ∏ b ∈ Γ.children (lastLayerIdx (by omega)) q,
          ∏ b' ∈ (Γ.children (lastLayerIdx (by omega)) q).filter (b < ·),
            (x (lastLayerIdx (by omega)) b' - x (lastLayerIdx (by omega)) b) := by
  let σ₂ := Γ.finalNodeEquivExcisedSigma hL2; let M := Γ.newtonBlockReducedMatrix (by omega) x hξ
  let I : Finset ℕ+ := Finset.Icc 1 (⟨Γ.maxPenultimateChildren (by omega),
    Γ.one_le_maxPenultimateChildren (by omega)⟩ : ℕ+)
  have htri : M.BlockTriangular (Γ.penultimateRank (by omega)) := fun T₁ T₂ hlt ↦ by
    have hZ := Γ.newtonBlockReducedMatrix_reindex_eq_zero_of_lt hL2 x hξ (p₁ := σ₂ T₁)
      (p₂ := σ₂ T₂) (by
        rw [finalNodeEquivExcisedSigma_apply, finalNodeEquivExcisedSigma_apply]
        exact Subtype.coe_lt_coe.mpr hlt)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hZ
    change M (σ₂.symm (σ₂ T₁)) (σ₂.symm (σ₂ T₂)) = 0 at hZ
    rwa [σ₂.symm_apply_apply, σ₂.symm_apply_apply] at hZ
  have himg : Finset.univ.image (Γ.penultimateRank (by omega)) = I := by
    ext d; rw [Finset.mem_image]; refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨_, _, rfl⟩; exact Finset.mem_Icc.mpr ⟨one_le,
        Subtype.coe_le_coe.mp (Γ.penultimateRank_le_maxPenultimateChildren _ _)⟩
    · have hd' := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp hd).2
      obtain ⟨q⟩ := (Γ.excisedGraph hL2 d hd').instNonemptyNode (Fin.last (L - 1))
      exact ⟨Γ.finalNodeOfExcised hL2 d hd' q, Finset.mem_univ _,
        Γ.penultimateRank_finalNodeOfExcised hL2 d hd' q⟩
  rw [Γ.newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul (by omega) x hξ, Matrix.det_mul,
    mul_comm, htri.det, himg, ← Finset.prod_attach I, Γ.det_blockSiblingNewtonMatrix (by omega) x]
  refine congrArg (· * _) (Finset.prod_congr rfl fun d _ ↦ ?_)
  let hd := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp d.2).2
  rw [← Matrix.det_reindex_self (Γ.penultimateFiberEquiv hL2 d.1 hd), ← congrArg Matrix.det
    (Γ.newtonBlockReducedMatrix_reindex_toSquareBlock hL2 x hξ ⟨d.1, hd⟩)]
  congr 1; ext q₁ q₂; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.toSquareBlock_def, Matrix.of_apply, excisedBlockEquiv_symm_apply,
    finalNodeEquivExcisedSigma_symm_apply]; rfl
end BlockFactorization

/-! ### Theorem 2.2 (`thm:newtondet`): $\det \mathcal{N} = \prod_{T \in V_L} \mathcal{N}_{T,T}$ -/

section TheoremNewtonDet
variable {L : ℕ} (Γ : DegeneracyGraph L)

private theorem injOn_excisedEigenvalues {R : Type*} (hL2 : 2 ≤ L) (d : ℕ+)
    (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (x : Γ.Eigenvalues R)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
    (j : Fin (L - 1)) (u : (Γ.excisedGraph hL2 d hd).Node j.castSucc) :
    Set.InjOn (Γ.excisedEigenvalues hL2 d hd x j) ((Γ.excisedGraph hL2 d hd).children j u) := by
  intro v₁ hv₁ v₂ hv₂ hEq; rw [excisedEigenvalues_apply, excisedEigenvalues_apply] at hEq
  have hm (v) (hv : v ∈ (Γ.excisedGraph hL2 d hd).children j u) := Γ.mem_children_iff.mpr
    ((Γ.excisedNodeEmb_parent hL2 d hd j v).symm.trans (congrArg (Γ.excisedNodeEmb hL2 d hd
      j.castSucc) ((Γ.excisedGraph hL2 d hd).mem_children_iff.mp hv)))
  exact (Γ.excisedNodeEmb hL2 d hd j.succ).injective (hx _ _ (hm v₁ hv₁) (hm v₂ hv₂) hEq)
private theorem prod_earlierFinalSiblings_eq_aux {R : Type*} [CommRing R] (hL2 : 2 ≤ L)
    (x : Γ.Eigenvalues R) (j : Fin L) (hj : j = ⟨L - 1, by omega⟩) :
    (∏ T : Γ.FinalNode, ∏ w ∈ Γ.earlierFinalSiblings (by omega) T, (x ⟨L - 1, by omega⟩
        (Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ) - x ⟨L - 1, by omega⟩ w)) =
      ∏ q : Γ.Node j.castSucc, ∏ b ∈ Γ.children j q,
        ∏ b' ∈ (Γ.children j q).filter (b < ·), (x j b' - x j b) := by
  subst hj; have hlast : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
  let eL : Γ.FinalNode ≃ Γ.Node (⟨L - 1, by omega⟩ : Fin L).succ :=
    (Fin.castOrderIso (congrArg Γ.layerCard hlast.symm)).toEquiv
  have heL : ∀ T, eL T = Γ.ancestor T (⟨L - 1, by omega⟩ : Fin L).succ := fun T ↦ Fin.ext <|
    Eq.symm ((show (Γ.ancestor T _).1 = (Γ.ancestor T (Fin.last L)).1 from hlast ▸ rfl).trans
      (congrArg Fin.val (Γ.ancestor_last T)))
  rw [Fintype.prod_equiv eL _ (fun b' ↦ ∏ b ∈ (Γ.children ⟨L - 1, by omega⟩
      (Γ.parent ⟨L - 1, by omega⟩ b')).filter (· < b'), (x ⟨L - 1, by omega⟩ b' -
      x ⟨L - 1, by omega⟩ b)) fun T ↦ by
    rw [show Γ.earlierFinalSiblings (by omega) T = (Γ.children ⟨L - 1, by omega⟩ (Γ.ancestor T
        (⟨L - 1, by omega⟩ : Fin L).castSucc)).filter (· < Γ.ancestor T (⟨L - 1, by omega⟩ :
        Fin L).succ) from rfl, heL T, Γ.ancestor_castSucc]]
  change (∏ b' ∈ (Finset.univ : Finset (Γ.Node (⟨L - 1, by omega⟩ : Fin L).succ)), _) = _
  rw [← Γ.biUnion_children_eq_univ ⟨L - 1, by omega⟩, Finset.prod_biUnion fun _ _ _ _ hne ↦
    Γ.disjoint_children hne]; refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun b' ↦ ∏ b ∈ Γ.children ⟨L - 1, by omega⟩ q, if b < b' then
      x ⟨L - 1, by omega⟩ b' - x ⟨L - 1, by omega⟩ b else 1) fun _ hb' ↦ by
    rw [Γ.mem_children_iff.mp hb', ← Finset.prod_filter], Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.prod_filter]
private theorem excised_diag_congr {R : Type*} [CommRing R] (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    {d₁ d₂ : ℕ+} (hd₁ : (d₁ : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (hd₂ : (d₂ : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q₁ : (Γ.excisedGraph hL2 d₁ hd₁).FinalNode) (q₂ : (Γ.excisedGraph hL2 d₂ hd₂).FinalNode)
    (hd : d₁ = d₂) (hq : q₁.1 = q₂.1) : (Γ.excisedGraph hL2 d₁ hd₁).newtonEvalMatrix
      (Γ.excisedEigenvalues hL2 d₁ hd₁ x) (by omega) q₁ q₁ = (Γ.excisedGraph hL2
        d₂ hd₂).newtonEvalMatrix (Γ.excisedEigenvalues hL2 d₂ hd₂ x) (by omega) q₂ q₂ := by
  subst hd; congr 1 <;> exact Fin.ext hq
private theorem prod_diag_newtonEvalMatrix_eq_prod_excised {R : Type*} [CommRing R] (hL2 : 2 ≤ L)
    (x : Γ.Eigenvalues R) :
    (∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x (by omega) T T) = (∏ d ∈ (Finset.Icc (1 : ℕ+)
        (⟨Γ.maxPenultimateChildren (by omega), Γ.one_le_maxPenultimateChildren (by omega)⟩ :
          ℕ+)).attach, let hd := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp d.2).2
        ∏ q : (Γ.excisedGraph hL2 d.1 hd).FinalNode, (Γ.excisedGraph hL2 d.1 hd).newtonEvalMatrix
          (Γ.excisedEigenvalues hL2 d.1 hd x) (by omega) q q) *
      ∏ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∏ b ∈ Γ.children (lastLayerIdx (by omega))
        q, ∏ b' ∈ (Γ.children (lastLayerIdx (by omega)) q).filter (b < ·),
          (x (lastLayerIdx (by omega)) b' - x (lastLayerIdx (by omega)) b) := by
  let I : Finset ℕ+ := Finset.Icc 1 (⟨Γ.maxPenultimateChildren (by omega),
    Γ.one_le_maxPenultimateChildren (by omega)⟩ : ℕ+)
  simp_rw [fun T ↦ Γ.newtonEvalMatrix_diag_eq_excised_mul x hL2
    (Γ.penultimateRank_le_maxPenultimateChildren (by omega) T)
    (Γ.excisedNodeEmb_excisedFinalOfNode hL2 T) rfl, Finset.prod_mul_distrib]
  rw [Γ.prod_earlierFinalSiblings_eq_aux hL2 x (lastLayerIdx (by omega))
    (lastLayerIdx_eq (by omega)), ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := I)
    (g := Γ.penultimateRank (by omega)) (fun T _ ↦ Finset.mem_Icc.mpr ⟨one_le,
      Subtype.coe_le_coe.mp (Γ.penultimateRank_le_maxPenultimateChildren _ T)⟩),
    ← Finset.prod_attach I]; refine congrArg (· * _) (Finset.prod_congr rfl fun d _ ↦ ?_)
  let hd := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp d.2).2; symm
  exact Finset.prod_bij (fun q _ ↦ Γ.finalNodeOfExcised hL2 d.1 hd q)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Γ.penultimateRank_finalNodeOfExcised hL2 d.1 hd q⟩) (fun q₁ _ q₂ _ hEq ↦ Fin.ext <|
      (Γ.val_excisedFinalOfNode_finalNodeOfExcised hL2 d.1 hd q₁).symm.trans ((congrArg
        (fun T ↦ (Γ.excisedFinalOfNode hL2 T).1) hEq).trans
        (Γ.val_excisedFinalOfNode_finalNodeOfExcised hL2 d.1 hd q₂)))
    (fun T hT ↦ ⟨Fin.cast (Γ.excisedGraph_layerCard_congr hL2 _ hd (Finset.mem_filter.mp hT).2)
      (Γ.excisedFinalOfNode hL2 T), Finset.mem_univ _, by rw [Γ.finalNodeOfExcised_cast hL2 _ hd
      (Finset.mem_filter.mp hT).2, Γ.finalNodeOfExcised_excisedFinalOfNode]⟩)
    fun q _ ↦ Γ.excised_diag_congr hL2 x hd _ _ _ (Γ.penultimateRank_finalNodeOfExcised hL2 d.1 hd
      q).symm (Γ.val_excisedFinalOfNode_finalNodeOfExcised hL2 d.1 hd q).symm
private theorem det_newtonEvalMatrix_of_injOn_aux : ∀ (m : ℕ) {L : ℕ} (Γ : DegeneracyGraph L)
    {F : Type*} [Field F] (x : Γ.Eigenvalues F) (hL : L = m + 1)
    (_hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)),
    (Γ.newtonEvalMatrix x (by omega)).det = ∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x (by omega) T T
  | 0, _, Γ, _, _, x, hL, _ => by cases hL; exact Γ.det_newtonEvalMatrix_one_layer x
  | m + 1, L, Γ, _, _, x, hL, hx => by
    have hL2 : 2 ≤ L := by omega
    rw [Γ.det_newtonEvalMatrix_eq_prod_excised hL2 x (Γ.isUnit_sub_siblingEigenvalues_of_injOn
      (by omega) x hx), Γ.prod_diag_newtonEvalMatrix_eq_prod_excised hL2 x]
    refine congrArg (· * _) (Finset.prod_congr rfl fun d _ ↦ ?_)
    have hd := Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp d.2).2
    exact det_newtonEvalMatrix_of_injOn_aux m (Γ.excisedGraph hL2 d.1 hd)
      (Γ.excisedEigenvalues hL2 d.1 hd x) (by omega) (Γ.injOn_excisedEigenvalues hL2 d.1 hd x hx)
/-- Over any field $F$ with distinct sibling eigenvalues, $\det \mathcal{N} =
\prod_T \mathcal{N}_{T,T}$ (`thm:newtondet`). -/
theorem det_newtonEvalMatrix_of_injOn {F : Type*} [Field F] (x : Γ.Eigenvalues F)
    (hL : 1 ≤ L) (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.newtonEvalMatrix x hL).det = ∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x hL T T :=
  det_newtonEvalMatrix_of_injOn_aux (L - 1) Γ x (by omega) hx
private theorem map_newtonEvalMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonEvalMatrix x hL).map φ = Γ.newtonEvalMatrix (fun i u ↦ φ (x i u)) hL := by
  ext T' T; simp only [Matrix.map_apply, newtonEvalMatrix_apply, evalAtNode_graphNewtonPoly,
    map_prod, map_sub]
/-- **Theorem 2.2 (`thm:newtondet`, `eq:diagonalproduct`)**: for every degeneracy graph and
eigenvalue assignment over any commutative ring $R$,
$\det \mathcal{N} = \prod_T \mathcal{N}_{T,T}$. -/
theorem det_newtonEvalMatrix {R : Type*} [CommRing R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonEvalMatrix x hL).det = ∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x hL T T := by
  classical
  let K := FractionRing (GenericEigenRing Γ)
  let x_poly : Γ.Eigenvalues (GenericEigenRing Γ) := fun i u ↦ MvPolynomial.X ⟨i, u⟩
  let x_frac : Γ.Eigenvalues K := fun i u ↦ algebraMap (GenericEigenRing Γ) K (x_poly i u)
  have hx_inj : ∀ i u, Set.InjOn (x_frac i) (Γ.children i u) := fun i _ v₁ _ v₂ _ hEq ↦ by
    have hc := congrArg (fun P : GenericEigenRing Γ ↦ P.coeff (Finsupp.single ⟨i, v₁⟩ 1))
      (IsFractionRing.injective (GenericEigenRing Γ) K hEq)
    rw [MvPolynomial.coeff_X_same, MvPolynomial.coeff_X] at hc; split_ifs at hc with hs
    · exact eq_of_heq (Sigma.ext_iff.mp (Finsupp.single_left_injective one_ne_zero hs)).2.symm
    · exact absurd hc one_ne_zero
  have hFrac : algebraMap (GenericEigenRing Γ) K (Γ.newtonEvalMatrix x_poly hL).det =
      algebraMap (GenericEigenRing Γ) K (∏ T, Γ.newtonEvalMatrix x_poly hL T T) := by
    rw [RingHom.map_det]; change ((Γ.newtonEvalMatrix x_poly hL).map _).det = _
    rw [Γ.map_newtonEvalMatrix _ x_poly hL, Γ.det_newtonEvalMatrix_of_injOn x_frac hL hx_inj,
      map_prod]; exact Finset.prod_congr rfl fun T _ ↦
      congrArg (fun M : Matrix _ _ K ↦ M T T) (Γ.map_newtonEvalMatrix _ x_poly hL).symm
  let φ : GenericEigenRing Γ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ x p.1 p.2
  have hEval : (fun i u ↦ φ (x_poly i u)) = x := by ext i u; simp [φ, x_poly]
  have hR := congrArg φ (IsFractionRing.injective (GenericEigenRing Γ) K hFrac)
  rw [RingHom.map_det] at hR; change ((Γ.newtonEvalMatrix x_poly hL).map φ).det = _ at hR
  rw [Γ.map_newtonEvalMatrix φ x_poly hL, hEval] at hR; rw [hR, map_prod]
  exact Finset.prod_congr rfl fun T _ ↦ congrArg (fun M : Matrix _ _ R ↦ M T T)
    ((Γ.map_newtonEvalMatrix φ x_poly hL).trans (congrArg (Γ.newtonEvalMatrix · hL) hEval))
/-- Diagonal product formula for $\det \mathcal{M}$ (`thm:newtondet`, `eq:changebasisdet`). -/
theorem det_monomialEvalMatrix_eq_prod_diag {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = ∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x hL T T :=
  (Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL).trans (Γ.det_newtonEvalMatrix x hL)
end TheoremNewtonDet

/-! ### Theorem 2.11 (`thm:KR`): Kemp–Ramgoolam formula, signs, and invertibility -/

section TheoremKR
variable {L : ℕ} (Γ : DegeneracyGraph L)
variable {R : Type*} [CommRing R]

private theorem prod_diag_newtonEvalMatrix_eq_prod_card (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x hL T T) = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ p ∈ Γ.children i u, ∏ q ∈ (Γ.children i u).filter (p < ·),
        (x i q - x i p) ^ (Γ.nodeYoungPoints i.succ p ∩ Γ.nodeYoungPoints i.succ q).card := by
  classical
  simp_rw [Γ.newtonEvalMatrix_diag x hL]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs1 : (∏ T : Γ.FinalNode, ∏ w ∈ Γ.earlierAdmissible hL T i, (x i (Γ.ancestor T i.succ) -
        x i w)) = ∏ T : Γ.FinalNode, ∏ q : Γ.Node i.succ, ∏ p : Γ.Node i.succ, (if Γ.ancestor T
          i.succ = q ∧ p ∈ Γ.earlierAdmissible hL T i then x i q - x i p else 1) :=
    Finset.prod_congr rfl fun T _ ↦ Eq.symm (by
      rw [Finset.prod_eq_single (Γ.ancestor T i.succ) (fun _ _ hq ↦ Finset.prod_eq_one fun _ _ ↦
          ite_eq_right fun h ↦ hq h.1.symm) fun h ↦ absurd (Finset.mem_univ _) h]
      simp only [true_and, ← Finset.prod_filter]; exact Finset.prod_congr (by ext p; simp)
        fun _ _ ↦ rfl)
  have hs2 : (∏ q : Γ.Node i.succ, ∏ T : Γ.FinalNode, ∏ p : Γ.Node i.succ, (if Γ.ancestor T
        i.succ = q ∧ p ∈ Γ.earlierAdmissible hL T i then x i q - x i p else 1)) =
      ∏ p : Γ.Node i.succ, ∏ q : Γ.Node i.succ, (if Γ.Siblings i p q ∧ p < q then (x i q -
        x i p) ^ (Γ.nodeYoungPoints i.succ p ∩ Γ.nodeYoungPoints i.succ q).card else 1) := by
    rw [Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm, Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hc : Γ.Siblings i p q ∧ p < q
    · rw [ite_eq_left hc, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        ← Γ.siblingExp_eq_card_inter_nodeYoungPoints i p q hc.1 hc.2,
        Γ.card_finalNode_ancestor_eq_and_mem_earlierAdmissible hL i p q hc.1 hc.2]
    · rw [ite_eq_right hc]; refine Finset.prod_eq_one fun T _ ↦ ite_eq_right fun ⟨hT, hA⟩ ↦ hc ?_
      have hm := Γ.mem_earlierAdmissible_iff.mp hA
      exact ⟨by rw [siblings_iff, Γ.mem_children_iff.mp (Γ.admissibleChildren_subset_children _
        _ _ hm.1), ← hT, Γ.ancestor_castSucc], hT ▸ hm.2⟩
  rw [hs1, Finset.prod_comm, hs2]; change (∏ p ∈ (Finset.univ : Finset (Γ.Node i.succ)), _) = _
  nth_rw 1 [← Γ.biUnion_children_eq_univ i]; rw [Finset.prod_biUnion fun _ _ _ _ hne ↦
    Γ.disjoint_children hne]; refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun p
    hp ↦ ?_; have hpar := Γ.mem_children_iff.mp hp; rw [← Finset.prod_filter]
  exact Finset.prod_bij (fun q _ ↦ q) (fun q hq ↦ Finset.mem_filter.mpr ⟨Γ.mem_children_iff.mpr
      ((Γ.siblings_iff.mp (Finset.mem_filter.mp hq).2.1).symm.trans hpar),
    (Finset.mem_filter.mp hq).2.2⟩) (fun _ _ _ _ h ↦ h) (fun q hq ↦ ⟨q, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Γ.siblings_iff.mpr (hpar.trans (Γ.mem_children_iff.mp
      (Finset.mem_filter.mp hq).1).symm), (Finset.mem_filter.mp hq).2⟩, rfl⟩) fun _ _ ↦ rfl
/-- Diagonal product of $\mathcal{N}$ expressed in sibling exponents (`thm:KR`, `eq:KRdet`). -/
theorem prod_diag_newtonEvalMatrix_eq_prod_siblingExp (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x hL T T) = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ p ∈ (Γ.children i u).attach, ∏ q ∈ ((Γ.children i u).filter (p.1 < ·)).attach,
        (x i q.1 - x i p.1) ^ (Γ.siblingExp i p.1 q.1 (Γ.siblings_iff.mpr
          ((Γ.mem_children_iff.mp p.2).trans (Γ.mem_children_iff.mp
            (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2) := by
  rw [Γ.prod_diag_newtonEvalMatrix_eq_prod_card x hL]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  rw [← Finset.prod_attach (Γ.children i u)]; refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Finset.prod_attach ((Γ.children i u).filter (p.1 < ·))]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [Γ.siblingExp_eq_card_inter_nodeYoungPoints]
/-- **Theorem 2.11 (`thm:KR`, `eq:KRdet`)**: Kemp–Ramgoolam determinant formula for
$\det \mathcal{M}$. -/
theorem det_monomialEvalMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ p ∈ (Γ.children i u).attach, ∏ q ∈ ((Γ.children i u).filter (p.1 < ·)).attach,
        (x i q.1 - x i p.1) ^ (Γ.siblingExp i p.1 q.1 (Γ.siblings_iff.mpr
          ((Γ.mem_children_iff.mp p.2).trans (Γ.mem_children_iff.mp
            (Finset.mem_filter.mp q.2).1).symm)) (Finset.mem_filter.mp q.2).2) :=
  (Γ.det_monomialEvalMatrix_eq_prod_diag x hL).trans
    (Γ.prod_diag_newtonEvalMatrix_eq_prod_siblingExp x hL)
/-- **Overlap-volume form of Theorem 2.11 (`eq:KRdetY`)** (`prop:overlap`). -/
theorem det_monomialEvalMatrix_eq_prod_overlap (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ p ∈ Γ.children i u, ∏ q ∈ (Γ.children i u).filter (p < ·), (x i q - x i p) ^
        ((Γ.nodeYoungDiagram i.succ p).cells ∩ (Γ.nodeYoungDiagram i.succ q).cells).card := by
  rw [Γ.det_monomialEvalMatrix_eq_prod_diag x hL, Γ.prod_diag_newtonEvalMatrix_eq_prod_card x hL]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl
    fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ by rw [Γ.card_inter_cells_nodeYoungDiagram]
/-- Permuting columns of $\mathcal{M}$ by $\sigma$ multiplies $\det \mathcal{M}$ by
$\mathrm{sgn}\,\sigma$ (`sec:exponents`). -/
theorem det_monomialEvalMatrix_reindex_col (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (σ : Equiv.Perm Γ.FinalNode) : (Matrix.reindex (Equiv.refl _) σ
      (Γ.monomialEvalMatrix x hL)).det = Equiv.Perm.sign σ * (Γ.monomialEvalMatrix x hL).det := by
  rw [Matrix.det_reindex, Equiv.refl_symm, Equiv.trans_refl]
/-- Submatrix column-permutation sign law for $\mathcal{M}$ (`sec:exponents`). -/
theorem det_monomialEvalMatrix_submatrix_col (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (σ : Equiv.Perm Γ.FinalNode) : ((Γ.monomialEvalMatrix x hL).submatrix id σ).det =
      Equiv.Perm.sign σ * (Γ.monomialEvalMatrix x hL).det :=
  Matrix.det_permute' σ (Γ.monomialEvalMatrix x hL)
/-- When sibling differences are units, $\det \mathcal{M}$ is a unit (`sec:monomial-basis`). -/
theorem isUnit_det_monomialEvalMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    IsUnit (Γ.monomialEvalMatrix x hL).det := by
  rw [Γ.det_monomialEvalMatrix_eq_prod_overlap x hL]
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦
    Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun u _ ↦
      Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun p hp ↦
        Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun q hq ↦
          (hx i u hp (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2).pow _
/-- When sibling differences are units, $\mathcal{M}$ is invertible (`sec:monomial-basis`). -/
theorem isUnit_monomialEvalMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    IsUnit (Γ.monomialEvalMatrix x hL) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Γ.isUnit_det_monomialEvalMatrix x hL hx)
/-- When sibling eigenvalue differences are units, $\det \mathcal{N}$ is a unit
(`sec:monomial-basis`, `sec:inverse-evaluation`). -/
theorem isUnit_det_newtonEvalMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    IsUnit (Γ.newtonEvalMatrix x hL).det :=
  (Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL).symm ▸
    Γ.isUnit_det_monomialEvalMatrix x hL hx
/-- When sibling eigenvalue differences are units, $\mathcal{N}$ is invertible
(`sec:monomial-basis`, `sec:inverse-evaluation`). -/
theorem isUnit_newtonEvalMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    IsUnit (Γ.newtonEvalMatrix x hL) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Γ.isUnit_det_newtonEvalMatrix x hL hx)
/-- Over an integral domain, distinct sibling eigenvalues ensure $\det \mathcal{M} \ne 0$
(`sec:monomial-basis`). -/
theorem det_monomialEvalMatrix_ne_zero [IsDomain R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.monomialEvalMatrix x hL).det ≠ 0 := by
  rw [Γ.det_monomialEvalMatrix_eq_prod_overlap x hL]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_filter]
  exact fun i u p hp q ⟨hq, hpq⟩ ↦
    pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hpq.ne (hx i u hp hq h.symm))
/-- Over an integral domain, distinct sibling eigenvalues ensure $\det \mathcal{N} \ne 0$
(`sec:monomial-basis`). -/
theorem det_newtonEvalMatrix_ne_zero [IsDomain R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.newtonEvalMatrix x hL).det ≠ 0 :=
  (Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL).symm ▸
    Γ.det_monomialEvalMatrix_ne_zero x hL hx
end TheoremKR

/-! ### Corollary 3.3 (`cor:vdm`) and Remark 3.4 (`rem:vdm`, Kronecker product) -/

section CorollaryVdm
variable {L : ℕ} (Γ : DegeneracyGraph L)
variable {R : Type*} [CommRing R]

/-- Vandermonde product $\mathrm{Vdm}_A(x^{(i)}) = \prod_{p < q \in A} (x^{(i)}_q - x^{(i)}_p)$
on $A \subseteq V_i$ (`cor:vdm`). -/
def siblingVdm (i : Fin L) (x : Γ.Eigenvalues R) (A : Finset (Γ.Node i.succ)) : R :=
  ∏ p ∈ A, ∏ q ∈ A.filter (p < ·), (x i q - x i p)
theorem siblingVdm_def (i : Fin L) (x : Γ.Eigenvalues R) (A : Finset (Γ.Node i.succ)) :
    Γ.siblingVdm i x A = ∏ p ∈ A, ∏ q ∈ A.filter (p < ·), (x i q - x i p) := by rfl
@[simp] theorem siblingVdm_empty (i : Fin L) (x : Γ.Eigenvalues R) :
    Γ.siblingVdm i x ∅ = 1 := by rw [siblingVdm_def, Finset.prod_empty]
theorem siblingVdm_eq_one_of_card_le_one (i : Fin L) (x : Γ.Eigenvalues R)
    {A : Finset (Γ.Node i.succ)} (hA : A.card ≤ 1) : Γ.siblingVdm i x A = 1 := by
  rw [siblingVdm_def]; refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [Finset.filter_eq_empty_iff.mpr fun q hq hpq ↦
    not_lt.mpr hA (Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq.ne⟩), Finset.prod_empty]
/-- **Corollary 3.3 (`cor:vdm`, finite-box form)**: $\det \mathcal{M}$ as a finite product of
Vandermonde determinants $\mathrm{Vdm}_{R_i(u; d)}(x^{(i)})$ over $d \in \mathrm{contBox}$. -/
theorem det_monomialEvalMatrix_eq_prod_siblingVdm (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ d ∈ Γ.contBox i.succ, Γ.siblingVdm i x (Γ.admissibleChildren i u d) := by
  rw [Γ.det_monomialEvalMatrix_eq_prod_overlap x hL]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_; symm
  have hinner : ∀ d ∈ Γ.contBox i.succ, Γ.siblingVdm i x (Γ.admissibleChildren i u d) =
      ∏ p ∈ Γ.children i u, ∏ q ∈ (Γ.children i u).filter (p < ·), (if d ∈
        Γ.nodeYoungPoints i.succ p ∩ Γ.nodeYoungPoints i.succ q then x i q - x i p else 1) := by
    intro d _
    rw [siblingVdm_def, ← Finset.prod_subset (Γ.admissibleChildren_subset_children i u d)]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [show (Γ.admissibleChildren i u d).filter (p < ·) = ((Γ.children i u).filter
          (p < ·)).filter (· ∈ Γ.admissibleChildren i u d) by
        ext q; simp only [Finset.mem_filter, mem_admissibleChildren_iff]; tauto, Finset.prod_filter]
      exact Finset.prod_congr rfl fun q hq ↦ by simp only [Finset.mem_inter,
        mem_nodeYoungPoints_iff, mem_admissibleChildren_iff, (Finset.mem_filter.mp hq).1,
        (Γ.mem_admissibleChildren_iff.mp hp).2, true_and]
    · exact fun p hp hnot ↦ Finset.prod_eq_one fun q _ ↦ ite_eq_right fun hmem ↦ hnot
        (Γ.mem_admissibleChildren_iff.mpr ⟨hp, Γ.mem_nodeYoungPoints_iff.mp
          (Finset.mem_inter.mp hmem).1⟩)
  rw [Finset.prod_congr rfl hinner, Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ ↦
    Finset.prod_comm.trans (Finset.prod_congr rfl fun q _ ↦ ?_)
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Γ.card_inter_cells_nodeYoungDiagram]; congr 1; apply congrArg Finset.card; ext d
  simp only [Finset.mem_filter, Finset.mem_inter, mem_nodeYoungPoints_iff, and_iff_right_iff_imp]
  exact fun ⟨hp, _⟩ ↦ Γ.mem_contBox_of_mem_survivingSet hp
/-- Outside `Γ.contBox i.succ`, `siblingVdm i x (Γ.admissibleChildren i u d) = 1`. -/
theorem mulSupport_siblingVdm_admissibleChildren_subset (i : Fin L) (x : Γ.Eigenvalues R)
    (u : Γ.Node i.castSucc) : Function.mulSupport (fun d : Fin (L - i.succ.1) → ℕ+ ↦
      Γ.siblingVdm i x (Γ.admissibleChildren i u d)) ⊆
      (Γ.contBox i.succ : Set (Fin (L - i.succ.1) → ℕ+)) := by
  intro d hd; by_contra hnot; rw [Finset.mem_coe] at hnot; apply Function.mem_mulSupport.mp hd
  rw [Finset.eq_empty_iff_forall_notMem.mpr fun _ hw ↦ hnot (Γ.mem_contBox_of_mem_survivingSet
    (Γ.mem_admissibleChildren_iff.mp hw).2), Γ.siblingVdm_empty]
/-- **Corollary 3.3 (`cor:vdm`, `eq:KRdetVdm`)**: $\det \mathcal{M}$ as the finitely supported
infinite product of sibling Vandermonde determinants over all continuation tuples. -/
theorem det_monomialEvalMatrix_eq_finprod_siblingVdm (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = ∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
      ∏ᶠ d : Fin (L - i.succ.1) → ℕ+, Γ.siblingVdm i x (Γ.admissibleChildren i u d) := by
  rw [Γ.det_monomialEvalMatrix_eq_prod_siblingVdm x hL]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦
    (finprod_eq_prod_of_mulSupport_subset _
      (Γ.mulSupport_siblingVdm_admissibleChildren_subset i x u)).symm
end CorollaryVdm
end DegeneracyGraph

/-! ### Uniform two-layer tensor-product specialization (`rem:vdm`) -/

section UniformTwoLayer

/-- Uniform two-layer degeneracy graph with $m \ge 1$ nodes in $V_1$, each having $n \ge 1$
children in $V_2$ (`rem:vdm`). -/
@[expose] def uniformTwoLayerGraph (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : DegeneracyGraph 2 where
  layerCard i := if i.1 = 0 then 1 else if i.1 = 1 then m else m * n
  layerCard_zero := rfl
  parent i v := if hi : i.1 = 0 then ⟨0, by simp [hi]⟩ else ⟨v.1 / n, by
    have hi1 : i.1 = 1 := by have := i.isLt; omega
    have hi2 : i.succ.1 = 2 := by simp [hi1]
    have hv : v.1 < m * n := lt_of_lt_of_eq v.isLt (by split_ifs <;> first | rfl | omega)
    have hic : i.castSucc.1 = 1 := hi1; simp only [hic, Nat.one_ne_zero, ↓reduceIte]
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (Nat.mul_comm m n))⟩
  parent_mono i _ _ hv := by
    dsimp only; by_cases hi : i.1 = 0 <;> simp [hi, Fin.le_def, Nat.div_le_div_right hv]
  parent_surjective i u := by
    dsimp only; by_cases hi : i.1 = 0
    · have hu : u.1 = 0 := by
        have := u.isLt; simp only [Fin.val_castSucc, hi, ↓reduceIte, Nat.lt_one_iff] at this
        exact this
      exact ⟨⟨0, by simp only [Fin.val_succ, hi]; split_ifs <;> omega⟩,
        Fin.ext (by simp only [hi, ↓reduceDIte, hu])⟩
    · have hi1 : i.1 = 1 := by have := i.isLt; omega
      have hu : u.1 < m := by
        have := u.isLt; simp only [Fin.val_castSucc, hi1, Nat.one_ne_zero, ↓reduceIte] at this
        exact this
      refine ⟨⟨u.1 * n, by simp only [show i.succ.1 = 2 by simp [hi1], show ¬((2 : ℕ) = 0) by
          decide, show ¬((2 : ℕ) = 1) by decide, ↓reduceIte]; nlinarith⟩,
        Fin.ext (by simp only [hi, ↓reduceDIte, Nat.mul_div_left _ hn])⟩
/-- Tensor-product eigenvalue assignment $x^{(1)}_a$ and $x^{(2)}_{u, b} = y_b$ (`rem:vdm`). -/
def tensorEigenvalues {R : Type*} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x₁ : Fin m → R) (x₂ : Fin n → R) : (uniformTwoLayerGraph m n hm hn).Eigenvalues R :=
  fun i v ↦ if hi : i.1 = 0 then x₁ ⟨v.1, by
      have hv := v.isLt; simp only [uniformTwoLayerGraph, Fin.val_succ, hi] at hv; exact hv⟩
    else x₂ ⟨v.1 % n, Nat.mod_lt _ hn⟩
theorem tensorEigenvalues_def {R : Type*} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x₁ : Fin m → R) (x₂ : Fin n → R) : tensorEigenvalues hm hn x₁ x₂ = fun i v ↦
      if hi : i.1 = 0 then x₁ ⟨v.1, by
        have hv := v.isLt; simp only [uniformTwoLayerGraph, Fin.val_succ, hi] at hv; exact hv⟩
      else x₂ ⟨v.1 % n, Nat.mod_lt _ hn⟩ := by rfl
@[simp] theorem tensorEigenvalues_zero {R : Type*} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x₁ : Fin m → R) (x₂ : Fin n → R)
    (v : (uniformTwoLayerGraph m n hm hn).Node (0 : Fin 2).succ) :
    tensorEigenvalues hm hn x₁ x₂ 0 v = x₁ ⟨v.1, v.isLt⟩ := by simp [tensorEigenvalues]
@[simp] theorem tensorEigenvalues_one {R : Type*} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x₁ : Fin m → R) (x₂ : Fin n → R)
    (v : (uniformTwoLayerGraph m n hm hn).Node (1 : Fin 2).succ) :
    tensorEigenvalues hm hn x₁ x₂ 1 v = x₂ ⟨v.1 % n, Nat.mod_lt _ hn⟩ := by
  simp [tensorEigenvalues]
/-- Canonical path-order bijection `Fin m × Fin n ≃ (uniformTwoLayerGraph m n hm hn).FinalNode`
(`rem:vdm`). -/
def tensorFinalNodeEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fin m × Fin n ≃ (uniformTwoLayerGraph m n hm hn).FinalNode := (@finProdFinEquiv m n).trans
  (Fin.castOrderIso (rfl : m * n = (uniformTwoLayerGraph m n hm hn).layerCard
    (Fin.last 2))).toEquiv
theorem tensorFinalNodeEquiv_def {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tensorFinalNodeEquiv hm hn = (@finProdFinEquiv m n).trans (Fin.castOrderIso (rfl : m * n =
      (uniformTwoLayerGraph m n hm hn).layerCard (Fin.last 2))).toEquiv := by rfl
@[simp] theorem tensorFinalNodeEquiv_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m × Fin n) : (tensorFinalNodeEquiv hm hn p).1 = p.2.1 + n * p.1.1 := by rfl
@[simp] theorem tensorFinalNodeEquiv_symm_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : (uniformTwoLayerGraph m n hm hn).FinalNode) : (tensorFinalNodeEquiv hm hn).symm T =
      (⟨T.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ T.isLt)⟩, ⟨T.1 % n, Nat.mod_lt _ hn⟩) :=
  by exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
private theorem val_ancestor_one_tensor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin m)
    (b : Fin n) : ((uniformTwoLayerGraph m n hm hn).ancestor (tensorFinalNodeEquiv hm hn (a, b))
      (1 : Fin 2).castSucc).1 = a.1 := by
  let Γ := uniformTwoLayerGraph m n hm hn; rw [Γ.ancestor_castSucc]
  change (Γ.parent 1 (Γ.ancestor (tensorFinalNodeEquiv hm hn (a, b)) (Fin.last 2))).1 = a.1
  rw [Γ.ancestor_last]; change (b.1 + n * a.1) / n = a.1
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b.isLt, zero_add]
private theorem card_children_uniformTwoLayerGraph_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : (uniformTwoLayerGraph m n hm hn).Node 1) :
    ((uniformTwoLayerGraph m n hm hn).children 1 u).card = n := by
  let Γ := uniformTwoLayerGraph m n hm hn
  let f : Fin n ↪ Γ.Node (1 : Fin 2).succ := ⟨fun k ↦ ⟨k.1 + n * u.1,
    by change k.1 + n * u.1 < m * n; have := k.isLt; have : u.1 < m := u.isLt; nlinarith⟩,
    fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  rw [show Γ.children 1 u = Finset.univ.map f by
    ext v; simp only [DegeneracyGraph.mem_children_iff, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨⟨v.1 % n, Nat.mod_lt _ hn⟩, Fin.ext (by
        have hv' : v.1 / n = u.1 := congrArg Fin.val hv
        change v.1 % n + n * u.1 = v.1; rw [← hv']; exact Nat.mod_add_div v.1 n)⟩,
      fun ⟨k, hk⟩ ↦ Fin.ext (by
        rw [← hk]; change (k.1 + n * u.1) / n = u.1
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt k.isLt, zero_add])⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
private theorem rankDataOfNode_uniformTwoLayerGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : Fin m) (b : Fin n) : ((uniformTwoLayerGraph m n hm hn).rankDataOfNode (by omega)
      (tensorFinalNodeEquiv hm hn (a, b))).expVec = ![a.1, b.1] := by
  let Γ := uniformTwoLayerGraph m n hm hn; let T := tensorFinalNodeEquiv hm hn (a, b)
  let a₁ : Γ.Node (1 : Fin 2).castSucc := ⟨a.1, a.isLt⟩
  have hanc1 : Γ.ancestor T (1 : Fin 2).castSucc = a₁ :=
    Fin.ext (val_ancestor_one_tensor hm hn a b)
  have hord1 := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by omega) T 1
  have hadm1 := Γ.admissibleChildren_last (hL := by omega) (Γ.ancestor T (1 : Fin 2).castSucc)
    ((Γ.rankDataOfNode (by omega) T).tailFrom 1)
  change Γ.admissibleChildren 1 (Γ.ancestor T (1 : Fin 2).castSucc) _ =
    Γ.children 1 (Γ.ancestor T (1 : Fin 2).castSucc) at hadm1
  rw [hadm1, hanc1, ordRank_def] at hord1
  let g : Fin b.1 → Γ.Node (1 : Fin 2).succ := fun k ↦ ⟨k.1 + n * a.1, by
    have := k.isLt; have := a.isLt; have := b.isLt; change k.1 + n * a.1 < m * n; nlinarith⟩
  have hb_exp : (Γ.rankDataOfNode (by omega) T).expVec 1 = b.1 := by
    have hcard_f : ((Γ.children 1 a₁).filter (· < Γ.ancestor T (1 : Fin 2).succ)).card =
        (Finset.univ : Finset (Fin b.1)).card := (Finset.card_bij (fun k _ ↦ g k) (fun k _ ↦
        Finset.mem_filter.mpr ⟨Γ.mem_children_iff.mpr (Fin.ext (by
            change (k.1 + n * a.1) / n = a.1
            rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (k.isLt.trans b.isLt), zero_add])),
          by change k.1 + n * a.1 < (Γ.ancestor T (Fin.last 2)).1
             rw [Γ.ancestor_last T]; exact Nat.add_lt_add_right k.isLt _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [g] at hv; omega))
        fun v hv ↦ by
          obtain ⟨hv_ch, hv_lt⟩ := Finset.mem_filter.mp hv
          have hv_div : v.1 / n = a.1 := congrArg Fin.val (Γ.mem_children_iff.mp hv_ch)
          have hv_lt' : v.1 < b.1 + n * a.1 := by
            change v.1 < (Γ.ancestor T (Fin.last 2)).1 at hv_lt; rwa [Γ.ancestor_last T] at hv_lt
          refine ⟨⟨v.1 % n, by have hmod := Nat.mod_add_div v.1 n; rw [hv_div] at hmod; omega⟩,
            Finset.mem_univ _, Fin.ext ?_⟩
          change v.1 % n + n * a.1 = v.1; rw [← hv_div]; exact Nat.mod_add_div v.1 n).symm
    rw [← hord1, hcard_f, Finset.card_univ, Fintype.card_fin]
  have hsurv : Γ.survivingSet (0 : Fin 2).succ ((Γ.rankDataOfNode (by omega) T).tailFrom 0) =
      Finset.univ := by
    ext u; simp only [Finset.mem_univ, iff_true]
    change u ∈ Γ.survivingSet (1 : Fin 2).castSucc ((Γ.rankDataOfNode (by omega) T).tailFrom 0)
    have hsurv2 : Γ.survivingSet (1 : Fin 2).succ
        (contTail (1 : Fin 2) ((Γ.rankDataOfNode (by omega) T).tailFrom 0)) = Finset.univ :=
      Γ.survivingSet_last _
    rw [Γ.mem_survivingSet_castSucc, hsurv2, Finset.inter_univ, contHead_apply,
      card_children_uniformTwoLayerGraph_one hm hn u, RankData.tailFrom_apply]
    have h1 := RankData.expVec_succ (Γ.rankDataOfNode (by omega) T) 0
    change (Γ.rankDataOfNode (by omega) T).expVec 1 = _ at h1; rw [hb_exp] at h1
    have hpos := ((Γ.rankDataOfNode (by omega) T).cont 0).pos
    change ((Γ.rankDataOfNode (by omega) T).cont 0 : ℕ) ≤ n; omega
  have ha_exp : (Γ.rankDataOfNode (by omega) T).expVec 0 = a.1 := by
    have hord0 := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode (by omega) T 0
    let a₀ : Γ.Node (0 : Fin 2).succ := ⟨a.1, a.isLt⟩
    have hanc0 : Γ.ancestor T (0 : Fin 2).succ = a₀ := Fin.ext (val_ancestor_one_tensor hm hn a b)
    have hadm0 := Γ.admissibleChildren_zero (hL := by omega) (Γ.ancestor T (0 : Fin 2).castSucc)
      ((Γ.rankDataOfNode (by omega) T).tailFrom 0)
    change Γ.admissibleChildren 0 (Γ.ancestor T (0 : Fin 2).castSucc) _ =
      Γ.survivingSet (0 : Fin 2).succ _ at hadm0
    rw [hadm0, hsurv, hanc0, ordRank_def,
      show (Finset.univ : Finset (Γ.Node (0 : Fin 2).succ)).filter (· < a₀) =
        Finset.Iio a₀ by ext w; simp, Fin.card_Iio] at hord0
    exact hord0.symm
  ext ⟨i, hi⟩; rcases i with _ | ⟨_ | k⟩; exacts [ha_exp, hb_exp, by omega]
/-- **Remark 3.4 (`rem:vdm`)**: for a uniform two-layer degeneracy graph, $\mathcal{M}$
(reindexed along path order) equals the Kronecker product $V(x^{(1)}) \otimes V(x^{(2)})$. -/
theorem monomialEvalMatrix_uniformTwoLayerGraph_eq_kronecker {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (x₁ : Fin m → R) (x₂ : Fin n → R) :
    Matrix.reindex (tensorFinalNodeEquiv hm hn).symm (tensorFinalNodeEquiv hm hn).symm
        ((uniformTwoLayerGraph m n hm hn).monomialEvalMatrix (tensorEigenvalues hm hn x₁ x₂)
          (by omega)) = Matrix.vandermonde x₁ ⊗ₖ Matrix.vandermonde x₂ := by
  let Γ := uniformTwoLayerGraph m n hm hn; ext ⟨a', b'⟩ ⟨a, b⟩
  have hx0 : tensorEigenvalues hm hn x₁ x₂ 0 (Γ.ancestor (tensorFinalNodeEquiv hm hn (a', b'))
      (0 : Fin 2).succ) = x₁ a' := by
    rw [tensorEigenvalues_zero]; exact congrArg x₁ (Fin.ext (val_ancestor_one_tensor hm hn a' b'))
  have hx1 : tensorEigenvalues hm hn x₁ x₂ 1 (Γ.ancestor (tensorFinalNodeEquiv hm hn (a', b'))
      (1 : Fin 2).succ) = x₂ b' := by
    change tensorEigenvalues hm hn x₁ x₂ 1 (Γ.ancestor (tensorFinalNodeEquiv hm hn (a', b'))
      (Fin.last 2)) = x₂ b'
    rw [Γ.ancestor_last, tensorEigenvalues_one]
    have hmod : (tensorFinalNodeEquiv hm hn (a', b')).1 % n = b'.1 := by
      rw [tensorFinalNodeEquiv_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b'.isLt]
    exact congrArg x₂ (Fin.ext hmod)
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    DegeneracyGraph.monomialEvalMatrix_apply, DegeneracyGraph.graphMonomial_def,
    DegeneracyGraph.evalAtNode_graphMonomialPoly, Fin.prod_univ_two,
    rankDataOfNode_uniformTwoLayerGraph hm hn a b, Matrix.kronecker_apply,
    Matrix.vandermonde_apply, Matrix.vandermonde_apply, hx0, hx1]; rfl
/-- **Remark 3.4 (`rem:vdm`)**: determinant of the uniform two-layer monomial evaluation matrix
equals $(\det V(x^{(1)}))^n (\det V(x^{(2)}))^m$. -/
theorem det_monomialEvalMatrix_uniformTwoLayerGraph {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (x₁ : Fin m → R) (x₂ : Fin n → R) :
    ((uniformTwoLayerGraph m n hm hn).monomialEvalMatrix (tensorEigenvalues hm hn x₁ x₂)
        (by omega)).det = (Matrix.vandermonde x₁).det ^ n * (Matrix.vandermonde x₂).det ^ m := by
  rw [← Matrix.det_reindex_self (tensorFinalNodeEquiv hm hn).symm,
    monomialEvalMatrix_uniformTwoLayerGraph_eq_kronecker hm hn x₁ x₂, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]
end UniformTwoLayer
end Papers.arxiv_2610_20368
