module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.BlockResistance
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.SchurComplement

import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Graph Laplacian Pseudoinverses, Incidence Factorizations, and Kron Reduction

This module formalizes the first part of Section 6.2 (*Effective resistance calculations*) of
Karpowicz and Strang, *Generalized Inverses of Matrix Products: From Fundamental Subspaces to
Randomized Decompositions* (`arXiv:2602.00386v1`, preprint dated 2026-01-30), under standard Lean
axioms: the `Matrix.hermitianPseudoInverse` / `Matrix.pinv` bridge, the effective resistance matrix
`R` and sketched resistance matrix `R_p`, signed edge-incidence matrices `edgeIncidenceMatrix`
bridged canonically to `ElectricalNetwork.directedIncidenceMatrix` and
`ElectricalNetwork.busSusceptanceMatrix`, the incidence factorization `L = Aᵀ W A`, connected
equilibrium potential solvability and affine solutions `x = L⁺ f + a 1`, principal-submatrix
approximations `approxEffectiveResistance`, Kron reduction `kronReduce`, and Kron-reduction
invariance of effective resistance.

## Main declarations

- `Papers.arxiv_2602_00386.hermitianPseudoInverse_eq_pinv`,
  `Papers.arxiv_2602_00386.mpEffectiveResistance_eq_pinv`,
  `Papers.arxiv_2602_00386.effectiveResistance_eq_pinv_of_connected`,
  `Papers.arxiv_2602_00386.effectiveResistanceMatrix`,
  `Papers.arxiv_2602_00386.sketchedResistanceMatrix`,
  `Papers.arxiv_2602_00386.sketchedResistanceMatrix_apply_eq_quadForm`.
- `Papers.arxiv_2602_00386.edgeIncidenceMatrix`,
  `Papers.arxiv_2602_00386.edgeIncidenceMatrix_eq_transpose_directedIncidenceMatrix`,
  `Papers.arxiv_2602_00386.transpose_edgeIncidence_mul_diagonal_eq_busSusceptanceMatrix`,
  `Papers.arxiv_2602_00386.weightedEdgeNetwork`,
  `Papers.arxiv_2602_00386.transpose_edgeIncidence_mul_diagonal_mul_edgeIncidence`,
  `Papers.arxiv_2602_00386.exists_incidence_factorization_laplacianMatrix`.
- `Papers.arxiv_2602_00386.exists_laplacianMatrix_mulVec_eq_iff_of_connected`,
  `Papers.arxiv_2602_00386.one_sub_pinv_mul_laplacianMatrix_of_connected`,
  `Papers.arxiv_2602_00386.laplacianMatrix_mulVec_eq_iff_exists_pinv_add_proj`,
  `Papers.arxiv_2602_00386.laplacianMatrix_mulVec_eq_iff_exists_add_const_of_connected`,
  `Papers.arxiv_2602_00386.potential_diff_pinv_add_const`.
- `Papers.arxiv_2602_00386.approxEffectiveResistance`,
  `Papers.arxiv_2602_00386.approxEffectiveResistance_eq_sketch`,
  `Papers.arxiv_2602_00386.kronReduce`,
  `Papers.arxiv_2602_00386.posSemidef_kronReduce`,
  `Papers.arxiv_2602_00386.posSemidef_submatrix_sub_kronReduce`,
  `Papers.arxiv_2602_00386.mpEffectiveResistance_eq_kronReduce`,
  `Papers.arxiv_2602_00386.mpEffectiveResistance_eq_kronReduce_pair`.

## Source correspondence

Corresponds to `mpk_gs_pseudoinverse_laa.tex`, Section 6.2 (*Effective resistance calculations*,
lines 1486–1588).
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork
open scoped Matrix MatrixOrder

/-! ### 1. Pseudoinverse Bridge and Effective Resistance Matrices -/

/-- For any real symmetric (`IsHermitian`) matrix `L`, `L.hermitianPseudoInverse` equals
`L.pinv`. -/
theorem hermitianPseudoInverse_eq_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsHermitian) : L.hermitianPseudoInverse = L.pinv :=
  (Matrix.eq_hermitianPseudoInverse_of_penrose hL (Matrix.mul_pinv_mul_self L)
    (Matrix.pinv_mul_self_mul_pinv L) (Matrix.isHermitian_mul_pinv L)
    (Matrix.isHermitian_pinv_mul L)).symm

/-- Reindexing a square real matrix by a bijection commutes with `Matrix.pinv`. -/
theorem pinv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α α ℝ) (e : β ≃ α) : (M.submatrix e e).pinv = M.pinv.submatrix e e := by
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv M M.pinv e e e, Matrix.submatrix_mul_equiv _ M e e e,
      Matrix.mul_pinv_mul_self]
  · rw [Matrix.submatrix_mul_equiv M.pinv M e e e, Matrix.submatrix_mul_equiv _ M.pinv e e e,
      Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.submatrix_mul_equiv M M.pinv e e e]
    exact (Matrix.isHermitian_mul_pinv M).submatrix e
  · rw [Matrix.submatrix_mul_equiv M.pinv M e e e]
    exact (Matrix.isHermitian_pinv_mul M).submatrix e

/-- The Moore–Penrose pseudoinverse of a real symmetric (`IsHermitian`) matrix is symmetric. -/
theorem isHermitian_pinv {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ} (hL : L.IsHermitian) :
    L.pinv.IsHermitian := by
  classical
  rw [← hermitianPseudoInverse_eq_pinv hL]
  exact Matrix.isHermitian_hermitianPseudoInverse L

/-- The Moore–Penrose pseudoinverse of a real positive semidefinite matrix is positive
semidefinite. -/
theorem posSemidef_pinv {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    L.pinv.PosSemidef := by
  classical
  rw [← hermitianPseudoInverse_eq_pinv hL.isHermitian]
  exact Matrix.posSemidef_hermitianPseudoInverse hL

private lemma commute_pinv {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ} (hL : L.IsHermitian) :
    Commute L L.pinv := by
  classical
  rw [← hermitianPseudoInverse_eq_pinv hL]
  exact Matrix.commute_hermitianPseudoInverse L

private lemma dotProduct_pinv_mulVec_eq_of_mulVec_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {b z : ι → ℝ} (hz : M *ᵥ z = b) :
    b ⬝ᵥ M.pinv *ᵥ b = z ⬝ᵥ M *ᵥ z := by
  have hsym : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hL : M *ᵥ z = z ᵥ* M := by
    have h := (Matrix.vecMul_transpose Mᵀ z).symm; rwa [Matrix.transpose_transpose, hsym] at h
  calc b ⬝ᵥ M.pinv *ᵥ b = (z ᵥ* M) ⬝ᵥ M.pinv *ᵥ (M *ᵥ z) := by rw [← hz, hL]
    _ = z ⬝ᵥ (M * M.pinv * M) *ᵥ z := by
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = z ⬝ᵥ M *ᵥ z := by rw [Matrix.mul_pinv_mul_self]

section EffectiveResistanceMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Moore–Penrose effective resistance expressed directly via `Matrix.pinv`:
`R_{\mathrm{mp}}(i, j) = δ_{i, j}ᵀ L_N⁺ δ_{i, j}`. -/
theorem mpEffectiveResistance_eq_pinv (N : ResistorNetwork V) (i j : V) :
    N.mpEffectiveResistance i j = unitDemand i j ⬝ᵥ N.laplacianMatrix.pinv *ᵥ unitDemand i j := by
  rw [mpEffectiveResistance_def, hermitianPseudoInverse_eq_pinv N.isHermitian_laplacianMatrix]

/-- On reachable vertices `i, j`, `N.effectiveResistance i j` equals
`δ_{i, j}ᵀ L_N⁺ δ_{i, j}` via `Matrix.pinv`. -/
theorem effectiveResistance_eq_pinv_of_reachable {N : ResistorNetwork V} {i j : V}
    (hreach : N.supportGraph.Reachable i j) :
    N.effectiveResistance i j = unitDemand i j ⬝ᵥ N.laplacianMatrix.pinv *ᵥ unitDemand i j := by
  rw [← mpEffectiveResistance_eq_effectiveResistance hreach, mpEffectiveResistance_eq_pinv]

/-- On a connected network, `N.effectiveResistance i j` equals
`δ_{i, j}ᵀ L_N⁺ δ_{i, j}` via `Matrix.pinv`. -/
theorem effectiveResistance_eq_pinv_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (i j : V) :
    N.effectiveResistance i j = unitDemand i j ⬝ᵥ N.laplacianMatrix.pinv *ᵥ unitDemand i j :=
  effectiveResistance_eq_pinv_of_reachable (hconn.preconnected i j)

/-- The effective resistance matrix `R = \mathrm{diag}(L⁺) 1ᵀ + 1 \mathrm{diag}(L⁺)ᵀ - 2 L⁺`. -/
noncomputable def effectiveResistanceMatrix (N : ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.replicateCol V N.laplacianMatrix.pinv.diag +
    Matrix.replicateRow V N.laplacianMatrix.pinv.diag - (2 : ℝ) • N.laplacianMatrix.pinv

/-- Definitional formula for `effectiveResistanceMatrix`. -/
theorem effectiveResistanceMatrix_def (N : ResistorNetwork V) :
    effectiveResistanceMatrix N =
      Matrix.replicateCol V N.laplacianMatrix.pinv.diag +
        Matrix.replicateRow V N.laplacianMatrix.pinv.diag -
          (2 : ℝ) • N.laplacianMatrix.pinv := by rfl

/-- Each `(i, j)` entry of `effectiveResistanceMatrix N` equals `N.mpEffectiveResistance i j`. -/
@[simp, grind =]
theorem effectiveResistanceMatrix_apply (N : ResistorNetwork V) (i j : V) :
    effectiveResistanceMatrix N i j = N.mpEffectiveResistance i j := by
  rw [effectiveResistanceMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply,
    smul_eq_mul, mpEffectiveResistance_eq_entry,
    hermitianPseudoInverse_eq_pinv N.isHermitian_laplacianMatrix]

/-- On a connected network, each `(i, j)` entry of `effectiveResistanceMatrix N` equals
`N.effectiveResistance i j`. -/
theorem effectiveResistanceMatrix_apply_eq_effectiveResistance_of_connected
    {N : ResistorNetwork V} (hconn : N.Connected) (i j : V) :
    effectiveResistanceMatrix N i j = N.effectiveResistance i j := by
  rw [effectiveResistanceMatrix_apply,
    mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]

end EffectiveResistanceMatrix

/-- Resistance-type matrix `R_p = \mathrm{diag}(G) 1ᵀ + 1 \mathrm{diag}(G)ᵀ - 2 G` associated
with any approximate or sketched Laplacian pseudoinverse `G : Matrix V V ℝ`. -/
noncomputable def sketchedResistanceMatrix {V : Type*} (G : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.replicateCol V G.diag + Matrix.replicateRow V G.diag - (2 : ℝ) • G

/-- Definitional formula for `sketchedResistanceMatrix`. -/
theorem sketchedResistanceMatrix_def {V : Type*} (G : Matrix V V ℝ) :
    sketchedResistanceMatrix G =
      Matrix.replicateCol V G.diag + Matrix.replicateRow V G.diag - (2 : ℝ) • G := by rfl

/-- Entrywise evaluation of `sketchedResistanceMatrix`. -/
@[simp, grind =]
theorem sketchedResistanceMatrix_apply {V : Type*} (G : Matrix V V ℝ) (i j : V) :
    sketchedResistanceMatrix G i j = G i i + G j j - 2 * G i j := by
  rw [sketchedResistanceMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- For any symmetric matrix `G`, the `(i, j)` entry of `sketchedResistanceMatrix G` equals the
pairwise demand quadratic form `(e_i - e_j)ᵀ G (e_i - e_j)`. -/
theorem sketchedResistanceMatrix_apply_eq_quadForm {V : Type*} [Fintype V]
    {G : Matrix V V ℝ} (hG : G.IsSymm) (i j : V) :
    sketchedResistanceMatrix G i j = unitDemand i j ⬝ᵥ G *ᵥ unitDemand i j := by
  have houter : unitDemand i j ⬝ᵥ G *ᵥ unitDemand i j =
      (G *ᵥ unitDemand i j) i - (G *ᵥ unitDemand i j) j := by
    rw [dotProduct_comm]; exact sum_mul_unitDemand (G *ᵥ unitDemand i j) i j
  have hi : (G *ᵥ unitDemand i j) i = G i i - G i j := sum_mul_unitDemand (G i) i j
  have hj : (G *ᵥ unitDemand i j) j = G j i - G j j := sum_mul_unitDemand (G j) i j
  have hji : G j i = G i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hG i) j
  rw [sketchedResistanceMatrix_apply, houter, hi, hj, hji]; ring

/-! ### 2. Weighted Incidence Laplacian `L = Aᵀ W A` and `SusceptancePTDF` Bridge -/

/-- Signed edge-node incidence matrix `A ∈ ℝ^{E × V}` with `A_{e, dst e} = 1`,
`A_{e, src e} = -1`, and `0` on self-loops and non-incident vertices. -/
def edgeIncidenceMatrix {E V : Type*} [DecidableEq V] (src dst : E → V) : Matrix E V ℝ :=
  Matrix.of fun e v ↦ (if v = dst e then 1 else 0) - (if v = src e then 1 else 0)

/-- Definitional formula for `edgeIncidenceMatrix`. -/
theorem edgeIncidenceMatrix_def {E V : Type*} [DecidableEq V] (src dst : E → V) :
    edgeIncidenceMatrix src dst =
      Matrix.of fun e v ↦ (if v = dst e then 1 else 0) - (if v = src e then 1 else 0) := by rfl

/-- Entrywise evaluation of `edgeIncidenceMatrix`. -/
@[simp, grind =]
theorem edgeIncidenceMatrix_apply {E V : Type*} [DecidableEq V] (src dst : E → V)
    (e : E) (v : V) :
    edgeIncidenceMatrix src dst e v =
      (if v = dst e then 1 else 0) - (if v = src e then 1 else 0) := by rfl

/-- Canonical bridge: the edge-node incidence matrix `edgeIncidenceMatrix src dst` is the transpose
of the vertex-edge incidence matrix `ElectricalNetwork.directedIncidenceMatrix src dst`. -/
@[simp]
theorem edgeIncidenceMatrix_eq_transpose_directedIncidenceMatrix {E V : Type*} [DecidableEq V]
    (src dst : E → V) :
    edgeIncidenceMatrix src dst = (ElectricalNetwork.directedIncidenceMatrix src dst)ᵀ := by
  ext e v; simp [edgeIncidenceMatrix_apply]

/-- Canonical bridge: the weighted incidence product `Aᵀ W A` coincides identically with
`ElectricalNetwork.busSusceptanceMatrix src dst w`. -/
theorem transpose_edgeIncidence_mul_diagonal_eq_busSusceptanceMatrix
    {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) :
    (edgeIncidenceMatrix src dst)ᵀ * Matrix.diagonal w * edgeIncidenceMatrix src dst =
      ElectricalNetwork.busSusceptanceMatrix src dst w := by
  rw [edgeIncidenceMatrix_eq_transpose_directedIncidenceMatrix, Matrix.transpose_transpose,
    ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul]

/-- Resistor network on `V` induced by a finite family of edges `(src, dst)` with nonnegative
conductances `w : E → ℝ`, summing weights of edges joining distinct vertices `u ≠ v`. -/
def weightedEdgeNetwork {E V : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) : ResistorNetwork V where
  conductance u v := if u = v then 0 else ∑ e : E, if s(src e, dst e) = s(u, v) then w e else 0
  conductance_nonneg u v := by
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hw e; exact le_rfl]
  conductance_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, Sym2.eq_swap]
  conductance_self u := by simp

/-- Definitional unfolding of `weightedEdgeNetwork`. -/
theorem weightedEdgeNetwork_def {E V : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    weightedEdgeNetwork src dst w hw =
      { conductance := fun u v ↦
          if u = v then 0 else ∑ e : E, if s(src e, dst e) = s(u, v) then w e else 0
        conductance_nonneg := fun u v ↦ by
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hw e; exact le_rfl]
        conductance_symm := fun u v ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, Ne.symm huv, Sym2.eq_swap]
        conductance_self := fun u ↦ by simp } := by rfl

/-- Entrywise conductance evaluation for `weightedEdgeNetwork`. -/
@[simp, grind =]
theorem weightedEdgeNetwork_conductance {E V : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (u v : V) :
    (weightedEdgeNetwork src dst w hw).conductance u v =
      if u = v then 0 else ∑ e : E, if s(src e, dst e) = s(u, v) then w e else 0 := by rfl

private lemma busSusceptanceMatrix_apply_of_ne {E V : Type*} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {u v : V} (huv : u ≠ v) :
    ElectricalNetwork.busSusceptanceMatrix src dst w u v =
      (weightedEdgeNetwork src dst w hw).laplacianMatrix u v := by
  rw [ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    directedIncidenceMatrix_apply, ResistorNetwork.laplacianMatrix_apply,
    weightedEdgeNetwork_conductance, huv, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hseq : s(src e, dst e) = s(u, v)
  · rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsd : src e ≠ dst e := fun h ↦ huv (h1.symm.trans (h.trans h2))
      simp [hseq, h1.symm, h2.symm, hsd, hsd.symm]
    · have hsd : src e ≠ dst e := fun h ↦ huv (h2.symm.trans (h.symm.trans h1))
      simp [hseq, h2.symm, h1.symm, hsd, hsd.symm]
  · have hnot : ¬ (u = dst e ∧ v = src e) ∧ ¬ (u = src e ∧ v = dst e) :=
      ⟨fun ⟨h1, h2⟩ ↦ hseq (by rw [← h1, ← h2, Sym2.eq_swap]),
       fun ⟨h1, h2⟩ ↦ hseq (by rw [← h1, ← h2])⟩
    by_cases hud : u = dst e <;> by_cases hus : u = src e <;>
      by_cases hvd : v = dst e <;> by_cases hvs : v = src e
    all_goals simp_all

/-- The weighted incidence Laplacian `Aᵀ W A` equals the Laplacian matrix of
`weightedEdgeNetwork src dst w hw`. -/
theorem transpose_edgeIncidence_mul_diagonal_mul_edgeIncidence
    {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (edgeIncidenceMatrix src dst)ᵀ * Matrix.diagonal w * edgeIncidenceMatrix src dst =
      (weightedEdgeNetwork src dst w hw).laplacianMatrix := by
  rw [transpose_edgeIncidence_mul_diagonal_eq_busSusceptanceMatrix]
  ext u v
  by_cases huv : u = v
  · subst huv
    have hB := ElectricalNetwork.sum_busSusceptanceMatrix_row src dst w u
    have hL : ∑ k : V, (weightedEdgeNetwork src dst w hw).laplacianMatrix u k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun ((weightedEdgeNetwork src dst w hw).laplacianMatrix_mulVec_const 1) u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hB hL
    have hoff : ∑ k ∈ Finset.univ.erase u, ElectricalNetwork.busSusceptanceMatrix src dst w u k =
        ∑ k ∈ Finset.univ.erase u, (weightedEdgeNetwork src dst w hw).laplacianMatrix u k :=
      Finset.sum_congr rfl fun k hk ↦
        busSusceptanceMatrix_apply_of_ne src dst w hw (Finset.ne_of_mem_erase hk).symm
    linarith
  · exact busSusceptanceMatrix_apply_of_ne src dst w hw huv

/-- The weighted incidence Laplacian `Aᵀ W A` is positive semidefinite whenever edge weights are
nonnegative. -/
theorem posSemidef_transpose_edgeIncidence_mul_diagonal_mul_edgeIncidence
    {E V : Type*} [Fintype E] [DecidableEq E] [Finite V] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ((edgeIncidenceMatrix src dst)ᵀ * Matrix.diagonal w *
      edgeIncidenceMatrix src dst).PosSemidef := by
  have := Fintype.ofFinite V
  rw [transpose_edgeIncidence_mul_diagonal_mul_edgeIncidence src dst w hw]
  exact (weightedEdgeNetwork src dst w hw).posSemidef_laplacianMatrix

/-- Every finite resistor network admits a weighted edge-incidence factorization
`L = Aᵀ W A` with nonnegative diagonal edge conductances `W`. -/
theorem exists_incidence_factorization_laplacianMatrix.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) :
    ∃ (E : Type u) (instF : Fintype E) (instD : DecidableEq E) (src dst : E → V) (w : E → ℝ),
      let _ := instF; let _ := instD
      (∀ e, 0 ≤ w e) ∧
      N.laplacianMatrix =
        (edgeIncidenceMatrix src dst)ᵀ * Matrix.diagonal w * edgeIncidenceMatrix src dst := by
  classical
  let src : Sym2 V → V := fun e ↦ e.out.1
  let dst : Sym2 V → V := fun e ↦ e.out.2
  let w : Sym2 V → ℝ := N.conductanceSym2
  refine ⟨Sym2 V, inferInstance, inferInstance, src, dst, w, N.conductanceSym2_nonneg, ?_⟩
  rw [transpose_edgeIncidence_mul_diagonal_mul_edgeIncidence src dst w N.conductanceSym2_nonneg]
  congr 1; ext u v; rw [weightedEdgeNetwork_conductance]
  by_cases huv : u = v
  · subst huv; simp [N.conductance_self]
  · simp only [huv, ↓reduceIte]
    have hpair : ∀ e : Sym2 V, s(src e, dst e) = s(u, v) ↔ e = s(u, v) := fun e ↦ by
      rw [show s(src e, dst e) = e from e.out_eq]
    simp_rw [hpair]; simp [w, ResistorNetwork.conductanceSym2_mk]

/-! ### 3. Equilibrium Potentials General Solution -/

section EquilibriumGeneralSolution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a connected resistor network, `L_N x = f` has a solution if and only if `∑ i, f i = 0`. -/
theorem exists_laplacianMatrix_mulVec_eq_iff_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (f : V → ℝ) :
    (∃ x : V → ℝ, N.laplacianMatrix *ᵥ x = f) ↔ ∑ i : V, f i = 0 := by
  simp_rw [laplacianMatrix_mulVec_eq_netCurrent, funext_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hx' : N.netCurrent x = f := funext hx
    rw [← hx']; exact N.sum_netCurrent_eq_zero x
  · refine (N.exists_netCurrent_eq_iff f).mpr fun ψ hψ ↦ ?_
    obtain ⟨c, hc⟩ := (N.netCurrent_eq_zero_iff_const_of_connected hconn ψ).mp hψ
    simp_rw [hc, ← Finset.mul_sum, hsum, mul_zero]

/-- For a connected network, the kernel projector `1 - L_N⁺ L_N` equals `|V|⁻¹ • J`. -/
theorem one_sub_pinv_mul_laplacianMatrix_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) :
    1 - N.laplacianMatrix.pinv * N.laplacianMatrix =
      (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have hres := hermitianRangeProj_laplacianMatrix_add_allOnes hconn
  rw [Matrix.hermitianRangeProj_def,
    (Matrix.commute_hermitianPseudoInverse N.laplacianMatrix).eq,
    hermitianPseudoInverse_eq_pinv N.isHermitian_laplacianMatrix] at hres
  exact sub_eq_of_eq_add' hres.symm

/-- For a connected network and balanced external flow `∑ i, f i = 0`, equilibrium potentials
satisfying `L_N x = f` are parameterized by `x = L_N⁺ f + (I - L_N⁺ L_N) y`. -/
theorem laplacianMatrix_mulVec_eq_iff_exists_pinv_add_proj {N : ResistorNetwork V}
    (hconn : N.Connected) {f : V → ℝ} (hf : ∑ i : V, f i = 0) (x : V → ℝ) :
    N.laplacianMatrix *ᵥ x = f ↔
      ∃ y : V → ℝ,
        x = N.laplacianMatrix.pinv *ᵥ f +
          (1 - N.laplacianMatrix.pinv * N.laplacianMatrix) *ᵥ y := by
  have hinner : N.laplacianMatrix.IsInnerInverse N.laplacianMatrix.pinv :=
    Matrix.isInnerInverse_iff.mpr (Matrix.mul_pinv_mul_self N.laplacianMatrix)
  have hsol : N.laplacianMatrix *ᵥ (N.laplacianMatrix.pinv *ᵥ f) = f :=
    hinner.exists_mulVec_eq_iff.mp
      ((exists_laplacianMatrix_mulVec_eq_iff_of_connected hconn f).mpr hf)
  rw [hinner.mulVec_eq_iff_exists hsol]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩ <;>
    rw [hy, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- For a connected network and balanced external flow `∑ i, f i = 0`, equilibrium potentials
satisfying `L_N x = f` are uniquely determined up to an additive constant `a • 1`. -/
theorem laplacianMatrix_mulVec_eq_iff_exists_add_const_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) {f : V → ℝ} (hf : ∑ i : V, f i = 0) (x : V → ℝ) :
    N.laplacianMatrix *ᵥ x = f ↔ ∃ a : ℝ, x = N.laplacianMatrix.pinv *ᵥ f + fun _ ↦ a := by
  have : Nonempty V := hconn.nonempty
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [laplacianMatrix_mulVec_eq_iff_exists_pinv_add_proj hconn hf,
    one_sub_pinv_mul_laplacianMatrix_of_connected hconn]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i, ?_⟩, fun ⟨a, ha⟩ ↦
      ⟨fun _ ↦ a, ?_⟩⟩
  · rw [hy]; congr 1; ext i; simp [Matrix.smul_mulVec]
  · rw [ha]; congr 1; ext i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, allOnesMatrix_mulVec, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- The potential difference of `L_N⁺ (e_i - e_j) + a 1` between `i` and `j` equals the
Moore–Penrose effective resistance `N.mpEffectiveResistance i j`. -/
theorem potential_diff_pinv_add_const (N : ResistorNetwork V) (i j : V) (a : ℝ) :
    let x : V → ℝ := N.laplacianMatrix.pinv *ᵥ unitDemand i j + fun _ ↦ a
    x i - x j = N.mpEffectiveResistance i j := by
  intro x
  rw [← sum_mul_unitDemand x i j, mpEffectiveResistance_eq_pinv]
  simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_unitDemand, mul_zero, add_zero]
  rw [dotProduct_comm]; rfl

end EquilibriumGeneralSolution

/-! ### 4. Principal Submatrix Approximation and Kron Reduction -/

section SubmatrixAndKron

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Principal submatrix effective resistance approximation
`R̃_{ij} = [1, -1] (L_{\{i, j\}, \{i, j\}})^+ [1, -1]ᵀ`. -/
noncomputable def approxEffectiveResistance (N : ResistorNetwork V) (i j : V) : ℝ :=
  let d : Fin 2 → ℝ := ![1, -1]
  d ⬝ᵥ (N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv *ᵥ d

/-- Definitional formula for `approxEffectiveResistance`. -/
theorem approxEffectiveResistance_def (N : ResistorNetwork V) (i j : V) :
    approxEffectiveResistance N i j =
      (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
        (N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv *ᵥ ![1, -1] := by rfl

private lemma hermitian_pinv_mulVec_eq_zero_of_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {v : ι → ℝ} (hv : M *ᵥ v = 0) :
    M.pinv *ᵥ v = 0 := by
  have hcomm : M * M.pinv = M.pinv * M := (commute_pinv hM).eq
  have hpinv : M.pinv = (M.pinv * M.pinv) * M := by
    calc M.pinv = M.pinv * (M * M.pinv) := by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = M.pinv * (M.pinv * M) := by rw [hcomm]
      _ = (M.pinv * M.pinv) * M := by rw [← Matrix.mul_assoc]
  rw [hpinv, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Diagonal entries of `approxEffectiveResistance` vanish. -/
@[simp, grind =]
theorem approxEffectiveResistance_self (N : ResistorNetwork V) (i : V) :
    approxEffectiveResistance N i i = 0 := by
  rw [approxEffectiveResistance_def]
  set M := N.laplacianMatrix.submatrix ![i, i] ![i, i]
  have hMd : M *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
    ext a; fin_cases a <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hermitian_pinv_mulVec_eq_zero_of_mulVec_eq_zero (N.isHermitian_laplacianMatrix.submatrix _)
    hMd, dotProduct_zero]

/-- Symmetry of the submatrix resistance approximation: `R̃_{ij} = R̃_{ji}`. -/
theorem approxEffectiveResistance_symm (N : ResistorNetwork V) (i j : V) :
    approxEffectiveResistance N i j = approxEffectiveResistance N j i := by
  rw [approxEffectiveResistance_def, approxEffectiveResistance_def]
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hsub : N.laplacianMatrix.submatrix ![j, i] ![j, i] =
      (N.laplacianMatrix.submatrix ![i, j] ![i, j]).submatrix σ σ := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hd : (![1, -1] : Fin 2 → ℝ) = -(![1, -1] : Fin 2 → ℝ) ∘ σ := by
    ext a; fin_cases a <;> simp [σ]
  conv_rhs => rw [hsub, pinv_submatrix_equiv, hd]
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, dotProduct,
    Function.comp_apply]
  exact (σ.sum_comp (fun k ↦ (![1, -1] : Fin 2 → ℝ) k *
    ((N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv *ᵥ ![1, -1]) k)).symm

/-- The submatrix resistance approximation is always nonnegative. -/
theorem approxEffectiveResistance_nonneg (N : ResistorNetwork V) (i j : V) :
    0 ≤ approxEffectiveResistance N i j := by
  rw [approxEffectiveResistance_def]
  simpa only [star_trivial] using
    (posSemidef_pinv (N.posSemidef_laplacianMatrix.submatrix _)).dotProduct_mulVec_nonneg ![1, -1]

/-- Sketching representation of `approxEffectiveResistance` with `P = I(:, [i, j])`:
`R̃_{ij} = (e_i - e_j)ᵀ (P (Pᵀ L P)⁺ Pᵀ) (e_i - e_j)`. -/
theorem approxEffectiveResistance_eq_sketch (N : ResistorNetwork V) (i j : V) :
    let P : Matrix V (Fin 2) ℝ := (1 : Matrix V V ℝ).submatrix id ![i, j]
    approxEffectiveResistance N i j =
      unitDemand i j ⬝ᵥ (P * (Pᵀ * N.laplacianMatrix * P).pinv * Pᵀ) *ᵥ unitDemand i j := by
  intro P
  have hPLP : Pᵀ * N.laplacianMatrix * P = N.laplacianMatrix.submatrix ![i, j] ![i, j] := by
    ext a b; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hPLP]
  by_cases hij : i = j
  · subst hij; have h0 : unitDemand i i = 0 := funext fun x ↦ unitDemand_self i x
    rw [approxEffectiveResistance_self, h0, Matrix.mulVec_zero, dotProduct_zero]
  · have hPTd : Pᵀ *ᵥ unitDemand i j = ![1, -1] := by
      ext a
      have ha : (Pᵀ *ᵥ unitDemand i j) a = unitDemand i j (![i, j] a) := by
        simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
          id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (![i, j] a)]
        · simp
        · intro x _ hx; simp [hx]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [ha]; fin_cases a <;> [simpa using unitDemand_apply_left hij;
        simpa using unitDemand_apply_right hij]
    have hL : Pᵀ *ᵥ unitDemand i j = unitDemand i j ᵥ* P := by
      simpa [Matrix.transpose_transpose] using (Matrix.vecMul_transpose Pᵀ (unitDemand i j)).symm
    calc approxEffectiveResistance N i j
        = (Pᵀ *ᵥ unitDemand i j) ⬝ᵥ
            (N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv *ᵥ (Pᵀ *ᵥ unitDemand i j) := by
          rw [approxEffectiveResistance_def, hPTd]
      _ = (unitDemand i j ᵥ* P) ⬝ᵥ
            (N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv *ᵥ (Pᵀ *ᵥ unitDemand i j) := by
          conv_lhs => arg 1; rw [hL]
      _ = unitDemand i j ⬝ᵥ
            (P * (N.laplacianMatrix.submatrix ![i, j] ![i, j]).pinv * Pᵀ) *ᵥ
            unitDemand i j := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc P, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]

/-- Kron reduction (generalized `(2, 2)` Schur complement) of `N.laplacianMatrix` onto a node
subset `S ⊆ V`: `L̂_S = L_{SS} - L_{ST} L_{TT}⁺ L_{TS}`. -/
noncomputable def kronReduce (N : ResistorNetwork V) (S : Set V)
    [Fintype (Sᶜ : Set V)] : Matrix S S ℝ :=
  Matrix.genSchurComplement₂₂
    (N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val)
    (N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V))
    (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) (Subtype.val : S → V))
    (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val).pinv

/-- Definitional formula for `kronReduce`. -/
theorem kronReduce_def (N : ResistorNetwork V) (S : Set V) [Fintype (Sᶜ : Set V)] :
    kronReduce N S =
      Matrix.genSchurComplement₂₂
        (N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val)
        (N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V))
        (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) (Subtype.val : S → V))
        (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val).pinv := by rfl

/-- Entrywise evaluation of `kronReduce`. -/
@[simp, grind =]
theorem kronReduce_apply (N : ResistorNetwork V) (S : Set V)
    [Fintype (Sᶜ : Set V)] (u v : S) :
    kronReduce N S u v =
      N.laplacianMatrix u.1 v.1 -
        ((N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V) *
          (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val).pinv *
          N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V)
            (Subtype.val : S → V)) : Matrix S S ℝ) u v := by
  rw [kronReduce_def, Matrix.genSchurComplement₂₂_apply, Matrix.submatrix_apply]

private lemma submatrix_compl_eq_conjTranspose (N : ResistorNetwork V) (S : Set V) :
    N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) (Subtype.val : S → V) =
      (N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V))ᴴ := by
  ext u v; simpa [Matrix.conjTranspose_apply] using N.isHermitian_laplacianMatrix.apply v.1 u.1

private lemma laplacian_fromBlocks_posSemidef (N : ResistorNetwork V) (S : Set V)
    [DecidablePred (· ∈ S)] :
    let e := Equiv.Set.sumCompl S
    let A := N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val
    let B := N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V)
    let D := N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val
    N.laplacianMatrix.submatrix e e = Matrix.fromBlocks A B Bᴴ D ∧
      (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  intro e A B D
  have hBA := submatrix_compl_eq_conjTranspose N S
  have hblk : N.laplacianMatrix.submatrix e e = Matrix.fromBlocks A B Bᴴ D := by
    ext (u | u) (v | v) <;> first | rfl | exact congrFun (congrFun hBA u) v
  exact ⟨hblk, hblk ▸ N.posSemidef_laplacianMatrix.submatrix e⟩

/-- The Kron-reduced matrix `kronReduce N S` is positive semidefinite. -/
theorem posSemidef_kronReduce (N : ResistorNetwork V) (S : Set V)
    [instSc : Fintype (Sᶜ : Set V)] : (kronReduce N S).PosSemidef := by
  classical
  obtain rfl := Subsingleton.elim instSc (Subtype.fintype (· ∈ (Sᶜ : Set V)))
  have hblk_psd : (Matrix.fromBlocks
      (N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val)
      (N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V))
      (N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V))ᴴ
      (N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val)).PosSemidef :=
    (laplacian_fromBlocks_posSemidef N S).2
  set D := N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val
  rw [kronReduce_def, Matrix.genSchurComplement₂₂_def, submatrix_compl_eq_conjTranspose]
  exact Matrix.PosSemidef.schur_complement₂₂ hblk_psd
    (isHermitian_pinv (N.isHermitian_laplacianMatrix.submatrix _)) (Matrix.pinv_mul_self_mul_pinv D)

/-- The Kron-reduced matrix `kronReduce N S` is symmetric (`IsHermitian`). -/
theorem isHermitian_kronReduce (N : ResistorNetwork V) (S : Set V)
    [Fintype (Sᶜ : Set V)] : (kronReduce N S).IsHermitian :=
  (posSemidef_kronReduce N S).isHermitian

/-- Loewner dominance: `L_{SS} - L̂_S = L_{ST} L_{TT}⁺ L_{TS}` is positive semidefinite. -/
theorem posSemidef_submatrix_sub_kronReduce (N : ResistorNetwork V) (S : Set V)
    [instSc : Fintype (Sᶜ : Set V)] :
    (N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val -
      kronReduce N S).PosSemidef := by
  classical
  obtain rfl := Subsingleton.elim instSc (Subtype.fintype (· ∈ (Sᶜ : Set V)))
  set D := N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val
  set B := N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V)
  have hsub : N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val - kronReduce N S =
      B * D.pinv * Bᴴ := by
    rw [kronReduce_def, Matrix.genSchurComplement₂₂_def, submatrix_compl_eq_conjTranspose,
      sub_sub_cancel]
  rw [hsub]
  exact (posSemidef_pinv (N.posSemidef_laplacianMatrix.submatrix _)).mul_mul_conjTranspose_same B

private lemma kronReduce_range_and_invariance (N : ResistorNetwork V) (S : Set V)
    [instS : Fintype S] [instSc : Fintype (Sᶜ : Set V)]
    {d : S → ℝ} (hd : ∃ φ : V → ℝ, (N.laplacianMatrix *ᵥ φ) ∘ Subtype.val = d ∧
      ∀ v : (Sᶜ : Set V), (N.laplacianMatrix *ᵥ φ) v.1 = 0) :
    d ∈ LinearMap.range (kronReduce N S).mulVecLin ∧
      (∀ φ : V → ℝ, (N.laplacianMatrix *ᵥ φ) ∘ Subtype.val = d →
        (∀ v : (Sᶜ : Set V), (N.laplacianMatrix *ᵥ φ) v.1 = 0) →
        φ ⬝ᵥ N.laplacianMatrix *ᵥ φ = d ⬝ᵥ (kronReduce N S).pinv *ᵥ d) := by
  classical
  obtain rfl := Subsingleton.elim instS (Subtype.fintype (· ∈ S))
  obtain rfl := Subsingleton.elim instSc (Subtype.fintype (· ∈ (Sᶜ : Set V)))
  set e := Equiv.Set.sumCompl S
  set A := N.laplacianMatrix.submatrix (Subtype.val : S → V) Subtype.val
  set B := N.laplacianMatrix.submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V)
  set D := N.laplacianMatrix.submatrix (Subtype.val : (Sᶜ : Set V) → V) Subtype.val
  set K := kronReduce N S
  obtain ⟨hblk_eq, hblk_psd⟩ := laplacian_fromBlocks_posSemidef N S
  have hswap_psd : (Matrix.fromBlocks D Bᴴ B A).PosSemidef := by
    have hs := hblk_psd.submatrix (Equiv.sumComm (Sᶜ : Set V) S)
    rw [Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap] at hs
    simpa only [Matrix.conjTranspose_conjTranspose] using hs
  have hD_pinv : D * D.pinv * D = D := Matrix.mul_pinv_mul_self D
  have hD_herm : D.pinv.IsHermitian :=
    isHermitian_pinv (N.posSemidef_laplacianMatrix.submatrix _).isHermitian
  have hBHD : B * D.pinv * D = B := by simpa using hswap_psd.conjTranspose_mul_eq_of_mul_eq hD_pinv
  have hDHB : D * D.pinv * Bᴴ = Bᴴ := by simpa using hswap_psd.mul_eq_of_mul_eq hD_herm hD_pinv
  have hK_eq : K = A - B * D.pinv * Bᴴ := by
    dsimp only [K]
    rw [kronReduce_def, Matrix.genSchurComplement₂₂_def, submatrix_compl_eq_conjTranspose]
  let U : Matrix (S ⊕ (Sᶜ : Set V)) (S ⊕ (Sᶜ : Set V)) ℝ := Matrix.blockUpperShear (B * D.pinv)
  let Vshear : Matrix (S ⊕ (Sᶜ : Set V)) (S ⊕ (Sᶜ : Set V)) ℝ :=
    Matrix.blockLowerShear (D.pinv * Bᴴ)
  have hUT : Uᵀ = Vshear := by
    simp only [U, Vshear, Matrix.transpose_blockUpperShear, Matrix.transpose_mul]
    have hDT : D.pinvᵀ = D.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD_herm.eq
    rw [hDT]; rfl
  have hM_fact : Matrix.fromBlocks A B Bᴴ D = U * Matrix.fromBlocks K 0 0 D * Vshear := by
    rw [Matrix.fromBlocks_eq_blockUpperShear_mul_blockLowerShear₂₂ A hBHD hDHB,
      Matrix.genSchurComplement₂₂_def, ← hK_eq]
  have hsolve : ∀ φ : V → ℝ, (N.laplacianMatrix *ᵥ φ) ∘ Subtype.val = d →
      (∀ v : (Sᶜ : Set V), (N.laplacianMatrix *ᵥ φ) v.1 = 0) →
      let z := φ ∘ e; let w := Vshear *ᵥ z
      K *ᵥ (w ∘ Sum.inl) = d ∧ D *ᵥ (w ∘ Sum.inr) = 0 ∧
        φ ⬝ᵥ N.laplacianMatrix *ᵥ φ = d ⬝ᵥ K.pinv *ᵥ d := by
    intro φ hφS hφT z w
    have hcomp : z ∘ e.symm = φ := funext fun x ↦ by simp [z]
    have hMz : Matrix.fromBlocks A B Bᴴ D *ᵥ z = Sum.elim d 0 := by
      rw [← hblk_eq, Matrix.submatrix_mulVec_equiv, hcomp]
      ext (u | v) <;> [exact congrFun hφS u; exact hφT v]
    have hU_mul : U *ᵥ (Matrix.fromBlocks K 0 0 D *ᵥ w) = Sum.elim d 0 := by
      rw [← hMz, hM_fact, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hKw_eq : Matrix.fromBlocks K 0 0 D *ᵥ w = Sum.elim d 0 := by
      have hinv := congrArg (Matrix.blockUpperShear (-(B * D.pinv)) *ᵥ ·) hU_mul
      rw [Matrix.mulVec_mulVec, ← Matrix.blockUpperShear_add, neg_add_cancel,
        Matrix.blockUpperShear_zero, Matrix.one_mulVec] at hinv
      rw [hinv]; ext (u | v) <;> simp [Matrix.blockUpperShear_def, Matrix.fromBlocks_mulVec]
    have hKw1 : K *ᵥ (w ∘ Sum.inl) = d := by
      ext u; simpa [Matrix.fromBlocks_mulVec] using congrFun hKw_eq (Sum.inl u)
    have hDw2 : D *ᵥ (w ∘ Sum.inr) = 0 := by
      ext v; simpa [Matrix.fromBlocks_mulVec] using congrFun hKw_eq (Sum.inr v)
    refine ⟨hKw1, hDw2, ?_⟩
    have hquad_e : φ ⬝ᵥ N.laplacianMatrix *ᵥ φ = z ⬝ᵥ Matrix.fromBlocks A B Bᴴ D *ᵥ z := by
      rw [← hblk_eq, Matrix.submatrix_mulVec_equiv, hcomp]
      exact (e.sum_comp (fun x ↦ φ x * (N.laplacianMatrix *ᵥ φ) x)).symm
    have hquad_w : z ⬝ᵥ Matrix.fromBlocks A B Bᴴ D *ᵥ z = w ⬝ᵥ Matrix.fromBlocks K 0 0 D *ᵥ w := by
      have hzw : z ᵥ* U = w := by
        have h := (Matrix.vecMul_transpose Uᵀ z).symm; rw [Matrix.transpose_transpose, hUT] at h
        exact h.symm
      calc z ⬝ᵥ Matrix.fromBlocks A B Bᴴ D *ᵥ z
          = z ⬝ᵥ U *ᵥ ((Matrix.fromBlocks K 0 0 D * Vshear) *ᵥ z) := by
              rw [hM_fact, Matrix.mul_assoc U, Matrix.mulVec_mulVec]
        _ = (z ᵥ* U) ⬝ᵥ (Matrix.fromBlocks K 0 0 D * Vshear) *ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = w ⬝ᵥ Matrix.fromBlocks K 0 0 D *ᵥ w := by rw [hzw, Matrix.mulVec_mulVec]
    have hquad_split : w ⬝ᵥ Matrix.fromBlocks K 0 0 D *ᵥ w =
        (w ∘ Sum.inl) ⬝ᵥ K *ᵥ (w ∘ Sum.inl) + (w ∘ Sum.inr) ⬝ᵥ D *ᵥ (w ∘ Sum.inr) := by
      rw [← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp [Matrix.zero_mulVec]
    rw [hquad_e, hquad_w, hquad_split, hDw2, dotProduct_zero, add_zero]
    exact (dotProduct_pinv_mulVec_eq_of_mulVec_eq (isHermitian_kronReduce N S) hKw1).symm
  obtain ⟨φ₀, hφ₀S, hφ₀T⟩ := hd
  refine ⟨⟨(Vshear *ᵥ (φ₀ ∘ e)) ∘ Sum.inl, (hsolve φ₀ hφ₀S hφ₀T).1⟩, fun φ hφS hφT ↦
    (hsolve φ hφS hφT).2.2⟩

/-- **Kron-reduction invariance of effective resistance**: for any node subset `S` and any
reachable pair `u, v : S`, `N.mpEffectiveResistance u.1 v.1 = δ_{u,v}ᵀ (kronReduce N S)⁺ δ_{u,v}`.
-/
theorem mpEffectiveResistance_eq_kronReduce (N : ResistorNetwork V) (S : Set V)
    [Fintype S] [Fintype (Sᶜ : Set V)] {u v : S}
    (hreach : N.supportGraph.Reachable u.1 v.1) :
    N.mpEffectiveResistance u.1 v.1 =
      unitDemand u v ⬝ᵥ (kronReduce N S).pinv *ᵥ unitDemand u v := by
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable u.1 v.1).mpr hreach
  have hLφ : N.laplacianMatrix *ᵥ φ = unitDemand u.1 v.1 := by
    rw [laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
  have hS : (N.laplacianMatrix *ᵥ φ) ∘ (Subtype.val : S → V) = unitDemand u v := by
    ext w; rw [Function.comp_apply, hLφ]
    by_cases hwu : w.1 = u.1 <;> by_cases hwv : w.1 = v.1 <;>
      simp [unitDemand_def, hwu, hwv, Subtype.ext_iff]
  have hT : ∀ w : (Sᶜ : Set V), (N.laplacianMatrix *ᵥ φ) w.1 = 0 := fun w ↦ by
    rw [hLφ]; exact unitDemand_apply_of_ne (fun h ↦ w.2 (h ▸ u.2)) (fun h ↦ w.2 (h ▸ v.2))
  have hinv := (kronReduce_range_and_invariance N S ⟨φ, hS, hT⟩).2 φ hS hT
  have hquad : φ ⬝ᵥ N.laplacianMatrix *ᵥ φ = N.mpEffectiveResistance u.1 v.1 := by
    rw [mpEffectiveResistance_eq_pinv]
    exact (dotProduct_pinv_mulVec_eq_of_mulVec_eq N.isHermitian_laplacianMatrix hLφ).symm
  rw [← hquad, hinv]

/-- Connected specialization of Kron-reduction invariance of effective resistance. -/
theorem mpEffectiveResistance_eq_kronReduce_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)] (u v : S) :
    N.mpEffectiveResistance u.1 v.1 =
      unitDemand u v ⬝ᵥ (kronReduce N S).pinv *ᵥ unitDemand u v :=
  mpEffectiveResistance_eq_kronReduce N S (hconn.preconnected u.1 v.1)

/-- Specialization of Kron-reduction invariance to the two-node subset `S = {i, j}`,
recording both the quadratic form identity and range membership of `unitDemand`. -/
theorem mpEffectiveResistance_eq_kronReduce_pair (N : ResistorNetwork V) {i j : V}
    (hreach : N.supportGraph.Reachable i j)
    [Fintype ({i, j} : Set V)] [Fintype (({i, j} : Set V)ᶜ : Set V)] :
    let u : ({i, j} : Set V) := ⟨i, by simp⟩
    let v : ({i, j} : Set V) := ⟨j, by simp⟩
    N.mpEffectiveResistance i j =
      unitDemand u v ⬝ᵥ (kronReduce N ({i, j} : Set V)).pinv *ᵥ unitDemand u v ∧
      unitDemand u v ∈ LinearMap.range (kronReduce N ({i, j} : Set V)).mulVecLin := by
  intro u v
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable i j).mpr hreach
  have hLφ : N.laplacianMatrix *ᵥ φ = unitDemand i j := by
    rw [laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
  have hS : (N.laplacianMatrix *ᵥ φ) ∘ (Subtype.val : ({i, j} : Set V) → V) = unitDemand u v := by
    ext w; rw [Function.comp_apply, hLφ]
    by_cases hwu : w.1 = i <;> by_cases hwv : w.1 = j <;>
      simp [unitDemand_def, hwu, hwv, u, v, Subtype.ext_iff]
  have hT : ∀ w : (({i, j} : Set V)ᶜ : Set V), (N.laplacianMatrix *ᵥ φ) w.1 = 0 := fun w ↦ by
    rw [hLφ]; exact unitDemand_apply_of_ne (fun h ↦ w.2 (by rw [h]; exact u.2))
      (fun h ↦ w.2 (by rw [h]; exact v.2))
  exact ⟨mpEffectiveResistance_eq_kronReduce N ({i, j} : Set V) (u := u) (v := v) hreach,
    (kronReduce_range_and_invariance N ({i, j} : Set V) ⟨φ, hS, hT⟩).1⟩

end SubmatrixAndKron

end Papers.arxiv_2602_00386

end
