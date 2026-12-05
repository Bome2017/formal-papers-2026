module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, U. S. Jerisha, "The P-vertex
   problem for graphs with perfect matchings", arXiv:2608.02107,
   https://arxiv.org/abs/2608.02107v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2608_02107.CoveringBound

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Explicit P-Vertex Constructions and Worked Examples

This module formalizes Section 3 (Examples 1 and 2, Figures 1 and 2, and Remarks 3 and 4) of
G. Arunkumar and U. S. Jerisha, *"The P-vertex problem for graphs with perfect matchings"*
(`arXiv:2608.02107v1`), under standard Lean axioms, together with the sharpness proof showing
that the five-vertex graph of Example 2 does not satisfy property $(P)$ and therefore has exact
$P$-vertex covering number $p(G) = 2$.

## Main declarations

* `Papers.arxiv_2608_02107.example1Graph`, `Papers.arxiv_2608_02107.example1Matching`,
  `Papers.arxiv_2608_02107.example1Matching_isPerfectMatching`: the six-vertex bipartite graph
  on `Fin 6` (`0..5` corresponding to `1..6` in the paper) and its three-edge perfect matching.
* `Papers.arxiv_2608_02107.example1Matrix`,
  `Papers.arxiv_2608_02107.example1Matrix_eq_matchingMatrix`,
  `Papers.arxiv_2608_02107.example1InitialMatrix`,
  `Papers.arxiv_2608_02107.example1MinorMap`: the perturbed symmetric matrix family
  $A(\mathbf{d}, \epsilon)$ (identified with `matchingMatrix`), the initial matching matrix
  $A_0 = A(\mathbf{0}, 0)$, and the principal minor map $F(\mathbf{d}, \epsilon)$.
* `Papers.arxiv_2608_02107.example1MinorMap_hasFDerivAt_zero`,
  `Papers.arxiv_2608_02107.example1_det_deleteVertex_zero`,
  `Papers.arxiv_2608_02107.example1_det_zero`: Jacobian identity
  $D_{\mathbf{d}} F(\mathbf{0}, 0) = A_0$, vanishing of all principal minors
  $\det A(\mathbf{0}, \epsilon)(i) = 0$ (identifying the implicit function identically with
  $\mathbf{0}$), and exact determinant
  $\det A(\mathbf{0}, \epsilon) = -(\epsilon^3 - \epsilon^2 + 1)^2$.
* `Papers.arxiv_2608_02107.example1_forall_isPVertex_of_ne_zero`,
  `Papers.arxiv_2608_02107.example1Matrix_zero_one_eq_adjMatrix`,
  `Papers.arxiv_2608_02107.example1Graph_hasPropertyP`,
  `Papers.arxiv_2608_02107.example1Graph_pVertexCoverNumber`: every nonzero $\epsilon$ with
  $\epsilon^3 - \epsilon^2 + 1 \neq 0$ (and in particular $\epsilon = 1$, which recovers the
  unweighted adjacency matrix) witnesses property $(P)$ and $p(G) = 1$.
* `Papers.arxiv_2608_02107.example2Graph`, `Papers.arxiv_2608_02107.example2Matching`,
  `Papers.arxiv_2608_02107.example2Matching_isMaximal`: the five-vertex graph on `Fin 5` (`0..4`
  corresponding to `1..5` in the paper) with no isolated vertices and maximal two-edge matching
  saturating $W = \{0, 1, 2, 3\}$ and leaving $U = \{4\}$ unsaturated.
* `Papers.arxiv_2608_02107.example2MatrixW`,
  `Papers.arxiv_2608_02107.example2MatrixW_eq_matchingMatrix`,
  `Papers.arxiv_2608_02107.example2MinorMapW`, `Papers.arxiv_2608_02107.example2PhiW`,
  `Papers.arxiv_2608_02107.example2WitnessW`: the saturated-vertex perturbation family
  $\overline{A}_W$ (identified with `matchingMatrix`), its determinant, Jacobian, principal minor
  factorizations, explicit implicit solution $\varphi(\epsilon) = (0, \epsilon^2, \epsilon^2, 0)$
  with local uniqueness, constant determinant $\det A_W(\varphi(\epsilon), \epsilon) = 1$, and
  $\epsilon = 1$ witness $\mathcal{A}_W$.
* `Papers.arxiv_2608_02107.example2MatrixU`, `Papers.arxiv_2608_02107.example2MinorMapU`,
  `Papers.arxiv_2608_02107.example2PsiU`, `Papers.arxiv_2608_02107.example2WitnessU`: the
  unsaturated-vertex perturbation family $\overline{A}_U$, its determinant and principal minor
  formulas, explicit implicit function
  $\psi(\epsilon) = (2\epsilon^2 - \epsilon^4)/(1 - \epsilon^2)$, substituted determinant
  $-\frac{(1 - 2\epsilon^2)^2}{1 - \epsilon^2}$, and $\epsilon = 1/2$ witness $\mathcal{A}_U$.
* `Papers.arxiv_2608_02107.example2_isPVertexCover`,
  `Papers.arxiv_2608_02107.example2Graph_not_hasPropertyP`,
  `Papers.arxiv_2608_02107.example2Graph_pVertexCoverNumber`: $\{\mathcal{A}_W, \mathcal{A}_U\}$
  is a two-matrix $P$-vertex covering, the graph fails property $(P)$, and $p(G) = 2$.

## Source correspondence

* Section 3, Example 1, Figure 1, and Remark 3 (`final.tex`,
  lines 1166–1373): `example1Graph`, `example1Matching`, `example1Matching_isPerfectMatching`,
  `example1Matrix`, `example1Matrix_eq_matchingMatrix`, `example1InitialMatrix`,
  `example1MinorMap`, `example1MinorMap_zero_zero`, `example1MinorMap_hasFDerivAt_zero`,
  `example1InitialMatrix_det`, `example1_det_deleteVertex_zero`, `example1MinorMap_zero`,
  `example1_det_zero`, `example1_forall_isPVertex_of_ne_zero`,
  `example1Matrix_zero_one_eq_adjMatrix`, `example1Graph_hasPropertyP`,
  `example1Graph_pVertexCoverNumber`.
* Section 3, Example 2, Figure 2, and Remark 4 (`final.tex`,
  lines 1375–1754): `example2Graph`, `example2Graph_forall_not_isIsolated`, `example2Matching`,
  `example2Matching_isMatching`, `example2Matching_verts`, `example2Matching_isMaximal`,
  `example2MatrixW`, `example2MatrixW_eq_matchingMatrix`, `example2_det_matrixW`,
  `example2MinorMapW`, `example2MinorMapW_hasFDerivAt_zero`,
  `example2_det_deleteVertex_matrixW_one`, `example2_det_deleteVertex_matrixW_two`,
  `example2PhiW`, `example2MinorMapW_eq_zero_iff`, `example2_det_matrixW_phiW`,
  `example2WitnessW`, `example2MatrixU`, `example2_det_matrixU`, `example2MinorMapU_eq`,
  `example2MinorMapU_hasDerivAt_zero`, `example2PsiU`, `example2_det_matrixU_psiU`,
  `example2WitnessU`, `example2_isPVertexCover`, `example2Graph_pVertexCoverNumber_le_two`,
  `example2Graph_not_hasPropertyP`, `example2Graph_pVertexCoverNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02107

open scoped Matrix

/-! ### Private determinant and calculus helpers on small `Fin` types -/

/-- Value of `i.succAbove k` in `ℕ` for concrete index simplification. -/
@[simp]
private theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases hk : k.castSucc < i
  · have hlt : k.val < i.val := hk
    rw [Fin.succAbove_of_castSucc_lt i k hk, Fin.val_castSucc, ite_eq_left hlt]
  · have hge : ¬ k.val < i.val := hk
    rw [Fin.succAbove_of_le_castSucc i k (not_lt.mp hk), Fin.val_succ, ite_eq_right hge]

/-- Order-preserving equivalence between `Fin n` and `{j : Fin (n + 1) // j ≠ i}` given by
`i.succAbove`. -/
private def finSuccAboveEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {j : Fin (n + 1) // j ≠ i} where
  toFun k := ⟨i.succAbove k, Fin.succAbove_ne i k⟩
  invFun j :=
    if hj : j.1.val < i.val then ⟨j.1.val, by lia⟩
    else ⟨j.1.val - 1, by lia⟩
  left_inv k := by
    ext
    dsimp only
    by_cases hk : k.val < i.val
    · have hlt : (i.succAbove k).val < i.val := by
        rw [val_succAbove, ite_eq_left hk]
        exact hk
      rw [dite_eq_left hlt]
      dsimp only
      rw [val_succAbove, ite_eq_left hk]
    · have hge : ¬ (i.succAbove k).val < i.val := by
        rw [val_succAbove, ite_eq_right hk]
        lia
      rw [dite_eq_right hge]
      dsimp only
      rw [val_succAbove, ite_eq_right hk]
      lia
  right_inv j := by
    ext
    dsimp only
    by_cases hj : j.1.val < i.val
    · rw [dite_eq_left hj, val_succAbove]
      dsimp only
      exact ite_eq_left hj
    · have hne : j.1.val ≠ i.val := Fin.val_ne_of_ne j.2
      have hge : ¬ j.1.val - 1 < i.val := by lia
      rw [dite_eq_right hj, val_succAbove]
      dsimp only
      rw [ite_eq_right hge]
      lia

/-- Reindexing `deleteVertex A i` along `finSuccAboveEquiv i` identifies its determinant with the
`Fin n × Fin n` principal submatrix along `i.succAbove`. -/
private theorem det_deleteVertex_fin {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    (deleteVertex A i).det = (A.submatrix i.succAbove i.succAbove).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccAboveEquiv i) (deleteVertex A i)]
  congr 1
  ext r c
  simp [finSuccAboveEquiv]

/-- Direct 24-term polynomial expansion of the determinant of a `4 × 4` real matrix. -/
private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 *
          (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
            A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
            A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
        A 0 1 *
          (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
            A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
            A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
        A 0 2 *
          (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
            A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
            A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
        A 0 3 *
          (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
            A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
            A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h2, h3]
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hsucc2 : (2 : Fin 3).succ = 3 := rfl
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hsucc2]
  ring

/-- Row-zero Laplace expansion of a `5 × 5` real matrix into `4 × 4` submatrix determinants. -/
private theorem det_fin_five (A : Matrix (Fin 5) (Fin 5) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
        A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
        A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
        A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
        A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.isValue]
  have h2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [h2, h3, h4]
  ring

/-- Row-zero Laplace expansion of a `6 × 6` real matrix into `5 × 5` submatrix determinants. -/
private theorem det_fin_six (A : Matrix (Fin 6) (Fin 6) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
        A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
        A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
        A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
        A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det -
        A 0 5 * (A.submatrix Fin.succ (Fin.succAbove 5)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.isValue]
  have h2 : ((2 : Fin 6) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [h2, h3, h4, h5]
  ring

/-- Fréchet derivative at `0` of a coordinate multiplied by two quadratic factors `(d_a d_b - 1)`
and `(d_c d_e - 1)`. -/
private theorem hasFDerivAt_coord_mul_two_quad {n : ℕ} (j a b c e : Fin n) :
    HasFDerivAt (fun d : Fin n → ℝ ↦ d j * (d a * d b - 1) * (d c * d e - 1))
      (ContinuousLinearMap.proj (R := ℝ) j) 0 := by
  let z : Fin n → ℝ := 0
  let pj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  let pa : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  let pb : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
  let pc : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) c
  let pe : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) e
  have hj : HasFDerivAt (fun d : Fin n → ℝ ↦ d j) pj z := pj.hasFDerivAt
  have ha : HasFDerivAt (fun d : Fin n → ℝ ↦ d a) pa z := pa.hasFDerivAt
  have hb : HasFDerivAt (fun d : Fin n → ℝ ↦ d b) pb z := pb.hasFDerivAt
  have hc : HasFDerivAt (fun d : Fin n → ℝ ↦ d c) pc z := pc.hasFDerivAt
  have he : HasFDerivAt (fun d : Fin n → ℝ ↦ d e) pe z := pe.hasFDerivAt
  have hprod := (hj.fun_mul ((ha.fun_mul hb).sub_const 1)).fun_mul ((hc.fun_mul he).sub_const 1)
  have hder :
      ((z j * (z a * z b - 1)) • (z c • pe + z e • pc) +
        (z c * z e - 1) • (z j • (z a • pb + z b • pa) + (z a * z b - 1) • pj)) = pj := by
    ext v
    simp [z, pj]
  rwa [hder] at hprod

/-- Fréchet derivative at `0` of a coordinate multiplied by a single quadratic factor
`(d_a d_b - 1)`. -/
private theorem hasFDerivAt_coord_mul_one_quad {n : ℕ} (j a b : Fin n) :
    HasFDerivAt (fun d : Fin n → ℝ ↦ d j * (d a * d b - 1))
      (-ContinuousLinearMap.proj (R := ℝ) j) 0 := by
  let z : Fin n → ℝ := 0
  let pj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  let pa : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  let pb : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
  have hj : HasFDerivAt (fun d : Fin n → ℝ ↦ d j) pj z := pj.hasFDerivAt
  have ha : HasFDerivAt (fun d : Fin n → ℝ ↦ d a) pa z := pa.hasFDerivAt
  have hb : HasFDerivAt (fun d : Fin n → ℝ ↦ d b) pb z := pb.hasFDerivAt
  have hprod := hj.fun_mul ((ha.fun_mul hb).sub_const 1)
  have hder : (z j • (z a • pb + z b • pa) + (z a * z b - 1) • pj) = -pj := by
    ext v
    simp [z, pj]
  rwa [hder] at hprod

/-! ### 1. Six-vertex graph with a perfect matching and identically zero implicit function -/

/-- The six-vertex simple graph on `Fin 6` (with `0, …, 5` representing vertices `1, …, 6`) having
the seven edges `{0, 1}`, `{1, 4}`, `{3, 2}`, `{2, 5}`, `{0, 3}`, `{1, 2}`, and `{4, 5}`. -/
def example1Graph : SimpleGraph (Fin 6) where
  Adj i j :=
    s(i, j) ∈
      ({s(0, 1), s(1, 4), s(3, 2), s(2, 5), s(0, 3), s(1, 2), s(4, 5)} : Finset (Sym2 (Fin 6)))
  symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩
  loopless := ⟨by decide⟩

/-- Unfolding identity for `example1Graph`. -/
theorem example1Graph_def :
    example1Graph =
      { Adj := fun i j ↦
          s(i, j) ∈
            ({s(0, 1), s(1, 4), s(3, 2), s(2, 5), s(0, 3), s(1, 2), s(4, 5)} :
              Finset (Sym2 (Fin 6)))
        symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩
        loopless := ⟨by decide⟩ } := by rfl

/-- Edge-membership characterization of adjacency in `example1Graph`. -/
theorem example1Graph_adj (i j : Fin 6) :
    example1Graph.Adj i j ↔
      s(i, j) ∈
        ({s(0, 1), s(1, 4), s(3, 2), s(2, 5), s(0, 3), s(1, 2), s(4, 5)} :
          Finset (Sym2 (Fin 6))) := by
  rfl

/-- Decidability of adjacency in `example1Graph`. -/
instance instDecidableRelExample1GraphAdj : DecidableRel example1Graph.Adj :=
  fun i j ↦ decidable_of_iff' _ (example1Graph_adj i j)

/-- The spanning subgraph of `example1Graph` consisting of the three disjoint edges
`{0, 1}`, `{2, 3}`, and `{4, 5}`. -/
def example1Matching : example1Graph.Subgraph where
  verts := Set.univ
  Adj i j := s(i, j) ∈ ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6)))
  adj_sub := by decide
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩

/-- Unfolding identity for `example1Matching`. -/
theorem example1Matching_def :
    example1Matching =
      { verts := Set.univ
        Adj := fun i j ↦ s(i, j) ∈ ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6)))
        adj_sub := by decide
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩ } := by rfl

/-- The vertex set saturated by `example1Matching` is `Set.univ`. -/
@[simp]
theorem example1Matching_verts : example1Matching.verts = Set.univ := by rfl

/-- Edge-membership characterization of adjacency in `example1Matching`. -/
theorem example1Matching_adj (i j : Fin 6) :
    example1Matching.Adj i j ↔
      s(i, j) ∈ ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) := by
  rfl

/-- Decidability of adjacency in `example1Matching`. -/
instance instDecidableRelExample1MatchingAdj : DecidableRel example1Matching.Adj :=
  fun i j ↦ decidable_of_iff' _ (example1Matching_adj i j)

/-- The three-edge subgraph `example1Matching` is a perfect matching of `example1Graph`. -/
theorem example1Matching_isPerfectMatching : example1Matching.IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (by simp only [ExistsUnique]; decide)

/-- The two-parameter real symmetric matrix family $A(\mathbf{d}, \epsilon)$ on `Fin 6` placing
diagonal entries `d`, weight `1` on the matching edges `{0, 1}`, `{2, 3}`, `{4, 5}`, and weight
`ε` on the remaining four edges `{0, 3}`, `{1, 2}`, `{1, 4}`, `{2, 5}` of `example1Graph`. -/
def example1Matrix (d : Fin 6 → ℝ) (ε : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => d 0 | 0, 1 => 1   | 0, 3 => ε
    | 1, 0 => 1   | 1, 1 => d 1 | 1, 2 => ε | 1, 4 => ε
    | 2, 1 => ε   | 2, 2 => d 2 | 2, 3 => 1 | 2, 5 => ε
    | 3, 0 => ε   | 3, 2 => 1   | 3, 3 => d 3
    | 4, 1 => ε   | 4, 4 => d 4 | 4, 5 => 1
    | 5, 2 => ε   | 5, 4 => 1   | 5, 5 => d 5
    | _, _ => 0

/-- Unfolding identity for `example1Matrix`. -/
theorem example1Matrix_def (d : Fin 6 → ℝ) (ε : ℝ) :
    example1Matrix d ε =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => d 0 | 0, 1 => 1   | 0, 3 => ε
        | 1, 0 => 1   | 1, 1 => d 1 | 1, 2 => ε | 1, 4 => ε
        | 2, 1 => ε   | 2, 2 => d 2 | 2, 3 => 1 | 2, 5 => ε
        | 3, 0 => ε   | 3, 2 => 1   | 3, 3 => d 3
        | 4, 1 => ε   | 4, 4 => d 4 | 4, 5 => 1
        | 5, 2 => ε   | 5, 4 => 1   | 5, 5 => d 5
        | _, _ => 0 := by rfl

/-- Identification of `example1Matrix` with `matchingMatrix` on `example1Graph` and
`example1Matching`. -/
theorem example1Matrix_eq_matchingMatrix (d : Fin 6 → ℝ) (ε : ℝ) :
    example1Matrix d ε = matchingMatrix example1Graph example1Matching (fun v ↦ d v.1) ε := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [matchingMatrix_apply_diag_mem _ _ _ _ (by simp)]
    fin_cases i <;> simp [example1Matrix]
  · by_cases hm : example1Matching.Adj i j
    · rw [matchingMatrix_apply_of_adj_subgraph _ _ _ _ hm]
      fin_cases i <;> fin_cases j <;> simp_all [example1Matrix, example1Matching_adj]
    · by_cases hg : example1Graph.Adj i j
      · rw [matchingMatrix_apply_of_adj_not_adj _ _ _ _ hg hm]
        fin_cases i <;> fin_cases j <;>
          simp_all [example1Matrix, example1Matching_adj, example1Graph_adj]
      · rw [matchingMatrix_apply_of_ne_not_adj _ _ _ _ hij hg]
        fin_cases i <;> fin_cases j <;> simp_all [example1Matrix, example1Graph_adj]

/-- The initial block-swap matching matrix $A_0 = A(\mathbf{0}, 0)$ associated with
`example1Matching`. -/
def example1InitialMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  example1Matrix 0 0

/-- Unfolding identity for `example1InitialMatrix`. -/
theorem example1InitialMatrix_def : example1InitialMatrix = example1Matrix 0 0 := by rfl

/-- Evaluating `example1Matrix` at `(0, 0)` recovers `example1InitialMatrix`. -/
@[simp]
theorem example1Matrix_zero_zero : example1Matrix 0 0 = example1InitialMatrix := by
  rfl

/-- Every matrix `example1Matrix d ε` is symmetric. -/
theorem example1Matrix_isSymm (d : Fin 6 → ℝ) (ε : ℝ) : (example1Matrix d ε).IsSymm := by
  rw [example1Matrix_eq_matchingMatrix]
  exact isSymm_matchingMatrix _ _ _ _

/-- For every nonzero parameter `ε ≠ 0` and any diagonal vector `d`, `example1Matrix d ε` belongs
to `symmMatrixSet example1Graph`. -/
theorem example1Matrix_mem_symmMatrixSet (d : Fin 6 → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    example1Matrix d ε ∈ symmMatrixSet example1Graph := by
  rw [example1Matrix_eq_matchingMatrix]
  exact matchingMatrix_mem_symmMatrixSet _ _ _ hε

/-- The principal minor map $F(\mathbf{d}, \epsilon) \in \mathbb{R}^6$ sending `i` to
$\det A(\mathbf{d}, \epsilon)(i)$. -/
noncomputable def example1MinorMap (d : Fin 6 → ℝ) (ε : ℝ) : Fin 6 → ℝ :=
  fun i ↦ (deleteVertex (example1Matrix d ε) i).det

/-- Unfolding identity for `example1MinorMap`. -/
theorem example1MinorMap_def (d : Fin 6 → ℝ) (ε : ℝ) :
    example1MinorMap d ε = fun i ↦ (deleteVertex (example1Matrix d ε) i).det := by rfl

/-- Explicit component evaluation of `example1MinorMap`. -/
@[simp]
theorem example1MinorMap_apply (d : Fin 6 → ℝ) (ε : ℝ) (i : Fin 6) :
    example1MinorMap d ε i = (deleteVertex (example1Matrix d ε) i).det := by
  rfl

/-- Explicit polynomial factorization of the six principal minors of `example1Matrix d 0`. -/
private theorem example1MinorMap_zero_right_eq (d : Fin 6 → ℝ) :
    (example1MinorMap d 0 0 = d 1 * (d 2 * d 3 - 1) * (d 4 * d 5 - 1)) ∧
      (example1MinorMap d 0 1 = d 0 * (d 2 * d 3 - 1) * (d 4 * d 5 - 1)) ∧
      (example1MinorMap d 0 2 = d 3 * (d 0 * d 1 - 1) * (d 4 * d 5 - 1)) ∧
      (example1MinorMap d 0 3 = d 2 * (d 0 * d 1 - 1) * (d 4 * d 5 - 1)) ∧
      (example1MinorMap d 0 4 = d 5 * (d 0 * d 1 - 1) * (d 2 * d 3 - 1)) ∧
      (example1MinorMap d 0 5 = d 4 * (d 0 * d 1 - 1) * (d 2 * d 3 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [example1MinorMap_apply, det_deleteVertex_fin, det_fin_five]
    simp [det_fin_four, example1Matrix]
    ring

/-- At `(0, 0)`, the principal minor map `example1MinorMap` vanishes: $F(\mathbf{0}, 0) = 0$. -/
theorem example1MinorMap_zero_zero : example1MinorMap 0 0 = 0 := by
  have h := example1MinorMap_zero_right_eq 0
  ext i
  fin_cases i
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa using h.2.2.2.1
  · simpa using h.2.2.2.2.1
  · simpa using h.2.2.2.2.2

/-- The Fréchet derivative of `d ↦ example1MinorMap d 0` at `d = 0` is the continuous linear map
induced by `example1InitialMatrix` ($D_{\mathbf{d}} F(\mathbf{0}, 0) = A_0$). -/
theorem example1MinorMap_hasFDerivAt_zero :
    HasFDerivAt (fun d ↦ example1MinorMap d 0)
      (Matrix.toLin' example1InitialMatrix).toContinuousLinearMap 0 := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    (Matrix.toLin' example1InitialMatrix).toContinuousLinearMap
  have hL : L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L := by
    ext v i
    rfl
  change HasFDerivAt (fun d i ↦ example1MinorMap d 0 i) L 0
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 0) =
        fun d : Fin 6 → ℝ ↦ d 1 * (d 2 * d 3 - 1) * (d 4 * d 5 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 1 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 1 2 3 4 5
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 1) =
        fun d : Fin 6 → ℝ ↦ d 0 * (d 2 * d 3 - 1) * (d 4 * d 5 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 0 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 0 2 3 4 5
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 2) =
        fun d : Fin 6 → ℝ ↦ d 3 * (d 0 * d 1 - 1) * (d 4 * d 5 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).2.2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 3 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 3 0 1 4 5
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 3)
      ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 3) =
        fun d : Fin 6 → ℝ ↦ d 2 * (d 0 * d 1 - 1) * (d 4 * d 5 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).2.2.2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 2 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 2 0 1 4 5
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 4)
      ((ContinuousLinearMap.proj (R := ℝ) (4 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 4) =
        fun d : Fin 6 → ℝ ↦ d 5 * (d 0 * d 1 - 1) * (d 2 * d 3 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).2.2.2.2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (4 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 5 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 5 0 1 2 3
  · change HasFDerivAt (fun d ↦ example1MinorMap d 0 5)
      ((ContinuousLinearMap.proj (R := ℝ) (5 : Fin 6)).comp L) 0
    have hf : (fun d ↦ example1MinorMap d 0 5) =
        fun d : Fin 6 → ℝ ↦ d 4 * (d 0 * d 1 - 1) * (d 2 * d 3 - 1) :=
      funext fun d ↦ (example1MinorMap_zero_right_eq d).2.2.2.2.2
    have hder : (ContinuousLinearMap.proj (R := ℝ) (5 : Fin 6)).comp L =
        ContinuousLinearMap.proj (R := ℝ) 4 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        example1InitialMatrix, example1Matrix]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_two_quad 4 0 1 2 3

/-- Deleting any vertex `i : Fin 6` from `example1Matrix 0 ε` produces a singular `5 × 5`
bipartite submatrix: $\det A(\mathbf{0}, \epsilon)(i) = 0$ for every $\epsilon \in \mathbb{R}$. -/
theorem example1_det_deleteVertex_zero (ε : ℝ) (i : Fin 6) :
    (deleteVertex (example1Matrix 0 ε) i).det = 0 := by
  rw [det_deleteVertex_fin]
  fin_cases i <;>
  · rw [det_fin_five]
    conv_lhs => simp [det_fin_four, example1Matrix]

/-- The identically zero function $\varphi(\epsilon) = \mathbf{0}$ satisfies the implicit minor
equation $F(\mathbf{0}, \epsilon) = \mathbf{0}$ for all $\epsilon \in \mathbb{R}$. -/
@[simp]
theorem example1MinorMap_zero (ε : ℝ) : example1MinorMap 0 ε = 0 :=
  funext fun i ↦ example1_det_deleteVertex_zero ε i

/-- Exact determinant polynomial of `example1Matrix 0 ε`:
$\det A(\mathbf{0}, \epsilon) = -(\epsilon^3 - \epsilon^2 + 1)^2$. -/
theorem example1_det_zero (ε : ℝ) :
    (example1Matrix 0 ε).det = -(ε ^ 3 - ε ^ 2 + 1) ^ 2 := by
  rw [det_fin_six]
  have h00 : example1Matrix 0 ε 0 0 = 0 := by simp [example1Matrix]
  have h01 : example1Matrix 0 ε 0 1 = 1 := by simp [example1Matrix]
  have h02 : example1Matrix 0 ε 0 2 = 0 := by simp [example1Matrix]
  have h03 : example1Matrix 0 ε 0 3 = ε := by simp [example1Matrix]
  have h04 : example1Matrix 0 ε 0 4 = 0 := by simp [example1Matrix]
  have h05 : example1Matrix 0 ε 0 5 = 0 := by simp [example1Matrix]
  rw [h00, h01, h02, h03, h04, h05]
  simp only [zero_mul, one_mul, zero_sub, add_zero, sub_zero]
  rw [det_fin_five, det_fin_five]
  conv_lhs => simp [det_fin_four, example1Matrix]
  ring

/-- The determinant of `example1InitialMatrix` equals `-1`. -/
theorem example1InitialMatrix_det : example1InitialMatrix.det = -1 := by
  rw [← example1Matrix_zero_zero, example1_det_zero]
  norm_num

/-- Whenever $\epsilon^3 - \epsilon^2 + 1 \neq 0$, `example1Matrix 0 ε` is non-singular. -/
theorem example1_det_zero_ne_zero {ε : ℝ} (hpoly : ε ^ 3 - ε ^ 2 + 1 ≠ 0) :
    (example1Matrix 0 ε).det ≠ 0 := by
  rw [example1_det_zero]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hpoly)

/-- Every parameter $\epsilon \neq 0$ satisfying $\epsilon^3 - \epsilon^2 + 1 \neq 0$ produces a
non-singular matrix `example1Matrix 0 ε ∈ symmMatrixSet example1Graph` for which every vertex of
`example1Graph` is a $P$-vertex. -/
theorem example1_forall_isPVertex_of_ne_zero {ε : ℝ} (hε : ε ≠ 0)
    (hpoly : ε ^ 3 - ε ^ 2 + 1 ≠ 0) :
    example1Matrix 0 ε ∈ symmMatrixSet example1Graph ∧
      (example1Matrix 0 ε).det ≠ 0 ∧
      ∀ i : Fin 6, IsPVertex (example1Matrix 0 ε) i := by
  have hmem := example1Matrix_mem_symmMatrixSet 0 hε
  have hdet := example1_det_zero_ne_zero hpoly
  refine ⟨hmem, hdet, fun i ↦ ?_⟩
  rw [isPVertex_iff_det_deleteVertex_eq_zero (example1Matrix_isSymm 0 ε) hdet]
  exact example1_det_deleteVertex_zero ε i

/-- At $\epsilon = 1$ and $\mathbf{d} = \mathbf{0}$, `example1Matrix 0 1` coincides with the
unweighted adjacency matrix of `example1Graph`. -/
theorem example1Matrix_zero_one_eq_adjMatrix :
    example1Matrix 0 1 = example1Graph.adjMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example1Matrix, example1Graph_adj]

/-- At $\epsilon = 1$, the determinant of `example1Matrix 0 1` equals `-1`. -/
theorem example1_det_zero_one : (example1Matrix 0 1).det = -1 := by
  rw [example1_det_zero]
  norm_num

/-- Every vertex `i : Fin 6` is a $P$-vertex of `example1Matrix 0 1` (the adjacency matrix of
`example1Graph`). -/
theorem example1_forall_isPVertex_zero_one :
    ∀ i : Fin 6, IsPVertex (example1Matrix 0 1) i :=
  (example1_forall_isPVertex_of_ne_zero one_ne_zero (by norm_num)).2.2

/-- The six-vertex graph `example1Graph` has property $(P)$. -/
theorem example1Graph_hasPropertyP : HasPropertyP example1Graph := by
  rw [hasPropertyP_def]
  exact ⟨example1Matrix 0 1, example1Matrix_mem_symmMatrixSet 0 one_ne_zero,
    example1_forall_isPVertex_zero_one⟩

/-- The $P$-vertex covering number of `example1Graph` equals `1`. -/
theorem example1Graph_pVertexCoverNumber : pVertexCoverNumber example1Graph = 1 :=
  (pVertexCoverNumber_eq_one_iff_hasPropertyP example1Graph).mpr example1Graph_hasPropertyP

/-! ### 2. Five-vertex graph with a maximal matching and exact covering number $2$ -/

/-- The five-vertex simple graph on `Fin 5` (with `0, …, 4` representing vertices `1, …, 5`) having
the five edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{1, 4}`, and `{2, 4}`. -/
def example2Graph : SimpleGraph (Fin 5) where
  Adj i j :=
    s(i, j) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(2, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩
  loopless := ⟨by decide⟩

/-- Unfolding identity for `example2Graph`. -/
theorem example2Graph_def :
    example2Graph =
      { Adj := fun i j ↦
          s(i, j) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(2, 4)} : Finset (Sym2 (Fin 5)))
        symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩
        loopless := ⟨by decide⟩ } := by rfl

/-- Edge-membership characterization of adjacency in `example2Graph`. -/
theorem example2Graph_adj (i j : Fin 5) :
    example2Graph.Adj i j ↔
      s(i, j) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(2, 4)} : Finset (Sym2 (Fin 5))) := by
  rfl

/-- Decidability of adjacency in `example2Graph`. -/
instance instDecidableRelExample2GraphAdj : DecidableRel example2Graph.Adj :=
  fun i j ↦ decidable_of_iff' _ (example2Graph_adj i j)

/-- No vertex of `example2Graph` is isolated. -/
theorem example2Graph_forall_not_isIsolated : ∀ i : Fin 5, ¬ IsIsolated example2Graph i := by
  simp only [isIsolated_iff]
  decide

/-- The two-edge subgraph `{{0, 1}, {2, 3}}` of `example2Graph`, saturating the four-vertex set
$W = \{0, 1, 2, 3\}$ and leaving $U = \{4\}$ unsaturated. -/
def example2Matching : example2Graph.Subgraph where
  verts := ({0, 1, 2, 3} : Set (Fin 5))
  Adj i j := s(i, j) ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 5)))
  adj_sub := by decide
  edge_vert := by
    intro v w h
    fin_cases v <;> fin_cases w <;> simp at h ⊢
  symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩

/-- Unfolding identity for `example2Matching`. -/
theorem example2Matching_def :
    example2Matching =
      { verts := ({0, 1, 2, 3} : Set (Fin 5))
        Adj := fun i j ↦ s(i, j) ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 5)))
        adj_sub := by decide
        edge_vert := by intro v w h; fin_cases v <;> fin_cases w <;> simp at h ⊢
        symm := ⟨fun i j h ↦ by rwa [@Sym2.eq_swap _ j i]⟩ } := by rfl

/-- Edge-membership characterization of adjacency in `example2Matching`. -/
theorem example2Matching_adj (i j : Fin 5) :
    example2Matching.Adj i j ↔
      s(i, j) ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
  rfl

/-- Decidability of adjacency in `example2Matching`. -/
instance instDecidableRelExample2MatchingAdj : DecidableRel example2Matching.Adj :=
  fun i j ↦ decidable_of_iff' _ (example2Matching_adj i j)

/-- The vertex set saturated by `example2Matching` is `{0, 1, 2, 3}`. -/
@[simp]
theorem example2Matching_verts :
    example2Matching.verts = ({0, 1, 2, 3} : Set (Fin 5)) := by
  rfl

/-- The subgraph `example2Matching` is a matching of `example2Graph`. -/
theorem example2Matching_isMatching : example2Matching.IsMatching := by
  intro v hv
  simp only [ExistsUnique]
  fin_cases v <;> simp [example2Matching] at hv ⊢

/-- Maximality of `example2Matching`: no strictly larger subgraph of `example2Graph` is a
matching. -/
theorem example2Matching_isMaximal (M' : example2Graph.Subgraph) (hM' : M'.IsMatching)
    (hle : example2Matching ≤ M') :
    M' = example2Matching := by
  have h10 : M'.Adj 1 0 := hle.2 (by decide : example2Matching.Adj 1 0)
  have h23 : M'.Adj 2 3 := hle.2 (by decide : example2Matching.Adj 2 3)
  have hnot12 : ¬ M'.Adj 1 2 := fun h ↦ by
    have heq := hM'.eq_of_adj_left h10 h
    norm_num at heq
  have hnot14 : ¬ M'.Adj 1 4 := fun h ↦ by
    have heq := hM'.eq_of_adj_left h10 h
    norm_num at heq
  have hnot24 : ¬ M'.Adj 2 4 := fun h ↦ by
    have heq := hM'.eq_of_adj_left h23 h
    norm_num at heq
  have h4not : (4 : Fin 5) ∉ M'.verts := by
    intro h4
    obtain ⟨w, hw, -⟩ := hM' h4
    have hadj : example2Graph.Adj 4 w := M'.adj_sub hw
    fin_cases w <;> dsimp only at hw hadj
    · exact absurd hadj (by decide)
    · exact hnot14 hw.symm
    · exact hnot24 hw.symm
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
  ext v w
  · constructor
    · intro hv
      fin_cases v <;> dsimp only at hv ⊢
      · simp
      · simp
      · simp
      · simp
      · exact (h4not hv).elim
    · exact fun hv ↦ hle.1 hv
  · constructor
    · intro hvw
      have hadj : example2Graph.Adj v w := M'.adj_sub hvw
      fin_cases v <;> fin_cases w <;> dsimp only at hvw hadj ⊢
      all_goals
        try exact absurd hadj (by decide)
        try decide
      · exact (hnot12 hvw).elim
      · exact (hnot14 hvw).elim
      · exact (hnot12 hvw.symm).elim
      · exact (hnot24 hvw).elim
      · exact (hnot14 hvw.symm).elim
      · exact (hnot24 hvw.symm).elim
    · exact fun hvw ↦ hle.2 hvw

/-! #### Part W: Saturated vertices `{0, 1, 2, 3}` -/

/-- The perturbed symmetric matrix family $\overline{A}_W = A_W(\mathbf{d}, \epsilon)$ on `Fin 5`
designed to turn every saturated vertex in $W = \{0, 1, 2, 3\}$ into a $P$-vertex. -/
def example2MatrixW (d : Fin 4 → ℝ) (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => d 0 | 0, 1 => 1
    | 1, 0 => 1   | 1, 1 => d 1 | 1, 2 => ε | 1, 4 => ε
    | 2, 1 => ε   | 2, 2 => d 2 | 2, 3 => 1 | 2, 4 => ε
    | 3, 2 => 1   | 3, 3 => d 3
    | 4, 1 => ε   | 4, 2 => ε   | 4, 4 => 1
    | _, _ => 0

/-- Unfolding identity for `example2MatrixW`. -/
theorem example2MatrixW_def (d : Fin 4 → ℝ) (ε : ℝ) :
    example2MatrixW d ε =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => d 0 | 0, 1 => 1
        | 1, 0 => 1   | 1, 1 => d 1 | 1, 2 => ε | 1, 4 => ε
        | 2, 1 => ε   | 2, 2 => d 2 | 2, 3 => 1 | 2, 4 => ε
        | 3, 2 => 1   | 3, 3 => d 3
        | 4, 1 => ε   | 4, 2 => ε   | 4, 4 => 1
        | _, _ => 0 := by rfl

/-- Identification of `example2MatrixW` with `matchingMatrix` on `example2Graph` and
`example2Matching`. -/
theorem example2MatrixW_eq_matchingMatrix (d : Fin 4 → ℝ) (ε : ℝ) :
    example2MatrixW d ε =
      matchingMatrix example2Graph example2Matching
        (fun v ↦ if hv : v.1.val < 4 then d ⟨v.1.val, hv⟩ else 0) ε := by
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · rw [matchingMatrix_apply_diag_mem _ _ _ _ (by simp)]; simp [example2MatrixW]
    · rw [matchingMatrix_apply_diag_mem _ _ _ _ (by simp)]; simp [example2MatrixW]
    · rw [matchingMatrix_apply_diag_mem _ _ _ _ (by simp)]; simp [example2MatrixW]
    · rw [matchingMatrix_apply_diag_mem _ _ _ _ (by simp)]; simp [example2MatrixW]
    · rw [matchingMatrix_apply_diag_notMem _ _ _ _ (by simp)]; simp [example2MatrixW]
  · by_cases hm : example2Matching.Adj i j
    · rw [matchingMatrix_apply_of_adj_subgraph _ _ _ _ hm]
      fin_cases i <;> fin_cases j <;> simp_all [example2MatrixW, example2Matching_adj]
    · by_cases hg : example2Graph.Adj i j
      · rw [matchingMatrix_apply_of_adj_not_adj _ _ _ _ hg hm]
        fin_cases i <;> fin_cases j <;>
          simp_all [example2MatrixW, example2Matching_adj, example2Graph_adj]
      · rw [matchingMatrix_apply_of_ne_not_adj _ _ _ _ hij hg]
        fin_cases i <;> fin_cases j <;> simp_all [example2MatrixW, example2Graph_adj]

/-- Every matrix `example2MatrixW d ε` is symmetric. -/
theorem example2MatrixW_isSymm (d : Fin 4 → ℝ) (ε : ℝ) : (example2MatrixW d ε).IsSymm := by
  rw [example2MatrixW_eq_matchingMatrix]
  exact isSymm_matchingMatrix _ _ _ _

/-- For every nonzero parameter `ε ≠ 0` and any `d : Fin 4 → ℝ`, `example2MatrixW d ε` belongs to
`symmMatrixSet example2Graph`. -/
theorem example2MatrixW_mem_symmMatrixSet (d : Fin 4 → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    example2MatrixW d ε ∈ symmMatrixSet example2Graph := by
  rw [example2MatrixW_eq_matchingMatrix]
  exact matchingMatrix_mem_symmMatrixSet _ _ _ hε

/-- Exact polynomial formula for $\det A_W(\mathbf{d}, \epsilon)$. -/
theorem example2_det_matrixW (d : Fin 4 → ℝ) (ε : ℝ) :
    (example2MatrixW d ε).det =
      1 - d 0 * d 1 - d 2 * d 3 + d 0 * d 1 * d 2 * d 3 +
        ε ^ 2 * (d 0 + d 3 - d 0 * d 3 - d 0 * d 1 * d 3 - d 0 * d 2 * d 3) +
        2 * ε ^ 3 * d 0 * d 3 := by
  rw [det_fin_five]
  conv_lhs => simp [det_fin_four, example2MatrixW]
  ring

/-- The saturated-vertex principal minor map $F_W : \mathbb{R}^4 \times \mathbb{R} \to \mathbb{R}^4$
sending `i : Fin 4` to $\det A_W(\mathbf{d}, \epsilon)(i)$. -/
noncomputable def example2MinorMapW (d : Fin 4 → ℝ) (ε : ℝ) : Fin 4 → ℝ :=
  fun i ↦ (deleteVertex (example2MatrixW d ε) i.castSucc).det

/-- Unfolding identity for `example2MinorMapW`. -/
theorem example2MinorMapW_def (d : Fin 4 → ℝ) (ε : ℝ) :
    example2MinorMapW d ε = fun i ↦ (deleteVertex (example2MatrixW d ε) i.castSucc).det := by rfl

/-- Componentwise evaluation of `example2MinorMapW`. -/
@[simp]
theorem example2MinorMapW_apply (d : Fin 4 → ℝ) (ε : ℝ) (i : Fin 4) :
    example2MinorMapW d ε i = (deleteVertex (example2MatrixW d ε) i.castSucc).det := by
  rfl

/-- Explicit polynomial factorization of `example2MinorMapW d 0`. -/
private theorem example2MinorMapW_zero_right_eq (d : Fin 4 → ℝ) :
    (example2MinorMapW d 0 0 = d 1 * (d 2 * d 3 - 1)) ∧
      (example2MinorMapW d 0 1 = d 0 * (d 2 * d 3 - 1)) ∧
      (example2MinorMapW d 0 2 = d 3 * (d 0 * d 1 - 1)) ∧
      (example2MinorMapW d 0 3 = d 2 * (d 0 * d 1 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [example2MinorMapW_apply, det_deleteVertex_fin]
    conv_lhs => simp [det_fin_four, example2MatrixW]
  · rw [example2MinorMapW_apply, det_deleteVertex_fin]
    conv_lhs => simp [det_fin_four, example2MatrixW]
  · rw [example2MinorMapW_apply, det_deleteVertex_fin]
    conv_lhs => simp [det_fin_four, example2MatrixW]
    ring
  · rw [example2MinorMapW_apply, det_deleteVertex_fin]
    conv_lhs => simp [det_fin_four, example2MatrixW]
    ring

/-- At `(0, 0)`, the saturated-vertex principal minor map vanishes: $F_W(\mathbf{0}, 0) = 0$. -/
@[simp]
theorem example2MinorMapW_zero_zero : example2MinorMapW 0 0 = 0 := by
  have h := example2MinorMapW_zero_right_eq 0
  ext i
  fin_cases i
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa using h.2.2.2

/-- The Jacobian matrix $D_{\mathbf{d}} F_W(\mathbf{0}, 0)$ consisting of two negated $2 \times 2$
off-diagonal swap blocks. -/
def example2JacobianW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => -1
    | _, _ => 0

/-- Unfolding identity for `example2JacobianW`. -/
theorem example2JacobianW_def :
    example2JacobianW =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 | 1, 0 | 2, 3 | 3, 2 => -1
        | _, _ => 0 := by rfl

/-- The Jacobian matrix `example2JacobianW` has determinant `1` and is therefore non-singular. -/
theorem example2JacobianW_det : example2JacobianW.det = 1 := by
  simp [det_fin_four, example2JacobianW]

/-- Non-singularity of `example2JacobianW`. -/
theorem example2JacobianW_det_ne_zero : example2JacobianW.det ≠ 0 := by
  rw [example2JacobianW_det]
  exact one_ne_zero

/-- The Fréchet derivative of `d ↦ example2MinorMapW d 0` at `d = 0` equals the continuous linear
map induced by `example2JacobianW`. -/
theorem example2MinorMapW_hasFDerivAt_zero :
    HasFDerivAt (fun d ↦ example2MinorMapW d 0)
      (Matrix.toLin' example2JacobianW).toContinuousLinearMap 0 := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (Matrix.toLin' example2JacobianW).toContinuousLinearMap
  have hL : L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L := by
    ext v i
    rfl
  change HasFDerivAt (fun d i ↦ example2MinorMapW d 0 i) L 0
  rw [hL, hasFDerivAt_pi]
  intro i
  fin_cases i
  · change HasFDerivAt (fun d ↦ example2MinorMapW d 0 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).comp L) 0
    have hf : (fun d ↦ example2MinorMapW d 0 0) = fun d : Fin 4 → ℝ ↦ d 1 * (d 2 * d 3 - 1) :=
      funext fun d ↦ (example2MinorMapW_zero_right_eq d).1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).comp L =
        -ContinuousLinearMap.proj (R := ℝ) 1 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, example2JacobianW]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_one_quad 1 2 3
  · change HasFDerivAt (fun d ↦ example2MinorMapW d 0 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).comp L) 0
    have hf : (fun d ↦ example2MinorMapW d 0 1) = fun d : Fin 4 → ℝ ↦ d 0 * (d 2 * d 3 - 1) :=
      funext fun d ↦ (example2MinorMapW_zero_right_eq d).2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).comp L =
        -ContinuousLinearMap.proj (R := ℝ) 0 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, example2JacobianW]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_one_quad 0 2 3
  · change HasFDerivAt (fun d ↦ example2MinorMapW d 0 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).comp L) 0
    have hf : (fun d ↦ example2MinorMapW d 0 2) = fun d : Fin 4 → ℝ ↦ d 3 * (d 0 * d 1 - 1) :=
      funext fun d ↦ (example2MinorMapW_zero_right_eq d).2.2.1
    have hder : (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).comp L =
        -ContinuousLinearMap.proj (R := ℝ) 3 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, example2JacobianW]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_one_quad 3 0 1
  · change HasFDerivAt (fun d ↦ example2MinorMapW d 0 3)
      ((ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)).comp L) 0
    have hf : (fun d ↦ example2MinorMapW d 0 3) = fun d : Fin 4 → ℝ ↦ d 2 * (d 0 * d 1 - 1) :=
      funext fun d ↦ (example2MinorMapW_zero_right_eq d).2.2.2
    have hder : (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)).comp L =
        -ContinuousLinearMap.proj (R := ℝ) 2 := by
      ext v
      simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, example2JacobianW]
    rw [hf, hder]
    exact hasFDerivAt_coord_mul_one_quad 2 0 1

/-- Factorization of the principal minor of `example2MatrixW d ε` obtained by deleting vertex `1`
(`2` in 1-indexing): $\det \overline{A}_W(2) = d_1 [d_4 (d_3 - \epsilon^2) - 1]$. -/
theorem example2_det_deleteVertex_matrixW_one (d : Fin 4 → ℝ) (ε : ℝ) :
    (deleteVertex (example2MatrixW d ε) 1).det = d 0 * (d 3 * (d 2 - ε ^ 2) - 1) := by
  rw [det_deleteVertex_fin]
  conv_lhs => simp [det_fin_four, example2MatrixW]
  ring

/-- Factorization of the principal minor of `example2MatrixW d ε` obtained by deleting vertex `2`
(`3` in 1-indexing): $\det \overline{A}_W(3) = d_4 [d_1 (d_2 - \epsilon^2) - 1]$. -/
theorem example2_det_deleteVertex_matrixW_two (d : Fin 4 → ℝ) (ε : ℝ) :
    (deleteVertex (example2MatrixW d ε) 2).det = d 3 * (d 0 * (d 1 - ε ^ 2) - 1) := by
  rw [det_deleteVertex_fin]
  conv_lhs => simp [det_fin_four, example2MatrixW]
  ring

/-- When `d 0 = 0` and `d 3 = 0`, deleting vertex `0` (`1` in 1-indexing) from
`example2MatrixW d ε` gives determinant $-d_2 + \epsilon^2$. -/
theorem example2_det_deleteVertex_matrixW_zero_of_eq_zero {d : Fin 4 → ℝ} (ε : ℝ)
    (hd0 : d 0 = 0) (hd3 : d 3 = 0) :
    (deleteVertex (example2MatrixW d ε) 0).det = -d 1 + ε ^ 2 := by
  rw [det_deleteVertex_fin]
  simp [det_fin_four, example2MatrixW, hd0, hd3]
  ring

/-- When `d 0 = 0` and `d 3 = 0`, deleting vertex `3` (`4` in 1-indexing) from
`example2MatrixW d ε` gives determinant $-d_3 + \epsilon^2$. -/
theorem example2_det_deleteVertex_matrixW_three_of_eq_zero {d : Fin 4 → ℝ} (ε : ℝ)
    (hd0 : d 0 = 0) (hd3 : d 3 = 0) :
    (deleteVertex (example2MatrixW d ε) 3).det = -d 2 + ε ^ 2 := by
  rw [det_deleteVertex_fin]
  simp [det_fin_four, example2MatrixW, hd0, hd3]
  ring

/-- Explicit implicit function $\varphi(\epsilon) = (0, \epsilon^2, \epsilon^2, 0)$ solving
$F_W(\varphi(\epsilon), \epsilon) = \mathbf{0}$ for every $\epsilon \in \mathbb{R}$. -/
def example2PhiW (ε : ℝ) : Fin 4 → ℝ :=
  fun i ↦
    match i.val with
    | 1 | 2 => ε ^ 2
    | _ => 0

/-- Unfolding identity for `example2PhiW`. -/
theorem example2PhiW_def (ε : ℝ) :
    example2PhiW ε =
      fun i ↦
        match i.val with
        | 1 | 2 => ε ^ 2
        | _ => 0 := by rfl

/-- Evaluation of `example2PhiW` at coordinate `0`. -/
@[simp]
theorem example2PhiW_apply_zero (ε : ℝ) : example2PhiW ε 0 = 0 := by rfl

/-- Evaluation of `example2PhiW` at coordinate `1`. -/
@[simp]
theorem example2PhiW_apply_one (ε : ℝ) : example2PhiW ε 1 = ε ^ 2 := by rfl

/-- Evaluation of `example2PhiW` at coordinate `2`. -/
@[simp]
theorem example2PhiW_apply_two (ε : ℝ) : example2PhiW ε 2 = ε ^ 2 := by rfl

/-- Evaluation of `example2PhiW` at coordinate `3`. -/
@[simp]
theorem example2PhiW_apply_three (ε : ℝ) : example2PhiW ε 3 = 0 := by rfl

/-- At `ε = 0`, the explicit implicit function `example2PhiW` evaluates to `0`. -/
@[simp]
theorem example2PhiW_zero : example2PhiW 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- For every $\epsilon \in \mathbb{R}$, `example2PhiW ε` solves the saturated-vertex minor system
$F_W(\varphi(\epsilon), \epsilon) = \mathbf{0}$. -/
@[simp]
theorem example2MinorMapW_phiW (ε : ℝ) :
    example2MinorMapW (example2PhiW ε) ε = 0 := by
  ext i
  have hd0 : example2PhiW ε 0 = 0 := rfl
  have hd3 : example2PhiW ε 3 = 0 := rfl
  fin_cases i
  · change (deleteVertex (example2MatrixW (example2PhiW ε) ε) 0).det = 0
    rw [example2_det_deleteVertex_matrixW_zero_of_eq_zero ε hd0 hd3]
    simp
  · change (deleteVertex (example2MatrixW (example2PhiW ε) ε) 1).det = 0
    rw [example2_det_deleteVertex_matrixW_one, hd0, zero_mul]
  · change (deleteVertex (example2MatrixW (example2PhiW ε) ε) 2).det = 0
    rw [example2_det_deleteVertex_matrixW_two, hd3, zero_mul]
  · change (deleteVertex (example2MatrixW (example2PhiW ε) ε) 3).det = 0
    rw [example2_det_deleteVertex_matrixW_three_of_eq_zero ε hd0 hd3]
    simp

/-- Explicit open neighborhood of `(0, 0)` in `(Fin 4 → ℝ) × ℝ` on which the auxiliary factors
$d_4 (d_3 - \epsilon^2) - 1$ and $d_1 (d_2 - \epsilon^2) - 1$ are both nonzero, forcing
$F_W(\mathbf{d}, \epsilon) = \mathbf{0} \iff \mathbf{d} = \varphi(\epsilon)$. -/
def example2UniquenessNbhdW : Set ((Fin 4 → ℝ) × ℝ) :=
  {p | p.1 3 * (p.1 2 - p.2 ^ 2) - 1 ≠ 0 ∧ p.1 0 * (p.1 1 - p.2 ^ 2) - 1 ≠ 0}

/-- Unfolding identity for `example2UniquenessNbhdW`. -/
theorem example2UniquenessNbhdW_def :
    example2UniquenessNbhdW =
      {p | p.1 3 * (p.1 2 - p.2 ^ 2) - 1 ≠ 0 ∧ p.1 0 * (p.1 1 - p.2 ^ 2) - 1 ≠ 0} := by rfl

/-- Membership characterization for `example2UniquenessNbhdW`. -/
@[simp, grind =]
theorem mem_example2UniquenessNbhdW_iff {p : (Fin 4 → ℝ) × ℝ} :
    p ∈ example2UniquenessNbhdW ↔
      p.1 3 * (p.1 2 - p.2 ^ 2) - 1 ≠ 0 ∧ p.1 0 * (p.1 1 - p.2 ^ 2) - 1 ≠ 0 :=
  Iff.rfl

/-- The origin `(0, 0)` belongs to `example2UniquenessNbhdW`. -/
theorem zero_mem_example2UniquenessNbhdW : (0, 0) ∈ example2UniquenessNbhdW := by
  simp

/-- The set `example2UniquenessNbhdW` is open in `(Fin 4 → ℝ) × ℝ`. -/
theorem isOpen_example2UniquenessNbhdW : IsOpen example2UniquenessNbhdW := by
  have hc₁ : Continuous fun p : (Fin 4 → ℝ) × ℝ ↦ p.1 3 * (p.1 2 - p.2 ^ 2) - 1 := by
    fun_prop
  have hc₂ : Continuous fun p : (Fin 4 → ℝ) × ℝ ↦ p.1 0 * (p.1 1 - p.2 ^ 2) - 1 := by
    fun_prop
  exact (isOpen_ne_fun hc₁ continuous_const).inter (isOpen_ne_fun hc₂ continuous_const)

/-- Explicit uniqueness of the implicit solution on `example2UniquenessNbhdW`: whenever
$d_4(d_3 - \epsilon^2) - 1 \neq 0$ and $d_1(d_2 - \epsilon^2) - 1 \neq 0$, we have
$F_W(\mathbf{d}, \epsilon) = \mathbf{0}$ if and only if $\mathbf{d} = \varphi(\epsilon)$. -/
theorem example2MinorMapW_eq_zero_iff {d : Fin 4 → ℝ} {ε : ℝ}
    (h : (d, ε) ∈ example2UniquenessNbhdW) :
    example2MinorMapW d ε = 0 ↔ d = example2PhiW ε := by
  constructor
  · intro hF
    have h1 : (deleteVertex (example2MatrixW d ε) 1).det = 0 := congrFun hF 1
    have h2 : (deleteVertex (example2MatrixW d ε) 2).det = 0 := congrFun hF 2
    rw [example2_det_deleteVertex_matrixW_one, mul_eq_zero] at h1
    rw [example2_det_deleteVertex_matrixW_two, mul_eq_zero] at h2
    have hd0 : d 0 = 0 := h1.resolve_right h.1
    have hd3 : d 3 = 0 := h2.resolve_right h.2
    have h0 : (deleteVertex (example2MatrixW d ε) 0).det = 0 := congrFun hF 0
    have h3 : (deleteVertex (example2MatrixW d ε) 3).det = 0 := congrFun hF 3
    rw [example2_det_deleteVertex_matrixW_zero_of_eq_zero ε hd0 hd3] at h0
    rw [example2_det_deleteVertex_matrixW_three_of_eq_zero ε hd0 hd3] at h3
    have hd1 : d 1 = ε ^ 2 := by linarith
    have hd2 : d 2 = ε ^ 2 := by linarith
    ext i
    fin_cases i <;> simp [hd0, hd1, hd2, hd3]
  · rintro rfl
    exact example2MinorMapW_phiW ε

/-- Substituting $\mathbf{d} = \varphi(\epsilon)$ into $\overline{A}_W$ yields constant determinant
`1` for every $\epsilon \in \mathbb{R}$. -/
@[simp]
theorem example2_det_matrixW_phiW (ε : ℝ) :
    (example2MatrixW (example2PhiW ε) ε).det = 1 := by
  rw [example2_det_matrixW]
  simp

/-- For every nonzero $\epsilon \neq 0$, `example2MatrixW (example2PhiW ε) ε` is a non-singular
matrix in `symmMatrixSet example2Graph` making every vertex in $W = \{0, 1, 2, 3\}$ a
$P$-vertex. -/
theorem example2_isPVertex_matrixW_phiW {ε : ℝ} (hε : ε ≠ 0) :
    example2MatrixW (example2PhiW ε) ε ∈ symmMatrixSet example2Graph ∧
      (example2MatrixW (example2PhiW ε) ε).det ≠ 0 ∧
      ∀ i ∈ ({0, 1, 2, 3} : Set (Fin 5)),
        IsPVertex (example2MatrixW (example2PhiW ε) ε) i := by
  have hmem := example2MatrixW_mem_symmMatrixSet (example2PhiW ε) hε
  have hdet : (example2MatrixW (example2PhiW ε) ε).det ≠ 0 := by
    rw [example2_det_matrixW_phiW]
    exact one_ne_zero
  refine ⟨hmem, hdet, fun i hi ↦ ?_⟩
  rw [isPVertex_iff_det_deleteVertex_eq_zero (example2MatrixW_isSymm _ ε) hdet]
  have hF := example2MinorMapW_phiW ε
  fin_cases i
  · exact congrFun hF 0
  · exact congrFun hF 1
  · exact congrFun hF 2
  · exact congrFun hF 3
  · simp at hi

/-- The concrete witness matrix $\mathcal{A}_W = A_W(\varphi(1), 1)$ covering the four saturated
vertices `{0, 1, 2, 3}` of `example2Graph`. -/
def example2WitnessW : Matrix (Fin 5) (Fin 5) ℝ :=
  example2MatrixW (example2PhiW 1) 1

/-- Unfolding identity for `example2WitnessW`. -/
theorem example2WitnessW_def : example2WitnessW = example2MatrixW (example2PhiW 1) 1 := by rfl

/-- Membership, non-singularity, and $P$-vertex coverage of `example2WitnessW` on `{0, 1, 2, 3}`. -/
theorem example2WitnessW_spec :
    example2WitnessW ∈ symmMatrixSet example2Graph ∧
      example2WitnessW.det = 1 ∧
      ∀ i ∈ ({0, 1, 2, 3} : Set (Fin 5)), IsPVertex example2WitnessW i := by
  have h := example2_isPVertex_matrixW_phiW one_ne_zero
  exact ⟨h.1, example2_det_matrixW_phiW 1, h.2.2⟩

/-! #### Part U: Unsaturated vertex `{4}` and exact covering bound -/

/-- The perturbed symmetric matrix family $\overline{A}_U = A_U(h, \epsilon)$ on `Fin 5` designed
to turn the unsaturated vertex `4` (`5` in 1-indexing, paired with neighbor `2`, i.e. `3` in
1-indexing) into a $P$-vertex. -/
def example2MatrixU (h ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => ε
    | 1, 0 => ε | 1, 1 => 1 | 1, 2 => ε | 1, 4 => ε
    | 2, 1 => ε | 2, 2 => h | 2, 3 => ε | 2, 4 => 1
    | 3, 2 => ε | 3, 3 => 1
    | 4, 1 => ε | 4, 2 => 1 | 4, 4 => 1
    | _, _ => 0

/-- Unfolding identity for `example2MatrixU`. -/
theorem example2MatrixU_def (h ε : ℝ) :
    example2MatrixU h ε =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => ε
        | 1, 0 => ε | 1, 1 => 1 | 1, 2 => ε | 1, 4 => ε
        | 2, 1 => ε | 2, 2 => h | 2, 3 => ε | 2, 4 => 1
        | 3, 2 => ε | 3, 3 => 1
        | 4, 1 => ε | 4, 2 => 1 | 4, 4 => 1
        | _, _ => 0 := by rfl

/-- Every matrix `example2MatrixU h ε` is symmetric. -/
theorem example2MatrixU_isSymm (h ε : ℝ) : (example2MatrixU h ε).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example2MatrixU]

/-- For every nonzero parameter `ε ≠ 0` and any `h : ℝ`, `example2MatrixU h ε` belongs to
`symmMatrixSet example2Graph`. -/
theorem example2MatrixU_mem_symmMatrixSet (h : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    example2MatrixU h ε ∈ symmMatrixSet example2Graph := by
  rw [mem_symmMatrixSet_iff_forall_offDiag]
  refine ⟨example2MatrixU_isSymm h ε, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [example2MatrixU, example2Graph_adj]

/-- Exact polynomial formula for $\det A_U(h, \epsilon)$:
$\det \overline{A}_U = -1 + h(1 - 2\epsilon^2) + \epsilon^2 + 2\epsilon^4$. -/
theorem example2_det_matrixU (h ε : ℝ) :
    (example2MatrixU h ε).det = -1 + h * (1 - 2 * ε ^ 2) + ε ^ 2 + 2 * ε ^ 4 := by
  rw [det_fin_five]
  simp [det_fin_four, example2MatrixU]
  ring

/-- The unsaturated-vertex principal minor function $F_U(h, \epsilon) = \det A_U(h, \epsilon)(5)$
(deleting vertex `4` in 0-indexing). -/
noncomputable def example2MinorMapU (h ε : ℝ) : ℝ :=
  (deleteVertex (example2MatrixU h ε) 4).det

/-- Unfolding identity for `example2MinorMapU`. -/
theorem example2MinorMapU_def (h ε : ℝ) :
    example2MinorMapU h ε = (deleteVertex (example2MatrixU h ε) 4).det := by
  rfl

/-- Exact polynomial formula for $F_U(h, \epsilon) = \det \overline{A}_U(5)$:
$F_U(h, \epsilon) = h(1 - \epsilon^2) + \epsilon^4 - 2\epsilon^2$. -/
theorem example2MinorMapU_eq (h ε : ℝ) :
    example2MinorMapU h ε = h * (1 - ε ^ 2) + ε ^ 4 - 2 * ε ^ 2 := by
  rw [example2MinorMapU_def, det_deleteVertex_fin]
  simp [det_fin_four, example2MatrixU]
  ring

/-- At `(0, 0)`, the unsaturated-vertex minor function vanishes: $F_U(0, 0) = 0$. -/
@[simp]
theorem example2MinorMapU_zero_zero : example2MinorMapU 0 0 = 0 := by
  rw [example2MinorMapU_eq]
  norm_num

/-- Partial derivative of $F_U$ with respect to $h$ at `(0, 0)`:
$\left.\frac{\partial F_U}{\partial h}\right|_{(0, 0)} = 1$. -/
theorem example2MinorMapU_hasDerivAt_zero :
    HasDerivAt (fun h ↦ example2MinorMapU h 0) 1 0 := by
  have hfun : (fun h ↦ example2MinorMapU h 0) = fun h : ℝ ↦ h := by
    ext h
    rw [example2MinorMapU_eq]
    ring
  rw [hfun]
  exact hasDerivAt_id 0

/-- Explicit rational implicit function
$\psi(\epsilon) = \frac{2\epsilon^2 - \epsilon^4}{1 - \epsilon^2}$ solving
$F_U(\psi(\epsilon), \epsilon) = 0$ away from $\epsilon = \pm 1$. -/
noncomputable def example2PsiU (ε : ℝ) : ℝ :=
  (2 * ε ^ 2 - ε ^ 4) / (1 - ε ^ 2)

/-- Unfolding identity for `example2PsiU`. -/
theorem example2PsiU_def (ε : ℝ) :
    example2PsiU ε = (2 * ε ^ 2 - ε ^ 4) / (1 - ε ^ 2) := by rfl

/-- At `ε = 0`, `example2PsiU` evaluates to `0`. -/
@[simp]
theorem example2PsiU_zero : example2PsiU 0 = 0 := by
  simp [example2PsiU]

/-- Whenever $1 - \epsilon^2 \neq 0$ (i.e. $\epsilon \neq \pm 1$), the equation
$F_U(h, \epsilon) = 0$ holds if and only if $h = \psi(\epsilon)$. -/
theorem example2MinorMapU_eq_zero_iff {h ε : ℝ} (hε : 1 - ε ^ 2 ≠ 0) :
    example2MinorMapU h ε = 0 ↔ h = example2PsiU ε := by
  rw [example2MinorMapU_eq, example2PsiU, eq_div_iff hε]
  constructor <;> intro heq <;> linarith

/-- Whenever $1 - \epsilon^2 \neq 0$, `example2PsiU ε` satisfies
$F_U(\psi(\epsilon), \epsilon) = 0$. -/
theorem example2MinorMapU_psiU {ε : ℝ} (hε : 1 - ε ^ 2 ≠ 0) :
    example2MinorMapU (example2PsiU ε) ε = 0 :=
  (example2MinorMapU_eq_zero_iff hε).mpr rfl

/-- On the open interval `(-1, 1)`, $1 - \epsilon^2 > 0$, so $F_U(h, \epsilon) = 0$ is equivalent
to $h = \psi(\epsilon)$. -/
theorem example2MinorMapU_eq_zero_iff_of_mem_Ioo {h ε : ℝ} (hε : ε ∈ Set.Ioo (-1) 1) :
    example2MinorMapU h ε = 0 ↔ h = example2PsiU ε := by
  have hsq : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  exact example2MinorMapU_eq_zero_iff (by linarith)

/-- Substituting $h = \psi(\epsilon)$ into $\det A_U(h, \epsilon)$ gives
$-\frac{(1 - 2\epsilon^2)^2}{1 - \epsilon^2}$ whenever $1 - \epsilon^2 \neq 0$. -/
theorem example2_det_matrixU_psiU {ε : ℝ} (hε : 1 - ε ^ 2 ≠ 0) :
    (example2MatrixU (example2PsiU ε) ε).det = -(1 - 2 * ε ^ 2) ^ 2 / (1 - ε ^ 2) := by
  rw [example2_det_matrixU, example2PsiU]
  field_simp [hε]
  ring

/-- For every nonzero $\epsilon$ satisfying $1 - \epsilon^2 \neq 0$ and $1 - 2\epsilon^2 \neq 0$,
`example2MatrixU (example2PsiU ε) ε` is a non-singular matrix in `symmMatrixSet example2Graph`
making the unsaturated vertex `4` (`5` in 1-indexing) a $P$-vertex. -/
theorem example2_isPVertex_matrixU_psiU {ε : ℝ} (hε : ε ≠ 0) (hε1 : 1 - ε ^ 2 ≠ 0)
    (hε2 : 1 - 2 * ε ^ 2 ≠ 0) :
    example2MatrixU (example2PsiU ε) ε ∈ symmMatrixSet example2Graph ∧
      (example2MatrixU (example2PsiU ε) ε).det ≠ 0 ∧
      IsPVertex (example2MatrixU (example2PsiU ε) ε) 4 := by
  have hmem := example2MatrixU_mem_symmMatrixSet (example2PsiU ε) hε
  have hdet : (example2MatrixU (example2PsiU ε) ε).det ≠ 0 := by
    rw [example2_det_matrixU_psiU hε1]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hε2)) hε1
  refine ⟨hmem, hdet, ?_⟩
  rw [isPVertex_iff_det_deleteVertex_eq_zero (example2MatrixU_isSymm _ ε) hdet]
  exact example2MinorMapU_psiU hε1

/-- At $\epsilon = 1 / 2$, the rational implicit function evaluates to $\psi(1 / 2) = 7 / 12$. -/
theorem example2PsiU_half : example2PsiU (1 / 2) = 7 / 12 := by
  rw [example2PsiU_def]
  norm_num

/-- The concrete witness matrix $\mathcal{A}_U = A_U(7 / 12, 1 / 2)$ covering the unsaturated
vertex `4` (`5` in 1-indexing) of `example2Graph`. -/
noncomputable def example2WitnessU : Matrix (Fin 5) (Fin 5) ℝ :=
  example2MatrixU (7 / 12) (1 / 2)

/-- Unfolding identity for `example2WitnessU`. -/
theorem example2WitnessU_def : example2WitnessU = example2MatrixU (7 / 12) (1 / 2) := by rfl

/-- Identification of `example2WitnessU` with `example2MatrixU (example2PsiU (1 / 2)) (1 / 2)`. -/
theorem example2WitnessU_eq_psiU :
    example2WitnessU = example2MatrixU (example2PsiU (1 / 2)) (1 / 2) := by
  rw [example2WitnessU_def, example2PsiU_half]

/-- Membership, exact determinant `-1 / 3`, and $P$-vertex property at vertex `4` for
`example2WitnessU`. -/
theorem example2WitnessU_spec :
    example2WitnessU ∈ symmMatrixSet example2Graph ∧
      example2WitnessU.det = -1 / 3 ∧
      IsPVertex example2WitnessU 4 := by
  have h := example2_isPVertex_matrixU_psiU (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [← example2WitnessU_eq_psiU] at h
  have hdet : example2WitnessU.det = -1 / 3 := by
    rw [example2WitnessU_eq_psiU, example2_det_matrixU_psiU (by norm_num)]
    norm_num
  exact ⟨h.1, hdet, h.2.2⟩

/-- The two-element family `{example2WitnessW, example2WitnessU}` forms a valid $P$-vertex covering
of `example2Graph`. -/
theorem example2_isPVertexCover :
    IsPVertexCover example2Graph {example2WitnessW, example2WitnessU} := by
  rw [isPVertexCover_iff]
  have hW := example2WitnessW_spec
  have hU := example2WitnessU_spec
  refine ⟨?_, fun i ↦ ?_⟩
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨hW.1, hW.2.1 ▸ one_ne_zero⟩
    · exact ⟨hU.1, hU.2.1 ▸ by norm_num⟩
  · fin_cases i
    · exact ⟨example2WitnessW, by simp, hW.2.2 0 (by simp)⟩
    · exact ⟨example2WitnessW, by simp, hW.2.2 1 (by simp)⟩
    · exact ⟨example2WitnessW, by simp, hW.2.2 2 (by simp)⟩
    · exact ⟨example2WitnessW, by simp, hW.2.2 3 (by simp)⟩
    · exact ⟨example2WitnessU, by simp, hU.2.2⟩

/-- Upper bound $p(G) \le 2$ on the $P$-vertex covering number of `example2Graph`. -/
theorem example2Graph_pVertexCoverNumber_le_two :
    pVertexCoverNumber example2Graph ≤ 2 := by
  calc
    pVertexCoverNumber example2Graph
        ≤ ({example2WitnessW, example2WitnessU} : Finset (Matrix (Fin 5) (Fin 5) ℝ)).card :=
      pVertexCoverNumber_le_card_of_isPVertexCover example2_isPVertexCover
    _ ≤ 2 := by exact_mod_cast Finset.card_le_two

/-! #### Sharpness: failure of property $(P)$ and exact identity $p(G) = 2$ -/

/-- The five-vertex graph `example2Graph` does not satisfy property $(P)$: no single symmetric
matrix with support graph `example2Graph` can make all five vertices $P$-vertices
simultaneously. -/
theorem example2Graph_not_hasPropertyP : ¬ HasPropertyP example2Graph := by
  rw [hasPropertyP_iff_exists_nonsingular]
  rintro ⟨A, hAG, hdet, hPV⟩
  obtain ⟨hSymm, hoff⟩ := mem_symmMatrixSet_iff_forall_offDiag.mp hAG
  have hmin : ∀ i : Fin 5, (deleteVertex A i).det = 0 := fun i ↦
    (isPVertex_iff_det_deleteVertex_eq_zero hSymm hdet i).mp (hPV i)
  have h02 : A 0 2 = 0 := not_ne_iff.mp ((hoff 0 2 (by decide)).not.mpr (by decide))
  have h03 : A 0 3 = 0 := not_ne_iff.mp ((hoff 0 3 (by decide)).not.mpr (by decide))
  have h04 : A 0 4 = 0 := not_ne_iff.mp ((hoff 0 4 (by decide)).not.mpr (by decide))
  have h13 : A 1 3 = 0 := not_ne_iff.mp ((hoff 1 3 (by decide)).not.mpr (by decide))
  have h34 : A 3 4 = 0 := not_ne_iff.mp ((hoff 3 4 (by decide)).not.mpr (by decide))
  have h20 : A 2 0 = 0 := (hSymm.apply 0 2).trans h02
  have h30 : A 3 0 = 0 := (hSymm.apply 0 3).trans h03
  have h40 : A 4 0 = 0 := (hSymm.apply 0 4).trans h04
  have h31 : A 3 1 = 0 := (hSymm.apply 1 3).trans h13
  have h43 : A 4 3 = 0 := (hSymm.apply 3 4).trans h34
  have h10 : A 1 0 = A 0 1 := hSymm.apply 0 1
  have h21 : A 2 1 = A 1 2 := hSymm.apply 1 2
  have h32 : A 3 2 = A 2 3 := hSymm.apply 2 3
  have h41 : A 4 1 = A 1 4 := hSymm.apply 1 4
  have h42 : A 4 2 = A 2 4 := hSymm.apply 2 4
  have h01_ne : A 0 1 ≠ 0 := (hoff 0 1 (by decide)).mpr (by decide)
  have h23_ne : A 2 3 ≠ 0 := (hoff 2 3 (by decide)).mpr (by decide)
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => A 0 0 | 0, 1 => A 0 1
      | 1, 0 => A 0 1 | 1, 1 => A 1 1 | 1, 2 => A 1 2 | 1, 4 => A 1 4
      | 2, 1 => A 1 2 | 2, 2 => A 2 2 | 2, 3 => A 2 3 | 2, 4 => A 2 4
      | 3, 2 => A 2 3 | 3, 3 => A 3 3
      | 4, 1 => A 1 4 | 4, 2 => A 2 4 | 4, 4 => A 4 4
      | _, _ => 0
  have hAB : A = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [B, Matrix.of_apply, Fin.isValue]
    all_goals
      first
      | rfl
      | exact h02 | exact h03 | exact h04 | exact h13 | exact h34
      | exact h20 | exact h30 | exact h40 | exact h31 | exact h43
      | exact h10 | exact h21 | exact h32 | exact h41 | exact h42
  have hid0 :
      A 0 0 * B.det =
        (A 0 0) ^ 2 * (deleteVertex B 0).det - (A 0 1) ^ 2 * (deleteVertex B 1).det := by
    rw [det_deleteVertex_fin B 0, det_deleteVertex_fin B 1, det_fin_five]
    simp [det_fin_four, B]
    ring
  have h00 : A 0 0 = 0 := by
    rw [← hAB, hmin 0, hmin 1, mul_zero, mul_zero, sub_zero, mul_eq_zero] at hid0
    exact hid0.resolve_right hdet
  have hid3 :
      A 3 3 * B.det =
        (A 3 3) ^ 2 * (deleteVertex B 3).det - (A 2 3) ^ 2 * (deleteVertex B 2).det := by
    rw [det_deleteVertex_fin B 3, det_deleteVertex_fin B 2, det_fin_five]
    simp [det_fin_four, B]
    ring
  have h33 : A 3 3 = 0 := by
    rw [← hAB, hmin 3, hmin 2, mul_zero, mul_zero, sub_zero, mul_eq_zero] at hid3
    exact hid3.resolve_right hdet
  have hdet4 : (deleteVertex B 4).det = (A 0 1) ^ 2 * (A 2 3) ^ 2 := by
    rw [det_deleteVertex_fin B 4]
    simp [det_fin_four, B, h00, h33]
    ring
  have hne4 : (deleteVertex A 4).det ≠ 0 := by
    rw [hAB, hdet4]
    exact mul_ne_zero (pow_ne_zero 2 h01_ne) (pow_ne_zero 2 h23_ne)
  exact hne4 (hmin 4)

/-- Exact $P$-vertex covering number of `example2Graph`: $p(G) = 2$. -/
theorem example2Graph_pVertexCoverNumber : pVertexCoverNumber example2Graph = 2 := by
  have hle : pVertexCoverNumber example2Graph ≤ (2 : ℕ) := example2Graph_pVertexCoverNumber_le_two
  have h1le : ((1 : ℕ) : ℕ∞) ≤ pVertexCoverNumber example2Graph := by
    simpa using one_le_pVertexCoverNumber example2Graph
  have hne1 : pVertexCoverNumber example2Graph ≠ 1 := fun h1 ↦
    example2Graph_not_hasPropertyP ((pVertexCoverNumber_eq_one_iff_hasPropertyP _).mp h1)
  have hne_top : pVertexCoverNumber example2Graph ≠ ⊤ :=
    (hle.trans_lt (ENat.natCast_lt_top 2)).ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk] at hle h1le hne1 ⊢
  have hk_le : k ≤ 2 := Nat.cast_le.mp hle
  have hk_ge : 1 ≤ k := Nat.cast_le.mp h1le
  have hk_ne : k ≠ 1 := fun h ↦ hne1 (by simp [h])
  have hk_eq : k = 2 := by lia
  simp [hk_eq]

end Papers.arxiv_2608_02107
