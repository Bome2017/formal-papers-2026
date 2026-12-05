module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Papers.arxiv_2608_22290.PolytopeReduction

/-!
# Non-Total Unimodularity of $Q(C_3)$ and Joint Non-Vacuity Witness (Section 3)

Formalizes Section 3 of Guo and Jerrum (`arXiv:2608.22290`, p. 5):

* Constructs the 3-cycle $C_3$ (`c3Graph`) and its 6-dimensional 0/1 polytope $Q(C_3)$
  (`homPolytopeInput c3Graph`), proving both that $Q(C_3)$ satisfies the promise
  `ZeroOnePolytopePromise` with exactly `30` vertices (`polytopeVertexCount_c3Graph`) and that the
  defining rational constraint matrix $A$ of $Q(C_3)$ is **not** totally unimodular
  (`not_isTotallyUnimodular_c3Polytope`), witnessed by the $3 \times 3$ edge submatrix
  $-\begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$ of determinant `2`.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity

/-- The 3-cycle $C_3$ on vertex set $\{0, 1, 2\}$ (`arXiv:2608.22290`, Section 3). -/
@[expose] def c3Graph : Graph where
  vertices := [0, 1, 2]
  edges := [(0, 1), (0, 2), (1, 2)]

/-- $Q(C_3)$ is a bounded 0/1 polytope (`homPolytopeInput c3Graph ∈ ZeroOnePolytopePromise`). -/
theorem c3Polytope_mem_promise : homPolytopeInput c3Graph ∈ ZeroOnePolytopePromise :=
  homPolytopeInput_mem_promise c3Graph

/-- Concrete non-degenerate vertex-count witness: $Q(C_3)$ has exactly `30` extreme points
($27$ homomorphisms into the reflexive triangle $\{10, 01, 11\}$ plus $3$ mapping one vertex of
$C_3$ to $00$ and the other two to $11$). -/
theorem polytopeVertexCount_c3Graph :
    polytopeVertexCount (homPolytopeInput c3Graph) = 30 := by
  rw [polytopeVertexCount_homPolytopeInput, h4Graph.homCount_eq_card_filter]
  decide

private lemma c3Graph_distinctVertices : c3Graph.distinctVertices = [0, 1, 2] := by
  decide

private lemma c3Polytope_m_eq : (homPolytopeInput c3Graph).m = 15 := by
  decide

private lemma c3Polytope_n_eq : (homPolytopeInput c3Graph).n = 6 := by
  decide

/-- The $3 \times 3$ submatrix of $(Q(C_3)).A$ at edge rows `12, 13, 14` and columns `0, 2, 4`
equals $-\begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$ and has determinant
`2` (`arXiv:2608.22290`, Section 3, p. 5). -/
theorem det_c3EdgeSubmatrix_eq_two :
    let S := homPolytopeInput c3Graph
    let rowIdx : Fin 3 → Fin S.m :=
      ![⟨12, by rw [c3Polytope_m_eq]; omega⟩,
        ⟨13, by rw [c3Polytope_m_eq]; omega⟩,
        ⟨14, by rw [c3Polytope_m_eq]; omega⟩]
    let colIdx : Fin 3 → Fin S.n :=
      ![⟨0, by rw [c3Polytope_n_eq]; omega⟩,
        ⟨2, by rw [c3Polytope_n_eq]; omega⟩,
        ⟨4, by rw [c3Polytope_n_eq]; omega⟩]
    (S.A.submatrix rowIdx colIdx).det = 2 := by
  intro S rowIdx colIdx
  have hsub : S.A.submatrix rowIdx colIdx =
      !![(-1 : ℚ), -1, 0; -1, 0, -1; 0, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hsub, Matrix.det_fin_three]
  norm_num

/-- **Non-Total Unimodularity of $Q(C_3)$** (`arXiv:2608.22290`, Section 3, p. 5): the defining
constraint matrix $A$ of $Q(C_3)$ in $A y \le b$ is not totally unimodular. -/
theorem not_isTotallyUnimodular_c3Polytope :
    ¬ (homPolytopeInput c3Graph).A.IsTotallyUnimodular := by
  intro hTU
  rw [Matrix.isTotallyUnimodular_iff] at hTU
  let S := homPolytopeInput c3Graph
  let rowIdx : Fin 3 → Fin S.m :=
    ![⟨12, by rw [c3Polytope_m_eq]; omega⟩,
      ⟨13, by rw [c3Polytope_m_eq]; omega⟩,
      ⟨14, by rw [c3Polytope_m_eq]; omega⟩]
  let colIdx : Fin 3 → Fin S.n :=
    ![⟨0, by rw [c3Polytope_n_eq]; omega⟩,
      ⟨2, by rw [c3Polytope_n_eq]; omega⟩,
      ⟨4, by rw [c3Polytope_n_eq]; omega⟩]
  obtain ⟨s, hs⟩ := hTU 3 rowIdx colIdx
  rw [det_c3EdgeSubmatrix_eq_two] at hs
  cases s <;> norm_num at hs

end Papers.arxiv_2608_22290
