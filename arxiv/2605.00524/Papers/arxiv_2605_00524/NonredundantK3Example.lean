module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Stan van Hoesel, Valentin
   Michaux, "Optimization and complexity of inertia-type bounds on the independence and
   chromatic numbers of graph powers", arXiv:2605.00524, https://arxiv.org/abs/2605.00524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import Mathlib.Analysis.Convex.Extreme

/-!
# Nonredundant Cubic Closed-Walk Constraints on a 7-Vertex Graph (`arXiv:2605.00524v3`)

This module formalizes an explicit $7$-vertex witness illustrating the $k = 3$ nonredundancy remark
in Section 3.3 of Aida Abiad, Stan van Hoesel, and Valentin Michaux, *Optimization and complexity of
inertia-type bounds on the independence and chromatic numbers of graph powers*
(`arXiv:2605.00524v3`).

For $k = 2$, only the extremal degrees $\min_v d(v)$ and $\max_v d(v)$ yield nonredundant
closed-walk constraints $a_0 + d(v)\,a_2 \ge 0$. For $k = 3$, the closed-walk diagonal entries of a
real cubic polynomial $p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3$ evaluated at the adjacency matrix
$A_G$ take the form
$$(p(A_G))_{vv} = a_0 + d(v)\,a_2 + 2t(v)\,a_3,$$
where $d(v)$ is the degree of $v$ and $t(v)$ is the number of triangles containing $v$. On the
$7$-vertex, $10$-edge graph `nonredundantK3Graph`, vertices $0, \dots, 5$ realize six distinct
pairs $(d(v), 2t(v))$ forming the vertices of a convex hexagon in $\mathbb{R}^2$ (while vertex $6$
duplicates vertex $0$). Consequently, all $n - 1 = 6$ distinct closed-walk constraints are
nonredundant.

## Main declarations

* **7-vertex example graph**: `nonredundantK3Graph`, `instDecidableRelNonredundantK3GraphAdj`,
  `nonredundantK3Graph_adj`, `nonredundantK3Graph_edgeFinset`,
  `nonredundantK3Graph_card_edgeFinset`.
* **Exact closed-walk invariants**: `nonredundantK3Graph_degree`,
  `nonredundantK3Graph_card_trianglesAt`, `nonredundantK3Graph_adjMatrix_sq_cube_apply_self`,
  `nonredundantK3Graph_walkCounts_six_eq_zero`.
* **Cubic closed-walk diagonal formula**: `nonredundantK3Graph_aeval_cubic_apply_self`,
  `nonredundantK3Graph_aeval_apply_self_of_natDegree_le_three`.
* **Convex-hexagon non-redundancy**: `nonredundantK3Points`, `nonredundantK3Points_card`,
  `nonredundantK3Graph_image_walkPair`, `nonredundantK3Graph_halfspace_nonredundant`,
  `nonredundantK3Graph_constraints_nonredundant`,
  `nonredundantK3Points_subset_extremePoints_convexHull`,
  `nonredundantK3Points_notMem_convexHull_erase`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`), Section 3.3 ($k = 3$ nonredundancy remark):
  - 7-vertex graph $G$ on $\{0, \dots, 6\}$ (`Fin 7`): `nonredundantK3Graph`,
    `instDecidableRelNonredundantK3GraphAdj`, `nonredundantK3Graph_adj`,
    `nonredundantK3Graph_edgeFinset`, `nonredundantK3Graph_card_edgeFinset`.
  - Cubic closed-walk diagonal formula $(p(A_G))_{vv} = a_0 + d(v)\,a_2 + 2t(v)\,a_3$:
    `nonredundantK3Graph_aeval_cubic_apply_self`,
    `nonredundantK3Graph_aeval_apply_self_of_natDegree_le_three`.
  - Table of pairs $(d(v), 2t(v))$: `nonredundantK3Graph_degree`,
    `nonredundantK3Graph_card_trianglesAt`, `nonredundantK3Graph_adjMatrix_sq_cube_apply_self`,
    `nonredundantK3Graph_walkCounts_six_eq_zero`.
  - Six distinct constraints, convex hexagon, and non-redundancy: `nonredundantK3Points`,
    `nonredundantK3Points_card`, `nonredundantK3Graph_image_walkPair`,
    `nonredundantK3Graph_halfspace_nonredundant`, `nonredundantK3Graph_constraints_nonredundant`,
    `nonredundantK3Points_subset_extremePoints_convexHull`,
    `nonredundantK3Points_notMem_convexHull_erase`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. The 7-Vertex Example Graph -/

/-- The $7$-vertex simple graph on `Fin 7` (0-indexed vertices $0, \dots, 6$ corresponding to
$\{1, \dots, 7\}$) with edge set
$\{\{0,1\}, \{0,5\}, \{1,2\}, \{1,4\}, \{1,6\}, \{2,3\}, \{2,4\}, \{3,4\}, \{4,5\}, \{5,6\}\}$. -/
def nonredundantK3Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u == 0 && (v == 1 || v == 5)) ||
     (u == 1 && (v == 0 || v == 2 || v == 4 || v == 6)) ||
     (u == 2 && (v == 1 || v == 3 || v == 4)) ||
     (u == 3 && (v == 2 || v == 4)) ||
     (u == 4 && (v == 1 || v == 2 || v == 3 || v == 5)) ||
     (u == 5 && (v == 0 || v == 4 || v == 6)) ||
     (u == 6 && (v == 1 || v == 5))) = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

/-- Computable decidability of adjacency for `nonredundantK3Graph`. -/
instance instDecidableRelNonredundantK3GraphAdj :
    DecidableRel nonredundantK3Graph.Adj :=
  fun _ _ ↦ Bool.decEq _ true

/-- Adjacency characterization of `nonredundantK3Graph` in terms of unordered pairs. -/
theorem nonredundantK3Graph_adj (u v : Fin 7) :
    nonredundantK3Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 5), s(1, 2), s(1, 4), s(1, 6),
        s(2, 3), s(2, 4), s(3, 4), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7))) := by
  fin_cases u <;> fin_cases v <;>
    simp [nonredundantK3Graph]

/-- Exact edge finset of `nonredundantK3Graph`. -/
theorem nonredundantK3Graph_edgeFinset :
    nonredundantK3Graph.edgeFinset =
      ({s(0, 1), s(0, 5), s(1, 2), s(1, 4), s(1, 6),
        s(2, 3), s(2, 4), s(3, 4), s(4, 5), s(5, 6)} : Finset (Sym2 (Fin 7))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, nonredundantK3Graph_adj]

/-- `nonredundantK3Graph` has exactly $10$ edges. -/
theorem nonredundantK3Graph_card_edgeFinset :
    nonredundantK3Graph.edgeFinset.card = 10 := by
  rw [nonredundantK3Graph_edgeFinset]
  decide

/-! ### 2. Degrees, Local Triangles, and Adjacency-Power Diagonals -/

/-- Exact vertex degrees $d(v)$ of `nonredundantK3Graph`:
$(2, 4, 3, 2, 4, 3, 2)$ for vertices $0, \dots, 6$. -/
theorem nonredundantK3Graph_degree (v : Fin 7) :
    nonredundantK3Graph.degree v =
      match v with
      | 0 => 2
      | 1 => 4
      | 2 => 3
      | 3 => 2
      | 4 => 4
      | 5 => 3
      | 6 => 2 := by
  fin_cases v <;> decide

/-- Exact local triangle counts $t(v) = |G.\mathrm{trianglesAt}\;v|$ of
`nonredundantK3Graph`: $(0, 1, 2, 1, 2, 0, 0)$ for vertices $0, \dots, 6$. -/
theorem nonredundantK3Graph_card_trianglesAt (v : Fin 7) :
    (nonredundantK3Graph.trianglesAt v).card =
      match v with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 1
      | 4 => 2
      | 5 => 0
      | 6 => 0 := by
  fin_cases v <;> decide

/-- Exact pairs $((A^2)_{vv}, (A^3)_{vv}) = (d(v), 2t(v))$ for every vertex $v$ of
`nonredundantK3Graph`. -/
theorem nonredundantK3Graph_adjMatrix_sq_cube_apply_self (v : Fin 7) :
    (((nonredundantK3Graph.adjMatrix ℝ) ^ 2) v v,
        ((nonredundantK3Graph.adjMatrix ℝ) ^ 3) v v) =
      match v with
      | 0 => (2, 0)
      | 1 => (4, 2)
      | 2 => (3, 4)
      | 3 => (2, 2)
      | 4 => (4, 4)
      | 5 => (3, 0)
      | 6 => (2, 0) := by
  rw [adjMatrix_sq_apply_self, adjMatrix_cube_apply_self,
    nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]
  fin_cases v <;> norm_num

/-- Vertex $6$ (1-indexed vertex $7$) has the same degree and triangle count as vertex $0$
(1-indexed vertex $1$), namely $(d, t) = (2, 0)$. -/
theorem nonredundantK3Graph_walkCounts_six_eq_zero :
    (nonredundantK3Graph.degree 6, (nonredundantK3Graph.trianglesAt 6).card) =
      (nonredundantK3Graph.degree 0, (nonredundantK3Graph.trianglesAt 0).card) := by
  rw [nonredundantK3Graph_degree, nonredundantK3Graph_degree,
    nonredundantK3Graph_card_trianglesAt, nonredundantK3Graph_card_trianglesAt]

/-! ### 3. Cubic Closed-Walk Diagonal Formula -/

/-- Closed-walk diagonal entry formula for an explicit real cubic polynomial
$p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3$ evaluated at the adjacency matrix of
`nonredundantK3Graph`. -/
theorem nonredundantK3Graph_aeval_cubic_apply_self (a₀ a₁ a₂ a₃ : ℝ) (v : Fin 7) :
    (Polynomial.aeval (nonredundantK3Graph.adjMatrix ℝ)
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
          Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3)) v v =
      a₀ + (nonredundantK3Graph.degree v : ℝ) * a₂ +
        2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ) * a₃ := by
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    adjMatrix_apply_self, mul_zero, add_zero, adjMatrix_sq_apply_self,
    adjMatrix_cube_apply_self]
  ring

private lemma eq_cubic_of_natDegree_le_three {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 := by
  have hp_eq : p = Polynomial.C (p.coeff 0) * Polynomial.X ^ 0 +
      Polynomial.C (p.coeff 1) * Polynomial.X ^ 1 +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    rcases le_or_gt n 3 with hn | hn
    · interval_cases n <;> simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn)]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn2 : n ≠ 2 := by omega
      have hn3 : n ≠ 3 := by omega
      simp [hn0, hn1, hn2, hn3]
  simpa only [pow_zero, mul_one, pow_one] using hp_eq

/-- Closed-walk diagonal entry formula for any real polynomial $p$ of degree at most $3$
evaluated at the adjacency matrix of `nonredundantK3Graph`. -/
theorem nonredundantK3Graph_aeval_apply_self_of_natDegree_le_three {p : ℝ[X]}
    (hp : p.natDegree ≤ 3) (v : Fin 7) :
    (Polynomial.aeval (nonredundantK3Graph.adjMatrix ℝ) p) v v =
      p.coeff 0 + (nonredundantK3Graph.degree v : ℝ) * p.coeff 2 +
        2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ) * p.coeff 3 := by
  conv_lhs => rw [eq_cubic_of_natDegree_le_three hp]
  exact nonredundantK3Graph_aeval_cubic_apply_self
    (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) v

/-! ### 4. Convex-Hexagon Non-Redundancy of the Six Distinct Constraints -/

private def separatingCoeffs (v : Fin 7) : ℝ × ℝ × ℝ :=
  match v with
  | 0 => (-5, 2, 2)
  | 1 => (19, -6, 2)
  | 2 => (1, 2, -2)
  | 3 => (-9, 6, -2)
  | 4 => (15, -2, -2)
  | 5 => (5, -2, 4)
  | 6 => (-5, 2, 2)

private lemma separatingCoeffs_spec (v : Fin 7) :
    let (a₀, a₂, a₃) := separatingCoeffs v
    a₀ + (nonredundantK3Graph.degree v : ℝ) * a₂ +
        2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ) * a₃ = -1 ∧
      ∀ w : Fin 7,
        (nonredundantK3Graph.degree w, (nonredundantK3Graph.trianglesAt w).card) ≠
          (nonredundantK3Graph.degree v, (nonredundantK3Graph.trianglesAt v).card) →
        1 ≤ a₀ + (nonredundantK3Graph.degree w : ℝ) * a₂ +
          2 * ((nonredundantK3Graph.trianglesAt w).card : ℝ) * a₃ := by
  rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]
  fin_cases v <;>
    refine ⟨by dsimp only; norm_num [separatingCoeffs], fun w hw ↦ ?_⟩ <;>
    · rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt] at hw ⊢
      fin_cases w <;> dsimp only at hw ⊢ <;>
        first
        | exact (hw (by decide)).elim
        | norm_num [separatingCoeffs]

/-- Explicit $(a_0, a_2, a_3)$ halfspace separation: none of the six distinct closed-walk
inequalities $a_0 + d(v)\,a_2 + 2t(v)\,a_3 \ge 0$ for $v \in \{0, 1, 2, 3, 4, 5\}$ is implied by
the other five. -/
theorem nonredundantK3Graph_halfspace_nonredundant :
    ∀ v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)),
      ∃ a₀ a₂ a₃ : ℝ,
        a₀ + (nonredundantK3Graph.degree v : ℝ) * a₂ +
            2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ) * a₃ < 0 ∧
          ∀ w : Fin 7,
            (nonredundantK3Graph.degree w, (nonredundantK3Graph.trianglesAt w).card) ≠
              (nonredundantK3Graph.degree v, (nonredundantK3Graph.trianglesAt v).card) →
            0 ≤ a₀ + (nonredundantK3Graph.degree w : ℝ) * a₂ +
              2 * ((nonredundantK3Graph.trianglesAt w).card : ℝ) * a₃ := by
  intro v _
  obtain ⟨hv, hw⟩ := separatingCoeffs_spec v
  refine ⟨(separatingCoeffs v).1, (separatingCoeffs v).2.1, (separatingCoeffs v).2.2, ?_, ?_⟩
  · dsimp only [separatingCoeffs]; linarith
  · intro w hne; dsimp only [separatingCoeffs]; linarith [hw w hne]

/-- Non-redundancy of all six distinct cubic closed-walk constraints on
`nonredundantK3Graph`: for each $v \in \{0, 1, 2, 3, 4, 5\}$, there exists a real polynomial $p$
of degree at most $3$ with $(p(A_G))_{vv} < 0$ while $(p(A_G))_{ww} \ge 0$ for every vertex $w$
having a distinct $(d(w), t(w))$ pair. -/
theorem nonredundantK3Graph_constraints_nonredundant :
    ∀ v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)),
      ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
        (Polynomial.aeval (nonredundantK3Graph.adjMatrix ℝ) p) v v < 0 ∧
        ∀ w : Fin 7,
          (nonredundantK3Graph.degree w, (nonredundantK3Graph.trianglesAt w).card) ≠
            (nonredundantK3Graph.degree v, (nonredundantK3Graph.trianglesAt v).card) →
          0 ≤ (Polynomial.aeval (nonredundantK3Graph.adjMatrix ℝ) p) w w := by
  intro v hv
  obtain ⟨a₀, a₂, a₃, hlt, hge⟩ := nonredundantK3Graph_halfspace_nonredundant v hv
  let p : ℝ[X] :=
    Polynomial.C a₀ + Polynomial.C 0 * Polynomial.X +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3
  have hp_deg : p.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  refine ⟨p, hp_deg, ?_, ?_⟩
  · rw [nonredundantK3Graph_aeval_cubic_apply_self]
    exact hlt
  · intro w hne
    rw [nonredundantK3Graph_aeval_cubic_apply_self]
    exact hge w hne

/-- The six distinct $(d(v), 2t(v))$ points in $\mathbb{R}^2$ forming the vertices of a convex
hexagon: $(2,0), (3,0), (4,2), (4,4), (3,4), (2,2)$. -/
noncomputable def nonredundantK3Points : Finset (ℝ × ℝ) :=
  {(2, 0), (3, 0), (4, 2), (4, 4), (3, 4), (2, 2)}

/-- `nonredundantK3Points` consists of $6 = n - 1$ distinct points. -/
theorem nonredundantK3Points_card :
    nonredundantK3Points.card = 6 := by
  rw [nonredundantK3Points,
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_singleton]

/-- The image of all $7$ vertices under $v \mapsto (d(v), 2t(v))$ equals the $6$-element set
`nonredundantK3Points`. -/
theorem nonredundantK3Graph_image_walkPair :
    (Finset.univ : Finset (Fin 7)).image (fun v ↦
        ((nonredundantK3Graph.degree v : ℝ),
          2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ))) =
      nonredundantK3Points := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, nonredundantK3Points,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  simp_rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]
  constructor
  · rintro ⟨v, hv⟩
    fin_cases v <;> (rcases hv with ⟨rfl, rfl⟩; norm_num)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩

private lemma exists_separating_functional_of_mem_nonredundantK3Points {q : ℝ × ℝ}
    (hq : q ∈ nonredundantK3Points) :
    ∃ a₀ a₂ a₃ : ℝ,
      a₀ + q.1 * a₂ + q.2 * a₃ = -1 ∧
      ∀ r ∈ nonredundantK3Points, r ≠ q → 1 ≤ a₀ + r.1 * a₂ + r.2 * a₃ := by
  have hmem : ∃ v : Fin 7,
      ((nonredundantK3Graph.degree v : ℝ),
        2 * ((nonredundantK3Graph.trianglesAt v).card : ℝ)) = q := by
    simp only [nonredundantK3Points, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨5, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨1, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨4, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨2, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨3, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
  obtain ⟨v, rfl⟩ := hmem
  obtain ⟨hv, hw⟩ := separatingCoeffs_spec v
  refine ⟨(separatingCoeffs v).1, (separatingCoeffs v).2.1, (separatingCoeffs v).2.2, hv, ?_⟩
  intro r hr hne
  simp only [nonredundantK3Points, Finset.mem_insert, Finset.mem_singleton] at hr
  have hw_ex : ∃ w : Fin 7,
      ((nonredundantK3Graph.degree w : ℝ),
        2 * ((nonredundantK3Graph.trianglesAt w).card : ℝ)) = r := by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨5, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨1, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨4, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨2, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
    · exact ⟨3, by rw [nonredundantK3Graph_degree, nonredundantK3Graph_card_trianglesAt]; norm_num⟩
  obtain ⟨w, rfl⟩ := hw_ex
  apply hw w
  intro heq
  apply hne
  have hd : nonredundantK3Graph.degree w = nonredundantK3Graph.degree v := congrArg Prod.fst heq
  have ht : (nonredundantK3Graph.trianglesAt w).card = (nonredundantK3Graph.trianglesAt v).card :=
    congrArg Prod.snd heq
  rw [hd, ht]

private lemma linearFunctional_sum_smul (a₀ a₂ a₃ : ℝ) (s : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (hw₁ : ∑ y ∈ s, w y = 1) :
    a₀ + (∑ y ∈ s, w y • y).1 * a₂ + (∑ y ∈ s, w y • y).2 * a₃ =
      ∑ y ∈ s, w y * (a₀ + y.1 * a₂ + y.2 * a₃) := by
  have hfst : (∑ y ∈ s, w y • y).1 = ∑ y ∈ s, w y * y.1 := by simp [Prod.fst_sum]
  have hsnd : (∑ y ∈ s, w y • y).2 = ∑ y ∈ s, w y * y.2 := by simp [Prod.snd_sum]
  rw [hfst, hsnd]
  calc
    a₀ + (∑ y ∈ s, w y * y.1) * a₂ + (∑ y ∈ s, w y * y.2) * a₃
      = (∑ y ∈ s, w y) * a₀ + (∑ y ∈ s, w y * y.1 * a₂) + ∑ y ∈ s, w y * y.2 * a₃ := by
        rw [hw₁, one_mul, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ y ∈ s, (w y * a₀ + w y * y.1 * a₂ + w y * y.2 * a₃) := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    _ = ∑ y ∈ s, w y * (a₀ + y.1 * a₂ + y.2 * a₃) := by
        refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Each of the six points of `nonredundantK3Points` lies outside the convex hull of the
remaining five points. -/
theorem nonredundantK3Points_notMem_convexHull_erase {q : ℝ × ℝ}
    (hq : q ∈ nonredundantK3Points) :
    q ∉ convexHull ℝ ((nonredundantK3Points.erase q : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  obtain ⟨a₀, a₂, a₃, hq_eq, hr_ge⟩ := exists_separating_functional_of_mem_nonredundantK3Points hq
  intro hmem
  rw [Finset.mem_convexHull'] at hmem
  obtain ⟨w, hw₀, hw₁, hsum⟩ := hmem
  let L : ℝ × ℝ → ℝ := fun z ↦ a₀ + z.1 * a₂ + z.2 * a₃
  have hL_sum : L (∑ y ∈ nonredundantK3Points.erase q, w y • y) =
      ∑ y ∈ nonredundantK3Points.erase q, w y * L y :=
    linearFunctional_sum_smul a₀ a₂ a₃ _ w hw₁
  have hge_one : 1 ≤ L q := by
    rw [← hsum, hL_sum]
    calc
      (1 : ℝ) = ∑ y ∈ nonredundantK3Points.erase q, w y * 1 := by simp [hw₁]
      _ ≤ ∑ y ∈ nonredundantK3Points.erase q, w y * L y := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy' := Finset.mem_erase.mp hy
          exact mul_le_mul_of_nonneg_left (hr_ge y hy'.2 hy'.1) (hw₀ y hy)
  have hL_q : L q = -1 := hq_eq
  linarith

/-- Every point of `nonredundantK3Points` is an extreme point (vertex) of its convex hull, proving
that the six points form the vertices of a convex hexagon. -/
theorem nonredundantK3Points_subset_extremePoints_convexHull :
    (nonredundantK3Points : Set (ℝ × ℝ)) ⊆
      (convexHull ℝ (nonredundantK3Points : Set (ℝ × ℝ))).extremePoints ℝ := by
  intro q hq
  refine ⟨subset_convexHull ℝ _ hq, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
  obtain ⟨a₀, a₂, a₃, hq_eq, hr_ge⟩ := exists_separating_functional_of_mem_nonredundantK3Points hq
  let L : ℝ × ℝ → ℝ := fun z ↦ a₀ + z.1 * a₂ + z.2 * a₃
  have hL_hull : ∀ z ∈ convexHull ℝ (nonredundantK3Points : Set (ℝ × ℝ)), -1 ≤ L z := by
    intro z hz
    rw [Finset.mem_convexHull'] at hz
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hz
    dsimp only [L]
    rw [linearFunctional_sum_smul a₀ a₂ a₃ _ w hw₁]
    calc
      (-1 : ℝ) = ∑ y ∈ nonredundantK3Points, w y * (-1) := by
          rw [← Finset.sum_mul, hw₁, one_mul]
      _ ≤ ∑ y ∈ nonredundantK3Points, w y * L y := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy_ge : -1 ≤ L y := by
            by_cases hyq : y = q
            · subst hyq; exact le_of_eq hq_eq.symm
            · exact (by norm_num : (-1 : ℝ) ≤ 1).trans (hr_ge y hy hyq)
          exact mul_le_mul_of_nonneg_left hy_ge (hw₀ y hy)
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  have hL_comb : a * L x₁ + b * L x₂ = L q := by
    have h1 : (a • x₁ + b • x₂).1 = q.1 := congrArg Prod.fst hcomb
    have h2 : (a • x₁ + b • x₂).2 = q.2 := congrArg Prod.snd hcomb
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    simp only [L, ← h1, ← h2]
    linear_combination (a₀ * hab)
  have hLx₁_eq : L x₁ = -1 := by
    have h1 := hL_hull x₁ hx₁
    have h2 := hL_hull x₂ hx₂
    have hL_q : L q = -1 := hq_eq
    refine le_antisymm ?_ h1
    by_contra! hgt
    nlinarith
  rw [Finset.mem_convexHull'] at hx₁
  obtain ⟨w, hw₀, hw₁, hx₁_eq⟩ := hx₁
  have hL_sum : L (∑ y ∈ nonredundantK3Points, w y • y) =
      ∑ y ∈ nonredundantK3Points, w y * L y :=
    linearFunctional_sum_smul a₀ a₂ a₃ _ w hw₁
  have hw_erase_zero : ∀ y ∈ nonredundantK3Points.erase q, w y = 0 := by
    have hsplit : ∑ y ∈ nonredundantK3Points, w y * L y =
        w q * L q + ∑ y ∈ nonredundantK3Points.erase q, w y * L y := by
      rw [← Finset.add_sum_erase _ _ hq]
    have hsum_split : ∑ y ∈ nonredundantK3Points, w y =
        w q + ∑ y ∈ nonredundantK3Points.erase q, w y := by
      rw [← Finset.add_sum_erase _ _ hq]
    have hge_rest : ∑ y ∈ nonredundantK3Points.erase q, w y ≤
        ∑ y ∈ nonredundantK3Points.erase q, w y * L y := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hy' := Finset.mem_erase.mp hy
      have hy_ge := hr_ge y hy'.2 hy'.1
      simpa using mul_le_mul_of_nonneg_left hy_ge (hw₀ y hy'.2)
    have hL_val : ∑ y ∈ nonredundantK3Points, w y * L y = -1 := by
      rw [← hL_sum, hx₁_eq, hLx₁_eq]
    have hrest_le_zero : ∑ y ∈ nonredundantK3Points.erase q, w y ≤ 0 := by
      have hLq_neg : L q = -1 := hq_eq
      rw [hLq_neg] at hsplit
      linarith
    have hrest_nonneg : 0 ≤ ∑ y ∈ nonredundantK3Points.erase q, w y :=
      Finset.sum_nonneg fun y hy ↦ hw₀ y (Finset.erase_subset _ _ hy)
    have hrest_eq_zero : ∑ y ∈ nonredundantK3Points.erase q, w y = 0 :=
      le_antisymm hrest_le_zero hrest_nonneg
    exact fun y hy ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun z hz ↦ hw₀ z (Finset.erase_subset _ _ hz))).mp
        hrest_eq_zero y hy
  have hwq : w q = 1 := by
    have hsum_split : ∑ y ∈ nonredundantK3Points, w y =
        w q + ∑ y ∈ nonredundantK3Points.erase q, w y := by
      rw [← Finset.add_sum_erase _ _ hq]
    have hrest_zero : ∑ y ∈ nonredundantK3Points.erase q, w y = 0 :=
      Finset.sum_eq_zero hw_erase_zero
    linarith
  rw [← hx₁_eq, ← Finset.add_sum_erase _ _ hq]
  have hsum_zero : ∑ y ∈ nonredundantK3Points.erase q, w y • y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by rw [hw_erase_zero y hy, zero_smul]
  rw [hsum_zero, add_zero, hwq, one_smul]

end Papers.arxiv_2605_00524
