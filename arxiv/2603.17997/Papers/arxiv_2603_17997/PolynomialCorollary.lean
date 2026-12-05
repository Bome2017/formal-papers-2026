module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997, https://arxiv.org/abs/2603.17997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2603_17997.MainTheorem

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Polynomial Corollary of Ehrenborg's Ferrers Bound

Formalizes the polynomial extension of Ehrenborg's bound for bipartite graphs (`arXiv:2603.17997`,
Section 1), proving that for any bipartite graph `G` with parts `(X, Y)` covering `Finset.univ` and
any nonnegative vertex weights `z : V → ℝ`,
`P_G(z) * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤ ∏ v, ∑ u ∈ N_G(v), z u`,
where `P_G(z) = ∑ T, ∏ v, z v ^ (deg_T(v) - 1)` sums over all spanning trees `T` of `G`.

The proof proceeds via:
1. Vertex-blowup graphs `blowupGraph G k` for positive integer weights `k : V → ℕ`, reducing the
   positive-integer case to `ferrers_bound` via a block-diagonal basis change on the shifted
   Laplacian and Kirchhoff's weighted matrix-tree theorem.
2. Homogeneity of `P_G` of degree `|V| - 2` (for `2 ≤ |V|`) and rational approximation from above
   to extend the inequality to all nonnegative real weights `z : V → ℝ`.

## Main declarations

* Polynomial definitions and helpers: `spanningTreePoly`, `spanningTreePoly_def`,
  `spanningTreePolyEval`, `spanningTreePolyEval_def`, `eval_spanningTreePoly`,
  `spanningTreePoly_eq_zero_of_not_connected`, `spanningTreePolyEval_eq_zero_of_not_connected`,
  `neighborWeightSum`, `neighborWeightSum_def`, `neighborWeightSum_eq_sum_neighborFinset`.
* Vertex blowup and determinant identities: `BlowupVert`, `blowupGraph`, `blowupGraph_adj`,
  `blowupLeft`, `blowupRight`, `isBipartiteWith_blowupGraph`, `connected_blowupGraph`,
  `card_blowupLeft`, `card_blowupRight`, `degree_blowupGraph`, `det_one_add_allOnesMatrix`,
  `det_add_smul_col_mul_row`, `prod_sym2Weight_mul_eq_prod_pow_degree`,
  `spanningTreeCount_blowupGraph`, `ferrers_bound_positive_int`.
* Homogeneity and main polynomial corollary: `spanningTreePolyEval_smul`,
  `ferrers_polynomial_corollary`, `ferrers_polynomial_corollary_eval`,
  `ferrers_polynomial_corollary_neighborFinset`.
* Concrete non-degenerate witness on `path5Graph`: `isTree_path5`, `spanningTreePolyEval_path5`,
  `witness_polynomial_corollary_path5`.

## Source correspondence

`ferrers.tex`:
* Section 1, lines 139–153 (Corollary): `spanningTreePoly`, `spanningTreePolyEval`,
  `neighborWeightSum`, `ferrers_polynomial_corollary`, `ferrers_polynomial_corollary_eval`,
  `ferrers_polynomial_corollary_neighborFinset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17997

open scoped BigOperators Matrix

/-! ### 1. Spanning-tree polynomial and neighbor weight sum -/

section PolynomialDefs

/-- The spanning-tree degree polynomial
`P_G(z) = ∑ T, ∏ v, X_v ^ (deg_T(v) - 1)` of a finite simple graph `G`. -/
noncomputable def spanningTreePoly {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MvPolynomial V ℝ := by
  classical
  exact ∑ T : G.SpanningTree, ∏ v : V, MvPolynomial.X v ^ (T.toSimpleGraph.degree v - 1)

/-- Definitional formula for `spanningTreePoly`. -/
theorem spanningTreePoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningTreePoly G =
      (by
        classical
        exact ∑ T : G.SpanningTree,
          ∏ v : V, MvPolynomial.X v ^ (T.toSimpleGraph.degree v - 1)) := rfl

/-- Direct real evaluation `∑ T, ∏ v, z v ^ (deg_T(v) - 1)` of the spanning-tree polynomial. -/
noncomputable def spanningTreePolyEval {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : V → ℝ) : ℝ := by
  classical
  exact ∑ T : G.SpanningTree, ∏ v : V, z v ^ (T.toSimpleGraph.degree v - 1)

/-- Definitional formula for `spanningTreePolyEval`. -/
theorem spanningTreePolyEval_def {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V → ℝ) :
    spanningTreePolyEval G z =
      (by
        classical
        exact ∑ T : G.SpanningTree, ∏ v : V, z v ^ (T.toSimpleGraph.degree v - 1)) := rfl

/-- Evaluating `spanningTreePoly G` at `z : V → ℝ` equals `spanningTreePolyEval G z`. -/
@[simp, grind =]
theorem eval_spanningTreePoly {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V → ℝ) :
    MvPolynomial.eval z (spanningTreePoly G) = spanningTreePolyEval G z := by
  classical
  rw [spanningTreePoly_def, spanningTreePolyEval_def]
  simp only [map_sum, map_prod, map_pow, MvPolynomial.eval_X]

private lemma isEmpty_spanningTree_of_not_connected {V : Type*} {G : SimpleGraph V}
    (hnc : ¬G.Connected) : IsEmpty G.SpanningTree :=
  ⟨fun T ↦ hnc (T.isTree.connected.mono T.le)⟩

/-- If `G` is not connected, then `spanningTreePoly G = 0`. -/
theorem spanningTreePoly_eq_zero_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hnc : ¬G.Connected) :
    spanningTreePoly G = 0 := by
  classical
  have : IsEmpty G.SpanningTree := isEmpty_spanningTree_of_not_connected hnc
  rw [spanningTreePoly_def, Fintype.sum_empty]

/-- If `G` is not connected, then `spanningTreePolyEval G z = 0`. -/
theorem spanningTreePolyEval_eq_zero_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hnc : ¬G.Connected) (z : V → ℝ) :
    spanningTreePolyEval G z = 0 := by
  classical
  have : IsEmpty G.SpanningTree := isEmpty_spanningTree_of_not_connected hnc
  rw [spanningTreePolyEval_def, Fintype.sum_empty]

/-- Sum of weights `z u` over all neighbors `u` of `v` in `G`. -/
noncomputable def neighborWeightSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u ∈ G.neighborFinset v, z u

/-- Definitional formula for `neighborWeightSum`. -/
theorem neighborWeightSum_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : V → ℝ) (v : V) :
    neighborWeightSum G z v = (by classical exact ∑ u ∈ G.neighborFinset v, z u) := rfl

/-- `neighborWeightSum G z v` agrees with `∑ u ∈ G.neighborFinset v, z u` for any neighbor-set
finiteness instance. -/
theorem neighborWeightSum_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : V → ℝ) (v : V) [Fintype ↑(G.neighborSet v)] :
    neighborWeightSum G z v = ∑ u ∈ G.neighborFinset v, z u := by
  classical
  rw [neighborWeightSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

private lemma neighborWeightSum_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → ℝ) (v : V) :
    neighborWeightSum G z v = ∑ u : V, if G.Adj v u then z u else 0 := by
  rw [neighborWeightSum_eq_sum_neighborFinset, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

private lemma neighborWeightSum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (v : V) :
    0 ≤ neighborWeightSum G z v := by
  classical
  rw [neighborWeightSum_eq_sum_neighborFinset]
  exact Finset.sum_nonneg fun u _ ↦ hz u

private lemma neighborWeightSum_smul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℝ) (z : V → ℝ) (v : V) :
    neighborWeightSum G (fun w ↦ c * z w) v = c * neighborWeightSum G z v := by
  classical
  simp only [neighborWeightSum_eq_sum_neighborFinset, Finset.mul_sum]

end PolynomialDefs

/-! ### 2. Vertex blowup graphs -/

section BlowupGraph

/-- Vertex type `(v : V) × Fin (k v)` of the `k`-fold blowup of `V`. -/
abbrev BlowupVert {V : Type*} (k : V → ℕ) := (v : V) × Fin (k v)

/-- Vertex blowup graph replacing each vertex `v` by an independent set of size `k v` and each
edge by a complete bipartite graph between the corresponding fibers. -/
def blowupGraph {V : Type*} (G : SimpleGraph V) (k : V → ℕ) : SimpleGraph (BlowupVert k) where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a.1 h⟩

/-- Adjacency criterion for `blowupGraph`. -/
@[simp, grind =]
theorem blowupGraph_adj {V : Type*} (G : SimpleGraph V) (k : V → ℕ) (a b : BlowupVert k) :
    (blowupGraph G k).Adj a b ↔ G.Adj a.1 b.1 := Iff.rfl

/-- Decidable adjacency relation for `blowupGraph G k`. -/
instance instDecidableRelBlowupGraphAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : V → ℕ) : DecidableRel (blowupGraph G k).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1))

/-- Left bipartition part of `blowupGraph G k` lying over `X`. -/
def blowupLeft {V : Type*} (X : Finset V) (k : V → ℕ) : Finset (BlowupVert k) :=
  X.sigma fun v ↦ (Finset.univ : Finset (Fin (k v)))

/-- Right bipartition part of `blowupGraph G k` lying over `Y`. -/
def blowupRight {V : Type*} (Y : Finset V) (k : V → ℕ) : Finset (BlowupVert k) :=
  Y.sigma fun v ↦ (Finset.univ : Finset (Fin (k v)))

/-- Membership criterion for `blowupLeft`. -/
@[simp, grind =]
theorem mem_blowupLeft {V : Type*} (X : Finset V) (k : V → ℕ) (a : BlowupVert k) :
    a ∈ blowupLeft X k ↔ a.1 ∈ X := by
  simp [blowupLeft]

/-- Membership criterion for `blowupRight`. -/
@[simp, grind =]
theorem mem_blowupRight {V : Type*} (Y : Finset V) (k : V → ℕ) (a : BlowupVert k) :
    a ∈ blowupRight Y k ↔ a.1 ∈ Y := by
  simp [blowupRight]

/-- Cardinality of `blowupLeft X k` equals `∑ x ∈ X, k x`. -/
theorem card_blowupLeft {V : Type*} (X : Finset V) (k : V → ℕ) :
    (blowupLeft X k).card = ∑ x ∈ X, k x := by
  simp [blowupLeft]

/-- Cardinality of `blowupRight Y k` equals `∑ y ∈ Y, k y`. -/
theorem card_blowupRight {V : Type*} (Y : Finset V) (k : V → ℕ) :
    (blowupRight Y k).card = ∑ y ∈ Y, k y := by
  simp [blowupRight]

private lemma blowupLeft_nonempty {V : Type*} {X : Finset V} (hX : X.Nonempty)
    {k : V → ℕ} (hk : ∀ v, 1 ≤ k v) : (blowupLeft X k).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  exact ⟨⟨x, ⟨0, hk x⟩⟩, (mem_blowupLeft X k _).mpr hx⟩

private lemma blowupRight_nonempty {V : Type*} {Y : Finset V} (hY : Y.Nonempty)
    {k : V → ℕ} (hk : ∀ v, 1 ≤ k v) : (blowupRight Y k).Nonempty := by
  obtain ⟨y, hy⟩ := hY
  exact ⟨⟨y, ⟨0, hk y⟩⟩, (mem_blowupRight Y k _).mpr hy⟩

/-- The blowup of a bipartite graph `(X, Y)` is bipartite with parts
`(blowupLeft X k, blowupRight Y k)`. -/
theorem isBipartiteWith_blowupGraph {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (k : V → ℕ) :
    (blowupGraph G k).IsBipartiteWith (blowupLeft X k) (blowupRight Y k) := by
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro a haX haY
    rw [Finset.mem_coe, mem_blowupLeft] at haX
    rw [Finset.mem_coe, mem_blowupRight] at haY
    exact Set.disjoint_left.mp hbip.disjoint haX haY
  · rw [blowupGraph_adj] at hab
    simpa [mem_blowupLeft, mem_blowupRight] using hbip.mem_of_adj hab

/-- If `X ∪ Y = Finset.univ`, then `blowupLeft X k ∪ blowupRight Y k = Finset.univ`. -/
theorem blowupLeft_union_blowupRight {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (huniv : X ∪ Y = Finset.univ) (k : V → ℕ) :
    blowupLeft X k ∪ blowupRight Y k = Finset.univ := by
  ext a
  have ha : a.1 ∈ X ∨ a.1 ∈ Y := Finset.mem_union.mp (huniv ▸ Finset.mem_univ a.1)
  simp [ha]

private lemma reachable_blowupGraph_of_walk_cons {V : Type*} {G : SimpleGraph V} {k : V → ℕ}
    (hk : ∀ v, 1 ≤ k v) {u w v : V} (huw : G.Adj u w) :
    G.Walk w v → ∀ (i : Fin (k u)) (j : Fin (k v)),
      (blowupGraph G k).Reachable ⟨u, i⟩ ⟨v, j⟩
  | .nil, i, j => (show (blowupGraph G k).Adj ⟨u, i⟩ ⟨w, j⟩ from huw).reachable
  | .cons hbc q', i, j =>
    (show (blowupGraph G k).Adj ⟨u, i⟩ ⟨w, ⟨0, hk w⟩⟩ from huw).reachable.trans
      (reachable_blowupGraph_of_walk_cons hk hbc q' ⟨0, hk w⟩ j)

/-- If `G` is connected on at least `2` vertices and `∀ v, 1 ≤ k v`, then `blowupGraph G k`
is connected. -/
theorem connected_blowupGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) {k : V → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (blowupGraph G k).Connected := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty (BlowupVert k) := ⟨⟨v₀, ⟨0, hk v₀⟩⟩⟩
  refine ⟨fun ⟨va, ia⟩ ⟨vb, ib⟩ ↦ ?_⟩
  by_cases hab : va = vb
  · subst hab
    obtain ⟨u, hu⟩ := exists_ne va
    obtain ⟨w⟩ := hconn va u
    cases w with
    | nil => exact absurd rfl hu
    | @cons _ c _ hac _ =>
      have h1 : (blowupGraph G k).Adj ⟨va, ia⟩ ⟨c, ⟨0, hk c⟩⟩ := hac
      have h2 : (blowupGraph G k).Adj ⟨c, ⟨0, hk c⟩⟩ ⟨va, ib⟩ := hac.symm
      exact h1.reachable.trans h2.reachable
  · obtain ⟨w⟩ := hconn va vb
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac q => exact reachable_blowupGraph_of_walk_cons hk hac q ia ib

/-- Degree of a vertex `a` in `blowupGraph G k` equals `∑ u ∈ G.neighborFinset a.1, k u`. -/
theorem degree_blowupGraph {V : Type*} (G : SimpleGraph V) (k : V → ℕ)
    [∀ v, Fintype ↑(G.neighborSet v)]
    [∀ a : BlowupVert k, Fintype ↑((blowupGraph G k).neighborSet a)]
    (a : BlowupVert k) :
    (blowupGraph G k).degree a = ∑ u ∈ G.neighborFinset a.1, k u := by
  rw [← (blowupGraph G k).card_neighborFinset_eq_degree]
  have hnf : (blowupGraph G k).neighborFinset a =
      (G.neighborFinset a.1).sigma fun u ↦ (Finset.univ : Finset (Fin (k u))) := by
    ext b
    simp [blowupGraph_adj]
  rw [hnf, Finset.card_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.card_fin (k u)

end BlowupGraph

/-! ### 3. Matrix, determinant, and edge-weight identities -/

section MatrixIdentities

/-- Determinant of `1 + J` on a finite type `ι` equals `|ι| + 1`. -/
theorem det_one_add_allOnesMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 + allOnesMatrix ι).det = (Fintype.card ι : ℝ) + 1 := by
  let U : Matrix Unit Unit ℝ := 1
  let V : Matrix Unit ι ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  let W : Matrix ι Unit ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Z : Matrix ι ι ℝ := 1
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks U V W Z
  have h1 : M.det = (1 + allOnesMatrix ι).det := by
    rw [show M = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) V W Z from rfl,
      Matrix.det_fromBlocks_one₁₁]
    congr 1
    ext i j
    simp [Z, W, V, allOnesMatrix_apply, Matrix.mul_apply, sub_eq_add_neg]
  have h2 : M.det = (Fintype.card ι : ℝ) + 1 := by
    rw [show M = Matrix.fromBlocks U V W Z from rfl, schur_complement_det isUnit_one]
    have hZdet : Z.det = 1 := Matrix.det_one
    have hZinv : Z⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul Z)
    rw [hZdet, hZinv, one_mul, Matrix.mul_one, Matrix.det_unique]
    simp [U, V, W, Matrix.mul_apply, sub_eq_add_neg, add_comm]
  exact h1.symm.trans h2

/-- Determinant of a rank-one perturbation `A + t • (k ⊗ k)` of a zero-row-sum, zero-column-sum
real matrix `A` with `∑ x, k x ≠ 0`. -/
theorem det_add_smul_col_mul_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hrow : ∀ x, ∑ y, A x y = 0) (hcol : ∀ y, ∑ x, A x y = 0)
    {k : ι → ℝ} (hk : ∑ x, k x ≠ 0) (t : ℝ) (r : ι) :
    (A + t • Matrix.of fun x y ↦ k x * k y).det = (∑ x, k x) ^ 2 * t * A.adjugate r r := by
  let ι' := {x : ι // x ≠ r}
  let e : Unit ⊕ ι' ≃ ι :=
    { toFun := Sum.elim (fun _ ↦ r) Subtype.val
      invFun := fun x ↦ if h : x = r then Sum.inl () else Sum.inr ⟨x, h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨x, hx⟩
        · simp
        · simp [hx]
      right_inv := fun x ↦ by
        by_cases h : x = r <;> simp [h] }
  let S : ℝ := ∑ x : ι, k x
  let M : Matrix ι ι ℝ := A + t • Matrix.of fun x y ↦ k x * k y
  let M' : Matrix (Unit ⊕ ι') (Unit ⊕ ι') ℝ := M.submatrix e e
  let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ M r r
  let M₁₂ : Matrix Unit ι' ℝ := Matrix.of fun _ j ↦ M r j.1
  let M₂₁ : Matrix ι' Unit ℝ := Matrix.of fun i _ ↦ M i.1 r
  let M₂₂ : Matrix ι' ι' ℝ := M.submatrix Subtype.val Subtype.val
  let u : Matrix Unit ι' ℝ := Matrix.of fun _ _ ↦ 1
  let v : Matrix ι' Unit ℝ := Matrix.of fun _ _ ↦ 1
  let w : Matrix ι' Unit ℝ := Matrix.of fun i _ ↦ k i.1
  let E : Matrix (Unit ⊕ ι') (Unit ⊕ ι') ℝ := Matrix.fromBlocks 1 u 0 1
  let F : Matrix (Unit ⊕ ι') (Unit ⊕ ι') ℝ := Matrix.fromBlocks 1 0 (-S⁻¹ • w) 1
  have hsum_split : ∀ f : ι → ℝ, f r + ∑ x : ι', f x.1 = ∑ x : ι, f x := fun f ↦ by
    simpa [e, Fintype.sum_sum_type] using Fintype.sum_equiv e (fun z ↦ f (e z)) f fun _ ↦ rfl
  have hMrow : ∀ x : ι, ∑ y : ι, M x y = t * S * k x := fun x ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_add_distrib, hrow x, zero_add]
    rw [show (∑ y : ι, t * (k x * k y)) = t * k x * ∑ y : ι, k y by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring]
    change t * k x * S = t * S * k x
    ring
  have hMcol : ∀ y : ι, ∑ x : ι, M x y = t * S * k y := fun y ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_add_distrib, hcol y, zero_add]
    rw [show (∑ x : ι, t * (k x * k y)) = t * k y * ∑ x : ι, k x by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring]
    change t * k y * S = t * S * k y
    ring
  have hM' : M' = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext (i | i) (j | j) <;> rfl
  have hET : Eᵀ = Matrix.fromBlocks 1 0 v 1 := by
    have huT : uᵀ = v := by ext i j; rfl
    simp [E, Matrix.fromBlocks_transpose, huT]
  have hEM' : E * M' = Matrix.fromBlocks (Matrix.of fun _ _ ↦ t * S * k r)
      (Matrix.of fun _ j ↦ t * S * k j.1) M₂₁ M₂₂ := by
    rw [hM', show E = Matrix.fromBlocks 1 u 0 1 from rfl, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, M₁₁, M₂₁, u, Matrix.of_apply, one_mul]
      exact (hsum_split fun x ↦ M x r).trans (hMcol r)
    · ext _ j
      simp only [Matrix.add_apply, Matrix.mul_apply, M₁₂, M₂₂, u, Matrix.of_apply,
        Matrix.submatrix_apply, one_mul]
      exact (hsum_split fun x ↦ M x j.1).trans (hMcol j.1)
  have hEME : E * M' * Eᵀ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ S ^ 2 * t)
        (Matrix.of fun _ j ↦ t * S * k j.1)
        (Matrix.of fun i _ ↦ t * S * k i.1) M₂₂ := by
    rw [hEM', hET, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, v, Matrix.of_apply, mul_one]
      have htot : t * S * k r + ∑ x : ι', t * S * k x.1 = t * S * S := by
        rw [← Finset.mul_sum, ← mul_add, hsum_split k]
      exact htot.trans (by ring)
    · ext i _
      simp only [Matrix.add_apply, Matrix.mul_apply, M₂₁, M₂₂, v, Matrix.of_apply,
        Matrix.submatrix_apply, mul_one]
      exact (hsum_split fun y ↦ M i.1 y).trans (hMrow i.1)
  let A₂₂ : Matrix ι' ι' ℝ := A.submatrix Subtype.val Subtype.val
  have hFEME : F * (E * M' * Eᵀ) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ S ^ 2 * t)
        (Matrix.of fun _ j ↦ t * S * k j.1) 0 A₂₂ := by
    rw [hEME, show F = Matrix.fromBlocks 1 0 (-S⁻¹ • w) 1 from rfl, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · ext i _
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply,
        w, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply]
      have hmul : (-S⁻¹ * k i.1) * (S ^ 2 * t) + t * S * k i.1 =
          -(S⁻¹ * S) * S * t * k i.1 + t * S * k i.1 := by ring
      rw [hmul, inv_mul_cancel₀ hk]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply,
        w, Matrix.of_apply, smul_eq_mul, M₂₂, M, A₂₂, Matrix.submatrix_apply]
      have hmul : (-S⁻¹ * k i.1) * (t * S * k j.1) + (A i.1 j.1 + t * (k i.1 * k j.1)) =
          -(S⁻¹ * S) * t * k i.1 * k j.1 + A i.1 j.1 + t * k i.1 * k j.1 := by ring
      rw [hmul, inv_mul_cancel₀ hk]
      ring
  have hdetF : F.det = 1 := by simp [F]
  have hdetE : E.det = 1 := by simp [E]
  have hdet_lhs : M.det = (F * (E * M' * Eᵀ)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetF, hdetE,
      one_mul, one_mul, mul_one, Matrix.det_submatrix_equiv_self]
  rw [hdet_lhs, hFEME, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
  simp only [Matrix.of_apply, A₂₂, det_submatrix_ne_eq_adjugate A r]
  ring

private lemma prod_sym2Weight_mul_finset {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℝ) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag) :
    ∏ e ∈ E, SimpleGraph.sym2Weight (fun u v ↦ k u * k v) e =
      ∏ v : V, k v ^ (E.filter fun e ↦ v ∈ e).card := by
  induction E using Finset.induction with
  | empty => simp
  | insert e E he hih =>
    have he_nd : ¬e.IsDiag := hE e (Finset.mem_insert_self e E)
    have hE_nd : ∀ e' ∈ E, ¬e'.IsDiag := fun e' he' ↦ hE e' (Finset.mem_insert_of_mem he')
    rw [Finset.prod_insert he, hih hE_nd]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he_nd
      rw [SimpleGraph.sym2Weight_mk_of_symm (fun u v ↦ mul_comm (k u) (k v))]
      have ha_univ : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
      have hb_erase : b ∈ (Finset.univ : Finset V).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase Finset.univ _ ha_univ,
        ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_erase]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ ha_univ,
        ← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_erase]
      have hcard_a : ((insert s(a, b) E).filter fun e' ↦ a ∈ e').card =
          (E.filter fun e' ↦ a ∈ e').card + 1 := by
        have ha_mem : a ∈ s(a, b) := by simp
        rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd ha_mem h),
          Finset.card_insert_of_notMem (fun hm ↦ he (Finset.mem_filter.mp hm).1)]
      have hcard_b : ((insert s(a, b) E).filter fun e' ↦ b ∈ e').card =
          (E.filter fun e' ↦ b ∈ e').card + 1 := by
        have hb_mem : b ∈ s(a, b) := by simp
        rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hb_mem h),
          Finset.card_insert_of_notMem (fun hm ↦ he (Finset.mem_filter.mp hm).1)]
      have hrest : ∏ v ∈ (Finset.univ.erase a).erase b,
            k v ^ ((insert s(a, b) E).filter fun e' ↦ v ∈ e').card =
          ∏ v ∈ (Finset.univ.erase a).erase b,
            k v ^ (E.filter fun e' ↦ v ∈ e').card := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hnot : v ∉ s(a, b) := by simp [hva, hvb]
        rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      rw [hcard_a, hcard_b, hrest, pow_succ', pow_succ']
      ring

/-- Product of multiplicative edge weights `k u * k v` over a finite simple graph `H` equals
`∏ v, k v ^ H.degree v`. -/
theorem prod_sym2Weight_mul_eq_prod_pow_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [∀ v, Fintype ↑(H.neighborSet v)] (k : V → ℝ) :
    ∏ e ∈ H.edgeFinsetClassical, SimpleGraph.sym2Weight (fun u v ↦ k u * k v) e =
      ∏ v : V, k v ^ H.degree v := by
  classical
  have hnd : ∀ e ∈ H.edgeFinsetClassical, ¬e.IsDiag := fun e he ↦
    H.not_isDiag_of_mem_edgeSet ((SimpleGraph.mem_edgeFinsetClassical H e).mp he)
  rw [prod_sym2Weight_mul_finset k H.edgeFinsetClassical hnd]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  rw [← H.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinsetClassical, H.mem_edgeSet]
    exact ⟨(H.mem_neighborFinset v u).mp hu, by simp⟩
  · intro u₁ _ u₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinsetClassical] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := (H.mem_edgeSet).mp he.1
      rcases Sym2.mem_iff.mp he.2 with hvx | hvy
      · subst hvx
        exact ⟨y, (H.mem_neighborFinset v y).mpr hadj, rfl⟩
      · subst hvy
        exact ⟨x, (H.mem_neighborFinset v x).mpr hadj.symm, Sym2.eq_swap⟩

end MatrixIdentities

/-! ### 4. Block-diagonal basis change and blowup spanning-tree formula -/

section BlowupReduction

private noncomputable def blockDiagMatrix {V : Type*} [DecidableEq V] {α : V → Type*}
    (A : ∀ v : V, Matrix (α v) (α v) ℝ) :
    Matrix ((v : V) × α v) ((v : V) × α v) ℝ :=
  Matrix.of fun x y ↦ if h : x.1 = y.1 then A x.1 x.2 (cast (congrArg α h.symm) y.2) else 0

private lemma blockDiagMatrix_apply_same {V : Type*} [DecidableEq V] {α : V → Type*}
    (A : ∀ v : V, Matrix (α v) (α v) ℝ) (v : V) (i j : α v) :
    blockDiagMatrix A ⟨v, i⟩ ⟨v, j⟩ = A v i j := by
  simp [blockDiagMatrix]

private lemma blockDiagMatrix_apply_ne {V : Type*} [DecidableEq V] {α : V → Type*}
    (A : ∀ v : V, Matrix (α v) (α v) ℝ) {x y : (v : V) × α v} (h : x.1 ≠ y.1) :
    blockDiagMatrix A x y = 0 := by
  simp [blockDiagMatrix, h]

private lemma det_blockDiagMatrix_fin :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (A : ∀ i : Fin n, Matrix (α i) (α i) ℝ),
      (blockDiagMatrix A).det = ∏ i : Fin n, (A i).det
  | 0, _, _, _, _ => by
    rw [Matrix.det_isEmpty, Fintype.prod_empty]
  | n + 1, α, _, _, A => by
    let β := (i : Fin n) × α i.succ
    let toFun : α 0 ⊕ β → ((i : Fin (n + 1)) × α i) :=
      Sum.elim (fun x ↦ ⟨0, x⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
    let invFun : ((i : Fin (n + 1)) × α i) → α 0 ⊕ β := fun ⟨i, x⟩ ↦
      Fin.cases (motive := fun i ↦ α i → α 0 ⊕ β)
        (fun x ↦ Sum.inl x) (fun j x ↦ Sum.inr ⟨j, x⟩) i x
    let e : α 0 ⊕ β ≃ ((i : Fin (n + 1)) × α i) :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun z ↦ by
          rcases z with x | ⟨i, x⟩
          · simp [toFun, invFun]
          · simp [toFun, invFun]
        right_inv := fun ⟨i, x⟩ ↦
          Fin.cases (motive := fun i ↦ ∀ x : α i, toFun (invFun ⟨i, x⟩) = ⟨i, x⟩)
            (fun _ ↦ rfl) (fun _ _ ↦ rfl) i x }
    have hsub : (blockDiagMatrix A).submatrix e e =
        Matrix.fromBlocks (A 0) 0 0 (blockDiagMatrix fun i : Fin n ↦ A i.succ) := by
      ext (x | ⟨i, x⟩) (y | ⟨j, y⟩)
      · exact blockDiagMatrix_apply_same A 0 x y
      · exact blockDiagMatrix_apply_ne A (x := ⟨0, x⟩) (y := ⟨j.succ, y⟩)
          (Fin.succ_ne_zero j).symm
      · exact blockDiagMatrix_apply_ne A (x := ⟨i.succ, x⟩) (y := ⟨0, y⟩) (Fin.succ_ne_zero i)
      · change blockDiagMatrix A ⟨i.succ, x⟩ ⟨j.succ, y⟩ =
          blockDiagMatrix (fun i : Fin n ↦ A i.succ) ⟨i, x⟩ ⟨j, y⟩
        by_cases hij : i = j
        · subst hij
          rw [blockDiagMatrix_apply_same, blockDiagMatrix_apply_same]
        · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
          rw [blockDiagMatrix_apply_ne _ hne, blockDiagMatrix_apply_ne _ hij]
    rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₁₂,
      det_blockDiagMatrix_fin (fun i : Fin n ↦ A i.succ), Fin.prod_univ_succ]

private lemma det_blockDiagMatrix {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (A : ∀ v : V, Matrix (α v) (α v) ℝ) :
    (blockDiagMatrix A).det = ∏ v : V, (A v).det := by
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let e : ((i : Fin (Fintype.card V)) × α (eV i)) ≃ ((v : V) × α v) :=
    Equiv.sigmaCongrLeft eV
  have hsub : (blockDiagMatrix A).submatrix e e = blockDiagMatrix fun i ↦ A (eV i) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.submatrix_apply, e, Equiv.sigmaCongrLeft_apply]
    by_cases hij : i = j
    · subst hij
      rw [blockDiagMatrix_apply_same, blockDiagMatrix_apply_same]
    · have hne : eV i ≠ eV j := fun h ↦ hij (eV.injective h)
      rw [blockDiagMatrix_apply_ne _ (x := ⟨eV i, x⟩) (y := ⟨eV j, y⟩) hne,
        blockDiagMatrix_apply_ne _ hij]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, det_blockDiagMatrix_fin,
    Equiv.prod_comp eV fun v ↦ (A v).det]

private def fiberBasisMat (n : ℕ) (hn : 1 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j = ⟨0, hn⟩ then 1
    else if i = j then 1
    else if i = ⟨0, hn⟩ then -1
    else 0

private lemma sum_fiberBasisMat (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    ∑ i : Fin n, fiberBasisMat n hn i j = if j = ⟨0, hn⟩ then (n : ℝ) else 0 := by
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    simp [fiberBasisMat]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    let r0 : Fin n := ⟨0, hn⟩
    have hj0 : j ≠ r0 := hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)]
    have h0 : fiberBasisMat n hn r0 j = -1 := by
      simp [fiberBasisMat, r0, hj, hj0.symm]
    have hj_val : fiberBasisMat n hn j j = 1 := by
      simp [fiberBasisMat, hj]
    have hrest : ∑ i ∈ (Finset.univ.erase r0).erase j, fiberBasisMat n hn i j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hir : i ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [fiberBasisMat, r0, hj, hij, hir]
    rw [h0, hj_val, hrest]
    ring

private lemma det_fiberBasisMat (n : ℕ) (hn : 1 ≤ n) : (fiberBasisMat n hn).det = (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P := fiberBasisMat (m + 1) hn
  have hsum := Matrix.det_updateRow_sum P 0 (fun _ ↦ (1 : ℝ))
  have hupd : P.updateRow 0 (∑ i : Fin (m + 1), (1 : ℝ) • P i) =
      P.updateRow 0 (fun j ↦ if j = 0 then (m + 1 : ℝ) else 0) := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
      simpa only [h0, Nat.cast_add, Nat.cast_one] using sum_fiberBasisMat (m + 1) hn j
    · simp [Matrix.updateRow_ne hi]
  rw [one_smul, hupd] at hsum
  let M := P.updateRow 0 (fun j ↦ if j = 0 then (m + 1 : ℝ) else 0)
  have hlap := Matrix.det_succ_row M 0
  rw [Fin.sum_univ_succ] at hlap
  simp only [Fin.val_zero, zero_add, Fin.succAbove_zero] at hlap
  have htail : ∑ j : Fin m,
      (-1 : ℝ) ^ j.succ.val * M 0 j.succ * (M.submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [M, Fin.succ_ne_zero j]
  have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    have hi0 : i.succ ≠ (⟨0, hn⟩ : Fin (m + 1)) := Fin.succ_ne_zero i
    have hj0 : j.succ ≠ (⟨0, hn⟩ : Fin (m + 1)) := Fin.succ_ne_zero j
    simp only [M, Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i), P,
      fiberBasisMat, Matrix.of_apply, hj0, ↓reduceIte, hi0, Fin.succ_inj]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [htail, add_zero] at hlap
  have hM00 : M 0 0 = (m + 1 : ℝ) := by simp [M]
  rw [← hsum, hlap, pow_zero, one_mul, hM00, hsub, Matrix.det_one, mul_one]
  push_cast
  ring

private lemma dot_fiberBasisMat (n : ℕ) (hn : 1 ≤ n) (c d : Fin n) :
    ∑ i : Fin n, fiberBasisMat n hn i c * fiberBasisMat n hn i d =
      if c = ⟨0, hn⟩ ∧ d = ⟨0, hn⟩ then (n : ℝ)
      else if c ≠ ⟨0, hn⟩ ∧ d ≠ ⟨0, hn⟩ then (if c = d then 1 else 0) + 1
      else 0 := by
  by_cases hc : c = ⟨0, hn⟩
  · subst hc
    by_cases hd : d = ⟨0, hn⟩
    · subst hd
      simp [fiberBasisMat]
    · simp only [true_and, hd, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      have h1 : ∀ i : Fin n, fiberBasisMat n hn i ⟨0, hn⟩ = 1 := fun i ↦ by
        simp [fiberBasisMat]
      simp_rw [h1, one_mul]
      rw [sum_fiberBasisMat n hn d, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
  · by_cases hd : d = ⟨0, hn⟩
    · subst hd
      simp only [hc, false_and, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
      have h1 : ∀ i : Fin n, fiberBasisMat n hn i ⟨0, hn⟩ = 1 := fun i ↦ by
        simp [fiberBasisMat]
      simp_rw [h1, mul_one]
      rw [sum_fiberBasisMat n hn c, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true, hd, and_self]
      let r0 : Fin n := ⟨0, hn⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
      have h0c : fiberBasisMat n hn r0 c = -1 := by
        simp [fiberBasisMat, r0, hc, Ne.symm hc]
      have h0d : fiberBasisMat n hn r0 d = -1 := by
        simp [fiberBasisMat, r0, hd, Ne.symm hd]
      have hrest : ∀ i ∈ Finset.univ.erase r0,
          fiberBasisMat n hn i c * fiberBasisMat n hn i d =
            if i = c ∧ i = d then 1 else 0 := fun i hi ↦ by
        have hir : i ≠ r0 := (Finset.mem_erase.mp hi).1
        by_cases hic : i = c <;> by_cases hid : i = d <;>
          simp [fiberBasisMat, r0, hc, hd, hir, hic, hid]
      rw [h0c, h0d, Finset.sum_congr rfl hrest]
      by_cases hcd : c = d
      · subst hcd
        have hc_mem : c ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
        simp only [↓reduceIte, and_self, Finset.sum_ite_eq', hc_mem]
        ring
      · have hzero : ∑ i ∈ Finset.univ.erase r0, (if i = c ∧ i = d then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hcd
          · rfl
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcd), hzero]
        ring

private lemma mul_transpose_blockDiag_mul {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)]
    (B : ∀ v : V, Matrix (α v) (α v) ℝ)
    (M : Matrix ((v : V) × α v) ((v : V) × α v) ℝ) (a b : (v : V) × α v) :
    ((blockDiagMatrix B)ᵀ * M * blockDiagMatrix B) a b =
      ∑ i : α a.1, ∑ j : α b.1, B a.1 i a.2 * M ⟨a.1, i⟩ ⟨b.1, j⟩ * B b.1 j b.2 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have houter : (∑ v : V, ∑ j : α v,
      ((blockDiagMatrix B)ᵀ * M) a ⟨v, j⟩ * blockDiagMatrix B ⟨v, j⟩ b) =
      ∑ j : α b.1, ((blockDiagMatrix B)ᵀ * M) a ⟨b.1, j⟩ * B b.1 j b.2 := by
    rw [Finset.sum_eq_single b.1]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockDiagMatrix_apply_same]
    · intro v _ hvb
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [blockDiagMatrix_apply_ne B hvb, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ b.1) hm
  rw [houter]
  have hinner : ∀ j : α b.1, ((blockDiagMatrix B)ᵀ * M) a ⟨b.1, j⟩ =
      ∑ i : α a.1, B a.1 i a.2 * M ⟨a.1, i⟩ ⟨b.1, j⟩ := fun j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single a.1]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, blockDiagMatrix_apply_same]
    · intro u _ hua
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.transpose_apply, blockDiagMatrix_apply_ne B (x := ⟨u, i⟩) (y := a) hua,
        zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ a.1) hm
  simp_rw [hinner, Finset.sum_mul]
  exact Finset.sum_comm

private lemma blowupGraph_lapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (a b : BlowupVert k) :
    (blowupGraph G k).lapMatrix ℝ a b =
      if a = b then neighborWeightSum G (fun v ↦ (k v : ℝ)) a.1
      else if (blowupGraph G k).Adj a b then -1 else 0 := by
  let B := blowupGraph G k
  rw [← weightedLapMatrix_one_eq_lapMatrix (R := ℝ) B]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), SimpleGraph.weightedLapMatrix_apply_same]
    have hdeg : ((∑ u : BlowupVert k, if B.Adj a u then (1 : ℝ) else 0)) = (B.degree a : ℝ) := by
      have hnf : (B.neighborFinset a).card = (Finset.univ.filter fun u ↦ B.Adj a u).card := by
        congr 1; ext u; simp
      rw [← B.card_neighborFinset_eq_degree, hnf, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    have hdeg_s : (B.degree a : ℝ) = neighborWeightSum G (fun v ↦ (k v : ℝ)) a.1 := by
      rw [degree_blowupGraph G k a, Nat.cast_sum]
      exact (neighborWeightSum_eq_sum_neighborFinset G (fun v ↦ (k v : ℝ)) a.1).symm
    rw [show (∑ u : BlowupVert k, if B.Adj u a then (1 : ℝ) else 0) =
        ∑ u : BlowupVert k, if B.Adj a u then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun u _ ↦ by simp [B.adj_comm], hdeg, hdeg_s]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
      SimpleGraph.weightedLapMatrix_apply_of_ne B _ hab]

private lemma conj_allOnes_blowup {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) (a b : BlowupVert k) :
    ((blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v))ᵀ *
        allOnesMatrix (BlowupVert k) *
        blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v)) a b =
      if a.2 = ⟨0, hk a.1⟩ ∧ b.2 = ⟨0, hk b.1⟩ then (k a.1 : ℝ) * (k b.1 : ℝ) else 0 := by
  rw [mul_transpose_blockDiag_mul (fun v ↦ fiberBasisMat (k v) (hk v))
    (allOnesMatrix (BlowupVert k)) a b]
  have h1 : ∀ i : Fin (k a.1), ∑ j : Fin (k b.1),
      fiberBasisMat (k a.1) (hk a.1) i a.2 *
        allOnesMatrix (BlowupVert k) ⟨a.1, i⟩ ⟨b.1, j⟩ *
        fiberBasisMat (k b.1) (hk b.1) j b.2 =
      fiberBasisMat (k a.1) (hk a.1) i a.2 *
        ∑ j : Fin (k b.1), fiberBasisMat (k b.1) (hk b.1) j b.2 := fun i ↦ by
    simp only [allOnesMatrix_apply, mul_one, Finset.mul_sum]
  simp_rw [h1, ← Finset.sum_mul, sum_fiberBasisMat]
  by_cases ha : a.2 = ⟨0, hk a.1⟩ <;> by_cases hb : b.2 = ⟨0, hk b.1⟩ <;> simp [ha, hb]

private lemma conj_lapMatrix_blowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (hk : ∀ v, 1 ≤ k v)
    (a b : BlowupVert k) :
    ((blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v))ᵀ *
        (blowupGraph G k).lapMatrix ℝ *
        blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v)) a b =
      if h : a.1 = b.1 then
        if a.2 = ⟨0, hk a.1⟩ ∧ b.2 = ⟨0, hk b.1⟩ then
          neighborWeightSum G (fun v ↦ (k v : ℝ)) a.1 * (k a.1 : ℝ)
        else if a.2 ≠ ⟨0, hk a.1⟩ ∧ b.2 ≠ ⟨0, hk b.1⟩ then
          neighborWeightSum G (fun v ↦ (k v : ℝ)) a.1 * ((if a.2 = h ▸ b.2 then 1 else 0) + 1)
        else 0
      else
        if a.2 = ⟨0, hk a.1⟩ ∧ b.2 = ⟨0, hk b.1⟩ then
          if G.Adj a.1 b.1 then -((k a.1 : ℝ) * (k b.1 : ℝ)) else 0
        else 0 := by
  let B := blowupGraph G k
  let K_real : V → ℝ := fun v ↦ (k v : ℝ)
  let S : V → ℝ := fun v ↦ neighborWeightSum G K_real v
  let L_B : Matrix (BlowupVert k) (BlowupVert k) ℝ := B.lapMatrix ℝ
  rw [mul_transpose_blockDiag_mul (fun v ↦ fiberBasisMat (k v) (hk v)) L_B a b]
  by_cases hab : a.1 = b.1
  · rcases a with ⟨u, c⟩; rcases b with ⟨v, d⟩; dsimp only at hab ⊢; subst hab
    simp only [↓reduceDIte]
    have hterm : ∀ i j : Fin (k u),
        fiberBasisMat (k u) (hk u) i c * L_B ⟨u, i⟩ ⟨u, j⟩ * fiberBasisMat (k u) (hk u) j d =
        if i = j then S u * (fiberBasisMat (k u) (hk u) i c * fiberBasisMat (k u) (hk u) i d)
        else 0 := fun i j ↦ by
      rw [show L_B ⟨u, i⟩ ⟨u, j⟩ = _ from blowupGraph_lapMatrix_apply G k ⟨u, i⟩ ⟨u, j⟩]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; dsimp only [S, K_real]; ring
      · have hne : (⟨u, i⟩ : BlowupVert k) ≠ ⟨u, j⟩ := fun h ↦ hij (by cases h; rfl)
        simp [hij, hne]
    have hsum : (∑ i : Fin (k u), ∑ j : Fin (k u),
        fiberBasisMat (k u) (hk u) i c * L_B ⟨u, i⟩ ⟨u, j⟩ * fiberBasisMat (k u) (hk u) j d) =
        S u * ∑ i : Fin (k u),
          fiberBasisMat (k u) (hk u) i c * fiberBasisMat (k u) (hk u) i d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [hterm i]
    rw [hsum, dot_fiberBasisMat (k u) (hk u) c d]
    split_ifs <;> simp [S, K_real]
  · simp only [hab, ↓reduceDIte]
    have hterm : ∀ i : Fin (k a.1), ∀ j : Fin (k b.1),
        L_B ⟨a.1, i⟩ ⟨b.1, j⟩ = if G.Adj a.1 b.1 then -1 else 0 := fun i j ↦ by
      have hne : (⟨a.1, i⟩ : BlowupVert k) ≠ ⟨b.1, j⟩ := fun h ↦ hab (Sigma.ext_iff.mp h).1
      rw [show L_B ⟨a.1, i⟩ ⟨b.1, j⟩ = _ from blowupGraph_lapMatrix_apply G k ⟨a.1, i⟩ ⟨b.1, j⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp [blowupGraph_adj]
    have hsum : (∑ i : Fin (k a.1), ∑ j : Fin (k b.1),
        fiberBasisMat (k a.1) (hk a.1) i a.2 * L_B ⟨a.1, i⟩ ⟨b.1, j⟩ *
          fiberBasisMat (k b.1) (hk b.1) j b.2) =
        (if G.Adj a.1 b.1 then (-1 : ℝ) else 0) *
          (∑ i : Fin (k a.1), fiberBasisMat (k a.1) (hk a.1) i a.2) *
          (∑ j : Fin (k b.1), fiberBasisMat (k b.1) (hk b.1) j b.2) := by
      simp_rw [hterm]
      have h1 : ∀ i : Fin (k a.1),
          ∑ j : Fin (k b.1),
            fiberBasisMat (k a.1) (hk a.1) i a.2 * (if G.Adj a.1 b.1 then (-1 : ℝ) else 0) *
              fiberBasisMat (k b.1) (hk b.1) j b.2 =
          fiberBasisMat (k a.1) (hk a.1) i a.2 *
            ((if G.Adj a.1 b.1 then (-1 : ℝ) else 0) *
              ∑ j : Fin (k b.1), fiberBasisMat (k b.1) (hk b.1) j b.2) := fun i ↦ by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1, ← Finset.sum_mul]; ring
    rw [hsum, sum_fiberBasisMat, sum_fiberBasisMat]
    by_cases ha : a.2 = ⟨0, hk a.1⟩ <;> by_cases hb : b.2 = ⟨0, hk b.1⟩ <;>
      by_cases hadj : G.Adj a.1 b.1 <;> simp [ha, hb, hadj]

private noncomputable def blowupSplitEquiv {V : Type*} (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    V ⊕ ((v : V) × {j : Fin (k v) // j ≠ ⟨0, hk v⟩}) ≃ BlowupVert k where
  toFun := Sum.elim (fun v ↦ ⟨v, ⟨0, hk v⟩⟩) (fun p ↦ ⟨p.1, p.2.1⟩)
  invFun := fun a ↦
    if h : a.2 = ⟨0, hk a.1⟩ then Sum.inl a.1 else Sum.inr ⟨a.1, ⟨a.2, h⟩⟩
  left_inv := fun z ↦ by
    rcases z with v | ⟨v, j, hj⟩
    · simp
    · simp [hj]
  right_inv := fun ⟨v, j⟩ ↦ by
    by_cases hj : j = ⟨0, hk v⟩ <;> simp [hj]

private lemma submatrix_conj_blowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    let P : Matrix (BlowupVert k) (BlowupVert k) ℝ :=
      blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v)
    let K_real : V → ℝ := fun v ↦ (k v : ℝ)
    let W : Matrix V V ℝ := SimpleGraph.weightedLapMatrix G fun x y ↦ K_real x * K_real y
    let Kmat : Matrix V V ℝ := Matrix.of fun x y ↦ K_real x * K_real y
    let D := blockDiagMatrix fun v : V ↦
      neighborWeightSum G K_real v • (1 + allOnesMatrix {j : Fin (k v) // j ≠ ⟨0, hk v⟩})
    (Pᵀ * ((blowupGraph G k).lapMatrix ℝ + allOnesMatrix (BlowupVert k)) * P).submatrix
        (blowupSplitEquiv k hk) (blowupSplitEquiv k hk) =
      Matrix.fromBlocks (W + Kmat) 0 0 D := by
  intro P K_real W Kmat D
  have hdist : Pᵀ * ((blowupGraph G k).lapMatrix ℝ + allOnesMatrix (BlowupVert k)) * P =
      Pᵀ * (blowupGraph G k).lapMatrix ℝ * P + Pᵀ * allOnesMatrix (BlowupVert k) * P := by
    rw [Matrix.mul_add, Matrix.add_mul]
  ext (u | ⟨u, a, ha⟩) (v | ⟨v, b, hb⟩)
  · rw [Matrix.submatrix_apply, hdist, Matrix.add_apply]
    change (Pᵀ * (blowupGraph G k).lapMatrix ℝ * P) ⟨u, ⟨0, hk u⟩⟩ ⟨v, ⟨0, hk v⟩⟩ +
        (Pᵀ * allOnesMatrix (BlowupVert k) * P) ⟨u, ⟨0, hk u⟩⟩ ⟨v, ⟨0, hk v⟩⟩ =
      (W + Kmat) u v
    rw [conj_lapMatrix_blowup G k hk ⟨u, ⟨0, hk u⟩⟩ ⟨v, ⟨0, hk v⟩⟩,
      conj_allOnes_blowup k hk ⟨u, ⟨0, hk u⟩⟩ ⟨v, ⟨0, hk v⟩⟩, Matrix.add_apply]
    congr 1
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceDIte, ↓reduceIte]
      dsimp only [W]
      rw [SimpleGraph.weightedLapMatrix_apply_same, neighborWeightSum_eq_sum_ite, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hadj_iff : G.Adj u w ↔ G.Adj w u := G.adj_comm u w
      by_cases hadj : G.Adj w u <;> simp [hadj, hadj_iff, K_real, mul_comm]
    · simp only [huv, ↓reduceDIte, and_self, ↓reduceIte]
      dsimp only [W]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne G _ huv]
  · rw [Matrix.submatrix_apply, hdist, Matrix.add_apply]
    change (Pᵀ * (blowupGraph G k).lapMatrix ℝ * P) ⟨u, ⟨0, hk u⟩⟩ ⟨v, b⟩ +
        (Pᵀ * allOnesMatrix (BlowupVert k) * P) ⟨u, ⟨0, hk u⟩⟩ ⟨v, b⟩ = 0
    rw [conj_lapMatrix_blowup G k hk ⟨u, ⟨0, hk u⟩⟩ ⟨v, b⟩,
      conj_allOnes_blowup k hk ⟨u, ⟨0, hk u⟩⟩ ⟨v, b⟩]
    by_cases huv : u = v <;> simp [huv, hb]
  · rw [Matrix.submatrix_apply, hdist, Matrix.add_apply]
    change (Pᵀ * (blowupGraph G k).lapMatrix ℝ * P) ⟨u, a⟩ ⟨v, ⟨0, hk v⟩⟩ +
        (Pᵀ * allOnesMatrix (BlowupVert k) * P) ⟨u, a⟩ ⟨v, ⟨0, hk v⟩⟩ = 0
    rw [conj_lapMatrix_blowup G k hk ⟨u, a⟩ ⟨v, ⟨0, hk v⟩⟩,
      conj_allOnes_blowup k hk ⟨u, a⟩ ⟨v, ⟨0, hk v⟩⟩]
    by_cases huv : u = v <;> simp [huv, ha]
  · rw [Matrix.submatrix_apply, hdist, Matrix.add_apply]
    change (Pᵀ * (blowupGraph G k).lapMatrix ℝ * P) ⟨u, a⟩ ⟨v, b⟩ +
        (Pᵀ * allOnesMatrix (BlowupVert k) * P) ⟨u, a⟩ ⟨v, b⟩ =
      D ⟨u, ⟨a, ha⟩⟩ ⟨v, ⟨b, hb⟩⟩
    rw [conj_lapMatrix_blowup G k hk ⟨u, a⟩ ⟨v, b⟩, conj_allOnes_blowup k hk ⟨u, a⟩ ⟨v, b⟩]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceDIte, ha, hb, ↓reduceIte, ne_eq, not_false_eq_true, and_self, add_zero]
      dsimp only [D]
      rw [blockDiagMatrix_apply_same]
      simp [Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply, Subtype.ext_iff, K_real]
    · simp only [huv, ↓reduceDIte, ha, false_and, ↓reduceIte, add_zero]
      dsimp only [D]
      exact (blockDiagMatrix_apply_ne
        (fun v : V ↦ neighborWeightSum G K_real v •
          (1 + allOnesMatrix {j : Fin (k v) // j ≠ ⟨0, hk v⟩}))
        (x := ⟨u, ⟨a, ha⟩⟩) (y := ⟨v, ⟨b, hb⟩⟩) huv).symm

private lemma det_weightedLap_add_rankOne_blowup {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (k : V → ℕ) (hk : ∀ v, 1 ≤ k v) :
    let K_real : V → ℝ := fun v ↦ (k v : ℝ)
    let W : Matrix V V ℝ := SimpleGraph.weightedLapMatrix G fun x y ↦ K_real x * K_real y
    let Kmat : Matrix V V ℝ := Matrix.of fun x y ↦ K_real x * K_real y
    (W + Kmat).det =
      (∑ v : V, K_real v) ^ 2 * (∏ v : V, K_real v) * spanningTreePolyEval G K_real := by
  classical
  intro K_real W Kmat
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₀⟩ := hnt.to_nonempty
  have hKsum_ne : ∑ v : V, K_real v ≠ 0 :=
    (Finset.sum_pos (fun v _ ↦ by positivity [hk v]) ⟨r₀, Finset.mem_univ r₀⟩).ne'
  have hw_symm : ∀ x y : V, K_real x * K_real y = K_real y * K_real x := fun x y ↦ mul_comm _ _
  have hrowW : ∀ x, ∑ y, W x y = 0 := SimpleGraph.sum_row_weightedLapMatrix_eq_zero G hw_symm
  have hcolW : ∀ y, ∑ x, W x y = 0 := SimpleGraph.sum_col_weightedLapMatrix_eq_zero G _
  have hdet := det_add_smul_col_mul_row hrowW hcolW hKsum_ne 1 r₀
  rw [one_smul, mul_one] at hdet
  change (W + Kmat).det = (∑ v : V, K_real v) ^ 2 * W.adjugate r₀ r₀ at hdet
  have hadj := SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G hw_symm r₀ r₀
  have hadj' : W.adjugate r₀ r₀ = (∏ v : V, K_real v) * spanningTreePolyEval G K_real := by
    change W.adjugate r₀ r₀ = _ at hadj
    rw [hadj, spanningTreePolyEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [prod_sym2Weight_mul_eq_prod_pow_degree T.toSimpleGraph K_real, ← Finset.prod_mul_distrib]
    simp_rw [← SimpleGraph.ncard_neighborSet]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hdeg : 1 ≤ (T.toSimpleGraph.neighborSet v).ncard := by
      rw [SimpleGraph.ncard_neighborSet]
      exact degree_pos_of_connected T.isTree.connected hnt v
    have hdeg_eq : (T.toSimpleGraph.neighborSet v).ncard =
        ((T.toSimpleGraph.neighborSet v).ncard - 1) + 1 := (Nat.sub_add_cancel hdeg).symm
    conv_lhs => rw [hdeg_eq, pow_succ']
  rw [hdet, hadj']
  ring

/-- Spanning-tree count of `blowupGraph G k` expressed via `spanningTreePolyEval` and the
positive-integer neighbor-weight sums. -/
theorem spanningTreeCount_blowupGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) {k : V → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (spanningTreeCount (blowupGraph G k) : ℝ) =
      spanningTreePolyEval G (fun v ↦ (k v : ℝ)) *
        ∏ v : V, neighborWeightSum G (fun w ↦ (k w : ℝ)) v ^ (k v - 1) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₀⟩ := hnt.to_nonempty
  let B := blowupGraph G k
  let b₀ : BlowupVert k := ⟨r₀, ⟨0, hk r₀⟩⟩
  let P : Matrix (BlowupVert k) (BlowupVert k) ℝ :=
    blockDiagMatrix fun v ↦ fiberBasisMat (k v) (hk v)
  let L_B : Matrix (BlowupVert k) (BlowupVert k) ℝ := B.lapMatrix ℝ
  let J_B : Matrix (BlowupVert k) (BlowupVert k) ℝ := allOnesMatrix (BlowupVert k)
  let K_real : V → ℝ := fun v ↦ (k v : ℝ)
  let S : V → ℝ := fun v ↦ neighborWeightSum G K_real v
  let W : Matrix V V ℝ := SimpleGraph.weightedLapMatrix G fun x y ↦ K_real x * K_real y
  let Kmat : Matrix V V ℝ := Matrix.of fun x y ↦ K_real x * K_real y
  let D := blockDiagMatrix fun v : V ↦
    S v • (1 + allOnesMatrix {j : Fin (k v) // j ≠ ⟨0, hk v⟩})
  let e := blowupSplitEquiv k hk
  have hL_row : ∀ x : BlowupVert k, ∑ y : BlowupVert k, L_B x y = 0 := fun x ↦ by
    dsimp only [L_B]
    rw [← weightedLapMatrix_one_eq_lapMatrix (R := ℝ) B]
    exact SimpleGraph.sum_row_weightedLapMatrix_eq_zero B (fun _ _ ↦ rfl) x
  have hL_col : ∀ y : BlowupVert k, ∑ x : BlowupVert k, L_B x y = 0 := fun y ↦ by
    dsimp only [L_B]
    rw [← weightedLapMatrix_one_eq_lapMatrix (R := ℝ) B]
    exact SimpleGraph.sum_col_weightedLapMatrix_eq_zero B _ y
  have hP_det : P.det = ∏ v : V, K_real v := by
    dsimp only [P]
    rw [det_blockDiagMatrix]
    exact Finset.prod_congr rfl fun v _ ↦ det_fiberBasisMat (k v) (hk v)
  have hD_det : D.det = (∏ v : V, K_real v) * ∏ v : V, S v ^ (k v - 1) := by
    dsimp only [D]
    rw [det_blockDiagMatrix]
    have hterm : ∀ v : V, (S v • (1 + allOnesMatrix {j : Fin (k v) // j ≠ ⟨0, hk v⟩})).det =
        K_real v * S v ^ (k v - 1) := fun v ↦ by
      have hcard : Fintype.card {j : Fin (k v) // j ≠ ⟨0, hk v⟩} = k v - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq (⟨0, hk v⟩ : Fin (k v))]
      rw [Matrix.det_smul, det_one_add_allOnesMatrix, hcard]
      have hkv : ((k v - 1 : ℕ) : ℝ) + 1 = K_real v := by
        dsimp only [K_real]
        exact_mod_cast Nat.sub_add_cancel (hk v)
      rw [hkv, mul_comm]
    rw [Finset.prod_congr rfl fun v _ ↦ hterm v, Finset.prod_mul_distrib]
  have hKsum_eq : ∑ v : V, K_real v = (Fintype.card (BlowupVert k) : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [K_real]
  have hWK_det := det_weightedLap_add_rankOne_blowup (G := G) hV k hk
  have hLB_det : (L_B + J_B).det = (∑ v : V, K_real v) ^ 2 * (spanningTreeCount B : ℝ) := by
    have : Nonempty (BlowupVert k) := ⟨b₀⟩
    have hdet := det_add_smul_allOnes_eq_of_sum_zero hL_row hL_col 1 b₀
    rw [one_smul, mul_one, ← allOnesMatrix_def] at hdet
    change (L_B + J_B).det = (Fintype.card (BlowupVert k) : ℝ) ^ 2 * L_B.adjugate b₀ b₀ at hdet
    rw [hdet, hKsum_eq, adjugate_lapMatrix_eq_card_spanningTree B b₀ b₀, ← spanningTreeCount_def]
  have hLHS_RHS :
      (∏ v : V, K_real v) ^ 2 * ((∑ v : V, K_real v) ^ 2 * (spanningTreeCount B : ℝ)) =
        (∏ v : V, K_real v) ^ 2 *
          ((∑ v : V, K_real v) ^ 2 *
            (spanningTreePolyEval G K_real * ∏ v : V, S v ^ (k v - 1))) := by
    calc
      (∏ v : V, K_real v) ^ 2 * ((∑ v : V, K_real v) ^ 2 * (spanningTreeCount B : ℝ))
          = P.det * (L_B + J_B).det * P.det := by rw [hP_det, hLB_det]; ring
      _ = (Pᵀ * (L_B + J_B) * P).det := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      _ = ((Pᵀ * (L_B + J_B) * P).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
      _ = (Matrix.fromBlocks (W + Kmat) 0 0 D).det := by rw [submatrix_conj_blowup G k hk]
      _ = (W + Kmat).det * D.det := Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = (∏ v : V, K_real v) ^ 2 *
            ((∑ v : V, K_real v) ^ 2 *
              (spanningTreePolyEval G K_real * ∏ v : V, S v ^ (k v - 1))) := by
          rw [hWK_det, hD_det]
          ring
  have hprod_ne : (∏ v : V, K_real v) ^ 2 ≠ 0 := by
    have hne : ∏ v : V, K_real v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      have hv := hk v
      dsimp only [K_real]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero 2 hne
  have hKsum_sq_ne : (∑ v : V, K_real v) ^ 2 ≠ 0 := by
    have hpos : 0 < ∑ v : V, K_real v :=
      Finset.sum_pos (fun v _ ↦ by positivity [hk v]) ⟨r₀, Finset.mem_univ r₀⟩
    exact pow_ne_zero 2 hpos.ne'
  exact mul_left_cancel₀ hKsum_sq_ne (mul_left_cancel₀ hprod_ne hLHS_RHS)

private lemma nonempty_parts_of_connected_bipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y) (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) : X.Nonempty ∧ Y.Nonempty := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ =>
    rcases hbip.mem_of_adj hab with ⟨huX, hbY⟩ | ⟨huY, hbX⟩
    · exact ⟨⟨u, huX⟩, ⟨b, hbY⟩⟩
    · exact ⟨⟨b, hbX⟩, ⟨u, huY⟩⟩

/-- Positive-integer specialization of the polynomial Ferrers inequality, derived by applying
`ferrers_bound` to `blowupGraph G k`. -/
theorem ferrers_bound_positive_int {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (hconn : G.Connected) (hV : 2 ≤ Fintype.card V)
    {k : V → ℕ} (hk : ∀ v, 1 ≤ k v) :
    spanningTreePolyEval G (fun v ↦ (k v : ℝ)) *
        (∑ x ∈ X, (k x : ℝ)) * (∑ y ∈ Y, (k y : ℝ)) ≤
      ∏ v : V, neighborWeightSum G (fun w ↦ (k w : ℝ)) v := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hX, hY⟩ := nonempty_parts_of_connected_bipartite hbip hconn hV
  have hbip' := isBipartiteWith_blowupGraph hbip k
  have huniv' := blowupLeft_union_blowupRight huniv k
  have hconn' := connected_blowupGraph hconn hV hk
  have hX' := blowupLeft_nonempty hX hk
  have hY' := blowupRight_nonempty hY hk
  have hfb := ferrers_bound hbip' huniv' hconn' hX' hY'
  rw [spanningTreeCount_blowupGraph hV hk, ferrersInvariant_def, degProd_eq_prod_degree,
    card_blowupLeft, card_blowupRight] at hfb
  let S : V → ℝ := fun v ↦ neighborWeightSum G (fun w ↦ (k w : ℝ)) v
  have hdeg_prod : (∏ a : BlowupVert k, ((blowupGraph G k).degree a : ℝ)) =
      (∏ v : V, S v) * ∏ v : V, S v ^ (k v - 1) := by
    rw [Fintype.prod_sigma]
    have hinner : ∀ v : V, (∏ _i : Fin (k v), ((blowupGraph G k).degree ⟨v, _i⟩ : ℝ)) =
        S v * S v ^ (k v - 1) := fun v ↦ by
      have hconst : ∀ i : Fin (k v), ((blowupGraph G k).degree ⟨v, i⟩ : ℝ) = S v := fun i ↦ by
        rw [degree_blowupGraph G k ⟨v, i⟩, Nat.cast_sum]
        exact (neighborWeightSum_eq_sum_neighborFinset G (fun w ↦ (k w : ℝ)) v).symm
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hkv : k v = (k v - 1) + 1 := (Nat.sub_add_cancel (hk v)).symm
      conv_lhs => rw [hkv, pow_succ']
    rw [Finset.prod_congr rfl fun v _ ↦ hinner v, Finset.prod_mul_distrib]
  have hS_pos : ∀ v : V, 0 < S v := fun v ↦ by
    have hdeg_pos : 0 < G.degree v := degree_pos_of_connected hconn hnt v
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    dsimp only [S]
    rw [neighborWeightSum_eq_sum_neighborFinset]
    exact Finset.sum_pos (fun w _ ↦ by positivity [hk w]) hdeg_pos
  have hS_pow_pos : 0 < ∏ v : V, S v ^ (k v - 1) :=
    Finset.prod_pos fun v _ ↦ pow_pos (hS_pos v) (k v - 1)
  have hX_pos : 0 < ∑ x ∈ X, (k x : ℝ) :=
    Finset.sum_pos (fun x _ ↦ by positivity [hk x]) hX
  have hY_pos : 0 < ∑ y ∈ Y, (k y : ℝ) :=
    Finset.sum_pos (fun y _ ↦ by positivity [hk y]) hY
  have hXY_pos : 0 < (∑ x ∈ X, (k x : ℝ)) * (∑ y ∈ Y, (k y : ℝ)) := mul_pos hX_pos hY_pos
  have hfb' : spanningTreePolyEval G (fun v ↦ (k v : ℝ)) * (∏ v : V, S v ^ (k v - 1)) ≤
      ((∏ v : V, S v) / ((∑ x ∈ X, (k x : ℝ)) * (∑ y ∈ Y, (k y : ℝ)))) *
        (∏ v : V, S v ^ (k v - 1)) := by
    calc
      spanningTreePolyEval G (fun v ↦ (k v : ℝ)) * (∏ v : V, S v ^ (k v - 1))
          ≤ ((degProd (blowupGraph G k) : ℝ) /
              (((∑ x ∈ X, k x) * (∑ y ∈ Y, k y) : ℕ) : ℝ)) := hfb
      _ = ((∏ v : V, S v) / ((∑ x ∈ X, (k x : ℝ)) * (∑ y ∈ Y, (k y : ℝ)))) *
            (∏ v : V, S v ^ (k v - 1)) := by
          rw [degProd_eq_prod_degree, Nat.cast_prod, hdeg_prod, Nat.cast_mul, Nat.cast_sum,
            Nat.cast_sum]
          ring
  have hdiv := le_of_mul_le_mul_right hfb' hS_pow_pos
  rw [mul_assoc]
  exact (le_div_iff₀ hXY_pos).mp hdiv

end BlowupReduction

/-! ### 5. Homogeneity, continuity, and main Polynomial Corollary -/

section PolynomialCorollary

/-- Homogeneity of `spanningTreePolyEval`: for `2 ≤ |V|`, scaling weights by `c` multiplies
`spanningTreePolyEval G z` by `c ^ (|V| - 2)`. -/
theorem spanningTreePolyEval_smul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (c : ℝ) (z : V → ℝ) :
    spanningTreePolyEval G (fun v ↦ c * z v) =
      c ^ (Fintype.card V - 2) * spanningTreePolyEval G z := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [spanningTreePolyEval_def, spanningTreePolyEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsum_deg_sub : ∑ v : V, (T.toSimpleGraph.degree v - 1) = Fintype.card V - 2 := by
    have hdeg : ∀ v : V, 1 ≤ T.toSimpleGraph.degree v := fun v ↦
      degree_pos_of_connected T.isTree.connected hnt v
    have hadd : ∑ v : V, (T.toSimpleGraph.degree v - 1) + Fintype.card V =
        ∑ v : V, T.toSimpleGraph.degree v := by
      have h1 : (∑ _v : V, 1) = Fintype.card V := by simp
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg v)
    have hshake := T.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have hcard := SimpleGraph.card_edgeFinset_spanningTree T
    omega
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_deg_sub]

/-- **Polynomial Corollary of Ehrenborg's Ferrers bound** (evaluated form): for any bipartite
graph `G` with parts `(X, Y)` covering `Finset.univ` and any nonnegative vertex weights
`z : V → ℝ`, `spanningTreePolyEval G z * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤
∏ v, neighborWeightSum G z v`. -/
theorem ferrers_polynomial_corollary_eval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    spanningTreePolyEval G z * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤
      ∏ v : V, neighborWeightSum G z v := by
  classical
  have hRHS_nonneg : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → 0 ≤ ∏ v : V, neighborWeightSum G w v :=
    fun w hw ↦ Finset.prod_nonneg fun v _ ↦ neighborWeightSum_nonneg G hw v
  by_cases hconn : G.Connected
  · by_cases hV : 2 ≤ Fintype.card V
    · let k : ℕ → V → ℕ := fun m v ↦ Nat.floor ((m : ℝ) * z v) + 1
      let zm : ℕ → V → ℝ := fun m v ↦ (k m v : ℝ) / (m : ℝ)
      have hk : ∀ m v, 1 ≤ k m v := fun m v ↦ Nat.le_add_left 1 _
      have hineq_m : ∀ m : ℕ, 1 ≤ m →
          spanningTreePolyEval G (zm m) * (∑ x ∈ X, zm m x) * (∑ y ∈ Y, zm m y) ≤
            ∏ v : V, neighborWeightSum G (zm m) v := fun m hm ↦ by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hzm_eq : zm m = fun v ↦ (m : ℝ)⁻¹ * (k m v : ℝ) := by
          ext v
          simp only [zm, div_eq_inv_mul]
        have hLHS_scale :
            spanningTreePolyEval G (zm m) * (∑ x ∈ X, zm m x) * (∑ y ∈ Y, zm m y) =
              (m : ℝ)⁻¹ ^ Fintype.card V *
                (spanningTreePolyEval G (fun v ↦ (k m v : ℝ)) *
                  (∑ x ∈ X, (k m x : ℝ)) * (∑ y ∈ Y, (k m y : ℝ))) := by
          rw [hzm_eq, spanningTreePolyEval_smul G hV (m : ℝ)⁻¹ (fun v ↦ (k m v : ℝ))]
          simp only [← Finset.mul_sum]
          have hpow : (m : ℝ)⁻¹ ^ (Fintype.card V - 2) * (m : ℝ)⁻¹ * (m : ℝ)⁻¹ =
              (m : ℝ)⁻¹ ^ Fintype.card V := by
            rw [← pow_succ, ← pow_succ, show Fintype.card V - 2 + 1 + 1 = Fintype.card V by omega]
          rw [← hpow]
          ring
        have hRHS_scale :
            ∏ v : V, neighborWeightSum G (zm m) v =
              (m : ℝ)⁻¹ ^ Fintype.card V *
                ∏ v : V, neighborWeightSum G (fun w ↦ (k m w : ℝ)) v := by
          simp_rw [hzm_eq, neighborWeightSum_smul, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ]
        rw [hLHS_scale, hRHS_scale]
        exact mul_le_mul_of_nonneg_left
          (ferrers_bound_positive_int hbip huniv hconn hV (hk m)) (by positivity)
      have hz_lim : ∀ v : V, Filter.Tendsto (fun m : ℕ ↦ zm m v) Filter.atTop (nhds (z v)) := by
        intro v
        have hlo : ∀ᶠ m : ℕ in Filter.atTop, z v ≤ zm m v := by
          refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hlt : (m : ℝ) * z v < (k m v : ℝ) := by
            dsimp only [k]
            push_cast
            exact Nat.lt_floor_add_one ((m : ℝ) * z v)
          exact le_of_lt ((lt_div_iff₀ hm_pos).mpr (by linarith))
        have hhi : ∀ᶠ m : ℕ in Filter.atTop, zm m v ≤ z v + (m : ℝ)⁻¹ := by
          refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hle : (k m v : ℝ) ≤ (m : ℝ) * z v + 1 := by
            dsimp only [k]
            push_cast
            have hfl : ((Nat.floor ((m : ℝ) * z v) : ℕ) : ℝ) ≤ (m : ℝ) * z v :=
              Nat.floor_le (mul_nonneg hm_pos.le (hz v))
            linarith
          rw [div_le_iff₀ hm_pos]
          calc
            (k m v : ℝ) ≤ (m : ℝ) * z v + 1 := hle
            _ = (z v + (m : ℝ)⁻¹) * (m : ℝ) := by field_simp [hm_pos.ne']
        have htop : Filter.Tendsto (fun m : ℕ ↦ z v + (m : ℝ)⁻¹) Filter.atTop (nhds (z v)) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := z v)).add tendsto_inv_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi
      have hLHS_lim : Filter.Tendsto
          (fun m : ℕ ↦ spanningTreePolyEval G (zm m) * (∑ x ∈ X, zm m x) * (∑ y ∈ Y, zm m y))
          Filter.atTop
          (nhds (spanningTreePolyEval G z * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y))) := by
        have hP_lim : Filter.Tendsto (fun m : ℕ ↦ spanningTreePolyEval G (zm m))
            Filter.atTop (nhds (spanningTreePolyEval G z)) := by
          simp_rw [spanningTreePolyEval_def]
          exact tendsto_finsetSum Finset.univ fun T _ ↦
            tendsto_finsetProd Finset.univ fun v _ ↦ (hz_lim v).pow _
        have hX_lim : Filter.Tendsto (fun m : ℕ ↦ ∑ x ∈ X, zm m x)
            Filter.atTop (nhds (∑ x ∈ X, z x)) :=
          tendsto_finsetSum X fun x _ ↦ hz_lim x
        have hY_lim : Filter.Tendsto (fun m : ℕ ↦ ∑ y ∈ Y, zm m y)
            Filter.atTop (nhds (∑ y ∈ Y, z y)) :=
          tendsto_finsetSum Y fun y _ ↦ hz_lim y
        exact (hP_lim.mul hX_lim).mul hY_lim
      have hRHS_lim : Filter.Tendsto (fun m : ℕ ↦ ∏ v : V, neighborWeightSum G (zm m) v)
          Filter.atTop (nhds (∏ v : V, neighborWeightSum G z v)) := by
        refine tendsto_finsetProd Finset.univ fun v _ ↦ ?_
        simp_rw [neighborWeightSum_eq_sum_neighborFinset]
        exact tendsto_finsetSum (G.neighborFinset v) fun u _ ↦ hz_lim u
      exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun m ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h0 : zm 0 = fun _ ↦ 0 := funext fun v ↦ by simp [zm]
          rw [h0]
          have hLHS0 : spanningTreePolyEval G (fun _ ↦ 0) * (∑ x ∈ X, (0 : ℝ)) *
              (∑ y ∈ Y, (0 : ℝ)) = 0 := by
            simp
          rw [hLHS0]
          exact hRHS_nonneg (fun _ ↦ 0) (fun _ ↦ le_refl 0)
        · exact hineq_m m hm
    · have hcard : X.card + Y.card ≤ 1 := by
        have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
        omega
      have hLHS0 : spanningTreePolyEval G z * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) = 0 := by
        have hXY : X = ∅ ∨ Y = ∅ := by
          by_contra hne
          push Not at hne
          have hX1 := Finset.card_pos.mpr hne.1
          have hY1 := Finset.card_pos.mpr hne.2
          omega
        rcases hXY with rfl | rfl <;> simp
      rw [hLHS0]
      exact hRHS_nonneg z hz
  · rw [spanningTreePolyEval_eq_zero_of_not_connected hconn z, zero_mul, zero_mul]
    exact hRHS_nonneg z hz

/-- **Polynomial Corollary of Ehrenborg's Ferrers bound** (multivariate polynomial form): for any
bipartite graph `G` with parts `(X, Y)` covering `Finset.univ` and any nonnegative real weights
`z : V → ℝ`, `MvPolynomial.eval z (spanningTreePoly G) * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤
∏ v, neighborWeightSum G z v`. -/
theorem ferrers_polynomial_corollary {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith X Y)
    (huniv : X ∪ Y = Finset.univ) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    MvPolynomial.eval z (spanningTreePoly G) * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤
      ∏ v : V, neighborWeightSum G z v := by
  rw [eval_spanningTreePoly]
  exact ferrers_polynomial_corollary_eval hbip huniv z hz

/-- **Polynomial Corollary of Ehrenborg's Ferrers bound** (`neighborFinset` form). -/
theorem ferrers_polynomial_corollary_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [∀ v, Fintype ↑(G.neighborSet v)] {X Y : Finset V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Finset.univ) (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    MvPolynomial.eval z (spanningTreePoly G) * (∑ x ∈ X, z x) * (∑ y ∈ Y, z y) ≤
      ∏ v : V, ∑ u ∈ G.neighborFinset v, z u := by
  have h := ferrers_polynomial_corollary hbip huniv z hz
  have hprod : (∏ v : V, neighborWeightSum G z v) = ∏ v : V, ∑ u ∈ G.neighborFinset v, z u :=
    Finset.prod_congr rfl fun v _ ↦ neighborWeightSum_eq_sum_neighborFinset G z v
  rwa [hprod] at h

end PolynomialCorollary

/-! ### 6. Concrete non-degenerate witness on `path5Graph` -/

section ConcreteWitness

/-- The path graph `path5Graph` on `Fin 5` is a tree. -/
theorem isTree_path5 : path5Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    ← path5Graph.edgeFinset_card, Nat.card_eq_fintype_card]
  exact ⟨connected_path5, by decide⟩

/-- Since `path5Graph` is a tree, `spanningTreePolyEval path5Graph z = z 1 * z 2 * z 3`. -/
theorem spanningTreePolyEval_path5 (z : Fin 5 → ℝ) :
    spanningTreePolyEval path5Graph z = z 1 * z 2 * z 3 := by
  classical
  let T₀ : path5Graph.SpanningTree := ⟨path5Graph, le_rfl, isTree_path5⟩
  have hsub : Subsingleton path5Graph.SpanningTree :=
    Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← spanningTreeCount_def, spanningTreeCount_path5])
  rw [spanningTreePolyEval_def, Finset.sum_eq_single T₀
    (fun T _ hT ↦ absurd (Subsingleton.elim T T₀) hT)
    (fun hm ↦ absurd (Finset.mem_univ T₀) hm)]
  have hdeg0 : (path5Graph.neighborSet 0).ncard = 1 := by
    rw [SimpleGraph.ncard_neighborSet]; decide
  have hdeg1 : (path5Graph.neighborSet 1).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet]; decide
  have hdeg2 : (path5Graph.neighborSet 2).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet]; decide
  have hdeg3 : (path5Graph.neighborSet 3).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet]; decide
  have hdeg4 : (path5Graph.neighborSet 4).ncard = 1 := by
    rw [SimpleGraph.ncard_neighborSet]; decide
  rw [Fin.prod_univ_five]
  simp_rw [← SimpleGraph.ncard_neighborSet]
  change z 0 ^ ((path5Graph.neighborSet 0).ncard - 1) *
      z 1 ^ ((path5Graph.neighborSet 1).ncard - 1) *
      z 2 ^ ((path5Graph.neighborSet 2).ncard - 1) *
      z 3 ^ ((path5Graph.neighborSet 3).ncard - 1) *
      z 4 ^ ((path5Graph.neighborSet 4).ncard - 1) = z 1 * z 2 * z 3
  rw [hdeg0, hdeg1, hdeg2, hdeg3, hdeg4]
  ring

/-- Non-degenerate witness for `ferrers_polynomial_corollary` on `path5Graph` with non-constant
nonnegative weights `z = ![0, 2, 3, 5, 7]` (having a `0` entry at vertex `0`). -/
theorem witness_polynomial_corollary_path5 :
    let z : Fin 5 → ℝ := ![0, 2, 3, 5, 7]
    spanningTreePolyEval path5Graph z = 30 ∧
      MvPolynomial.eval z (spanningTreePoly path5Graph) = 30 ∧
      (∑ x ∈ path5X, z x) * (∑ y ∈ path5Y, z y) = 70 ∧
      ∏ v : Fin 5, neighborWeightSum path5Graph z v = 2100 ∧
      MvPolynomial.eval z (spanningTreePoly path5Graph) *
          (∑ x ∈ path5X, z x) * (∑ y ∈ path5Y, z y) ≤
        ∏ v : Fin 5, neighborWeightSum path5Graph z v := by
  intro z
  have hz : ∀ v : Fin 5, 0 ≤ z v := fun v ↦ by
    fin_cases v <;> simp [z]
  have hP : spanningTreePolyEval path5Graph z = 30 := by
    rw [spanningTreePolyEval_path5]
    simp [z]
    norm_num
  have hP_eval : MvPolynomial.eval z (spanningTreePoly path5Graph) = 30 := by
    rw [eval_spanningTreePoly, hP]
  have hX : ∑ x ∈ path5X, z x = 10 := by
    have hx : path5X = ({0, 2, 4} : Finset (Fin 5)) := by decide
    rw [hx, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [z]
    norm_num
  have hY : ∑ y ∈ path5Y, z y = 7 := by
    have hy : path5Y = ({1, 3} : Finset (Fin 5)) := by decide
    rw [hy, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [z]
    norm_num
  have hXY : (∑ x ∈ path5X, z x) * (∑ y ∈ path5Y, z y) = 70 := by
    rw [hX, hY]
    norm_num
  have hN : ∏ v : Fin 5, neighborWeightSum path5Graph z v = 2100 := by
    have hnf0 : path5Graph.neighborFinset 0 = {1} := by decide
    have hnf1 : path5Graph.neighborFinset 1 = {0, 2} := by decide
    have hnf2 : path5Graph.neighborFinset 2 = {1, 3} := by decide
    have hnf3 : path5Graph.neighborFinset 3 = {2, 4} := by decide
    have hnf4 : path5Graph.neighborFinset 4 = {3} := by decide
    simp only [neighborWeightSum_eq_sum_neighborFinset, Fin.prod_univ_five, hnf0, hnf1, hnf2,
      hnf3, hnf4, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4)]
    simp [z]
    norm_num
  exact ⟨hP, hP_eval, hXY, hN,
    ferrers_polynomial_corollary isBipartiteWith_path5.1 isBipartiteWith_path5.2 z hz⟩

end ConcreteWitness

end Papers.arxiv_2603_17997
