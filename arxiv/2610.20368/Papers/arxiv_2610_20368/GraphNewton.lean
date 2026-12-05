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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2610_20368.RankBijection

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Graph Newton Polynomials, Unitriangular Change of Basis, and Evaluation Matrices

Formalizes Kemp–Ramgoolam graph Newton polynomials $N_T$, their monic leading-term structure and
unitriangular expansion $N_T = \sum_{S \in V_L} U_{S,T} m_S$ in graph monomials, the graph
monomial evaluation matrix $\mathcal{M}$ and Newton evaluation matrix $\mathcal{N} = \mathcal{M} U$
with $\det \mathcal{M} = \det \mathcal{N}$, the one-layer Newton–Vandermonde specialization, and
the initial-segment criterion for lower triangularity of $\mathcal{N}$ (`rem:nontri`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20368.DegeneracyGraph.Eigenvalues`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.evalPoint`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.evalAtNode`: node eigenvalue assignments and
  polynomial evaluation at final nodes.
- `Papers.arxiv_2610_20368.DegeneracyGraph.graphNewtonLayerFactor`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.graphNewtonPoly`: graph Newton polynomials $N_T$
  (`eq:graphNewton`), leading coefficient $1$ at $m_T$ (`eq:leadingterm`), and exponent bounds.
- `Papers.arxiv_2610_20368.DegeneracyGraph.newtonChangeMatrix`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.graphNewtonPoly_eq_sum_newtonChangeMatrix`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.det_newtonChangeMatrix`: unitriangular change-of-basis
  matrix $U$ (`eq:Umatrix`) with $\det U = 1$.
- `Papers.arxiv_2610_20368.DegeneracyGraph.monomialEvalMatrix`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.newtonEvalMatrix`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.newtonEvalMatrix_eq_monomialEvalMatrix_mul`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.det_monomialEvalMatrix_eq_det_newtonEvalMatrix`:
  evaluation matrices $\mathcal{M}$ (`eq:Mmatrix`) and $\mathcal{N}$ (`eq:Nmatrix`), diagonal
  formula (`eq:diagonal`), and $\det \mathcal{M} = \det \mathcal{N}$ (`eq:changebasisdet`).
- `Papers.arxiv_2610_20368.IsInitialSegment`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.newtonEvalMatrix_eq_zero_of_lt_of_initialSegment`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.all_admissible_initialSegment_two_layer_iff`:
  one-layer Newton–Vandermonde specialization and initial-segment triangularity (`rem:nontri`).

## Source correspondence

Formalizes `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:graphNewton`, the
one-layer specialization of Section `sec:evalNewton`, and Remark `rem:nontri`:
- `eq:graphNewton`, `eq:leadingterm`: `DegeneracyGraph.graphNewtonPoly`,
  `DegeneracyGraph.coeff_expVec_graphNewtonPoly_eq_one`,
  `DegeneracyGraph.le_expVec_of_coeff_graphNewtonPoly_ne_zero`.
- `eq:Umatrix`, `eq:Mmatrix`, `eq:Nmatrix`, `eq:changebasisdet`, `eq:diagonal`:
  `DegeneracyGraph.newtonChangeMatrix`, `DegeneracyGraph.det_newtonChangeMatrix`,
  `DegeneracyGraph.monomialEvalMatrix`, `DegeneracyGraph.newtonEvalMatrix`,
  `DegeneracyGraph.newtonEvalMatrix_diag`,
  `DegeneracyGraph.det_monomialEvalMatrix_eq_det_newtonEvalMatrix`.
- `sec:evalNewton` (one-layer case) and Remark after `thm:KR`:
  `DegeneracyGraph.monomialEvalMatrix_one_layer_eq_vandermonde`,
  `DegeneracyGraph.newtonEvalMatrix_one_layer_eq_zero_of_lt`,
  `DegeneracyGraph.det_newtonEvalMatrix_one_layer`.
- `rem:nontri`: `IsInitialSegment`,
  `DegeneracyGraph.newtonEvalMatrix_eq_zero_of_lt_of_initialSegment`,
  `DegeneracyGraph.all_admissible_initialSegment_two_layer_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20368

/-! ### Coefficient lemma for products of single-variable polynomials -/

private theorem coeff_prod_aeval_X_finset {R : Type*} [CommSemiring R] {L : ℕ}
    (P : Fin L → Polynomial R) (s : Finset (Fin L)) (m : Fin L →₀ ℕ) :
    (∏ j ∈ s, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) R) (P j)).coeff m =
      if ∀ j, j ∉ s → m j = 0 then ∏ j ∈ s, (P j).coeff (m j) else 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const]
    rw [MvPolynomial.coeff_one]
    have hiff : m = 0 ↔ ∀ j : Fin L, m j = 0 := Finsupp.ext_iff
    by_cases hm : m = 0
    · subst hm; simp
    · have hnot : ¬∀ j : Fin L, m j = 0 := mt hiff.mpr hm
      rw [ite_eq_right (Ne.symm hm), ite_eq_right hnot]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have haeval : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin L) R) (P i) =
        ∑ k ∈ Finset.range ((P i).natDegree + 1),
          MvPolynomial.monomial (Finsupp.single i k) ((P i).coeff k) := by
      conv_lhs => rw [Polynomial.as_sum_range (P i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
        Finsupp.prod_single_index]
      exact pow_zero _
    rw [haeval, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ k : ℕ,
        (MvPolynomial.monomial (Finsupp.single i k) ((P i).coeff k) *
          ∏ j ∈ s, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) R) (P j)).coeff m =
        if k = m i ∧ ∀ j, j ∉ insert i s → m j = 0 then
          (P i).coeff k * ∏ j ∈ s, (P j).coeff (m j)
        else 0 := by
      intro k
      rw [MvPolynomial.coeff_monomial_mul']
      have hle_iff : Finsupp.single i k ≤ m ↔ k ≤ m i := by
        refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simpa using h
        · rw [Finsupp.single_eq_of_ne hji]
          exact Nat.zero_le _
      by_cases hcond : k = m i ∧ ∀ j, j ∉ insert i s → m j = 0
      · rw [ite_eq_left hcond]
        rcases hcond with ⟨rfl, hall⟩
        rw [ite_eq_left (hle_iff.mpr le_rfl), ih]
        have hs0 : ∀ j, j ∉ s → (m - Finsupp.single i (m i)) j = 0 := by
          intro j hj
          rw [Finsupp.tsub_apply]
          by_cases hji : j = i
          · subst hji; simp
          · rw [Finsupp.single_eq_of_ne hji, tsub_zero]
            exact hall j (by simp [hji, hj])
        rw [ite_eq_left hs0]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun hEq ↦ hi (hEq ▸ hj)
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero]
      · rw [ite_eq_right hcond]
        by_cases hle : Finsupp.single i k ≤ m
        · rw [ite_eq_left hle, ih]
          have hkm : k ≤ m i := hle_iff.mp hle
          have hnot_s : ¬∀ j, j ∉ s → (m - Finsupp.single i k) j = 0 := by
            intro hs0
            apply hcond
            refine ⟨le_antisymm hkm ?_, fun j hj ↦ ?_⟩
            · have hi0 := hs0 i hi
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at hi0
              omega
            · have hji : j ≠ i := fun hEq ↦ hj (hEq ▸ Finset.mem_insert_self i s)
              have hjs : j ∉ s := fun hmems ↦ hj (Finset.mem_insert_of_mem hmems)
              have hj0 := hs0 j hjs
              rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero] at hj0
          rw [ite_eq_right hnot_s, mul_zero]
        · rw [ite_eq_right hle]
    simp_rw [hterm]
    split_ifs with hall
    · rw [Finset.prod_insert hi]
      by_cases hmi : m i < (P i).natDegree + 1
      · rw [Finset.sum_eq_single (m i)]
        · exact ite_eq_left ⟨rfl, hall⟩
        · intro k _ hk; exact ite_eq_right fun h ↦ hk h.1
        · intro hnot; exact absurd (Finset.mem_range.mpr hmi) hnot
      · have hcoeff0 : (P i).coeff (m i) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff0, zero_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        have hk_ne : k ≠ m i := by omega
        exact ite_eq_right fun h ↦ hk_ne h.1
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact ite_eq_right fun h ↦ hall h.2

private theorem coeff_prod_aeval_X {R : Type*} [CommSemiring R] {L : ℕ}
    (P : Fin L → Polynomial R) (m : Fin L →₀ ℕ) :
    (∏ j : Fin L, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) R) (P j)).coeff m =
      ∏ j : Fin L, (P j).coeff (m j) := by
  simpa using coeff_prod_aeval_X_finset P Finset.univ m

/-! ### Initial-segment predicate on linearly ordered finite sets -/

/-- A subset $s \subseteq t$ is an **initial segment** of $t$ if every element of $t$ strictly
smaller than an element of $s$ also belongs to $s$ (`rem:nontri`). -/
def IsInitialSegment {α : Type*} [Preorder α] (s t : Finset α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t → y < x → y ∈ s

theorem isInitialSegment_def {α : Type*} [Preorder α] (s t : Finset α) :
    IsInitialSegment s t ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t → y < x → y ∈ s := by
  rfl

@[simp]
theorem isInitialSegment_self {α : Type*} [Preorder α] (t : Finset α) :
    IsInitialSegment t t :=
  fun _ _ _ hy _ ↦ hy

namespace DegeneracyGraph

/-! ### Node eigenvalues and evaluation at final nodes -/

section Evaluation

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Assignment of eigenvalues $x^{(i)}_u \in R$ to every node $u \in V_i$ across layers
$1 \le i \le L$. -/
abbrev Eigenvalues (R : Type*) : Type _ :=
  ∀ i : Fin L, Γ.Node i.succ → R

/-- Joint eigenvalue tuple $(x^{(1)}_{v_1(T)}, \dots, x^{(L)}_{v_L(T)}) \in R^L$ at a final node
$T \in V_L$. -/
def evalPoint {R : Type*} (x : Γ.Eigenvalues R) (T : Γ.FinalNode) : Fin L → R :=
  fun i ↦ x i (Γ.ancestor T i.succ)

theorem evalPoint_def {R : Type*} (x : Γ.Eigenvalues R) (T : Γ.FinalNode) :
    Γ.evalPoint x T = fun i ↦ x i (Γ.ancestor T i.succ) := by
  rfl

@[simp]
theorem evalPoint_apply {R : Type*} (x : Γ.Eigenvalues R) (T : Γ.FinalNode) (i : Fin L) :
    Γ.evalPoint x T i = x i (Γ.ancestor T i.succ) := by
  rfl

/-- Evaluates a polynomial $P \in R[C_1, \dots, C_L]$ at the joint eigenvalue tuple of
$T \in V_L$. -/
noncomputable def evalAtNode {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (P : MvPolynomial (Fin L) R) : R :=
  MvPolynomial.eval (Γ.evalPoint x T) P

theorem evalAtNode_def {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (P : MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T P = MvPolynomial.eval (Γ.evalPoint x T) P := by
  rfl

@[simp]
theorem evalAtNode_C {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (c : R) :
    Γ.evalAtNode x T (MvPolynomial.C c) = c := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_X {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (i : Fin L) :
    Γ.evalAtNode x T (MvPolynomial.X i) = x i (Γ.ancestor T i.succ) := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_zero {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode) :
    Γ.evalAtNode x T 0 = 0 := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_one {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode) :
    Γ.evalAtNode x T 1 = 1 := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_add {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode)
    (P Q : MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T (P + Q) = Γ.evalAtNode x T P + Γ.evalAtNode x T Q := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_sub {R : Type*} [CommRing R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode)
    (P Q : MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T (P - Q) = Γ.evalAtNode x T P - Γ.evalAtNode x T Q := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_mul {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode)
    (P Q : MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T (P * Q) = Γ.evalAtNode x T P * Γ.evalAtNode x T Q := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_pow {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (T : Γ.FinalNode)
    (P : MvPolynomial (Fin L) R) (n : ℕ) :
    Γ.evalAtNode x T (P ^ n) = (Γ.evalAtNode x T P) ^ n := by
  simp [evalAtNode]

@[simp]
theorem evalAtNode_sum {R : Type*} [CommSemiring R] {ι : Type*} (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (s : Finset ι) (f : ι → MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T (∑ k ∈ s, f k) = ∑ k ∈ s, Γ.evalAtNode x T (f k) := by
  simp [evalAtNode, map_sum]

@[simp]
theorem evalAtNode_prod {R : Type*} [CommSemiring R] {ι : Type*} (x : Γ.Eigenvalues R)
    (T : Γ.FinalNode) (s : Finset ι) (f : ι → MvPolynomial (Fin L) R) :
    Γ.evalAtNode x T (∏ k ∈ s, f k) = ∏ k ∈ s, Γ.evalAtNode x T (f k) := by
  simp [evalAtNode, map_prod]

/-- Evaluates `graphMonomialPoly R r` at a final node $T'$. -/
theorem evalAtNode_graphMonomialPoly {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (T' : Γ.FinalNode) (r : RankData L) :
    Γ.evalAtNode x T' (graphMonomialPoly R r) =
      ∏ i : Fin L, (x i (Γ.ancestor T' i.succ)) ^ r.expVec i := by
  rw [evalAtNode_def, graphMonomialPoly_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype]
  · rfl
  · intro i; simp

end Evaluation

/-! ### Graph Newton polynomials and unitriangular change of basis -/

section GraphNewton

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Set of earlier admissible siblings of $v_{j+1}(T)$ in $R_{j+1}(v_j(T); d_{j+2}(T),\dots,d_L(T))$
contributing linear factors at layer $j$ of $N_T$. -/
def earlierAdmissible {L : ℕ} (Γ : DegeneracyGraph L) (hL : 1 ≤ L) (T : Γ.FinalNode)
    (j : Fin L) : Finset (Γ.Node j.succ) :=
  (Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
    ((Γ.rankDataOfNode hL T).tailFrom j)).filter (· < Γ.ancestor T j.succ)

theorem earlierAdmissible_def (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    Γ.earlierAdmissible hL T j =
      (Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom j)).filter (· < Γ.ancestor T j.succ) := by
  rfl

@[simp, grind =]
theorem mem_earlierAdmissible_iff {hL : 1 ≤ L} {T : Γ.FinalNode} {j : Fin L}
    {w : Γ.Node j.succ} :
    w ∈ Γ.earlierAdmissible hL T j ↔
      w ∈ Γ.admissibleChildren j (Γ.ancestor T j.castSucc)
        ((Γ.rankDataOfNode hL T).tailFrom j) ∧ w < Γ.ancestor T j.succ := by
  simp [earlierAdmissible]

@[simp]
theorem card_earlierAdmissible (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    (Γ.earlierAdmissible hL T j).card = (Γ.rankDataOfNode hL T).expVec j := by
  rw [earlierAdmissible_def, ← ordRank_def]
  exact Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T j

/-- Univariate monic polynomial $\prod_{w \in \text{earlierAdmissible}} (t - x^{(j+1)}_w) \in R[t]$
at layer $j$. -/
noncomputable def graphNewtonUniPoly {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) : Polynomial R :=
  ∏ w ∈ Γ.earlierAdmissible hL T j, (Polynomial.X - Polynomial.C (x j w))

theorem graphNewtonUniPoly_def {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    Γ.graphNewtonUniPoly x hL T j =
      ∏ w ∈ Γ.earlierAdmissible hL T j, (Polynomial.X - Polynomial.C (x j w)) := by
  rfl

theorem monic_graphNewtonUniPoly {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    (Γ.graphNewtonUniPoly x hL T j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C (x j w)

@[simp]
theorem natDegree_graphNewtonUniPoly {R : Type*} [CommRing R] [Nontrivial R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    (Γ.graphNewtonUniPoly x hL T j).natDegree = (Γ.rankDataOfNode hL T).expVec j := by
  rw [graphNewtonUniPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun w _ ↦ Polynomial.monic_X_sub_C (x j w))]
  simp_rw [Polynomial.natDegree_X_sub_C]
  rw [Finset.sum_const, smul_eq_mul, mul_one, Γ.card_earlierAdmissible hL T j]

/-- Layer-$j$ factor $\prod_{w < v_{j+1}(T),\, w \in R_{j+1}} (C_{j+1} - x^{(j+1)}_w)$ of the graph
Newton polynomial $N_T$. -/
noncomputable def graphNewtonLayerFactor {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) : MvPolynomial (Fin L) R :=
  ∏ w ∈ Γ.earlierAdmissible hL T j, (MvPolynomial.X j - MvPolynomial.C (x j w))

theorem graphNewtonLayerFactor_def {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    Γ.graphNewtonLayerFactor x hL T j =
      ∏ w ∈ Γ.earlierAdmissible hL T j, (MvPolynomial.X j - MvPolynomial.C (x j w)) := by
  rfl

theorem graphNewtonLayerFactor_eq_aeval {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) (j : Fin L) :
    Γ.graphNewtonLayerFactor x hL T j =
      Polynomial.aeval (MvPolynomial.X j) (Γ.graphNewtonUniPoly x hL T j) := by
  rw [graphNewtonLayerFactor_def, graphNewtonUniPoly_def, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp

/-- **Graph Newton polynomial** $N_T \in R[C_1, \dots, C_L]$ associated with a final node
$T \in V_L$ (`eq:graphNewton`). -/
noncomputable def graphNewtonPoly {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) : MvPolynomial (Fin L) R :=
  ∏ j : Fin L, Γ.graphNewtonLayerFactor x hL T j

theorem graphNewtonPoly_def {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.graphNewtonPoly x hL T = ∏ j : Fin L, Γ.graphNewtonLayerFactor x hL T j := by
  rfl

/-- Evaluates $N_T$ at a final node $T' \in V_L$. -/
theorem evalAtNode_graphNewtonPoly {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T' T : Γ.FinalNode) :
    Γ.evalAtNode x T' (Γ.graphNewtonPoly x hL T) =
      ∏ j : Fin L, ∏ w ∈ Γ.earlierAdmissible hL T j,
        (x j (Γ.ancestor T' j.succ) - x j w) := by
  rw [graphNewtonPoly_def, evalAtNode_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [graphNewtonLayerFactor_def, evalAtNode_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp

/-- Leading coefficient of $N_T$ at the exponent vector of $m_T$ equals $1$ (`eq:leadingterm`). -/
theorem coeff_expVec_graphNewtonPoly_eq_one {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) :
    (Γ.graphNewtonPoly x hL T).coeff
        (Finsupp.equivFunOnFinite.symm (Γ.rankDataOfNode hL T).expVec) = 1 := by
  nontriviality R
  rw [graphNewtonPoly_def]
  simp_rw [Γ.graphNewtonLayerFactor_eq_aeval x hL T]
  rw [coeff_prod_aeval_X]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hdeg := Γ.natDegree_graphNewtonUniPoly x hL T j
  have hmon := Γ.monic_graphNewtonUniPoly x hL T j
  change (Γ.graphNewtonUniPoly x hL T j).coeff ((Γ.rankDataOfNode hL T).expVec j) = 1
  rw [← hdeg]
  exact hmon.leadingCoeff

/-- Every monomial appearing with nonzero coefficient in $N_T$ has exponent vector bounded above
coordinatewise by `(Γ.rankDataOfNode hL T).expVec` (`eq:leadingterm`). -/
theorem le_expVec_of_coeff_graphNewtonPoly_ne_zero {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (T : Γ.FinalNode) {m : Fin L →₀ ℕ}
    (hm : (Γ.graphNewtonPoly x hL T).coeff m ≠ 0) :
    (m : Fin L → ℕ) ≤ (Γ.rankDataOfNode hL T).expVec := by
  have : Nontrivial R := ⟨⟨(Γ.graphNewtonPoly x hL T).coeff m, 0, hm⟩⟩
  rw [graphNewtonPoly_def] at hm
  simp_rw [Γ.graphNewtonLayerFactor_eq_aeval x hL T] at hm
  rw [coeff_prod_aeval_X] at hm
  intro j
  have hj : (Γ.graphNewtonUniPoly x hL T j).coeff (m j) ≠ 0 :=
    fun h0 ↦ hm (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  rw [← Γ.natDegree_graphNewtonUniPoly x hL T j]
  exact Polynomial.le_natDegree_of_ne_zero hj

/-- Unitriangular change-of-basis matrix $U_{S, T}$ expanding graph Newton polynomials in the graph
monomials (`eq:Umatrix`). -/
noncomputable def newtonChangeMatrix {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) : Matrix Γ.FinalNode Γ.FinalNode R :=
  fun S T ↦ (Γ.graphNewtonPoly x hL T).coeff
    (Finsupp.equivFunOnFinite.symm (Γ.rankDataOfNode hL S).expVec)

theorem newtonChangeMatrix_def {R : Type*} [CommRing R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.newtonChangeMatrix x hL = fun S T ↦ (Γ.graphNewtonPoly x hL T).coeff
      (Finsupp.equivFunOnFinite.symm (Γ.rankDataOfNode hL S).expVec) := by
  rfl

@[simp]
theorem newtonChangeMatrix_apply {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (S T : Γ.FinalNode) :
    Γ.newtonChangeMatrix x hL S T = (Γ.graphNewtonPoly x hL T).coeff
      (Finsupp.equivFunOnFinite.symm (Γ.rankDataOfNode hL S).expVec) := by
  rfl

/-- Diagonal entries of $U$ equal $1$ (`eq:Umatrix`). -/
theorem newtonChangeMatrix_diag {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.newtonChangeMatrix x hL T T = 1 :=
  Γ.coeff_expVec_graphNewtonPoly_eq_one x hL T

private theorem eq_of_expVec_rankDataOfNode_eq (hL : 1 ≤ L) {S T : Γ.FinalNode}
    (hexp : (Γ.rankDataOfNode hL S).expVec = (Γ.rankDataOfNode hL T).expVec) :
    S = T := by
  apply (Γ.finalNodeEquivAdmissibleRankData hL).injective
  rw [finalNodeEquivAdmissibleRankData_apply, finalNodeEquivAdmissibleRankData_apply,
    admissibleRankDataOfNode_def, admissibleRankDataOfNode_def]
  exact Subtype.ext (RankData.expVec_injective hL hexp)

/-- Expansion of graph Newton polynomials in Kemp–Ramgoolam graph monomials:
$N_T = \sum_{S \in V_L} U_{S, T} m_S$ (`eq:Umatrix`). -/
theorem graphNewtonPoly_eq_sum_newtonChangeMatrix {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.graphNewtonPoly x hL T =
      ∑ S : Γ.FinalNode,
        MvPolynomial.C (Γ.newtonChangeMatrix x hL S T) * Γ.graphMonomial R hL S := by
  nontriviality R
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul, graphMonomial_def, graphMonomialPoly_def,
    MvPolynomial.coeff_monomial, mul_boole]
  by_cases hm : (Γ.graphNewtonPoly x hL T).coeff m = 0
  · rw [hm]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hEq
    · rw [newtonChangeMatrix_apply, hEq, hm]
    · rfl
  · have hle := Γ.le_expVec_of_coeff_graphNewtonPoly_ne_zero x hL T hm
    have hadmT : Γ.IsAdmissibleRankData hL
        (RankData.ofExpVec hL (Γ.rankDataOfNode hL T).expVec) := by
      rw [RankData.ofExpVec_expVec hL]
      exact Γ.isAdmissibleRankData_rankDataOfNode hL T
    have hadmM : Γ.IsAdmissibleRankData hL (RankData.ofExpVec hL m) :=
      Γ.isAdmissibleRankData_ofExpVec_of_le hL hle hadmT
    let S₀ : Γ.FinalNode := Γ.nodeOfRankData hL ⟨RankData.ofExpVec hL m, hadmM⟩
    have hS₀ : Finsupp.equivFunOnFinite.symm (Γ.rankDataOfNode hL S₀).expVec = m := by
      rw [Γ.rankDataOfNode_nodeOfRankData hL ⟨RankData.ofExpVec hL m, hadmM⟩,
        RankData.expVec_ofExpVec hL]
      exact Finsupp.equivFunOnFinite.symm_apply_apply m
    rw [Finset.sum_eq_single S₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS₀ h, newtonChangeMatrix_apply, hS₀]
    · intro S _ hne
      refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hne ?_)
      exact Γ.eq_of_expVec_rankDataOfNode_eq hL
        (Finsupp.equivFunOnFinite.symm.injective (hEq.trans hS₀.symm))
    · intro hnot; exact absurd (Finset.mem_univ S₀) hnot

/-- Off-diagonal nonzero entries $U_{S, T} \ne 0$ ($S \ne T$) have strictly smaller total degree:
$\sum_i \text{expVec}(S)_i < \sum_i \text{expVec}(T)_i$ (`eq:Umatrix`). -/
theorem sum_expVec_lt_of_newtonChangeMatrix_ne_zero {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) {S T : Γ.FinalNode} (hne : S ≠ T)
    (hU : Γ.newtonChangeMatrix x hL S T ≠ 0) :
    ∑ i : Fin L, (Γ.rankDataOfNode hL S).expVec i <
      ∑ i : Fin L, (Γ.rankDataOfNode hL T).expVec i := by
  have hle := Γ.le_expVec_of_coeff_graphNewtonPoly_ne_zero x hL T hU
  have hle' : ∀ i : Fin L, (Γ.rankDataOfNode hL S).expVec i ≤ (Γ.rankDataOfNode hL T).expVec i :=
    hle
  refine Finset.sum_lt_sum (fun i _ ↦ hle' i) ?_
  by_contra hnot
  push Not at hnot
  have hexpEq : (Γ.rankDataOfNode hL S).expVec = (Γ.rankDataOfNode hL T).expVec := by
    ext i
    exact le_antisymm (hle' i) (hnot i (Finset.mem_univ i))
  exact hne (Γ.eq_of_expVec_rankDataOfNode_eq hL hexpEq)

/-- $U$ is block upper-triangular with respect to total degree $\sum_i e_i(T)$ (`eq:Umatrix`). -/
theorem blockTriangular_newtonChangeMatrix {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonChangeMatrix x hL).BlockTriangular
      (fun T ↦ ∑ i : Fin L, (Γ.rankDataOfNode hL T).expVec i) := by
  intro S T hlt
  by_contra hU
  have hne : S ≠ T := by rintro rfl; exact lt_irrefl _ hlt
  exact not_lt_of_gt hlt (Γ.sum_expVec_lt_of_newtonChangeMatrix_ne_zero x hL hne hU)

/-- **Determinant of the unitriangular change-of-basis matrix**: $\det U = 1$ (`eq:Umatrix`). -/
@[simp]
theorem det_newtonChangeMatrix {R : Type*} [CommRing R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonChangeMatrix x hL).det = 1 := by
  let deg : Γ.FinalNode → ℕ := fun T ↦ ∑ i : Fin L, (Γ.rankDataOfNode hL T).expVec i
  let σ := Tuple.sort deg
  rw [← Matrix.det_reindex_self σ.symm (Γ.newtonChangeMatrix x hL)]
  have htri : (Matrix.reindex σ.symm σ.symm (Γ.newtonChangeMatrix x hL)).IsUpperTriangular := by
    intro i j hij
    change Γ.newtonChangeMatrix x hL (σ i) (σ j) = 0
    by_contra hU
    have hne : σ i ≠ σ j := σ.injective.ne (ne_of_gt hij)
    have hdeg_lt : deg (σ i) < deg (σ j) :=
      Γ.sum_expVec_lt_of_newtonChangeMatrix_ne_zero x hL hne hU
    have hdeg_le : deg (σ j) ≤ deg (σ i) := Tuple.monotone_sort deg hij.le
    exact not_lt_of_ge hdeg_le hdeg_lt
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact Γ.newtonChangeMatrix_diag x hL (σ i)

end GraphNewton

/-! ### Graph monomial and Newton evaluation matrices -/

section EvalMatrices

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- **Graph monomial evaluation matrix** $\mathcal{M}_{T', T} = m_T(T')$ (`eq:Mmatrix`). -/
noncomputable def monomialEvalMatrix {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) : Matrix Γ.FinalNode Γ.FinalNode R :=
  fun T' T ↦ Γ.evalAtNode x T' (Γ.graphMonomial R hL T)

theorem monomialEvalMatrix_def {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.monomialEvalMatrix x hL = fun T' T ↦ Γ.evalAtNode x T' (Γ.graphMonomial R hL T) := by
  rfl

@[simp]
theorem monomialEvalMatrix_apply {R : Type*} [CommSemiring R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T' T : Γ.FinalNode) :
    Γ.monomialEvalMatrix x hL T' T = Γ.evalAtNode x T' (Γ.graphMonomial R hL T) := by
  rfl

/-- **Graph Newton evaluation matrix** $\mathcal{N}_{T', T} = N_T(T')$ (`eq:Nmatrix`). -/
noncomputable def newtonEvalMatrix {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) : Matrix Γ.FinalNode Γ.FinalNode R :=
  fun T' T ↦ Γ.evalAtNode x T' (Γ.graphNewtonPoly x hL T)

theorem newtonEvalMatrix_def {R : Type*} [CommRing R] (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.newtonEvalMatrix x hL = fun T' T ↦ Γ.evalAtNode x T' (Γ.graphNewtonPoly x hL T) := by
  rfl

@[simp]
theorem newtonEvalMatrix_apply {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T' T : Γ.FinalNode) :
    Γ.newtonEvalMatrix x hL T' T = Γ.evalAtNode x T' (Γ.graphNewtonPoly x hL T) := by
  rfl

/-- Diagonal entry formula for $\mathcal{N}_{T, T}$ (`eq:diagonal`). -/
theorem newtonEvalMatrix_diag {R : Type*} [CommRing R] (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L) (T : Γ.FinalNode) :
    Γ.newtonEvalMatrix x hL T T =
      ∏ j : Fin L, ∏ w ∈ Γ.earlierAdmissible hL T j,
        (x j (Γ.ancestor T j.succ) - x j w) :=
  Γ.evalAtNode_graphNewtonPoly x hL T T

/-- Matrix factorization $\mathcal{N} = \mathcal{M} U$ (`eq:changebasisdet`). -/
theorem newtonEvalMatrix_eq_monomialEvalMatrix_mul {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.newtonEvalMatrix x hL = Γ.monomialEvalMatrix x hL * Γ.newtonChangeMatrix x hL := by
  ext T' T
  rw [newtonEvalMatrix_apply, Γ.graphNewtonPoly_eq_sum_newtonChangeMatrix x hL T, evalAtNode_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [evalAtNode_mul, evalAtNode_C, mul_comm, monomialEvalMatrix_apply]

/-- **Equality of determinants** $\det \mathcal{M} = \det \mathcal{N}$ (`eq:changebasisdet`). -/
theorem det_monomialEvalMatrix_eq_det_newtonEvalMatrix {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.monomialEvalMatrix x hL).det = (Γ.newtonEvalMatrix x hL).det := by
  rw [Γ.newtonEvalMatrix_eq_monomialEvalMatrix_mul x hL, Matrix.det_mul,
    Γ.det_newtonChangeMatrix x hL, mul_one]

/-! ### One-layer Newton–Vandermonde specialization ($L = 1$) -/

/-- For a one-layer degeneracy graph ($L = 1$), the rank datum $a(T)$ of node $T \in V_1$ equals
its zero-based index $T.1$. -/
@[simp]
theorem rankDataOfNode_a_one_layer (Γ : DegeneracyGraph 1) (T : Γ.FinalNode) :
    (Γ.rankDataOfNode le_rfl T).a = T.1 := by
  rw [rankDataOfNode_def]
  change ordRank (Γ.survivingSet (Fin.last 1) (Γ.contRanksOfNode T (Fin.last 1)).1)
    (Γ.ancestor T (Fin.last 1)) = T.1
  rw [Γ.survivingSet_last _, Γ.ancestor_last T, ordRank_def]
  have hlt : (Finset.univ : Finset Γ.FinalNode).filter (· < T) = Finset.Iio T := by
    ext w; simp
  rw [hlt, Fin.card_Iio]

/-- For $L = 1$, $\mathcal{M}$ coincides with `Matrix.vandermonde` on the layer-$1$ eigenvalues. -/
theorem monomialEvalMatrix_one_layer_eq_vandermonde {R : Type*} [CommRing R]
    (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues R) :
    Γ.monomialEvalMatrix x le_rfl = Matrix.vandermonde (x 0) := by
  ext T' T
  rw [monomialEvalMatrix_apply, graphMonomial_def, evalAtNode_graphMonomialPoly,
    Fin.prod_univ_one, Matrix.vandermonde_apply]
  have hanc : Γ.ancestor T' (0 : Fin 1).succ = T' := Γ.ancestor_last T'
  have hexp : (Γ.rankDataOfNode le_rfl T).expVec 0 = T.1 :=
    (RankData.expVec_zero le_rfl (Γ.rankDataOfNode le_rfl T)).trans (Γ.rankDataOfNode_a_one_layer T)
  rw [hanc, hexp]

/-- For $L = 1$, $\mathcal{N}$ is lower triangular: $\mathcal{N}_{T', T} = 0$ for $T' < T$. -/
theorem newtonEvalMatrix_one_layer_eq_zero_of_lt {R : Type*} [CommRing R]
    (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues R) {T' T : Γ.FinalNode} (hlt : T' < T) :
    Γ.newtonEvalMatrix x le_rfl T' T = 0 := by
  rw [newtonEvalMatrix_apply, evalAtNode_graphNewtonPoly, Fin.prod_univ_one]
  refine Finset.prod_eq_zero ?_ (sub_self _)
  rw [mem_earlierAdmissible_iff, mem_admissibleChildren_iff, mem_children_iff]
  have hancT' : Γ.ancestor T' (0 : Fin 1).succ = T' := Γ.ancestor_last T'
  have hancT : Γ.ancestor T (0 : Fin 1).succ = T := Γ.ancestor_last T
  have hsurv : Γ.ancestor T' (0 : Fin 1).succ ∈
      Γ.survivingSet (0 : Fin 1).succ ((Γ.rankDataOfNode le_rfl T).tailFrom 0) := by
    change Γ.ancestor T' (Fin.last 1) ∈ Γ.survivingSet (Fin.last 1) _
    rw [Γ.survivingSet_last]
    exact Finset.mem_univ _
  refine ⟨⟨Subsingleton.elim (α := Γ.Node 0) _ _, hsurv⟩, ?_⟩
  rwa [hancT', hancT]

/-- For $L = 1$, $\det \mathcal{N}$ equals the product of its diagonal entries, which is the
Vandermonde product $\prod_{T' < T} (x^{(1)}_T - x^{(1)}_{T'})$. -/
theorem det_newtonEvalMatrix_one_layer {R : Type*} [CommRing R]
    (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues R) :
    (Γ.newtonEvalMatrix x le_rfl).det =
      ∏ T : Γ.FinalNode, Γ.newtonEvalMatrix x le_rfl T T := by
  have hlow : (Γ.newtonEvalMatrix x le_rfl).IsLowerTriangular := by
    intro T' T hlt
    exact Γ.newtonEvalMatrix_one_layer_eq_zero_of_lt x hlt
  exact Matrix.det_of_isLowerTriangular (Γ.newtonEvalMatrix x le_rfl) hlow

/-! ### Initial-segment criterion for lower triangularity (`rem:nontri`) -/

/-- **Remark `rem:nontri`**: when every admissible child set $R_{j+1}(v_j; d)$ is an initial
segment of $\mathrm{Ch}_{j+1}(v_j)$, the Newton evaluation matrix $\mathcal{N}$ vanishes strictly
above the diagonal ($T' < T \implies \mathcal{N}_{T', T} = 0$), hence is lower triangular in path
order. -/
theorem newtonEvalMatrix_eq_zero_of_lt_of_initialSegment {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    {T' T : Γ.FinalNode} (hlt : T' < T) :
    Γ.newtonEvalMatrix x hL T' T = 0 := by
  obtain ⟨j, hEqAnc, hltAnc⟩ := Γ.lt_iff_pathOrder.mp hlt
  rw [newtonEvalMatrix_apply, evalAtNode_graphNewtonPoly]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero ?_ (sub_self _)
  rw [mem_earlierAdmissible_iff]
  have hparentEq : Γ.ancestor T' j.castSucc = Γ.ancestor T j.castSucc := hEqAnc j.castSucc le_rfl
  have hchildT' : Γ.ancestor T' j.succ ∈ Γ.children j (Γ.ancestor T j.castSucc) :=
    hparentEq ▸ Γ.ancestor_succ_mem_children T' j
  have hadmT : Γ.ancestor T j.succ ∈
      Γ.admissibleChildren j (Γ.ancestor T j.castSucc) ((Γ.rankDataOfNode hL T).tailFrom j) :=
    Γ.ancestor_mem_admissibleChildren_rankDataOfNode hL T j
  exact ⟨hInit j _ _ hadmT hchildT' hltAnc, hltAnc⟩

/-- Under the initial-segment hypothesis of `rem:nontri`, $\mathcal{N}$ is lower triangular
(`BlockTriangular OrderDual.toDual`). -/
theorem blockTriangular_newtonEvalMatrix_of_initialSegment {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v)) :
    (Γ.newtonEvalMatrix x hL).BlockTriangular OrderDual.toDual :=
  fun _ _ hlt ↦ Γ.newtonEvalMatrix_eq_zero_of_lt_of_initialSegment x hL hInit hlt

private theorem mem_survivingSet_one_two_layer_iff (Γ : DegeneracyGraph 2) {h0 : 0 < 2}
    (d : Fin (2 - (⟨0, h0⟩ : Fin 2).succ.1) → ℕ+) (u : Γ.Node (⟨0, h0⟩ : Fin 2).succ) :
    u ∈ Γ.survivingSet (⟨0, h0⟩ : Fin 2).succ d ↔
      (d ⟨0, Nat.one_pos⟩).1 ≤ (Γ.children 1 u).card := by
  change u ∈ Γ.survivingSet (1 : Fin 2).castSucc d ↔ _
  rw [Γ.mem_survivingSet_castSucc]
  have hsurv : Γ.survivingSet (1 : Fin 2).succ (contTail (1 : Fin 2) d) = Finset.univ :=
    Γ.survivingSet_last _
  rw [hsurv, Finset.inter_univ, contHead_apply]

/-- **Two-layer initial-segment characterization (`rem:nontri`)**: for $L = 2$, every admissible
set $R_{j+1}(v_j; d)$ is an initial segment of $\mathrm{Ch}_{j+1}(v_j)$ if and only if the
layer-$1$ child counts $u \mapsto |\mathrm{Ch}_2(u)|$ are antitone ($u \le u' \implies
|\mathrm{Ch}_2(u')| \le |\mathrm{Ch}_2(u)|$). -/
theorem all_admissible_initialSegment_two_layer_iff (Γ : DegeneracyGraph 2) :
    (∀ (j : Fin 2) (v : Γ.Node j.castSucc) (d : Fin (2 - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v)) ↔
      Antitone (fun u : Γ.Node 1 ↦ (Γ.children 1 u).card) := by
  refine ⟨fun hInit u u' huu' ↦ ?_, fun hAnti j v d ↦ ?_⟩
  · rcases eq_or_lt_of_le huu' with rfl | hlt
    · exact le_rfl
    · let c' := (Γ.children 1 u').card
      have hc'_pos : 0 < c' := (Γ.children_nonempty 1 u').card_pos
      let d0 : Fin (2 - (0 : Fin 2).succ.1) → ℕ+ := fun _ ↦ ⟨c', hc'_pos⟩
      have hu'_child : u' ∈ Γ.children 0 Γ.root :=
        Γ.mem_children_iff.mpr (Subsingleton.elim (α := Γ.Node 0) _ _)
      have hu_child : u ∈ Γ.children 0 Γ.root :=
        Γ.mem_children_iff.mpr (Subsingleton.elim (α := Γ.Node 0) _ _)
      have hu'_mem : u' ∈ Γ.admissibleChildren 0 Γ.root d0 :=
        Γ.mem_admissibleChildren_iff.mpr
          ⟨hu'_child, (mem_survivingSet_one_two_layer_iff Γ d0 u').mpr le_rfl⟩
      have hu_mem := hInit 0 Γ.root d0 hu'_mem hu_child hlt
      exact (mem_survivingSet_one_two_layer_iff Γ d0 u).mp
        (Γ.mem_admissibleChildren_iff.mp hu_mem).2
  · rcases j with ⟨_ | ⟨_ | m⟩, hm⟩
    · intro x hx y hy hlt
      rw [Γ.mem_admissibleChildren_iff, mem_survivingSet_one_two_layer_iff] at hx ⊢
      exact ⟨hy, hx.2.trans (hAnti hlt.le)⟩
    · intro x _ y hy _
      refine Γ.mem_admissibleChildren_iff.mpr ⟨hy, ?_⟩
      change y ∈ Γ.survivingSet (Fin.last 2) d
      rw [Γ.survivingSet_last]
      exact Finset.mem_univ y
    · omega

/-- Under the weakly increasing convention $p_{1,1} \le p_{1,2} \le \dots$ of Kemp–Ramgoolam,
every admissible set of a two-layer graph is an initial segment if and only if all nodes of $V_1$
have the same number of children (`rem:nontri`). -/
theorem all_admissible_initialSegment_two_layer_iff_const_of_mono (Γ : DegeneracyGraph 2)
    (hMono : Monotone (fun u : Γ.Node 1 ↦ (Γ.children 1 u).card)) :
    (∀ (j : Fin 2) (v : Γ.Node j.castSucc) (d : Fin (2 - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v)) ↔
      ∀ u u' : Γ.Node 1, (Γ.children 1 u).card = (Γ.children 1 u').card := by
  rw [all_admissible_initialSegment_two_layer_iff]
  refine ⟨fun hAnti u u' ↦ ?_, fun hConst u u' _ ↦ (hConst u' u).le⟩
  rcases le_total u u' with h | h
  · exact le_antisymm (hMono h) (hAnti h)
  · exact le_antisymm (hAnti h) (hMono h)

end EvalMatrices

end DegeneracyGraph

end Papers.arxiv_2610_20368
