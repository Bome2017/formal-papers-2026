module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdmondsMatrix
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2604_20138.BipartiteMatching

/-!
# Counting Massless Fermion Modes from Bipartite Theory-Space Graphs

This module formalizes Section 3 (`\label{Lm}`–`\label{res_1}`) of Ketan M. Patel,
*Graph-theoretic determination of massless modes in latticized theory-space models*
(`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Weighted biadjacency matrix and zero-mode spaces** (`weightedBiadjMatrix`, `biadjMatrix`,
   `masslessModeSpace`, `leftMasslessModeSpace`, `adjointMasslessModeSpace`, `masslessModeCount`,
   `\label{Lm}`, `\label{A}`): the `n × n` fermion mass matrix `A_{ij} = μ_{ij}` for
   `(l_i, r_j) ∈ E` and `0` otherwise, and the right/left/Hermitian-adjoint zero-mode subspaces
   `ker A`, `ker Aᵀ`, and `ker Aᴴ`.
2. **Vertex-cover block decomposition and rank upper bound** (`rank_le_vertexCover_parts`,
   `rank_le_matchingNumber`, `matchingNumber_sub_le_masslessModeCount`,
   `\label{A_decomp}`–`\label{rankA_1}`): splitting `A = X + Y` along a vertex cover
   `C = C_L ∪ C_R` of size `p + q = τ(G)` yields `rank(A) ≤ p + min(n - p, q) ≤ τ(G) = ν(G)`
   and hence `dim ker(A) ≥ n - ν(G)` for every coupling assignment.
3. **Generic rank equality and exact massless mode count** (`matchingMinorPoly`,
   `masslessModeCount_eq_of_matchingMinor_ne_zero`,
   `exists_generic_couplings_masslessModeCount_eq`, `symbolic_masslessModeCount_eq`,
   `\label{rankA}`, `\label{res_1}`): using a maximum matching of size `ν(G)`, the
   `ν(G) × ν(G)` matching minor polynomial is nonzero, so `rank(A) = ν(G)` and
   `dim ker(A) = n - ν(G)` both symbolically over `FractionRing (MvPolynomial (ι × ι) K)` and on
   a nonempty Zariski-open locus of couplings over any infinite field `K` (such as `ℂ` or `ℝ`).

## Main declarations

- `weightedBiadjMatrix`, `weightedBiadjMatrix_def`, `weightedBiadjMatrix_apply`, `biadjMatrix`:
  weighted and unit biadjacency matrices of a bipartite graph on `ι ⊕ ι`.
- `IsSupportedOnBipartite`, `isSupportedOnBipartite_iff`,
  `weightedBiadjMatrix_isSupportedOnBipartite`: matrix support predicate on a bipartite graph.
- `masslessModeSpace`, `leftMasslessModeSpace`, `adjointMasslessModeSpace`, `masslessModeCount`,
  `masslessModeCount_add_rank`, `masslessModeCount_eq_card_sub_rank`,
  `finrank_leftMasslessModeSpace_eq`, `finrank_adjointMasslessModeSpace_eq`: zero-mode spaces
  and rank–nullity formulas.
- `rank_le_vertexCover_parts`, `rank_le_matchingNumber`,
  `matchingNumber_sub_le_masslessModeCount`: vertex-cover block-matrix rank upper bound and
  universal lower bound on massless modes.
- `matchingMinorPoly`, `matchingMinorPoly_ne_zero`,
  `masslessModeCount_eq_of_matchingMinor_ne_zero`,
  `exists_balanced_maxMatching_indices`, `exists_generic_couplings_masslessModeCount_eq`,
  `symbolic_masslessModeCount_eq`: exact generic rank and massless-mode count `n - ν(G)`.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 3, formalized under
standard Lean axioms:
- `\label{Lm}`, `\label{A}`: `weightedBiadjMatrix`, `biadjMatrix`.
- `\label{A_decomp}`, `\label{A_decomp2}`, `\label{rankA_2}`, `\label{rankA_1}`:
  `rank_le_vertexCover_parts`, `rank_le_matchingNumber`.
- `\label{rankA}`, `\label{res_1}`: `masslessModeCount_eq_of_matchingMinor_ne_zero`,
  `exists_generic_couplings_masslessModeCount_eq`, `symbolic_masslessModeCount_eq`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset Matrix Module SimpleGraph

section WeightedBiadjacency

variable {ι K : Type*}

/-- The **weighted biadjacency matrix** of a bipartite graph `G` on `ι ⊕ ι` with coupling
weights `μ : ι → ι → K`: entry `(i, j)` equals `μ i j` if `G.Adj (Sum.inl i) (Sum.inr j)` and
`0` otherwise. -/
noncomputable def weightedBiadjMatrix [Zero K] (G : SimpleGraph (ι ⊕ ι))
    (μ : ι → ι → K) : Matrix ι ι K := by
  classical
  exact Matrix.of fun i j ↦ if G.Adj (Sum.inl i) (Sum.inr j) then μ i j else 0

lemma weightedBiadjMatrix_def [Zero K] (G : SimpleGraph (ι ⊕ ι)) (μ : ι → ι → K) :
    weightedBiadjMatrix G μ =
      Matrix.of fun i j ↦
        @ite _ (G.Adj (Sum.inl i) (Sum.inr j)) (Classical.propDecidable _) (μ i j) 0 := by
  rfl

@[simp, grind =]
lemma weightedBiadjMatrix_apply [Zero K] (G : SimpleGraph (ι ⊕ ι)) (μ : ι → ι → K)
    [DecidableRel G.Adj] (i j : ι) :
    weightedBiadjMatrix G μ i j = if G.Adj (Sum.inl i) (Sum.inr j) then μ i j else 0 := by
  classical
  simp only [weightedBiadjMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The standard `0`–`1` biadjacency matrix of `G` over `K` (unit weights `μ_{ij} = 1`). -/
noncomputable def biadjMatrix (G : SimpleGraph (ι ⊕ ι)) (K : Type*) [Zero K] [One K] :
    Matrix ι ι K :=
  weightedBiadjMatrix G (fun _ _ ↦ 1)

lemma biadjMatrix_def (G : SimpleGraph (ι ⊕ ι)) (K : Type*) [Zero K] [One K] :
    biadjMatrix G K = weightedBiadjMatrix G (fun _ _ ↦ 1) := by
  rfl

@[simp, grind =]
lemma biadjMatrix_apply (G : SimpleGraph (ι ⊕ ι)) (K : Type*) [Zero K] [One K]
    [DecidableRel G.Adj] (i j : ι) :
    biadjMatrix G K i j = if G.Adj (Sum.inl i) (Sum.inr j) then 1 else 0 :=
  weightedBiadjMatrix_apply G (fun _ _ ↦ 1) i j

/-- A matrix `A : Matrix ι ι K` is **supported on the bipartite graph `G`** if every nonzero
entry `A i j ≠ 0` corresponds to an edge `G.Adj (Sum.inl i) (Sum.inr j)`. -/
def IsSupportedOnBipartite [Zero K] (G : SimpleGraph (ι ⊕ ι)) (A : Matrix ι ι K) : Prop :=
  ∀ i j, A i j ≠ 0 → G.Adj (Sum.inl i) (Sum.inr j)

@[simp, grind =]
lemma isSupportedOnBipartite_iff [Zero K] {G : SimpleGraph (ι ⊕ ι)} {A : Matrix ι ι K} :
    IsSupportedOnBipartite G A ↔ ∀ i j, A i j ≠ 0 → G.Adj (Sum.inl i) (Sum.inr j) :=
  Iff.rfl

/-- Every `weightedBiadjMatrix G μ` is supported on `G`. -/
theorem weightedBiadjMatrix_isSupportedOnBipartite [Zero K] (G : SimpleGraph (ι ⊕ ι))
    (μ : ι → ι → K) :
    IsSupportedOnBipartite G (weightedBiadjMatrix G μ) := by
  classical
  intro i j hij
  simp only [weightedBiadjMatrix_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hij
  exact hij.1

/-- The subspace of **right massless fermion modes** `ker A`. -/
noncomputable def masslessModeSpace [Fintype ι] [CommRing K] (A : Matrix ι ι K) :
    Submodule K (ι → K) :=
  LinearMap.ker A.mulVecLin

lemma masslessModeSpace_def [Fintype ι] [CommRing K] (A : Matrix ι ι K) :
    masslessModeSpace A = LinearMap.ker A.mulVecLin := by
  rfl

@[simp, grind =]
lemma mem_masslessModeSpace_iff [Fintype ι] [CommRing K] {A : Matrix ι ι K} {r : ι → K} :
    r ∈ masslessModeSpace A ↔ A.mulVec r = 0 :=
  Iff.rfl

/-- The subspace of **left massless fermion modes** `ker Aᵀ`. -/
noncomputable def leftMasslessModeSpace [Fintype ι] [CommRing K] (A : Matrix ι ι K) :
    Submodule K (ι → K) :=
  LinearMap.ker Aᵀ.mulVecLin

lemma leftMasslessModeSpace_def [Fintype ι] [CommRing K] (A : Matrix ι ι K) :
    leftMasslessModeSpace A = LinearMap.ker Aᵀ.mulVecLin := by
  rfl

@[simp, grind =]
lemma mem_leftMasslessModeSpace_iff [Fintype ι] [CommRing K] {A : Matrix ι ι K} {l : ι → K} :
    l ∈ leftMasslessModeSpace A ↔ Aᵀ.mulVec l = 0 :=
  Iff.rfl

/-- The subspace of **Hermitian-adjoint left massless fermion modes** `ker Aᴴ` over a
commutative ring with involutive `StarRing`. -/
noncomputable def adjointMasslessModeSpace [Fintype ι] [CommRing K] [StarRing K]
    (A : Matrix ι ι K) : Submodule K (ι → K) :=
  LinearMap.ker Aᴴ.mulVecLin

lemma adjointMasslessModeSpace_def [Fintype ι] [CommRing K] [StarRing K] (A : Matrix ι ι K) :
    adjointMasslessModeSpace A = LinearMap.ker Aᴴ.mulVecLin := by
  rfl

@[simp, grind =]
lemma mem_adjointMasslessModeSpace_iff [Fintype ι] [CommRing K] [StarRing K]
    {A : Matrix ι ι K} {l : ι → K} :
    l ∈ adjointMasslessModeSpace A ↔ Aᴴ.mulVec l = 0 :=
  Iff.rfl

/-- Componentwise star conjugation links `adjointMasslessModeSpace A` (`ker Aᴴ`) to
`leftMasslessModeSpace A` (`ker Aᵀ`): `l ∈ ker Aᴴ ↔ star l ∈ ker Aᵀ`. -/
theorem mem_adjointMasslessModeSpace_iff_star_mem_left [Fintype ι] [CommRing K] [StarRing K]
    {A : Matrix ι ι K} {l : ι → K} :
    l ∈ adjointMasslessModeSpace A ↔ star l ∈ leftMasslessModeSpace A := by
  rw [mem_adjointMasslessModeSpace_iff, mem_leftMasslessModeSpace_iff]
  have hstar : Aᵀ.mulVec (star l) = star (Aᴴ.mulVec l) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [hstar]
  exact ⟨fun h ↦ by rw [h, star_zero], fun h ↦ by simpa using congrArg star h⟩

/-- The **number of massless modes** `dim ker A` of a fermion mass matrix `A`. -/
noncomputable def masslessModeCount [Fintype ι] [CommRing K] (A : Matrix ι ι K) : ℕ :=
  Module.finrank K (masslessModeSpace A)

lemma masslessModeCount_def [Fintype ι] [CommRing K] (A : Matrix ι ι K) :
    masslessModeCount A = Module.finrank K (masslessModeSpace A) := by
  rfl

/-- Rank–nullity identity for the fermion mass matrix `A` over a field `K`:
`masslessModeCount A + A.rank = Fintype.card ι`. -/
theorem masslessModeCount_add_rank [Fintype ι] [Field K] (A : Matrix ι ι K) :
    masslessModeCount A + A.rank = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [masslessModeCount_def, masslessModeSpace_def, Matrix.rank]
  omega

/-- Exact expression for the number of massless modes in terms of matrix rank over a field `K`:
`masslessModeCount A = Fintype.card ι - A.rank`. -/
theorem masslessModeCount_eq_card_sub_rank [Fintype ι] [Field K] (A : Matrix ι ι K) :
    masslessModeCount A = Fintype.card ι - A.rank := by
  have h := masslessModeCount_add_rank A
  omega

/-- The left zero-mode space `ker Aᵀ` has the same dimension as the right zero-mode space
`ker A` for any square matrix `A : Matrix ι ι K` over a field `K`. -/
theorem finrank_leftMasslessModeSpace_eq [Fintype ι] [Field K] (A : Matrix ι ι K) :
    Module.finrank K (leftMasslessModeSpace A) = masslessModeCount A := by
  have hL := masslessModeCount_eq_card_sub_rank Aᵀ
  have hR := masslessModeCount_eq_card_sub_rank A
  rw [Matrix.rank_transpose] at hL
  rw [masslessModeCount_def, masslessModeSpace_def] at hL
  rw [leftMasslessModeSpace_def, hL, hR]

/-- Over a field `K` with `[StarRing K]`, the Hermitian-adjoint zero-mode space `ker Aᴴ` also
has dimension `masslessModeCount A`. -/
theorem finrank_adjointMasslessModeSpace_eq [Fintype ι] [Field K] [StarRing K]
    (A : Matrix ι ι K) :
    Module.finrank K (adjointMasslessModeSpace A) = masslessModeCount A := by
  let b := Module.Basis.ofVectorSpace K (leftMasslessModeSpace A)
  let : Fintype (Module.Basis.ofVectorSpaceIndex K (leftMasslessModeSpace A)) :=
    Fintype.ofFinite _
  let v : Module.Basis.ofVectorSpaceIndex K (leftMasslessModeSpace A) →
      adjointMasslessModeSpace A :=
    fun s ↦ ⟨star (b s).1,
      mem_adjointMasslessModeSpace_iff_star_mem_left.mpr (by simp)⟩
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro t c hc s hs
    have hval : (Submodule.subtype (adjointMasslessModeSpace A)) (∑ x ∈ t, c x • v x) = 0 := by
      rw [hc, map_zero]
    have hstar : ∑ x ∈ t, star (c x) • (b x : leftMasslessModeSpace A) = 0 := by
      apply Subtype.ext
      change (Submodule.subtype (leftMasslessModeSpace A))
          (∑ x ∈ t, star (c x) • b x) = 0
      ext j
      have hj := congrArg (fun f : ι → K ↦ star (f j)) hval
      simp only [map_sum, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, star_zero, star_sum, star_mul', v, Pi.star_apply] at hj ⊢
      have hj' : ∑ x ∈ t, star (c x) * (b x).1 j = 0 := by
        rw [← hj]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_star, mul_comm]
      exact hj'
    have hcs := linearIndependent_iff'.mp b.linearIndependent t (fun x ↦ star (c x)) hstar s hs
    simpa using congrArg star hcs
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro w _
    let w' : leftMasslessModeSpace A :=
      ⟨star w.1, mem_adjointMasslessModeSpace_iff_star_mem_left.mp w.2⟩
    have hw' : (Submodule.subtype (leftMasslessModeSpace A))
        (∑ s, (b.repr w' s) • b s) = w'.1 :=
      congrArg Subtype.val (b.sum_repr w')
    have hw_eq : w = ∑ s, star (b.repr w' s) • v s := by
      apply Subtype.ext
      change w.1 = (Submodule.subtype (adjointMasslessModeSpace A))
        (∑ s, star (b.repr w' s) • v s)
      ext j
      have hj := congrArg (fun f : ι → K ↦ star (f j)) hw'
      simp only [map_sum, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, star_sum, star_mul', w', v, Pi.star_apply, star_star] at hj ⊢
      exact hj.symm
    rw [hw_eq]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let b_adj := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b_adj, ← Module.finrank_eq_card_basis b,
    finrank_leftMasslessModeSpace_eq]

end WeightedBiadjacency

section VertexCoverRankBound

variable {ι K : Type*}

/-- **Block-decomposition rank upper bound**: if `C_L ⊆ L` and `C_R ⊆ R` form a vertex cover of
`G` with `|C_L| = p` and `|C_R| = q`, then any matrix `A` supported on `G` decomposes as
`A = X + Y` (row-supported on `C_L` and column-supported on `C_R` off `C_L`) and satisfies
`A.rank ≤ p + min(n - p, q) ≤ p + q`. -/
theorem rank_le_vertexCover_parts [Fintype ι] [DecidableEq ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} {C_L C_R : Finset ι}
    (hcov : G.IsVertexCover (((C_L.image Sum.inl ∪ C_R.image Sum.inr : Finset (ι ⊕ ι)) :
      Set (ι ⊕ ι))))
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A) :
    A.rank ≤ C_L.card + min (Fintype.card ι - C_L.card) C_R.card ∧
      A.rank ≤ C_L.card + C_R.card := by
  let X : Matrix ι ι K := Matrix.of fun i j ↦ if i ∈ C_L then A i j else 0
  let Y : Matrix ι ι K := Matrix.of fun i j ↦ if i ∉ C_L then A i j else 0
  have hXY : A = X + Y := by
    ext i j
    simp only [X, Y, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hX_rank : X.rank ≤ C_L.card := by
    let fX : (C_L → K) →ₗ[K] (ι → K) :=
      LinearMap.pi fun i ↦ if hi : i ∈ C_L then LinearMap.proj (⟨i, hi⟩ : C_L) else 0
    have hrange : LinearMap.range X.mulVecLin ≤ LinearMap.range fX := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun r : C_L ↦ X.mulVec v r.1, ?_⟩
      ext i
      simp only [fX, LinearMap.pi_apply, Matrix.mulVecLin_apply]
      by_cases hi : i ∈ C_L <;> simp [hi, Matrix.mulVec, dotProduct, X]
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hrange).trans ((LinearMap.finrank_range_le fX).trans (by simp))
  have hY_supp : ∀ i j, Y i j ≠ 0 → i ∉ C_L ∧ j ∈ C_R := by
    intro i j hij
    simp only [Y, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hij
    refine ⟨hij.1, ?_⟩
    have hadj := hsupp i j hij.2
    rcases hcov hadj with hi | hj
    · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false] at hi
      exact False.elim (hij.1 hi)
    · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        exists_eq_right, false_or] at hj
      exact hj
  have hY_le_q : Y.rank ≤ C_R.card := by
    let fYq : (C_R → K) →ₗ[K] (ι → K) := (Y.submatrix id (Subtype.val : C_R → ι)).mulVecLin
    have hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range fYq := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun c : C_R ↦ v c.1, ?_⟩
      ext i
      simp only [fYq, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (C_R.attach.image Subtype.val))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
        rfl
      · intro j _ hj
        have hjC : j ∉ C_R := fun hjR ↦
          hj (Finset.mem_image.mpr ⟨⟨j, hjR⟩, Finset.mem_attach _ _, rfl⟩)
        have hY0 : Y i j = 0 := by
          by_contra hne
          exact hjC (hY_supp i j hne).2
        simp [hY0]
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hrange).trans ((LinearMap.finrank_range_le fYq).trans (by simp))
  have hY_le_np : Y.rank ≤ Fintype.card ι - C_L.card := by
    let NotCL := {i : ι // i ∉ C_L}
    let fYp : (NotCL → K) →ₗ[K] (ι → K) :=
      LinearMap.pi fun i ↦ if hi : i ∉ C_L then LinearMap.proj (⟨i, hi⟩ : NotCL) else 0
    have hrange : LinearMap.range Y.mulVecLin ≤ LinearMap.range fYp := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun r : NotCL ↦ Y.mulVec v r.1, ?_⟩
      ext i
      simp only [fYp, LinearMap.pi_apply, Matrix.mulVecLin_apply]
      by_cases hi : i ∈ C_L <;> simp [hi, Matrix.mulVec, dotProduct, Y]
    have hcard_not : Fintype.card NotCL = Fintype.card ι - C_L.card := by
      simp [NotCL, Fintype.card_subtype_compl]
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hrange).trans
      ((LinearMap.finrank_range_le fYp).trans (by simp [hcard_not]))
  have hadd : A.rank ≤ X.rank + Y.rank := by
    rw [hXY, Matrix.rank, Matrix.rank, Matrix.rank]
    let PX := LinearMap.range X.mulVecLin
    let PY := LinearMap.range Y.mulVecLin
    let fXY : (PX × PY) →ₗ[K] (ι → K) :=
      (Submodule.subtype PX).comp (LinearMap.fst K PX PY) +
        (Submodule.subtype PY).comp (LinearMap.snd K PX PY)
    have hsub : LinearMap.range (X + Y).mulVecLin ≤ LinearMap.range fXY := by
      rintro _ ⟨v, rfl⟩
      refine ⟨(⟨X.mulVecLin v, ⟨v, rfl⟩⟩, ⟨Y.mulVecLin v, ⟨v, rfl⟩⟩), ?_⟩
      simp [fXY]
    exact (Submodule.finrank_mono hsub).trans
      ((LinearMap.finrank_range_le fXY).trans (Module.finrank_prod.le))
  refine ⟨by omega, by omega⟩

/-- **Topological rank upper bound**: for any balanced bipartite graph `G` on finite `ι` and any
matrix `A` supported on `G` over a field `K`, `A.rank ≤ G.matchingNumber`. -/
theorem rank_le_matchingNumber [Fintype ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A) :
    A.rank ≤ G.matchingNumber := by
  classical
  obtain ⟨C_L, C_R, hcov, hcard, _⟩ := exists_minVertexCover_parts hG
  have hle := (rank_le_vertexCover_parts hcov hsupp).2
  omega

/-- **Universal lower bound on massless modes**: for any balanced bipartite graph `G` on finite
`ι` and any coupling matrix `A` supported on `G` over a field `K`, the number of massless modes
is at least `Fintype.card ι - G.matchingNumber`. -/
theorem matchingNumber_sub_le_masslessModeCount [Fintype ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {A : Matrix ι ι K} (hsupp : IsSupportedOnBipartite G A) :
    Fintype.card ι - G.matchingNumber ≤ masslessModeCount A := by
  have hr := rank_le_matchingNumber hG hsupp
  have hnull := masslessModeCount_eq_card_sub_rank A
  omega

end VertexCoverRankBound

section GenericMasslessModeCount

variable {ι K : Type*}

/-- Symbolic `k × k` matching minor polynomial `det (A_sym[f, g])` in `MvPolynomial (ι × ι) K`
associated with left and right vertex injections `f, g : Fin k → ι`. -/
noncomputable def matchingMinorPoly (K : Type*) [CommRing K] {k : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (f g : Fin k → ι) : MvPolynomial (ι × ι) K :=
  ((weightedBiadjMatrix G fun i j ↦ (MvPolynomial.X (i, j) : MvPolynomial (ι × ι) K)).submatrix
    f g).det

lemma matchingMinorPoly_def (K : Type*) [CommRing K] {k : ℕ}
    (G : SimpleGraph (ι ⊕ ι)) (f g : Fin k → ι) :
    matchingMinorPoly K G f g =
      ((weightedBiadjMatrix G
        fun i j ↦ (MvPolynomial.X (i, j) : MvPolynomial (ι × ι) K)).submatrix f g).det := by
  rfl

/-- Evaluating `matchingMinorPoly K G f g` at couplings `μ : ι → ι → K` recovers the `k × k`
submatrix determinant `((weightedBiadjMatrix G μ).submatrix f g).det`. -/
theorem eval_matchingMinorPoly [CommRing K] {k : ℕ} (G : SimpleGraph (ι ⊕ ι))
    (f g : Fin k → ι) (μ : ι → ι → K) :
    MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) (matchingMinorPoly K G f g) =
      ((weightedBiadjMatrix G μ).submatrix f g).det := by
  classical
  rw [matchingMinorPoly_def, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
    weightedBiadjMatrix_apply]
  split_ifs <;> simp

/-- For any `k`-edge matching `(f, g)` of `G` (`f, g` injective and
`G.Adj (Sum.inl (f t)) (Sum.inr (g t))`), the `k × k` matching minor polynomial
`matchingMinorPoly K G f g` is nonzero over any nontrivial commutative ring `K`. -/
theorem matchingMinorPoly_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    {G : SimpleGraph (ι ⊕ ι)} {f g : Fin k → ι}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hadj : ∀ t : Fin k, G.Adj (Sum.inl (f t)) (Sum.inr (g t))) :
    matchingMinorPoly K G f g ≠ 0 := by
  classical
  let ψ : MvPolynomial (ι × ι) K →+* MvPolynomial (Fin k × Fin k) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun p : ι × ι ↦
      if h : ∃ ab : Fin k × Fin k, f ab.1 = p.1 ∧ g ab.2 = p.2 then
        MvPolynomial.X h.choose
      else 0
  let adj' : Fin k → Fin k → Prop := fun a b ↦ G.Adj (Sum.inl (f a)) (Sum.inr (g b))
  have hmap : ψ (matchingMinorPoly K G f g) = (Matrix.edmondsMatrix K adj').det := by
    rw [matchingMinorPoly_def, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      weightedBiadjMatrix_apply, Matrix.edmondsMatrix_apply, adj']
    split_ifs with h
    · simp only [ψ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      split_ifs with hex
      · have huniq : hex.choose = (a, b) :=
          Prod.ext (hf hex.choose_spec.1) (hg hex.choose_spec.2)
        rw [huniq]
      · exact False.elim (hex ⟨(a, b), rfl, rfl⟩)
    · simp
  intro hzero
  have hedm_zero : (Matrix.edmondsMatrix K adj').det = 0 := by
    rw [← hmap, hzero, map_zero]
  have hedm_ne : (Matrix.edmondsMatrix K adj').det ≠ 0 :=
    (Matrix.det_edmondsMatrix_ne_zero_iff K adj').mpr ⟨Equiv.refl (Fin k), hadj⟩
  exact hedm_ne hedm_zero

/-- **Exact massless mode count at any non-singular coupling assignment**: if
`f, g : Fin G.matchingNumber → ι` index a `ν(G) × ν(G)` minor of `G` that does not vanish at
`μ : ι → ι → K`, then `(weightedBiadjMatrix G μ).rank = G.matchingNumber` and
`masslessModeCount (weightedBiadjMatrix G μ) = Fintype.card ι - G.matchingNumber`. -/
theorem masslessModeCount_eq_of_matchingMinor_ne_zero [Fintype ι] [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G)
    {f g : Fin G.matchingNumber → ι} {μ : ι → ι → K}
    (hminor : MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2)
      (matchingMinorPoly K G f g) ≠ 0) :
    (weightedBiadjMatrix G μ).rank = G.matchingNumber ∧
      masslessModeCount (weightedBiadjMatrix G μ) = Fintype.card ι - G.matchingNumber := by
  classical
  have hle : (weightedBiadjMatrix G μ).rank ≤ G.matchingNumber :=
    rank_le_matchingNumber hG (weightedBiadjMatrix_isSupportedOnBipartite G μ)
  have hsub_det : ((weightedBiadjMatrix G μ).submatrix f g).det ≠ 0 := by
    rwa [eval_matchingMinorPoly] at hminor
  have hsub_rank : ((weightedBiadjMatrix G μ).submatrix f g).rank = G.matchingNumber := by
    simpa using Matrix.rank_of_det_ne_zero hsub_det
  have hge : G.matchingNumber ≤ (weightedBiadjMatrix G μ).rank := by
    rw [← hsub_rank]
    exact Matrix.rank_submatrix_le _ f g
  have hrank : (weightedBiadjMatrix G μ).rank = G.matchingNumber := le_antisymm hle hge
  refine ⟨hrank, ?_⟩
  rw [masslessModeCount_eq_card_sub_rank, hrank]

/-- Extracts left and right index injections `f, g : Fin G.matchingNumber → ι` for a maximum
matching of a balanced bipartite graph `G` on finite `ι`. -/
theorem exists_balanced_maxMatching_indices [Finite ι]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    ∃ (f g : Fin G.matchingNumber → ι),
      Function.Injective f ∧ Function.Injective g ∧
      ∀ t : Fin G.matchingNumber, G.Adj (Sum.inl (f t)) (Sum.inr (g t)) := by
  cases nonempty_fintype ι
  obtain ⟨M, hM, _, hcard⟩ :=
    cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
  classical
  let m := matchOnOfSubgraph hM
  have hm := isMatchOn_matchOnOfSubgraph hM
  rw [isMatchOn_def] at hm
  let L_matched : Finset ι := Finset.univ.filter fun i ↦ (m (Sum.inl i)).isSome
  have htoR : ∀ i ∈ L_matched, ∃ j : ι,
      m (Sum.inl i) = some (Sum.inr j) ∧ G.Adj (Sum.inl i) (Sum.inr j) := by
    intro i hi
    simp only [L_matched, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists] at hi
    obtain ⟨w, hw⟩ := hi
    have hadj : G.Adj (Sum.inl i) w := (hm.1 _ _ hw).2.2
    cases w with
    | inl j => exact False.elim ((isBalancedBipartite_iff.mp hG).1 i j hadj)
    | inr j => exact ⟨j, hw, hadj⟩
  have hcardL : L_matched.card = G.matchingNumber := by
    have htot := matchedOn_matchOnOfSubgraph hM
    rw [hcard, matchedOn_def] at htot
    let R_matched : Finset ι := Finset.univ.filter fun j ↦ (m (Sum.inr j)).isSome
    have hsum_eq : (Finset.univ.filter fun v : ι ⊕ ι ↦ (m v).isSome).card =
        L_matched.card + R_matched.card := by
      have hunion : (Finset.univ.filter fun v : ι ⊕ ι ↦ (m v).isSome) =
          L_matched.image Sum.inl ∪ R_matched.image Sum.inr := by
        ext v; cases v <;> simp [L_matched, R_matched, m]
      have hdisj : Disjoint (L_matched.image Sum.inl) (R_matched.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        simp only [Finset.mem_image] at hxL hxR
        obtain ⟨i, _, rfl⟩ := hxL
        obtain ⟨j, _, h⟩ := hxR
        cases h
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hLR_eq : L_matched.card = R_matched.card := by
      refine Finset.card_bij (fun i hi ↦ (htoR i hi).choose)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_)
      · simp only [R_matched, Finset.mem_filter, Finset.mem_univ, true_and, m]
        rw [hm.2 _ _ (htoR i hi).choose_spec.1]
        rfl
      · have h1 := hm.2 _ _ (htoR i₁ hi₁).choose_spec.1
        have h2 := hm.2 _ _ (htoR i₂ hi₂).choose_spec.1
        rw [heq] at h1
        exact Sum.inl.inj (Option.some.inj (h1.symm.trans h2))
      · simp only [R_matched, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_exists] at hj
        obtain ⟨w, hw⟩ := hj
        have hadj : G.Adj (Sum.inr j) w := (hm.1 _ _ hw).2.2
        cases w with
        | inr k => exact False.elim ((isBalancedBipartite_iff.mp hG).2 j k hadj)
        | inl i =>
          have hmi : m (Sum.inl i) = some (Sum.inr j) := hm.2 _ _ hw
          have hi : i ∈ L_matched := by simp [L_matched, m, hmi]
          refine ⟨i, hi, ?_⟩
          exact Sum.inr.inj (Option.some.inj ((htoR i hi).choose_spec.1.symm.trans hmi))
    dsimp only [m] at hsum_eq
    omega
  let e : Fin G.matchingNumber ≃ L_matched :=
    (Fintype.equivFinOfCardEq (by simp [hcardL])).symm
  let f : Fin G.matchingNumber → ι := fun t ↦ (e t).1
  let g : Fin G.matchingNumber → ι := fun t ↦ (htoR (e t).1 (e t).2).choose
  refine ⟨f, g, fun t₁ t₂ hft ↦ e.injective (Subtype.ext hft), fun t₁ t₂ hgt ↦ ?_,
    fun t ↦ (htoR (e t).1 (e t).2).choose_spec.2⟩
  have h1 := hm.2 _ _ (htoR (e t₁).1 (e t₁).2).choose_spec.1
  have h2 := hm.2 _ _ (htoR (e t₂).1 (e t₂).2).choose_spec.1
  change m (Sum.inr (g t₁)) = some (Sum.inl (f t₁)) at h1
  change m (Sum.inr (g t₂)) = some (Sum.inl (f t₂)) at h2
  rw [hgt] at h1
  exact e.injective (Subtype.ext (Sum.inl.inj (Option.some.inj (h1.symm.trans h2))))

/-- **Zariski-generic massless mode formula**: for every balanced bipartite graph `G` on finite
`ι` and any field `K`, there exists a nonzero polynomial `P : MvPolynomial (ι × ι) K` such that
for every coupling assignment `μ : ι → ι → K` with `MvPolynomial.eval (fun p ↦ μ p.1 p.2) P ≠ 0`,
`(weightedBiadjMatrix G μ).rank = G.matchingNumber` and
`masslessModeCount (weightedBiadjMatrix G μ) = Fintype.card ι - G.matchingNumber`. When `K` is
infinite (for example `ℂ` or `ℝ`), the generic locus is nonempty. -/
theorem exists_generic_couplings_masslessModeCount_eq [Fintype ι] (K : Type*)
    [Field K] {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    ∃ P : MvPolynomial (ι × ι) K,
      P ≠ 0 ∧
      (∀ μ : ι → ι → K,
        MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix G μ).rank = G.matchingNumber ∧
          masslessModeCount (weightedBiadjMatrix G μ) = Fintype.card ι - G.matchingNumber) ∧
      (Infinite K → ∃ μ : ι → ι → K,
        MvPolynomial.eval (fun p : ι × ι ↦ μ p.1 p.2) P ≠ 0) := by
  obtain ⟨f, g, hf, hg, hadj⟩ := exists_balanced_maxMatching_indices hG
  refine ⟨matchingMinorPoly K G f g, matchingMinorPoly_ne_zero K hf hg hadj,
    fun μ hμ ↦ masslessModeCount_eq_of_matchingMinor_ne_zero hG hμ,
    fun _ ↦ ?_⟩
  have hne := matchingMinorPoly_ne_zero K hf hg hadj
  by_contra! hall
  exact hne (MvPolynomial.funext fun x ↦ by simpa using hall (fun i j ↦ x (i, j)))

/-- **Symbolic massless mode formula**: over the rational function field
`FractionRing (MvPolynomial (ι × ι) K)` of independent symbolic couplings, the generic weighted
biadjacency matrix has rank `G.matchingNumber` and massless mode count
`Fintype.card ι - G.matchingNumber`. -/
theorem symbolic_masslessModeCount_eq [Fintype ι] (K : Type*) [Field K]
    {G : SimpleGraph (ι ⊕ ι)} (hG : IsBalancedBipartite G) :
    let F := FractionRing (MvPolynomial (ι × ι) K)
    let A_sym := weightedBiadjMatrix G
      (fun i j ↦ (algebraMap (MvPolynomial (ι × ι) K) F) (MvPolynomial.X (i, j)))
    A_sym.rank = G.matchingNumber ∧
      masslessModeCount A_sym = Fintype.card ι - G.matchingNumber := by
  intro F A_sym
  classical
  obtain ⟨f, g, hf, hg, hadj⟩ := exists_balanced_maxMatching_indices hG
  have hle : A_sym.rank ≤ G.matchingNumber :=
    rank_le_matchingNumber hG (weightedBiadjMatrix_isSupportedOnBipartite G _)
  have hpoly_ne : matchingMinorPoly K G f g ≠ 0 :=
    matchingMinorPoly_ne_zero K hf hg hadj
  have hdet_eq : (A_sym.submatrix f g).det =
      (algebraMap (MvPolynomial (ι × ι) K) F) (matchingMinorPoly K G f g) := by
    rw [matchingMinorPoly_def, RingHom.map_det]
    congr 1
    ext a b
    simp only [A_sym, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      weightedBiadjMatrix_apply]
    split_ifs <;> simp
  have hdet_ne : (A_sym.submatrix f g).det ≠ 0 := by
    rw [hdet_eq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hpoly_ne)
  have hsub_rank : (A_sym.submatrix f g).rank = G.matchingNumber := by
    simpa using Matrix.rank_of_det_ne_zero hdet_ne
  have hge : G.matchingNumber ≤ A_sym.rank := by
    rw [← hsub_rank]
    exact Matrix.rank_submatrix_le _ f g
  have hrank : A_sym.rank = G.matchingNumber := le_antisymm hle hge
  refine ⟨hrank, ?_⟩
  rw [masslessModeCount_eq_card_sub_rank, hrank]

end GenericMasslessModeCount

end Papers.arxiv_2604_20138
