module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_27211.Fillings
public import Papers.arxiv_2607_27211.PolyhedralVertices
public import Papers.arxiv_2607_27211.BinaryTrees
public import Papers.arxiv_2607_27211.MultiTours

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Cut Matrices, Tree Polytopes, and LP Duality

This module formalizes Section 2.3 and the definitions of Section 3 of A. O. Ivanov and
A. A. Tuzhilin, *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra*
(`arXiv:2607.27211`):

1. **Edge-cut matrix `cutMatrix` (`A_G`)**: the `(2n - 3) × N` incidence matrix of fundamental
   edge cuts of a binary tree `(G, ι)`, multi-tour equation `A_G *ᵥ w^σ = 2k • 1`, and full row
   rank `2n - 3`.
2. **Tree polytope `treeCutPolytope` (`W_G`)**: `{x ≥ 0 | A_G *ᵥ x = 1}`, closedness,
   coordinate upper bound `x_e ≤ 1`, compactness, and constructive nonemptiness.
3. **LP strong duality and semiperimeter bound**: equality between
   `minimalParametricGeneralizedFillingWeight M G ι` and `sSup (dualFillingObjective M '' W_G)`,
   together with `semiperimeter π ≤ minimalParametricGeneralizedFillingWeight M G ι`.
4. **All-2-cuts matrix `allTwoCutsMatrix` (`B`) and polyhedron `allTwoCutsPolytope` (`T_n`)**:
   `{x ≥ 0 | B *ᵥ x ≥ 1}` and the submatrix relation `A_G = B.submatrix hG.edgeCut id`.

## Main declarations

- `cutMatrix`, `cutMatrix_apply`, `cutMatrix_mulVec_multiCyclicOrderVec`, `cutMatrix_rank_eq`.
- `treeCutPolytope`, `mem_treeCutPolytope_iff`, `convex_treeCutPolytope`,
  `half_inv_smul_multiCyclicOrderVec_mem_treeCutPolytope`, `isClosed_treeCutPolytope`,
  `mem_treeCutPolytope_coord_le_one`, `isCompact_treeCutPolytope`, `exists_mem_treeCutPolytope`.
- `dualFillingObjective`, `dualFillingObjective_def`,
  `dualFillingObjective_half_inv_smul_multiCyclicOrderVec`,
  `minimalParametricGeneralizedFillingWeight_eq_sSup_treeCutPolytope`,
  `semiperimeter_le_minimalParametricGeneralizedFillingWeight`.
- `allTwoCutsMatrix`, `allTwoCutsMatrix_apply`, `allTwoCutsPolytope`,
  `mem_allTwoCutsPolytope_iff`, `convex_allTwoCutsPolytope`,
  `cutMatrix_eq_submatrix_allTwoCutsMatrix`.

## Source correspondence

Corresponds to `T-poly-art-eng.tex`:
- Section 2.3 (lines 218–228) and `\label{prop:m_tour_vec}`: `cutMatrix`,
  `cutMatrix_mulVec_multiCyclicOrderVec`, `cutMatrix_rank_eq`, `treeCutPolytope`,
  `dualFillingObjective`, `minimalParametricGeneralizedFillingWeight_eq_sSup_treeCutPolytope`.
- Section 3 (lines 250–254): `allTwoCutsMatrix`, `allTwoCutsPolytope`,
  `cutMatrix_eq_submatrix_allTwoCutsMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open LinearProgramming SimpleGraph

namespace Papers.arxiv_2607_27211

/-! ### Cut Matrices, Tree Polytopes `W_G`, and the All-2-Cuts Polyhedron `T_n` -/

section Definitions

/-- The edge-cut matrix `A_G` of a binary tree `(G, ι)` connecting `M`: rows are indexed by edges
`e : G.edgeSet`, columns by edges `f : (⊤ : SimpleGraph M).edgeSet` of `K(M)`, and entry `(e, f)`
is `1` if `f` crosses the 2-cut `hG.edgeCut e` and `0` otherwise. -/
noncomputable def cutMatrix {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) :
    Matrix G.edgeSet (⊤ : SimpleGraph M).edgeSet ℝ :=
  Matrix.of fun e f ↦ by
    classical
    exact if (hG.edgeCut e).CrossesEdge f then 1 else 0

lemma cutMatrix_apply {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (e : G.edgeSet) (f : (⊤ : SimpleGraph M).edgeSet)
    [Decidable ((hG.edgeCut e).CrossesEdge f)] :
    cutMatrix hG e f = if (hG.edgeCut e).CrossesEdge f then 1 else 0 := by
  classical
  simp only [cutMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- **Multi-tour cut-matrix identity.** For any multi-tour `σ` of multiplicity `k` of a binary
tree `(G, ι)`, `A_G *ᵥ w^σ = 2k • 1`. -/
theorem cutMatrix_mulVec_multiCyclicOrderVec {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] {σ : MultiCyclicOrder M k} (hσ : IsMultiTour hG σ) :
    cutMatrix hG *ᵥ multiCyclicOrderVec σ = (2 * (k : ℝ)) • (1 : G.edgeSet → ℝ) := by
  classical
  ext e
  simp only [Matrix.mulVec, dotProduct, cutMatrix_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  have h1 :
      (∑ f : (⊤ : SimpleGraph M).edgeSet,
        (if (hG.edgeCut e).CrossesEdge f then (1 : ℝ) else 0) * multiCyclicOrderVec σ f) =
      ∑ f : (⊤ : SimpleGraph M).edgeSet,
        if (hG.edgeCut e).CrossesEdge f then multiCyclicOrderVec σ f else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> ring
  rw [h1, sum_crossing_multiCyclicOrderVec σ (hG.edgeCut e), (isMultiTour_iff.mp hσ) e]
  push_cast
  ring

/-- The dual LP polyhedron `W_G = {x ∈ ℝ^{E(K_M)} | A_G *ᵥ x = 1, x ≥ 0}` associated to a binary
tree `(G, ι)`. -/
def treeCutPolytope {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) : Set ((⊤ : SimpleGraph M).edgeSet → ℝ) := by
  classical
  exact {x | IsPrimalFeasible (cutMatrix hG) 1 x}

theorem mem_treeCutPolytope_iff {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {x : (⊤ : SimpleGraph M).edgeSet → ℝ} :
    x ∈ treeCutPolytope hG ↔ cutMatrix hG *ᵥ x = 1 ∧ ∀ f, 0 ≤ x f := by
  classical
  unfold treeCutPolytope
  rw [Set.mem_ofPred_eq]
  convert isPrimalFeasible_iff (A := cutMatrix hG) (b := 1) (x := x)

/-- `W_G` is convex. -/
theorem convex_treeCutPolytope {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V}
    {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    Convex ℝ (treeCutPolytope hG) := by
  classical
  exact convex_isPrimalFeasible (cutMatrix hG) 1

/-- Any multi-tour `σ` of multiplicity `k` yields a point `(1 / (2k)) • w^σ ∈ W_G`. -/
theorem half_inv_smul_multiCyclicOrderVec_mem_treeCutPolytope {M V : Type*} [Fintype M]
    [Finite V] {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {k : ℕ}
    [NeZero (Fintype.card M * k)] {σ : MultiCyclicOrder M k} (hσ : IsMultiTour hG σ) :
    (1 / (2 * (k : ℝ))) • multiCyclicOrderVec σ ∈ treeCutPolytope hG := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
    σ.one_le_multiplicity)
  rw [mem_treeCutPolytope_iff]
  refine ⟨?_, fun f ↦ mul_nonneg (by positivity) (multiCyclicOrderVec_nonneg σ f)⟩
  rw [Matrix.mulVec_smul, cutMatrix_mulVec_multiCyclicOrderVec hG hσ, smul_smul]
  have h2k : (1 / (2 * (k : ℝ))) * (2 * (k : ℝ)) = 1 := by field_simp
  rw [h2k, one_smul]

/-- The dual objective function `g_M(x) = ∑_{e ∈ E(K_M)} x_e |e|` on `ℝ^{E(K_M)}`. -/
noncomputable def dualFillingObjective (M : Type*) [Fintype M] [PseudoMetricSpace M]
    (x : (⊤ : SimpleGraph M).edgeSet → ℝ) : ℝ := by
  classical
  exact edgeDist ⬝ᵥ x

theorem dualFillingObjective_def (M : Type*) [Fintype M] [PseudoMetricSpace M]
    (x : (⊤ : SimpleGraph M).edgeSet → ℝ) :
    dualFillingObjective M x =
      let _ := Classical.decEq M
      ∑ f : (⊤ : SimpleGraph M).edgeSet, edgeDist f * x f := by
  classical
  rfl

/-- At `x_σ = (1 / (2k)) • w^σ`, the dual objective `g_M(x_σ)` equals the semiperimeter `|σ|_M`. -/
theorem dualFillingObjective_half_inv_smul_multiCyclicOrderVec {M : Type*} [Fintype M]
    [PseudoMetricSpace M] {k : ℕ} [NeZero (Fintype.card M * k)] (σ : MultiCyclicOrder M k) :
    dualFillingObjective M ((1 / (2 * (k : ℝ))) • multiCyclicOrderVec σ) = semiperimeter σ := by
  classical
  rw [dualFillingObjective_def, semiperimeter_eq_half_sum_multiCyclicOrderVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The matrix `B` of all 2-cuts of `K(M)`: rows are indexed by `TwoCut M`, columns by edges
`f : (⊤ : SimpleGraph M).edgeSet` of `K(M)`, and entry `(q, f)` is `1` if `f` crosses `q` and `0`
otherwise. -/
noncomputable def allTwoCutsMatrix (M : Type*) :
    Matrix (TwoCut M) (⊤ : SimpleGraph M).edgeSet ℝ :=
  Matrix.of fun q f ↦ by
    classical
    exact if q.CrossesEdge f then 1 else 0

lemma allTwoCutsMatrix_apply (M : Type*) (q : TwoCut M)
    (f : (⊤ : SimpleGraph M).edgeSet) [Decidable (q.CrossesEdge f)] :
    allTwoCutsMatrix M q f = if q.CrossesEdge f then 1 else 0 := by
  classical
  simp only [allTwoCutsMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The polyhedron `T_n = {x ∈ ℝ^{E(K_M)} | B *ᵥ x ≥ 1, x ≥ 0}` defined by all 2-cuts of `K(M)`. -/
noncomputable def allTwoCutsPolytope (M : Type*) [Fintype M] :
    Set ((⊤ : SimpleGraph M).edgeSet → ℝ) := by
  classical
  exact ineqGePolyhedron (allTwoCutsMatrix M) 1

theorem mem_allTwoCutsPolytope_iff (M : Type*) [Fintype M] [DecidableEq M]
    {x : (⊤ : SimpleGraph M).edgeSet → ℝ} :
    x ∈ allTwoCutsPolytope M ↔
      (∀ q : TwoCut M, 1 ≤ (allTwoCutsMatrix M *ᵥ x) q) ∧ ∀ f, 0 ≤ x f := by
  classical
  unfold allTwoCutsPolytope
  convert mem_ineqGePolyhedron_iff (B := allTwoCutsMatrix M) (c := 1) (x := x)

/-- Definitional unfolding of `allTwoCutsPolytope`. -/
theorem allTwoCutsPolytope_def (M : Type*) [Fintype M] [DecidableEq M] :
    allTwoCutsPolytope M = ineqGePolyhedron (allTwoCutsMatrix M) 1 := by
  ext x
  rw [mem_allTwoCutsPolytope_iff, mem_ineqGePolyhedron_iff]
  simp only [Pi.le_def, Pi.one_apply, Pi.zero_apply]

/-- `T_n` is convex. -/
theorem convex_allTwoCutsPolytope (M : Type*) [Fintype M] :
    Convex ℝ (allTwoCutsPolytope M) := by
  classical
  exact convex_ineqGePolyhedron (allTwoCutsMatrix M) 1

/-- **Cut-matrix embedding.** For any binary tree `(G, ι)` connecting `M`, `A_G` is the
row-submatrix of `B` indexed by the injective edge-cut map `hG.edgeCut : G.edgeSet → TwoCut M`. -/
theorem cutMatrix_eq_submatrix_allTwoCutsMatrix {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    cutMatrix hG = (allTwoCutsMatrix M).submatrix hG.edgeCut id ∧
      Function.Injective hG.edgeCut := by
  classical
  refine ⟨?_, hG.edgeCut_injective⟩
  ext e f
  simp [cutMatrix, allTwoCutsMatrix, Matrix.submatrix_apply]

end Definitions

/-! ### Shared Edge-Set Decomposition Lemmas for Moustache Pruning -/

section EdgeSplitHelpers

/-- Split a sum over `E(K_M)` relative to two distinct elements `m₁ ≠ m₂`. -/
lemma sum_edgeSet_split_pair {M : Type*} [Fintype M] [DecidableEq M] {m₁ m₂ : M} (hm_ne : m₁ ≠ m₂)
    (g : (⊤ : SimpleGraph M).edgeSet → ℝ) :
    (∑ f : (⊤ : SimpleGraph M).edgeSet, g f) =
      (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
        g ⟨f.1.map Subtype.val, by
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
            simp only [Sym2.map_mk] at hf ⊢
            exact fun h ↦ hf (Subtype.ext h)⟩) +
      (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, g ⟨s(a.1, m₁), by simp [a.2.1]⟩) +
      (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, g ⟨s(a.1, m₂), by simp [a.2.2]⟩) +
      g ⟨s(m₁, m₂), by simp [hm_ne]⟩ := by
  classical
  let ι_inl_inl : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet →
      (⊤ : SimpleGraph M).edgeSet :=
    fun f ↦ ⟨f.1.map Subtype.val, by
      rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
        simp only [Sym2.map_mk] at hf ⊢
        exact fun h ↦ hf (Subtype.ext h)⟩
  let ι_m₁ : {m : M // m ≠ m₁ ∧ m ≠ m₂} → (⊤ : SimpleGraph M).edgeSet :=
    fun a ↦ ⟨s(a.1, m₁), by simp [a.2.1]⟩
  let ι_m₂ : {m : M // m ≠ m₁ ∧ m ≠ m₂} → (⊤ : SimpleGraph M).edgeSet :=
    fun a ↦ ⟨s(a.1, m₂), by simp [a.2.2]⟩
  let f_pair : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₁, m₂), by simp [hm_ne]⟩
  let S₁ := Finset.univ.image ι_inl_inl
  let S₂ := Finset.univ.image ι_m₁
  let S₃ := Finset.univ.image ι_m₂
  let S₄ : Finset (⊤ : SimpleGraph M).edgeSet := {f_pair}
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro f h1 h2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨e₀, rfl⟩ := h1; obtain ⟨a, ha⟩ := h2
    have hm1 : m₁ ∈ (ι_inl_inl e₀).1 := by rw [← ha]; exact Sym2.mem_mk_right _ _
    rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.inductionOn with | _ u v =>
      simp only [ι_inl_inl, Sym2.map_mk, Sym2.mem_iff] at hm1
      rcases hm1 with h | h <;> [exact u.2.1 h.symm; exact v.2.1 h.symm]
  have hd13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]; intro f h1 h3
    simp only [S₁, S₃, Finset.mem_image, Finset.mem_univ, true_and] at h1 h3
    obtain ⟨e₀, rfl⟩ := h1; obtain ⟨a, ha⟩ := h3
    have hm2 : m₂ ∈ (ι_inl_inl e₀).1 := by rw [← ha]; exact Sym2.mem_mk_right _ _
    rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.inductionOn with | _ u v =>
      simp only [ι_inl_inl, Sym2.map_mk, Sym2.mem_iff] at hm2
      rcases hm2 with h | h <;> [exact u.2.2 h.symm; exact v.2.2 h.symm]
  have hd23 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro f h2 h3
    simp only [S₂, S₃, Finset.mem_image, Finset.mem_univ, true_and] at h2 h3
    obtain ⟨a, rfl⟩ := h2; obtain ⟨b, hb⟩ := h3
    have hm2 : m₂ ∈ (ι_m₁ a).1 := by rw [← hb]; exact Sym2.mem_mk_right _ _
    simp only [ι_m₁, Sym2.mem_iff] at hm2
    rcases hm2 with h | h
    · exact a.2.2 h.symm
    · exact hm_ne.symm h
  have hd123_4 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, not_or, S₁, S₂, S₃, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists]
    refine ⟨⟨fun e₀ h ↦ ?_, fun a h ↦ ?_⟩, fun a h ↦ ?_⟩
    · have hm1 : m₁ ∈ (ι_inl_inl e₀).1 := by rw [h]; exact Sym2.mem_mk_left _ _
      rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.inductionOn with | _ u v =>
        simp only [ι_inl_inl, Sym2.map_mk, Sym2.mem_iff] at hm1
        rcases hm1 with h' | h' <;> [exact u.2.1 h'.symm; exact v.2.1 h'.symm]
    · have hm2 : m₂ ∈ (ι_m₁ a).1 := by rw [h]; exact Sym2.mem_mk_right _ _
      simp only [ι_m₁, Sym2.mem_iff] at hm2
      rcases hm2 with h' | h'
      · exact a.2.2 h'.symm
      · exact hm_ne.symm h'
    · have hm1 : m₁ ∈ (ι_m₂ a).1 := by rw [h]; exact Sym2.mem_mk_left _ _
      simp only [ι_m₂, Sym2.mem_iff] at hm1
      rcases hm1 with h' | h'
      · exact a.2.1 h'.symm
      · exact hm_ne h'
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph M).edgeSet) = S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    ext f
    simp only [Finset.mem_univ, true_iff, true_and, Finset.mem_union, S₁, S₂, S₃, S₄,
      Finset.mem_image, Finset.mem_singleton]
    rcases f with ⟨f_val, hf⟩
    induction f_val using Sym2.inductionOn with | _ p q =>
      change p ≠ q at hf
      by_cases hp : p ≠ m₁ ∧ p ≠ m₂ <;> by_cases hq : q ≠ m₁ ∧ q ≠ m₂
      · left; left; left
        refine ⟨⟨s(⟨p, hp⟩, ⟨q, hq⟩), by simpa [Subtype.ext_iff] using hf⟩, Subtype.ext ?_⟩
        simp [ι_inl_inl]
      · left; push Not at hq
        by_cases hqm1 : q = m₁
        · left; right; refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩; simp [ι_m₁, hqm1]
        · right; have hqm2 : q = m₂ := hq hqm1
          refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩; simp [ι_m₂, hqm2]
      · left; push Not at hp
        by_cases hpm1 : p = m₁
        · left; right; refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩; simp [ι_m₁, hpm1, Sym2.eq_swap]
        · right; have hpm2 : p = m₂ := hp hpm1
          refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩; simp [ι_m₂, hpm2, Sym2.eq_swap]
      · right; push Not at hp hq
        by_cases hpm1 : p = m₁
        · have hqm1 : q ≠ m₁ := hpm1 ▸ hf.symm
          have hqm2 : q = m₂ := hq hqm1
          exact Subtype.ext (by simp [f_pair, hpm1, hqm2])
        · have hpm2 : p = m₂ := hp hpm1
          have hqm2 : q ≠ m₂ := hpm2 ▸ hf.symm
          have hqm1 : q = m₁ := by_contra fun h ↦ hqm2 (hq h)
          exact Subtype.ext (by simp [f_pair, hpm2, hqm1, Sym2.eq_swap])
  rw [huniv, Finset.sum_union hd123_4,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.sum_union hd12, Finset.sum_singleton]
  have hs1 : ∑ x ∈ S₁, g x =
      ∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet, g (ι_inl_inl f) := by
    refine Finset.sum_image fun a _ b _ hab ↦ ?_
    have h := congrArg Subtype.val hab
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    induction a using Sym2.inductionOn with | _ u₁ v₁ =>
      induction b using Sym2.inductionOn with | _ u₂ v₂ =>
        simp only [ι_inl_inl, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (congrArg₂ (fun x y ↦ s(x, y)) (Subtype.ext h1) (Subtype.ext h2))
        · exact Subtype.ext
            ((congrArg₂ (fun x y ↦ s(x, y)) (Subtype.ext h1) (Subtype.ext h2)).trans Sym2.eq_swap)
  have hs2 : ∑ x ∈ S₂, g x = ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, g (ι_m₁ a) := by
    refine Finset.sum_image fun a _ b _ hab ↦ ?_
    have h := congrArg Subtype.val hab; simp only [ι_m₁, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact False.elim (a.2.1 h1)
  have hs3 : ∑ x ∈ S₃, g x = ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, g (ι_m₂ a) := by
    refine Finset.sum_image fun a _ b _ hab ↦ ?_
    have h := congrArg Subtype.val hab; simp only [ι_m₂, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact False.elim (a.2.2 h1)
  rw [hs1, hs2, hs3]

/-- Split a sum over `E(K_{α ⊕ Unit})` into edges inside `α` and edges incident to `Sum.inr ()`. -/
lemma sum_edgeSet_sumUnit {α : Type*} [Fintype α] [DecidableEq α]
    (g' : (⊤ : SimpleGraph (α ⊕ Unit)).edgeSet → ℝ) :
    (∑ f' : (⊤ : SimpleGraph (α ⊕ Unit)).edgeSet, g' f') =
      (∑ f : (⊤ : SimpleGraph α).edgeSet,
        g' ⟨f.1.map Sum.inl, by
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
            simp only [Sym2.map_mk] at hf ⊢
            exact fun h ↦ hf (Sum.inl.inj h)⟩) +
      ∑ a : α, g' ⟨s(.inl a, .inr ()), by simp⟩ := by
  classical
  let ι_inl : (⊤ : SimpleGraph α).edgeSet → (⊤ : SimpleGraph (α ⊕ Unit)).edgeSet :=
    fun f ↦ ⟨f.1.map Sum.inl, by
      rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
        simp only [Sym2.map_mk] at hf ⊢
        exact fun h ↦ hf (Sum.inl.inj h)⟩
  let ι_inr : α → (⊤ : SimpleGraph (α ⊕ Unit)).edgeSet :=
    fun a ↦ ⟨s(.inl a, .inr ()), by simp⟩
  let T₁ := Finset.univ.image ι_inl
  let T₂ := Finset.univ.image ι_inr
  have hd : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]; intro f' h1 h2
    simp only [T₁, T₂, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨e₀, rfl⟩ := h1; obtain ⟨a, ha⟩ := h2
    have hinr : (Sum.inr () : α ⊕ Unit) ∈ (ι_inl e₀).1 := by
      rw [← ha]; exact Sym2.mem_mk_right _ _
    rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.inductionOn with | _ u v =>
      simp only [ι_inl, Sym2.map_mk, Sym2.mem_iff, reduceCtorEq, or_self] at hinr
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (α ⊕ Unit)).edgeSet) = T₁ ∪ T₂ := by
    ext f'
    simp only [Finset.mem_univ, true_iff, true_and, Finset.mem_union, T₁, T₂, Finset.mem_image]
    rcases f' with ⟨f_val, hf⟩
    induction f_val using Sym2.inductionOn with | _ p q =>
      cases p with
      | inl a =>
        cases q with
        | inl b =>
          left; refine ⟨⟨s(a, b), by simpa using hf⟩, Subtype.ext ?_⟩; simp [ι_inl]
        | inr u0 =>
          cases u0; right; refine ⟨a, Subtype.ext ?_⟩; simp [ι_inr]
      | inr u0 =>
        cases u0
        cases q with
        | inl b =>
          right; refine ⟨b, Subtype.ext ?_⟩; simp [ι_inr, Sym2.eq_swap]
        | inr u1 => cases u1; simp at hf
  rw [huniv, Finset.sum_union hd]
  have ht1 : ∑ x ∈ T₁, g' x = ∑ f : (⊤ : SimpleGraph α).edgeSet, g' (ι_inl f) := by
    refine Finset.sum_image fun a _ b _ hab ↦ ?_
    have h := congrArg Subtype.val hab
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    induction a using Sym2.inductionOn with | _ u₁ v₁ =>
      induction b using Sym2.inductionOn with | _ u₂ v₂ =>
        simp only [ι_inl, Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Subtype.ext Sym2.eq_swap
  have ht2 : ∑ x ∈ T₂, g' x = ∑ a : α, g' (ι_inr a) := by
    refine Finset.sum_image fun a _ b _ hab ↦ ?_
    have h := congrArg Subtype.val hab
    simp only [ι_inr, Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, and_false, or_false] at h
    exact h.1
  rw [ht1, ht2]

end EdgeSplitHelpers

/-! ### Full Row Rank of `cutMatrix hG`, Compactness, and Nonemptiness of `W_G` -/

section RankAndCompactness

/-- Every boundary element `m : M` selects a row `e` of `cutMatrix hG` summing all entries incident
to `m`. -/
private lemma cutMatrix_leaf_row_dot {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {m : M} {e : G.edgeSet}
    (he_mem : ι m ∈ e.1)
    [DecidablePred fun f : (⊤ : SimpleGraph M).edgeSet ↦ m ∈ f.1]
    (x : (⊤ : SimpleGraph M).edgeSet → ℝ) :
    (cutMatrix hG *ᵥ x) e =
      ∑ f : (⊤ : SimpleGraph M).edgeSet, if m ∈ f.1 then x f else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hiff : (hG.edgeCut e).CrossesEdge f ↔ m ∈ f.1 := by
    rcases f with ⟨f, hf⟩
    induction f using Sym2.inductionOn with | _ a b =>
      simp only [TwoCut.crossesEdge_mk, Sym2.mem_iff]
      rw [hG.crosses_edgeCut_of_mem_edge he_mem]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, fun h ↦ by simp [h] at hf⟩
        · exact Or.inr ⟨rfl, fun h ↦ by simp [h] at hf⟩
  split_ifs with h₁ h₂ h₃
  · ring
  · exact False.elim (h₂ (hiff.mp h₁))
  · exact False.elim (h₁ (hiff.mpr h₃))
  · ring

/-- `W_G` is closed in `ℝ^{E(K_M)}`. -/
theorem isClosed_treeCutPolytope {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V}
    {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    IsClosed (treeCutPolytope hG) := by
  classical
  have heq : treeCutPolytope hG =
      {x : (⊤ : SimpleGraph M).edgeSet → ℝ | cutMatrix hG *ᵥ x = 1} ∩
        ⋂ f : (⊤ : SimpleGraph M).edgeSet, {x | 0 ≤ x f} := by
    ext x
    simp [mem_treeCutPolytope_iff]
  rw [heq]
  refine IsClosed.inter ?_
    (isClosed_iInter fun f ↦ isClosed_le continuous_const (continuous_apply f))
  exact isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const

/-- Every point `x ∈ W_G` satisfies `0 ≤ x f ≤ 1` for every edge `f` of `K(M)`. -/
theorem mem_treeCutPolytope_coord_le_one {M V : Type*} [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {x : (⊤ : SimpleGraph M).edgeSet → ℝ} (hx : x ∈ treeCutPolytope hG)
    (f : (⊤ : SimpleGraph M).edgeSet) :
    x f ≤ 1 := by
  classical
  obtain ⟨hAx, hx0⟩ := (mem_treeCutPolytope_iff hG).mp hx
  rcases f with ⟨f_val, hf⟩
  induction f_val using Sym2.inductionOn with | _ a b =>
    obtain ⟨e, he_mem, _⟩ := hG.existsUnique_mem_edge a
    have he_dot := cutMatrix_leaf_row_dot hG he_mem x
    have he1 : (cutMatrix hG *ᵥ x) e = 1 := congrFun hAx e
    rw [he1] at he_dot
    have hle : (if a ∈ s(a, b) then x ⟨s(a, b), hf⟩ else 0) ≤
        ∑ g : (⊤ : SimpleGraph M).edgeSet, if a ∈ g.1 then x g else 0 :=
      Finset.single_le_sum (f := fun g : (⊤ : SimpleGraph M).edgeSet ↦ if a ∈ g.1 then x g else 0)
        (fun g _ ↦ by split_ifs <;> [exact hx0 g; exact le_rfl]) (Finset.mem_univ ⟨s(a, b), hf⟩)
    simp only [Sym2.mem_mk_left, ↓reduceIte] at hle
    linarith

/-- `W_G` is compact in `ℝ^{E(K_M)}`. -/
theorem isCompact_treeCutPolytope {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V}
    {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    IsCompact (treeCutPolytope hG) := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_treeCutPolytope hG) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro f
  rw [Real.norm_of_nonneg (((mem_treeCutPolytope_iff hG).mp hx).2 f)]
  exact mem_treeCutPolytope_coord_le_one hG hx f

private lemma cutMatrix_mulVec_surjective_aux :
    ∀ (n : ℕ) {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
      {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι),
      Fintype.card M = n + 2 → Function.Surjective (cutMatrix hG).mulVec
  | 0, M, V, _, _, _, G, ι, hG, hcard => by
    classical
    let _ := Fintype.ofFinite V
    intro b
    obtain ⟨m₁, m₂, hm_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card M)
    have hM_eq : (Finset.univ : Finset M) = {m₁, m₂} :=
      (Finset.eq_univ_of_card {m₁, m₂} (by rw [Finset.card_pair hm_ne, hcard])).symm
    have hcardE : Fintype.card G.edgeSet = 1 := by
      have h := hG.card_edgeSet; omega
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card G.edgeSet)
    let f₀ : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₁, m₂), by simp [hm_ne]⟩
    refine ⟨fun f ↦ if f = f₀ then b e₀ else 0, funext fun e ↦ ?_⟩
    have he_eq : e = e₀ := Fintype.card_le_one_iff.mp (by omega) e e₀
    subst he_eq
    have hcross : (hG.edgeCut e).CrossesEdge f₀ := by
      rcases hcut : hG.edgeCut e with ⟨q, S, T, ⟨p1, hp1⟩, ⟨p2, hp2⟩, hST, rfl⟩
      have hp1_mem : p1 ∈ ({m₁, m₂} : Finset M) := hM_eq ▸ Finset.mem_univ p1
      have hp2_mem : p2 ∈ ({m₁, m₂} : Finset M) := hM_eq ▸ Finset.mem_univ p2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem
      have hp_ne : p1 ≠ p2 := fun h ↦ ((hST p2).mp hp2) (h ▸ hp1)
      simp only [f₀]
      rcases hp1_mem with rfl | rfl <;> rcases hp2_mem with rfl | rfl
      · exact False.elim (hp_ne rfl)
      · exact Or.inl ⟨hp1, hp2⟩
      · exact Or.inr ⟨hp2, hp1⟩
      · exact False.elim (hp_ne rfl)
    simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single f₀]
    · simp [hcross]
    · intro f _ hf; simp [hf]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | n + 1, M, V, _, _, _, G, ι, hG, hcard => by
    classical
    intro b
    obtain ⟨u, m₁, m₂, hm⟩ := hG.exists_moustache (by omega : 3 ≤ Fintype.card M)
    let hG' := hG.prune_moustache hm
    let M' := {m : M // m ≠ m₁ ∧ m ≠ m₂} ⊕ Unit
    have hcardM' : Fintype.card M' = n + 2 := by
      have hp := card_prune_boundary hm.ne; dsimp only [M'] at hp ⊢; omega
    obtain ⟨x', hx'⟩ := cutMatrix_mulVec_surjective_aux n hG' hcardM'
      (fun e' ↦ b (hm.pruneEdgeMap e'))
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by
      simp only [M', Fintype.card_sum, Fintype.card_unit] at hcardM'; omega :
      0 < Fintype.card {m : M // m ≠ m₁ ∧ m ≠ m₂})
    let e₁ : G.edgeSet := ⟨s(ι m₁, u), hm.adj_left⟩
    let e₂ : G.edgeSet := ⟨s(ι m₂, u), hm.adj_right⟩
    obtain ⟨e₃', he₃'_mem, _⟩ := hG'.existsUnique_mem_edge (.inr ())
    let e₃ : G.edgeSet := hm.pruneEdgeMap e₃'
    let δ : ℝ := (1 / 2) * (b e₂ - b e₁ + b e₃)
    let x : (⊤ : SimpleGraph M).edgeSet → ℝ := fun f ↦
      Sym2.lift ⟨fun p q ↦
        if hp : p ≠ m₁ ∧ p ≠ m₂ then
          if hq : q ≠ m₁ ∧ q ≠ m₂ then
            if hpq : (⟨p, hp⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨q, hq⟩ then
              x' ⟨s(.inl ⟨p, hp⟩, .inl ⟨q, hq⟩), by simp [hpq]⟩
            else 0
          else if q = m₁ then
            x' ⟨s(.inl ⟨p, hp⟩, .inr ()), by simp⟩ - (if ⟨p, hp⟩ = a₀ then δ else 0)
          else if ⟨p, hp⟩ = a₀ then δ else 0
        else if hq : q ≠ m₁ ∧ q ≠ m₂ then
          if p = m₁ then
            x' ⟨s(.inl ⟨q, hq⟩, .inr ()), by simp⟩ - (if ⟨q, hq⟩ = a₀ then δ else 0)
          else if ⟨q, hq⟩ = a₀ then δ else 0
        else if p ≠ q then (1 / 2) * (b e₁ + b e₂ - b e₃)
        else 0,
        fun p q ↦ by
          by_cases hp : p ≠ m₁ ∧ p ≠ m₂ <;> by_cases hq : q ≠ m₁ ∧ q ≠ m₂
          · dsimp only
            rw [dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hp]
            by_cases hpq : (⟨p, hp⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨q, hq⟩
            · have hqp : (⟨q, hq⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨p, hp⟩ := hpq.symm
              rw [dite_eq_left hpq, dite_eq_left hqp]; congr 1; exact Subtype.ext Sym2.eq_swap
            · have hqp : ¬((⟨q, hq⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨p, hp⟩) :=
                fun h ↦ hpq h.symm
              rw [dite_eq_right hpq, dite_eq_right hqp]
          · dsimp only
            rw [dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_left hp]
          · dsimp only
            rw [dite_eq_right hp, dite_eq_left hq, dite_eq_left hq, dite_eq_right hp]
          · dsimp only
            rw [dite_eq_right hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hp]
            by_cases hpq : p ≠ q
            · rw [ite_eq_left hpq, ite_eq_left hpq.symm]
            · rw [ite_eq_right hpq, ite_eq_right (fun h ↦ hpq h.symm)]⟩ f.1
    have hx_inl_inl : ∀ (a b : {m : M // m ≠ m₁ ∧ m ≠ m₂}) (hab : a ≠ b),
        x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ =
          x' ⟨s(.inl a, .inl b), by simp [hab]⟩ := fun a b hab ↦ by
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_left b.2, dite_eq_left hab]
    have hx_inl_m₁ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
        x ⟨s(a.1, m₁), by simp [a.2.1]⟩ =
          x' ⟨s(.inl a, .inr ()), by simp⟩ - (if a = a₀ then δ else 0) := fun a ↦ by
      have hm₁_not : ¬(m₁ ≠ m₁ ∧ m₁ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_right hm₁_not, ite_eq_left rfl]
    have hx_inl_m₂ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
        x ⟨s(a.1, m₂), by simp [a.2.2]⟩ = (if a = a₀ then δ else 0) := fun a ↦ by
      have hm₂_not : ¬(m₂ ≠ m₁ ∧ m₂ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_right hm₂_not, ite_eq_right hm.ne.symm]
    have hx_m₁_m₂ : x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = (1 / 2) * (b e₁ + b e₂ - b e₃) := by
      have hm₁_not : ¬(m₁ ≠ m₁ ∧ m₁ ≠ m₂) := by simp
      have hm₂_not : ¬(m₂ ≠ m₁ ∧ m₂ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_right hm₁_not, dite_eq_right hm₂_not, ite_eq_left hm.ne]
    have he₃_eq :
        (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, x' ⟨s(.inl a, .inr ()), by simp⟩) = b e₃ := by
      have hrow := congrFun hx' e₃'
      simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply] at hrow
      rw [sum_edgeSet_sumUnit] at hrow
      have hzero :
          (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG'.edgeCut e₃').CrossesEdge ⟨f.1.map Sum.inl, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simpa using hf⟩ then (1 : ℝ) else 0) *
              x' ⟨f.1.map Sum.inl, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simpa using hf⟩) = 0 := by
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
          have hnc : ¬(hG'.edgeCut e₃').Crosses (.inl a) (.inl b) := by
            rw [hG'.crosses_edgeCut_of_mem_edge he₃'_mem]; simp
          change (if (hG'.edgeCut e₃').Crosses (.inl a) (.inl b) then (1 : ℝ) else 0) * _ = 0
          rw [ite_eq_right hnc, zero_mul]
      have hone :
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG'.edgeCut e₃').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ then (1 : ℝ) else 0) *
              x' ⟨s(.inl a, .inr ()), by simp⟩) =
          ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, x' ⟨s(.inl a, .inr ()), by simp⟩ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc : (hG'.edgeCut e₃').Crosses (.inl a) (.inr ()) := by
          rw [hG'.crosses_edgeCut_of_mem_edge he₃'_mem]; simp
        change (if (hG'.edgeCut e₃').Crosses (.inl a) (.inr ()) then (1 : ℝ) else 0) * _ = _
        rw [ite_eq_left hc, one_mul]
      rw [hzero, zero_add, hone] at hrow
      exact hrow
    refine ⟨x, funext fun e ↦ ?_⟩
    by_cases he_rng : e ∈ Set.range hm.pruneEdgeMap
    · obtain ⟨e', rfl⟩ := he_rng
      simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply]
      rw [sum_edgeSet_split_pair hm.ne]
      have h_pair0 :
          (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(m₁, m₂), by simp [hm.ne]⟩
            then (1 : ℝ) else 0) * x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 0 := by
        have hnc := hG.not_crosses_edgeCut_pruneEdgeMap_pair hm e'
        change (if (hG.edgeCut (hm.pruneEdgeMap e')).Crosses m₁ m₂ then (1 : ℝ) else 0) * _ = 0
        rw [ite_eq_right hnc, zero_mul]
      have h_m₁_m₂ :
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩
              then (1 : ℝ) else 0) * x ⟨s(a.1, m₁), by simp [a.2.1]⟩) +
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩
              then (1 : ℝ) else 0) * x ⟨s(a.1, m₂), by simp [a.2.2]⟩) =
          ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ then (1 : ℝ) else 0) *
              x' ⟨s(.inl a, .inr ()), by simp⟩ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ ↔
            (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
          (hG.crosses_edgeCut_pruneEdgeMap_inl_inr hm e' a).symm
        have hc2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ ↔
            (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
          (hG.crosses_edgeCut_pruneEdgeMap_inl_inr_right hm e' a).symm
        rw [hx_inl_m₁ a, hx_inl_m₂ a]
        by_cases hc : (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩
        · have h1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
            hc1.mpr hc
          have h2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
            hc2.mpr hc
          simp only [h1, h2, hc, ↓reduceIte]
          ring
        · have h1 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
            fun h ↦ hc (hc1.mp h)
          have h2 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
            fun h ↦ hc (hc2.mp h)
          simp only [h1, h2, hc, ↓reduceIte]
          ring
      have h_inl :
          (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨f.1.map Subtype.val, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simp only [Sym2.map_mk] at hf ⊢
                exact fun h ↦ hf (Subtype.ext h)⟩ then (1 : ℝ) else 0) *
              x ⟨f.1.map Subtype.val, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simp only [Sym2.map_mk] at hf ⊢
                  exact fun h ↦ hf (Subtype.ext h)⟩) =
          ∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG'.edgeCut e').CrossesEdge ⟨f.1.map Sum.inl, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simpa using hf⟩ then (1 : ℝ) else 0) *
              x' ⟨f.1.map Sum.inl, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simpa using hf⟩ := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
          have hab : a ≠ b := by simpa using hf
          have hc : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ ↔
              (hG'.edgeCut e').CrossesEdge ⟨(s(a, b) : Sym2 _).map Sum.inl, by simpa using hf⟩ :=
            (hG.crosses_edgeCut_pruneEdgeMap_inl_inl hm e' a b).symm
          have hxv : x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ =
              x' ⟨(s(a, b) : Sym2 _).map Sum.inl, by simpa using hf⟩ := hx_inl_inl a b hab
          simp only [Sym2.map_mk] at hc hxv ⊢
          rw [hxv]
          congr 2
          exact propext hc
      rw [h_pair0, add_zero, add_assoc, h_m₁_m₂, h_inl,
        ← sum_edgeSet_sumUnit fun f' ↦
          (if (hG'.edgeCut e').CrossesEdge f' then (1 : ℝ) else 0) * x' f']
      have hrow := congrFun hx' e'
      simpa [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply] using hrow
    · rw [hG.notMem_range_pruneEdgeMap_iff hm e] at he_rng
      rcases he_rng with he1 | he2
      · have he_eq : e = e₁ := Subtype.ext he1
        subst he_eq
        rw [cutMatrix_leaf_row_dot hG (Sym2.mem_mk_left _ _) x, sum_edgeSet_split_pair hm.ne]
        have h1 :
            (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              if m₁ ∈ f.1.map Subtype.val then
                x ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
            simp [u.2.1.symm, v.2.1.symm]
        have h2 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) = b e₃ - δ := by
          have : (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) =
            ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (x' ⟨s(.inl a, .inr ()), by simp⟩ - (if a = a₀ then δ else 0)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Sym2.mem_mk_right, ↓reduceIte]; convert hx_inl_m₁ a
          rw [this, Finset.sum_sub_distrib, he₃_eq]
          simp
        have h3 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [a.2.1.symm, hm.ne]
        have h4 : (if m₁ ∈ (s(m₁, m₂) : Sym2 M) then
            x ⟨s(m₁, m₂), by simp [hm.ne]⟩ else 0) = (1 / 2) * (b e₁ + b e₂ - b e₃) := by
          simp only [Sym2.mem_mk_left, ↓reduceIte]; exact hx_m₁_m₂
        rw [h1, zero_add, h2, h3, add_zero, h4]
        dsimp only [δ]; ring
      · have he_eq : e = e₂ := Subtype.ext he2
        subst he_eq
        rw [cutMatrix_leaf_row_dot hG (Sym2.mem_mk_left _ _) x, sum_edgeSet_split_pair hm.ne]
        have h1 :
            (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              if m₂ ∈ f.1.map Subtype.val then
                x ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
            simp [u.2.2.symm, v.2.2.symm]
        have h2 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [a.2.2.symm, hm.ne.symm]
        have h3 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) = δ := by
          have : (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) =
            ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, (if a = a₀ then δ else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Sym2.mem_mk_right, ↓reduceIte]; convert hx_inl_m₂ a
          rw [this]
          simp
        have h4 : (if m₂ ∈ (s(m₁, m₂) : Sym2 M) then
            x ⟨s(m₁, m₂), by simp [hm.ne]⟩ else 0) = (1 / 2) * (b e₁ + b e₂ - b e₃) := by
          simp only [Sym2.mem_mk_right, ↓reduceIte]; exact hx_m₁_m₂
        rw [h1, h2, add_zero, zero_add, h3, h4]
        dsimp only [δ]; ring

/-- `cutMatrix hG` has full row rank `Fintype.card G.edgeSet`. -/
theorem cutMatrix_rank_eq {M V : Type*} [Fintype M] [DecidableEq M] [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    (cutMatrix hG).rank = Fintype.card G.edgeSet := by
  classical
  have h2 := hG.two_le_card
  have hsurj : Function.Surjective (cutMatrix hG).mulVec :=
    cutMatrix_mulVec_surjective_aux (Fintype.card M - 2) hG (by omega)
  exact (Matrix.mulVec_surjective_iff_rank_eq_card (M := cutMatrix hG)).mp hsurj

private lemma exists_mem_treeCutPolytope_aux :
    ∀ (n : ℕ) {M V : Type*} [Fintype M] [Finite V]
      {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι),
      Fintype.card M = n + 2 → (treeCutPolytope hG).Nonempty
  | 0, M, V, _, _, G, ι, hG, hcard => by
    classical
    obtain ⟨m₁, m₂, hm_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card M)
    have hM_eq : (Finset.univ : Finset M) = {m₁, m₂} :=
      (Finset.eq_univ_of_card {m₁, m₂} (by rw [Finset.card_pair hm_ne, hcard])).symm
    let f₀ : (⊤ : SimpleGraph M).edgeSet := ⟨s(m₁, m₂), by simp [hm_ne]⟩
    refine ⟨fun f ↦ if f = f₀ then 1 else 0, (mem_treeCutPolytope_iff hG).mpr ⟨?_, ?_⟩⟩
    · funext e
      have hcross : (hG.edgeCut e).CrossesEdge f₀ := by
        rcases hcut : hG.edgeCut e with ⟨q, S, T, ⟨p1, hp1⟩, ⟨p2, hp2⟩, hST, rfl⟩
        have hp1_mem : p1 ∈ ({m₁, m₂} : Finset M) := hM_eq ▸ Finset.mem_univ p1
        have hp2_mem : p2 ∈ ({m₁, m₂} : Finset M) := hM_eq ▸ Finset.mem_univ p2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem
        have hp_ne : p1 ≠ p2 := fun h ↦ ((hST p2).mp hp2) (h ▸ hp1)
        simp only [f₀]
        rcases hp1_mem with rfl | rfl <;> rcases hp2_mem with rfl | rfl
        · exact False.elim (hp_ne rfl)
        · exact Or.inl ⟨hp1, hp2⟩
        · exact Or.inr ⟨hp2, hp1⟩
        · exact False.elim (hp_ne rfl)
      simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single f₀]
      · simp [hcross]
      · intro f _ hf; simp [hf]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro f; split_ifs <;> norm_num
  | n + 1, M, V, _, _, G, ι, hG, hcard => by
    classical
    obtain ⟨u, m₁, m₂, hm⟩ := hG.exists_moustache (by omega : 3 ≤ Fintype.card M)
    let hG' := hG.prune_moustache hm
    let M' := {m : M // m ≠ m₁ ∧ m ≠ m₂} ⊕ Unit
    have hcardM' : Fintype.card M' = n + 2 := by
      have hp := card_prune_boundary hm.ne; dsimp only [M'] at hp ⊢; omega
    obtain ⟨x', hx'⟩ := exists_mem_treeCutPolytope_aux n hG' hcardM'
    obtain ⟨hAx', hx'0⟩ := (mem_treeCutPolytope_iff hG').mp hx'
    let x : (⊤ : SimpleGraph M).edgeSet → ℝ := fun f ↦
      Sym2.lift ⟨fun p q ↦
        if hp : p ≠ m₁ ∧ p ≠ m₂ then
          if hq : q ≠ m₁ ∧ q ≠ m₂ then
            if hpq : (⟨p, hp⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨q, hq⟩ then
              x' ⟨s(.inl ⟨p, hp⟩, .inl ⟨q, hq⟩), by simp [hpq]⟩
            else 0
          else (1 / 2) * x' ⟨s(.inl ⟨p, hp⟩, .inr ()), by simp⟩
        else if hq : q ≠ m₁ ∧ q ≠ m₂ then
          (1 / 2) * x' ⟨s(.inl ⟨q, hq⟩, .inr ()), by simp⟩
        else if p ≠ q then 1 / 2
        else 0,
        fun p q ↦ by
          by_cases hp : p ≠ m₁ ∧ p ≠ m₂ <;> by_cases hq : q ≠ m₁ ∧ q ≠ m₂
          · dsimp only
            rw [dite_eq_left hp, dite_eq_left hq, dite_eq_left hq, dite_eq_left hp]
            by_cases hpq : (⟨p, hp⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨q, hq⟩
            · have hqp : (⟨q, hq⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨p, hp⟩ := hpq.symm
              rw [dite_eq_left hpq, dite_eq_left hqp]; congr 1; exact Subtype.ext Sym2.eq_swap
            · have hqp : ¬((⟨q, hq⟩ : {m : M // m ≠ m₁ ∧ m ≠ m₂}) ≠ ⟨p, hp⟩) :=
                fun h ↦ hpq h.symm
              rw [dite_eq_right hpq, dite_eq_right hqp]
          · dsimp only
            rw [dite_eq_left hp, dite_eq_right hq, dite_eq_right hq, dite_eq_left hp]
          · dsimp only
            rw [dite_eq_right hp, dite_eq_left hq, dite_eq_left hq, dite_eq_right hp]
          · dsimp only
            rw [dite_eq_right hp, dite_eq_right hq, dite_eq_right hq, dite_eq_right hp]
            by_cases hpq : p ≠ q
            · rw [ite_eq_left hpq, ite_eq_left hpq.symm]
            · rw [ite_eq_right hpq, ite_eq_right (fun h ↦ hpq h.symm)]⟩ f.1
    have hx0 : ∀ f, 0 ≤ x f := fun f ↦ by
      rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ p q =>
        dsimp only [x, Sym2.lift_mk]; split_ifs
        · exact hx'0 _
        · exact le_rfl
        · exact mul_nonneg (by norm_num) (hx'0 _)
        · exact mul_nonneg (by norm_num) (hx'0 _)
        · norm_num
        · exact le_rfl
    refine ⟨x, (mem_treeCutPolytope_iff hG).mpr ⟨funext fun e ↦ ?_, hx0⟩⟩
    have hx_inl_inl : ∀ (a b : {m : M // m ≠ m₁ ∧ m ≠ m₂}) (hab : a ≠ b),
        x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ =
          x' ⟨s(.inl a, .inl b), by simp [hab]⟩ := fun a b hab ↦ by
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_left b.2, dite_eq_left hab]
    have hx_inl_m₁ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
        x ⟨s(a.1, m₁), by simp [a.2.1]⟩ =
          (1 / 2) * x' ⟨s(.inl a, .inr ()), by simp⟩ := fun a ↦ by
      have hm₁_not : ¬(m₁ ≠ m₁ ∧ m₁ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_right hm₁_not]
    have hx_inl_m₂ : ∀ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
        x ⟨s(a.1, m₂), by simp [a.2.2]⟩ =
          (1 / 2) * x' ⟨s(.inl a, .inr ()), by simp⟩ := fun a ↦ by
      have hm₂_not : ¬(m₂ ≠ m₁ ∧ m₂ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_left a.2, dite_eq_right hm₂_not]
    have hx_m₁_m₂ : x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 1 / 2 := by
      have hm₁_not : ¬(m₁ ≠ m₁ ∧ m₁ ≠ m₂) := by simp
      have hm₂_not : ¬(m₂ ≠ m₁ ∧ m₂ ≠ m₂) := by simp
      dsimp only [x, Sym2.lift_mk]
      rw [dite_eq_right hm₁_not, dite_eq_right hm₂_not, ite_eq_left hm.ne]
    obtain ⟨e₃', he₃'_mem, _⟩ := hG'.existsUnique_mem_edge (.inr ())
    have he₃'_sum :
        (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, x' ⟨s(.inl a, .inr ()), by simp⟩) = 1 := by
      have hrow := congrFun hAx' e₃'
      simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply, Pi.one_apply] at hrow
      rw [sum_edgeSet_sumUnit] at hrow
      have hzero :
          (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG'.edgeCut e₃').CrossesEdge ⟨f.1.map Sum.inl, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simpa using hf⟩ then (1 : ℝ) else 0) *
              x' ⟨f.1.map Sum.inl, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simpa using hf⟩) = 0 := by
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
          have hnc : ¬(hG'.edgeCut e₃').Crosses (.inl a) (.inl b) := by
            rw [hG'.crosses_edgeCut_of_mem_edge he₃'_mem]; simp
          change (if (hG'.edgeCut e₃').Crosses (.inl a) (.inl b) then (1 : ℝ) else 0) * _ = 0
          rw [ite_eq_right hnc, zero_mul]
      have hone :
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG'.edgeCut e₃').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ then (1 : ℝ) else 0) *
              x' ⟨s(.inl a, .inr ()), by simp⟩) =
          ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂}, x' ⟨s(.inl a, .inr ()), by simp⟩ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc : (hG'.edgeCut e₃').Crosses (.inl a) (.inr ()) := by
          rw [hG'.crosses_edgeCut_of_mem_edge he₃'_mem]; simp
        change (if (hG'.edgeCut e₃').Crosses (.inl a) (.inr ()) then (1 : ℝ) else 0) * _ = _
        rw [ite_eq_left hc, one_mul]
      rw [hzero, zero_add, hone] at hrow
      exact hrow
    by_cases he_rng : e ∈ Set.range hm.pruneEdgeMap
    · obtain ⟨e', rfl⟩ := he_rng
      simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply, Pi.one_apply]
      rw [sum_edgeSet_split_pair hm.ne]
      have h_pair0 :
          (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(m₁, m₂), by simp [hm.ne]⟩
            then (1 : ℝ) else 0) * x ⟨s(m₁, m₂), by simp [hm.ne]⟩ = 0 := by
        have hnc := hG.not_crosses_edgeCut_pruneEdgeMap_pair hm e'
        change (if (hG.edgeCut (hm.pruneEdgeMap e')).Crosses m₁ m₂ then (1 : ℝ) else 0) * _ = 0
        rw [ite_eq_right hnc, zero_mul]
      have h_m₁_m₂ :
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩
              then (1 : ℝ) else 0) * x ⟨s(a.1, m₁), by simp [a.2.1]⟩) +
          (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩
              then (1 : ℝ) else 0) * x ⟨s(a.1, m₂), by simp [a.2.2]⟩) =
          ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
            (if (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ then (1 : ℝ) else 0) *
              x' ⟨s(.inl a, .inr ()), by simp⟩ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ ↔
            (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
          (hG.crosses_edgeCut_pruneEdgeMap_inl_inr hm e' a).symm
        have hc2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ ↔
            (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩ :=
          (hG.crosses_edgeCut_pruneEdgeMap_inl_inr_right hm e' a).symm
        rw [hx_inl_m₁ a, hx_inl_m₂ a]
        by_cases hc : (hG'.edgeCut e').CrossesEdge ⟨s(.inl a, .inr ()), by simp⟩
        · have h1 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
            hc1.mpr hc
          have h2 : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
            hc2.mpr hc
          simp only [h1, h2, hc, ↓reduceIte]
          ring
        · have h1 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₁), by simp [a.2.1]⟩ :=
            fun h ↦ hc (hc1.mp h)
          have h2 : ¬(hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨s(a.1, m₂), by simp [a.2.2]⟩ :=
            fun h ↦ hc (hc2.mp h)
          simp only [h1, h2, hc, ↓reduceIte]
          ring
      have h_inl :
          (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge ⟨f.1.map Subtype.val, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simp only [Sym2.map_mk] at hf ⊢
                exact fun h ↦ hf (Subtype.ext h)⟩ then (1 : ℝ) else 0) *
              x ⟨f.1.map Subtype.val, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simp only [Sym2.map_mk] at hf ⊢
                  exact fun h ↦ hf (Subtype.ext h)⟩) =
          ∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
            (if (hG'.edgeCut e').CrossesEdge ⟨f.1.map Sum.inl, by
              rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                simpa using hf⟩ then (1 : ℝ) else 0) *
              x' ⟨f.1.map Sum.inl, by
                rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
                  simpa using hf⟩ := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ a b =>
          have hab : a ≠ b := by simpa using hf
          have hc : (hG.edgeCut (hm.pruneEdgeMap e')).CrossesEdge
                ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ ↔
              (hG'.edgeCut e').CrossesEdge ⟨(s(a, b) : Sym2 _).map Sum.inl, by simpa using hf⟩ :=
            (hG.crosses_edgeCut_pruneEdgeMap_inl_inl hm e' a b).symm
          have hxv : x ⟨s(a.1, b.1), by simpa [Subtype.ext_iff] using hab⟩ =
              x' ⟨(s(a, b) : Sym2 _).map Sum.inl, by simpa using hf⟩ := hx_inl_inl a b hab
          simp only [Sym2.map_mk] at hc hxv ⊢
          rw [hxv]
          congr 2
          exact propext hc
      rw [h_pair0, add_zero, add_assoc, h_m₁_m₂, h_inl,
        ← sum_edgeSet_sumUnit fun f' ↦
          (if (hG'.edgeCut e').CrossesEdge f' then (1 : ℝ) else 0) * x' f']
      have hrow := congrFun hAx' e'
      simpa [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply] using hrow
    · rw [hG.notMem_range_pruneEdgeMap_iff hm e] at he_rng
      rcases he_rng with he1 | he2
      · have he_eq : e = ⟨s(ι m₁, u), hm.adj_left⟩ := Subtype.ext he1
        subst he_eq
        rw [cutMatrix_leaf_row_dot hG (Sym2.mem_mk_left _ _) x, sum_edgeSet_split_pair hm.ne]
        have h1 :
            (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              if m₁ ∈ f.1.map Subtype.val then
                x ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
            simp [u.2.1.symm, v.2.1.symm]
        have h2 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) = 1 / 2 := by
          have : (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) =
            ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (1 / 2) * x' ⟨s(.inl a, .inr ()), by simp⟩ := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Sym2.mem_mk_right, ↓reduceIte]; exact hx_inl_m₁ a
          rw [this, ← Finset.mul_sum, he₃'_sum, mul_one]
        have h3 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₁ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [a.2.1.symm, hm.ne]
        have h4 : (if m₁ ∈ (s(m₁, m₂) : Sym2 M) then
            x ⟨s(m₁, m₂), by simp [hm.ne]⟩ else 0) = 1 / 2 := by
          simp only [Sym2.mem_mk_left, ↓reduceIte]; exact hx_m₁_m₂
        rw [h1, zero_add, h2, h3, add_zero, h4]; norm_num
      · have he_eq : e = ⟨s(ι m₂, u), hm.adj_right⟩ := Subtype.ext he2
        subst he_eq
        rw [cutMatrix_leaf_row_dot hG (Sym2.mem_mk_left _ _) x, sum_edgeSet_split_pair hm.ne]
        have h1 :
            (∑ f : (⊤ : SimpleGraph {m : M // m ≠ m₁ ∧ m ≠ m₂}).edgeSet,
              if m₂ ∈ f.1.map Subtype.val then
                x ⟨f.1.map Subtype.val, by
                  rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
                    simp only [Sym2.map_mk] at hf ⊢
                    exact fun h ↦ hf (Subtype.ext h)⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rcases f with ⟨f, hf⟩; induction f using Sym2.inductionOn with | _ u v =>
            simp [u.2.2.symm, v.2.2.symm]
        have h2 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₁) : Sym2 M) then
                x ⟨s(a.1, m₁), by simp [a.2.1]⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [a.2.2.symm, hm.ne.symm]
        have h3 :
            (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) = 1 / 2 := by
          have : (∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              if m₂ ∈ (s(a.1, m₂) : Sym2 M) then
                x ⟨s(a.1, m₂), by simp [a.2.2]⟩ else 0) =
            ∑ a : {m : M // m ≠ m₁ ∧ m ≠ m₂},
              (1 / 2) * x' ⟨s(.inl a, .inr ()), by simp⟩ := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Sym2.mem_mk_right, ↓reduceIte]; exact hx_inl_m₂ a
          rw [this, ← Finset.mul_sum, he₃'_sum, mul_one]
        have h4 : (if m₂ ∈ (s(m₁, m₂) : Sym2 M) then
            x ⟨s(m₁, m₂), by simp [hm.ne]⟩ else 0) = 1 / 2 := by
          simp only [Sym2.mem_mk_right, ↓reduceIte]; exact hx_m₁_m₂
        rw [h1, zero_add, h2, zero_add, h3, h4]; norm_num

/-- Every binary tree `(G, ι)` connecting a finite set `M` has nonempty dual LP polyhedron `W_G`. -/
theorem exists_mem_treeCutPolytope {M V : Type*} [Fintype M] [Finite V] {G : SimpleGraph V}
    {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    (treeCutPolytope hG).Nonempty := by
  classical
  have h2 := hG.two_le_card
  exact exists_mem_treeCutPolytope_aux (Fintype.card M - 2) hG (by omega)

end RankAndCompactness

/-! ### LP Strong Duality and Semiperimeter Lower Bound -/

section LPDuality

private lemma isGeneralizedFilling_iff_mulVec_transpose {M V : Type*} [Fintype M] [Fintype V]
    [PseudoMetricSpace M] {G : SimpleGraph V} [DecidableRel G.Adj] {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (ω : G.edgeSet → ℝ) :
    IsGeneralizedFilling G ι ω ↔
      ∀ f : (⊤ : SimpleGraph M).edgeSet, edgeDist f ≤ ((cutMatrix hG)ᵀ *ᵥ ω) f := by
  classical
  rw [isGeneralizedFilling_iff_of_isTree hG.isTree]
  have hsum : ∀ (m₁ m₂ : M),
      edgeWalkWeight ω (hG.isTree.uniquePath (ι m₁) (ι m₂)) =
        ∑ e : G.edgeSet, if (hG.edgeCut e).Crosses m₁ m₂ then ω e else 0 := fun m₁ m₂ ↦ by
    rw [edgeWalkWeight_eq_sum_of_isTrail ω (hG.isTree.uniquePath_isPath (ι m₁) (ι m₂)).isTrail]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hc := hG.crosses_edgeCut_iff_mem_edges_uniquePath e m₁ m₂
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact False.elim (h₂ (hc.mpr h₁))
    · exact False.elim (h₁ (hc.mp h₃))
    · rfl
  constructor
  · intro h f
    rcases f with ⟨f, hf⟩
    induction f using Sym2.inductionOn with | _ m₁ m₂ =>
      have hm := h m₁ m₂
      rw [hsum] at hm
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, edgeDist_mk,
        cutMatrix, Matrix.of_apply]
      have hmul :
          (∑ e : G.edgeSet,
            (if (hG.edgeCut e).CrossesEdge ⟨s(m₁, m₂), hf⟩ then (1 : ℝ) else 0) * ω e) =
            ∑ e : G.edgeSet, if (hG.edgeCut e).Crosses m₁ m₂ then ω e else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hc : (hG.edgeCut e).CrossesEdge ⟨s(m₁, m₂), hf⟩
        · have hc' : (hG.edgeCut e).Crosses m₁ m₂ := hc
          simp [hc, hc']
        · have hc' : ¬(hG.edgeCut e).Crosses m₁ m₂ := hc
          simp [hc, hc']
      rw [hmul]
      exact hm
  · intro h m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm
      simp
    · rw [hsum]
      have hf := h ⟨s(m₁, m₂), by simp [hm]⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, edgeDist_mk,
        cutMatrix, Matrix.of_apply] at hf
      have hmul :
          (∑ e : G.edgeSet,
            (if (hG.edgeCut e).CrossesEdge ⟨s(m₁, m₂), by simp [hm]⟩ then (1 : ℝ) else 0) * ω e) =
            ∑ e : G.edgeSet, if (hG.edgeCut e).Crosses m₁ m₂ then ω e else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hc : (hG.edgeCut e).CrossesEdge ⟨s(m₁, m₂), by simp [hm]⟩
        · have hc' : (hG.edgeCut e).Crosses m₁ m₂ := hc
          simp [hc, hc']
        · have hc' : ¬(hG.edgeCut e).Crosses m₁ m₂ := hc
          simp [hc, hc']
      rw [hmul] at hf
      exact hf

/-- **LP Strong Duality for Parametric Generalized Fillings.** For any binary tree `(G, ι)`
connecting a finite pseudometric space `M`, the minimal parametric generalized filling weight
equals the maximum of `dualFillingObjective M` over `treeCutPolytope hG`. -/
theorem minimalParametricGeneralizedFillingWeight_eq_sSup_treeCutPolytope {M V : Type*}
    [Fintype M] [Fintype V] [PseudoMetricSpace M] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) :
    minimalParametricGeneralizedFillingWeight M G ι =
      sSup (dualFillingObjective M '' treeCutPolytope hG) := by
  classical
  let A := cutMatrix hG
  let b : G.edgeSet → ℝ := 1
  let c : (⊤ : SimpleGraph M).edgeSet → ℝ := -edgeDist
  have hP : ∃ x, IsPrimalFeasible A b x := by
    obtain ⟨x, hx⟩ := exists_mem_treeCutPolytope hG
    exact ⟨x, (mem_treeCutPolytope_iff hG).mp hx⟩
  obtain ⟨ω₀, hω₀⟩ := exists_isGeneralizedFilling_of_connected hG.isTree.connected ι
  have hD : ∃ y, IsDualFeasible A c y := by
    refine ⟨-ω₀, fun f ↦ ?_⟩
    have hf := (isGeneralizedFilling_iff_mulVec_transpose hG ω₀).mp hω₀ f
    simp only [c, A, Pi.neg_apply, Matrix.mulVec_neg]
    linarith
  have hdual := sInf_primalObj_eq_sSup_dualObj_of_feasible hP hD
  have h_lhs :
      sInf ((c ⬝ᵥ ·) '' {x : (⊤ : SimpleGraph M).edgeSet → ℝ | IsPrimalFeasible A b x}) =
        -sSup (dualFillingObjective M '' treeCutPolytope hG) := by
    have hset :
        (c ⬝ᵥ ·) '' {x : (⊤ : SimpleGraph M).edgeSet → ℝ | IsPrimalFeasible A b x} =
          Neg.neg '' (dualFillingObjective M '' treeCutPolytope hG) := by
      ext r
      simp only [Set.mem_image, mem_treeCutPolytope_iff, isPrimalFeasible_iff,
        c, A, b, neg_dotProduct]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨dualFillingObjective M x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [hset, Set.image_neg_eq_neg, Real.sInf_neg]
  have h_rhs :
      sSup ((b ⬝ᵥ ·) '' {y : G.edgeSet → ℝ | IsDualFeasible A c y}) =
        -minimalParametricGeneralizedFillingWeight M G ι := by
    rw [minimalParametricGeneralizedFillingWeight_def]
    have hset :
        (b ⬝ᵥ ·) '' {y : G.edgeSet → ℝ | IsDualFeasible A c y} =
          Neg.neg '' {r : ℝ | ∃ ω : G.edgeSet → ℝ,
            IsGeneralizedFilling G ι ω ∧ graphWeight G ω = r} := by
      ext r
      simp only [Set.mem_image, b, c, A]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hgf : IsGeneralizedFilling G ι (-y) := by
          rw [isGeneralizedFilling_iff_mulVec_transpose hG]
          intro f
          have hyf := hy f
          simp only [Pi.neg_apply, Matrix.mulVec_neg] at hyf ⊢
          linarith
        refine ⟨graphWeight G (-y), ⟨-y, hgf, rfl⟩, ?_⟩
        simp [graphWeight_def, dotProduct]
      · rintro ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
        have hy : IsDualFeasible (cutMatrix hG) (-edgeDist) (-ω) := by
          intro f
          have hf := (isGeneralizedFilling_iff_mulVec_transpose hG ω).mp hω f
          simp only [Pi.neg_apply, Matrix.mulVec_neg]
          linarith
        refine ⟨-ω, hy, ?_⟩
        simp [graphWeight_def, dotProduct]
    rw [hset, Set.image_neg_eq_neg, Real.sSup_neg]
  linarith

/-- **Semiperimeter Lower Bound (`\label{ass:Eremin}` weak direction).** Every multi-tour `π` of a
binary tree `(G, ι)` has semiperimeter at most `minimalParametricGeneralizedFillingWeight M G ι`.
-/
theorem semiperimeter_le_minimalParametricGeneralizedFillingWeight {M V : Type*}
    [Fintype M] [Fintype V] [PseudoMetricSpace M] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {k : ℕ} [NeZero (Fintype.card M * k)]
    {π : MultiCyclicOrder M k} (hπ : IsMultiTour hG π) :
    semiperimeter π ≤ minimalParametricGeneralizedFillingWeight M G ι := by
  classical
  rw [minimalParametricGeneralizedFillingWeight_eq_sSup_treeCutPolytope hG,
    ← dualFillingObjective_half_inv_smul_multiCyclicOrderVec π]
  have hcont : Continuous (dualFillingObjective M) := by
    unfold dualFillingObjective
    fun_prop
  have hbdd : BddAbove (dualFillingObjective M '' treeCutPolytope hG) :=
    (isCompact_treeCutPolytope hG).bddAbove_image hcont.continuousOn
  exact le_csSup hbdd ⟨_, half_inv_smul_multiCyclicOrderVec_mem_treeCutPolytope hG hπ, rfl⟩

end LPDuality

end Papers.arxiv_2607_27211
