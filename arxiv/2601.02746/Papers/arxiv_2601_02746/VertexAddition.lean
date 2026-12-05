module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, K. C. Sivakumar,
   "Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix",
   arXiv:2601.02746, https://arxiv.org/abs/2601.02746. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_02746/README.md. -/

public import Papers.arxiv_2601_02746.Defs
public import Papers.arxiv_2601_02746.Reformulation
public import Papers.arxiv_2601_02746.EvenOrderWitnesses

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Vertex Addition with a Dominating Vertex and Example 5.2 (`fig:F18a`)

Formalizes Section 5.2 (`thm:single_vertex_addition`, Remark 5.3, and Example 5.2 / Figure 8
`fig:F18a`, lines 1241–1438) of Akansha–Sivakumar (`arXiv:2601.02746v1`), inside
`namespace Papers.arxiv_2601_02746` under standard Lean axioms.

## Main declarations

- **Dominating-vertex kernel-vanishing equivalences and diameter**:
  `ker_apply_eq_sum_of_isUniversal`,
  `forall_ker_apply_eq_zero_iff_not_isMainEigenvalue_zero`,
  `forall_ker_apply_eq_zero_iff_allOnes_mem_adjRowSpace`,
  `charVec_insert_mem_adjRowSpace_of_forall_ker_eq_zero`, `diam_addVertex_insert_eq_two`.
- **Theorem 9 (`thm:single_vertex_addition`) — repaired and counterexamples**:
  `ker_addVertex_insert_of_schur_ne_zero`, `isNonDuplicateSubset_addVertex_insert_map_some`,
  `single_vertex_addition_repaired_of_ker_none_eq_zero`,
  `single_vertex_addition_repaired_of_schur_witness`, `single_vertex_addition_repaired`,
  `thm9CtrexEdges`, `thm9CtrexGraph`, `single_vertex_addition_nullity_jump_counterexample`,
  `single_vertex_addition_complete_diam_one_and_dup`,
  `nutGraph_universal_vertex_reduction`.
- **Remark 5.3 (simultaneous vertex addition)**:
  `diam_addVertices_insert_eq_two`, `multi_vertex_addition_repaired_of_ker_inr_eq_zero`,
  `multi_vertex_addition_repaired_of_schur_witness`, `multi_vertex_addition_repaired_of_schur`,
  `rem53Edges`, `rem53Graph`, `remark53_decoupling_counterexample`.
- **Example 5.2 (`fig:F18a`)**: `ex52S`, `ex52S_def`, `ex52Graph`, `ex52Graph_def`,
  `ex52Graph_adj`, `fig6F18b_isUniversal_zero`, `ex52Graph_ker_iff`, `ex52Graph_adjNullity`,
  `ex52Graph_hasAckRowSpaceVec`, `ex52Graph_diam`,
  `ex52Graph_neighborFinset_inr_one_ne_inl`, `fig6F18b_card_eq_eighteen`.

## Source correspondence & errata

Corresponds to `arxivsub.tex` (lines 1241–1438).
1. **Theorem 9 (`thm:single_vertex_addition`)**: without a non-nullity-jump / Schur hypothesis
   (`χ_{S ∪ {r}} ⬝ᵥ u ≠ 0` where `A_G u = χ_{S ∪ {r}}`), the nullity can increase
   (`single_vertex_addition_nullity_jump_counterexample`), `y none` need not vanish, and `χ_S` need
   not stay orthogonal to `N(A_H)`; moreover, when `G = K_n` (`n ≥ 2`) and `r ∈ S`, `diam H = 1`
   and `S.map .some` duplicates `N_H(none)` (`single_vertex_addition_complete_diam_one_and_dup`).
   Adding `r ∉ S`, `G ≠ ⊤` (for `diam = 2`), and the Schur non-vanishing hypothesis restores the
   exact proof and conclusions (`single_vertex_addition_repaired`).
2. **Remark 5.3**: disjointness of `S₁, …, Sₖ` alone does not decouple the kernel equations
   (`remark53_decoupling_counterexample` exhibits a 5-vertex invertible graph where disjoint
   `S₁, S₂` yield a kernel vector with `z (.inr 0) = z (.inr 1) = 1 ≠ 0`); invertibility of the
   Schur matrix `M_{ij} = χ_{S_i ∪ {r}} ⬝ᵥ u_j` forces all new coordinates to vanish
   (`multi_vertex_addition_repaired_of_schur`).
3. **Example 5.2 (`fig:F18a`)**: the text describes `G` as having `"16 vertices"` and writes
   `N(20) = N(5) = {1, 13, 15}`; `G` is actually the 18-vertex graph `fig6F18b` (`order = 18`), and
   `N_{fig6F18b}(5) = {1, 4, 6} ≠ {1, 13, 15}` (`ex52Graph_neighborFinset_inr_one_ne_inl`). Under
   `N(19) = {1, 3, 5}` and `N(20) = {1, 13, 15}`, `ex52Graph` has nullity `1`, kernel spanned by
   `(fig6F18bKerVec, 0, 0)`, and satisfies ACK.
-/

public section

namespace Papers.arxiv_2601_02746

open Matrix SimpleGraph

/-! ### 1. Dominating-Vertex Kernel Vanishing Equivalences and Diameter -/

/-- When `r` is universal in `G`, every `x ∈ ker (G.adjMatrix ℝ)` satisfies `x r = ∑ v, x v`. -/
theorem ker_apply_eq_sum_of_isUniversal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r) {x : V → ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = 0) : x r = ∑ v : V, x v := by
  classical
  have hnf : G.neighborFinset r = Finset.univ.erase r := by
    ext v; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hadj ↦ hadj.ne.symm, fun hne ↦ hr hne.symm⟩
  have hrow : ∑ v ∈ G.neighborFinset r, x v = 0 := by
    simpa [adjMatrix_mulVec_apply] using congrFun hx r
  rw [hnf, Finset.sum_erase_eq_sub (Finset.mem_univ r)] at hrow
  linarith

/-- For a graph with universal vertex `r`, every kernel vector vanishes at `r` iff `0` is not a
main eigenvalue of `G`. -/
theorem forall_ker_apply_eq_zero_iff_not_isMainEigenvalue_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r) :
    (∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0) ↔ ¬ G.IsMainEigenvalue 0 := by
  rw [isMainEigenvalue_zero_iff]; push Not
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  rw [ker_apply_eq_sum_of_isUniversal hr hx]

/-- For a graph with universal vertex `r`, every kernel vector vanishes at `r` iff the all-ones
vector lies in `G.adjRowSpace`. -/
theorem forall_ker_apply_eq_zero_iff_allOnes_mem_adjRowSpace {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r) :
    (∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0) ↔
      (fun _ : V ↦ (1 : ℝ)) ∈ G.adjRowSpace := by
  rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  simp only [dotProduct, one_mul, ker_apply_eq_sum_of_isUniversal hr hx]

/-- Under the hypotheses of Theorem 9, `charVec (insert r S)` lies in `G.adjRowSpace`. -/
theorem charVec_insert_mem_adjRowSpace_of_forall_ker_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
    (hr0 : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0) {S : Finset V}
    (hS_orth : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0) :
    charVec (insert r S) ∈ G.adjRowSpace := by
  rw [mem_adjRowSpace_iff_forall_ker_dotProduct_eq_zero]
  intro x hx
  rw [charVec_dotProduct]
  by_cases hrS : r ∈ S
  · rw [Finset.insert_eq_of_mem hrS, ← charVec_dotProduct]; exact hS_orth x hx
  · rw [Finset.sum_insert hrS, ← charVec_dotProduct, hr0 x hx, hS_orth x hx, zero_add]

/-- When `G` has universal vertex `r` and is non-complete (`G ≠ ⊤`), `addVertex G (insert r S)`
has diameter `2`. -/
theorem diam_addVertex_insert_eq_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r : V} (hr : G.IsUniversal r) (hne_top : G ≠ ⊤) (S : Finset V) :
    (addVertex G (insert r S)).diam = 2 := by
  classical
  let H := addVertex G (insert r S)
  have _ : Nontrivial (Option V) := ⟨⟨none, some r, by simp⟩⟩
  have hru : H.IsUniversal (some r) := IsUniversal.addVertex_some hr (Finset.mem_insert_self r S)
  have hecc : H.eccent (some r) = 1 := (H.eccent_eq_one_iff (some r)).mpr fun a ha ↦ hru ha
  have hed_le : H.ediam ≤ 2 := (H.ediam_le_two_mul_eccent (some r)).trans (by rw [hecc, mul_one])
  have hed_ne_top : H.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed_le
  have hdiam_le : H.diam ≤ 2 :=
    Nat.cast_le.mp ((H.natCast_diam_eq_ediam_iff.mpr hed_ne_top).symm ▸ hed_le)
  have hdiam_ne0 : H.diam ≠ 0 := H.diam_ne_zero_of_ediam_ne_top hed_ne_top
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ hne_top (by
    ext u v; simp only [top_adj]; refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
    have hadj : H.Adj (some u) (some v) := by
      rw [htop, top_adj]; exact fun h ↦ huv (Option.some.inj h)
    exact (addVertex_adj_some_some G (insert r S) u v).mp hadj)
  have hdiam_ne1 : H.diam ≠ 1 := H.diam_eq_one.not.mpr hH_ne_top
  change H.diam = 2; omega

/-! ### 2. Theorem 9 (`thm:single_vertex_addition`): Repaired Form and Counterexamples -/

/-- When `G.adjMatrix ℝ *ᵥ u = charVec (insert r S)` and `charVec (insert r S) ⬝ᵥ u ≠ 0`,
every kernel vector of `addVertex G (insert r S)` vanishes at `none` and restricts to a kernel
vector of `G`; hence the nullity is preserved. -/
theorem ker_addVertex_insert_of_schur_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (S : Finset V)
    [DecidableRel (addVertex G (insert r S)).Adj]
    {u : V → ℝ} (hu : G.adjMatrix ℝ *ᵥ u = charVec (insert r S))
    (hschur : charVec (insert r S) ⬝ᵥ u ≠ 0) :
    (∀ y : Option V → ℝ, (addVertex G (insert r S)).adjMatrix ℝ *ᵥ y = 0 ↔
      y none = 0 ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0) ∧
      (addVertex G (insert r S)).adjNullity = G.adjNullity := by
  let H := addVertex G (insert r S)
  let c := charVec (insert r S)
  have hker : ∀ y : Option V → ℝ, H.adjMatrix ℝ *ᵥ y = 0 ↔
      y none = 0 ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0 := fun y ↦ by
    rw [addVertex_adjMatrix_mulVec_eq_zero_iff]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hy0, hyG⟩ ↦ ?_⟩
    · have hdot : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) + y none • c) = 0 := by
        rw [h1, dotProduct_zero]
      have huc : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v))) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq, hu]; exact h2
      rw [dotProduct_add, huc, zero_add, dotProduct_smul, smul_eq_mul, dotProduct_comm] at hdot
      have hy0 : y none = 0 := (mul_eq_zero.mp hdot).resolve_right hschur
      exact ⟨hy0, by simpa [hy0] using h1⟩
    · refine ⟨by simpa [hy0] using hyG, ?_⟩
      rw [← hu, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq,
        hyG, zero_dotProduct]
  refine ⟨hker, ?_⟩
  let φ : LinearMap.ker (H.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ] LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨fun v ↦ y (some v), ((hker y).mp hy).2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨fun a ↦ match a with | none => 0 | some v => x v,
        (hker _).mpr ⟨rfl, hx⟩⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun
        | none => ((hker y).mp hy).1.symm | some _ => rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]; exact φ.finrank_eq

/-- Under `r ∉ S` and `IsNonDuplicateSubset G S`, `S.map .some` remains non-duplicate in
`addVertex G (insert r S)`. -/
theorem isNonDuplicateSubset_addVertex_insert_map_some {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) {S : Finset V} (hrS : r ∉ S)
    (hS_nondup : IsNonDuplicateSubset G S) :
    IsNonDuplicateSubset (addVertex G (insert r S))
      (S.map ⟨Option.some, Option.some_injective V⟩) := by
  classical
  let _ := Fintype.ofFinite V
  let emb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  rw [isNonDuplicateSubset_iff_ne_neighborFinset]
  rintro (_ | u) heq
  · have hmem : some r ∈ S.map emb := by
      rw [heq, addVertex_neighborFinset_none, Finset.mem_map]
      exact ⟨r, Finset.mem_insert_self r S, rfl⟩
    obtain ⟨v, hv, hvr⟩ := Finset.mem_map.mp hmem
    exact hrS ((Option.some.inj hvr) ▸ hv)
  · by_cases hu : u ∈ insert r S
    · have hmem : (none : Option V) ∈ S.map emb := by
        rw [heq, mem_neighborFinset]; exact (addVertex_adj_some_none G (insert r S) u).mpr hu
      rcases Finset.mem_map.mp hmem with ⟨_, _, h⟩; exact Option.some_ne_none _ h
    · apply (isNonDuplicateSubset_iff_ne_neighborFinset G S).mp hS_nondup u
      ext w
      have hiff : some w ∈ S.map emb ↔
          some w ∈ (addVertex G (insert r S)).neighborFinset (some u) := by
        rw [heq]
      simpa [emb, mem_neighborFinset] using hiff

private lemma single_vertex_addition_ack_of_ker_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V} {S : Finset V}
    (hS_ne : S.Nonempty) (hrS : r ∉ S) (hS_nondup : IsNonDuplicateSubset G S)
    (hS_orth : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0)
    (hker : ∀ y : Option V → ℝ,
      ((by classical exact (addVertex G (insert r S)).adjMatrix ℝ) :
        Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 ↔
        y none = 0 ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0) :
    (addVertex G (insert r S)).adjNullity = G.adjNullity ∧
      IsNonDuplicateSubset (addVertex G (insert r S))
        (S.map ⟨Option.some, Option.some_injective V⟩) ∧
      (∀ y : Option V → ℝ,
        ((by classical exact (addVertex G (insert r S)).adjMatrix ℝ) :
          Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 →
          charVec (S.map ⟨Option.some, Option.some_injective V⟩) ⬝ᵥ y = 0) ∧
      (addVertex G (insert r S)).HasAckRowSpaceVec := by
  classical
  let H := addVertex G (insert r S)
  let T := S.map ⟨Option.some, Option.some_injective V⟩
  change H.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset H T ∧
    (∀ y : Option V → ℝ, H.adjMatrix ℝ *ᵥ y = 0 → charVec T ⬝ᵥ y = 0) ∧
    H.HasAckRowSpaceVec
  have hnull : H.adjNullity = G.adjNullity := by
    let φ : LinearMap.ker (H.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ]
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨fun v ↦ y (some v), ((hker y).mp hy).2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨fun a ↦ match a with | none => 0 | some v => x v,
          (hker _).mpr ⟨rfl, hx⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun
          | none => ((hker y).mp hy).1.symm | some _ => rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]; exact φ.finrank_eq
  have hT_nondup : IsNonDuplicateSubset H T :=
    isNonDuplicateSubset_addVertex_insert_map_some G r hrS hS_nondup
  have hT_orth : ∀ y : Option V → ℝ, H.adjMatrix ℝ *ᵥ y = 0 → charVec T ⬝ᵥ y = 0 := fun y hy ↦ by
    rw [charVec_dotProduct, Finset.sum_map]
    simpa [charVec_dotProduct] using hS_orth (fun v ↦ y (some v)) ((hker y).mp hy).2
  have hack : H.HasAckRowSpaceVec :=
    (hasAckRowSpaceVec_iff_exists_nondup_orth_ker H).mpr
      ⟨T, hS_ne.map (f := ⟨Option.some, Option.some_injective V⟩), hT_nondup, hT_orth⟩
  exact ⟨hnull, hT_nondup, hT_orth, hack⟩

/-- **Repaired Theorem 9 (via vanishing `none` kernel coordinate)**: if every kernel vector of `G`
vanishes at `r`, every kernel vector of `H := addVertex G (insert r S)` vanishes at `none`, and
`r ∉ S`, then `H` satisfies ACK via `S.map .some` and preserves nullity
(`H.adjNullity = G.adjNullity`). -/
theorem single_vertex_addition_repaired_of_ker_none_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hr0 : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0)
    {S : Finset V} (hS_ne : S.Nonempty) (hrS : r ∉ S) (hS_nondup : IsNonDuplicateSubset G S)
    (hS_orth : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0)
    (hnone : ∀ y : Option V → ℝ,
      ((by classical exact (addVertex G (insert r S)).adjMatrix ℝ) :
        Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 → y none = 0) :
    let H := addVertex G (insert r S)
    let T := S.map ⟨Option.some, Option.some_injective V⟩
    H.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset H T ∧
      (∀ y : Option V → ℝ,
        ((by classical exact H.adjMatrix ℝ) : Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 →
          charVec T ⬝ᵥ y = 0) ∧ H.HasAckRowSpaceVec := by
  classical
  have hker : ∀ y : Option V → ℝ, (addVertex G (insert r S)).adjMatrix ℝ *ᵥ y = 0 ↔
      y none = 0 ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0 := fun y ↦ by
    refine ⟨fun hy ↦ ⟨hnone y hy, ?_⟩, fun ⟨hy0, hyG⟩ ↦ ?_⟩
    · have h1 := ((addVertex_adjMatrix_mulVec_eq_zero_iff G (insert r S) y).mp hy).1
      simpa [hnone y hy] using h1
    · rw [addVertex_adjMatrix_mulVec_eq_zero_iff]; refine ⟨by simpa [hy0] using hyG, ?_⟩
      rw [charVec_dotProduct, Finset.sum_insert hrS, ← charVec_dotProduct,
        hr0 _ hyG, hS_orth _ hyG, zero_add]
  exact single_vertex_addition_ack_of_ker_iff G hS_ne hrS hS_nondup hS_orth hker

/-- **Repaired Theorem 9 (with explicit preimage witness `u`)**: given a universal vertex `r`,
`r ∉ S`, nonempty non-duplicate `S` with `charVec S ⊥ ker A_G`, and an explicit solution `u` to
`A_G *ᵥ u = charVec (insert r S)` with Schur scalar `charVec (insert r S) ⬝ᵥ u ≠ 0`,
`H := addVertex G (insert r S)` characterizes `ker A_H`, preserves nullity, satisfies ACK via
`S.map .some`, and has `diam = 2` whenever `G ≠ ⊤`. -/
theorem single_vertex_addition_repaired_of_schur_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r)
    {S : Finset V} (hS_ne : S.Nonempty) (hrS : r ∉ S)
    (hS_nondup : IsNonDuplicateSubset G S)
    (hS_orth : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0)
    {u : V → ℝ} (hu : G.adjMatrix ℝ *ᵥ u = charVec (insert r S))
    (hschur : charVec (insert r S) ⬝ᵥ u ≠ 0) :
    let H := addVertex G (insert r S)
    let T := S.map ⟨Option.some, Option.some_injective V⟩
    (∀ y : Option V → ℝ,
      ((by classical exact H.adjMatrix ℝ) : Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 ↔
        y none = 0 ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ y (some v)) = 0) ∧
      H.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset H T ∧
      (∀ y : Option V → ℝ,
        ((by classical exact H.adjMatrix ℝ) : Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 →
          charVec T ⬝ᵥ y = 0) ∧ H.HasAckRowSpaceVec ∧ (G ≠ ⊤ → H.diam = 2) := by
  classical
  have hker := (ker_addVertex_insert_of_schur_ne_zero G r S hu hschur).1
  have hres := single_vertex_addition_ack_of_ker_iff G hS_ne hrS hS_nondup hS_orth hker
  exact ⟨hker, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2,
    fun hne ↦ diam_addVertex_insert_eq_two hr hne S⟩

/-- **Repaired Theorem 9 (`thm:single_vertex_addition`)**: under `G.IsUniversal r`, vanishing of
all `ker A_G` vectors at `r`, `r ∉ S`, nonempty non-duplicate `S` with `charVec S ⊥ ker A_G`, and
the Schur non-vanishing hypothesis `charVec (insert r S) ⬝ᵥ u ≠ 0` for solutions to
`A_G *ᵥ u = charVec (insert r S)` (which exist by `hr0` and `hS_orth`), `H := addVertex G
(insert r S)` preserves nullity, keeps `S.map .some` non-duplicate and orthogonal to `ker A_H`,
satisfies `HasAckRowSpaceVec`, and has `diam = 2` whenever `G ≠ ⊤`. -/
theorem single_vertex_addition_repaired {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : V} (hr : G.IsUniversal r)
    (hr0 : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0)
    {S : Finset V} (hS_ne : S.Nonempty) (hrS : r ∉ S)
    (hS_nondup : IsNonDuplicateSubset G S)
    (hS_orth : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0)
    (hschur : ∀ u : V → ℝ, G.adjMatrix ℝ *ᵥ u = charVec (insert r S) →
      charVec (insert r S) ⬝ᵥ u ≠ 0) :
    let H := addVertex G (insert r S)
    let T := S.map ⟨Option.some, Option.some_injective V⟩
    H.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset H T ∧
      (∀ y : Option V → ℝ,
        ((by classical exact H.adjMatrix ℝ) : Matrix (Option V) (Option V) ℝ) *ᵥ y = 0 →
          charVec T ⬝ᵥ y = 0) ∧ H.HasAckRowSpaceVec ∧ (G ≠ ⊤ → H.diam = 2) := by
  have hmem : charVec (insert r S) ∈ G.adjRowSpace :=
    charVec_insert_mem_adjRowSpace_of_forall_ker_eq_zero hr0 hS_orth
  rw [adjRowSpace_eq_range_mulVecLin] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact (single_vertex_addition_repaired_of_schur_witness G hr hS_ne hrS hS_nondup hS_orth hu
    (hschur u hu)).2

/-- Edge finset of the `6`-vertex counterexample graph for unguarded Theorem 9. -/
def thm9CtrexEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 4), s(2, 3)}

/-- The `6`-vertex counterexample base graph for unguarded Theorem 9. -/
def thm9CtrexGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (thm9CtrexEdges : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `thm9CtrexGraph`. -/
theorem thm9CtrexGraph_def :
    thm9CtrexGraph = SimpleGraph.fromEdgeSet (thm9CtrexEdges : Set (Sym2 (Fin 6))) := by rfl

/-- Adjacency characterization for `thm9CtrexGraph`. -/
@[simp] theorem thm9CtrexGraph_adj (u v : Fin 6) :
    thm9CtrexGraph.Adj u v ↔ s(u, v) ∈ thm9CtrexEdges ∧ u ≠ v := by
  rw [thm9CtrexGraph_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `thm9CtrexGraph`. -/
instance instDecidableRelThm9CtrexGraphAdj : DecidableRel thm9CtrexGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ thm9CtrexEdges ∧ u ≠ v) (thm9CtrexGraph_adj u v).symm

private def thm9CtrexInvInt : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![ 0,  0,  0,  0,  0,  1],
    ![ 0,  0,  0,  0,  1, -1],
    ![ 0,  0,  0,  1,  0, -1],
    ![ 0,  0,  1,  0, -1,  0],
    ![ 0,  1,  0, -1,  0,  0],
    ![ 1, -1, -1,  0,  0,  2]]

/-- **Counterexample to unguarded Theorem 9 proof claims (nullity jump and `α ≠ 0`)**:
on a `6`-vertex invertible graph `G` with universal vertex `0` and `S = {1, 2, 5}` (`0 ∉ S`,
nonempty, non-duplicate, `charVec S ⊥ ker A_G`), `H = addVertex G (insert 0 S)` has nullity
`1 > 0` and admits kernel vector `(1, -1, -1, 1, 1, 1; -1)` with `y none = -1 ≠ 0` and
`charVec (S.map .some) ⬝ᵥ y = -1 ≠ 0`. -/
theorem single_vertex_addition_nullity_jump_counterexample :
    let G := thm9CtrexGraph
    let S : Finset (Fin 6) := {1, 2, 5}
    let H := addVertex G (insert 0 S)
    let y : Option (Fin 6) → ℝ := fun a ↦ Option.elim a (-1) ![1, -1, -1, 1, 1, 1]
    G.IsUniversal 0 ∧ IsUnit (G.adjMatrix ℝ).det ∧ S.Nonempty ∧ (0 : Fin 6) ∉ S ∧
      IsNonDuplicateSubset G S ∧ (∀ x : Fin 6 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x 0 = 0) ∧
      (∀ x : Fin 6 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec S ⬝ᵥ x = 0) ∧
      H.adjMatrix ℝ *ᵥ y = 0 ∧ y none = -1 ∧
      charVec (S.map ⟨Option.some, Option.some_injective (Fin 6)⟩) ⬝ᵥ y = -1 ∧
      H.adjNullity = 1 := by
  intro G S H y
  have huniv : G.IsUniversal 0 := fun v hv ↦ by
    fin_cases v <;> first | exact absurd rfl hv | decide
  have hGInt : G.adjMatrix ℝ =
      (Matrix.of fun i j : Fin 6 ↦ if G.Adj i j then (1 : ℤ) else 0).map Int.cast := by
    ext i j; simp [adjMatrix_apply]
  have hmulInv : thm9CtrexInvInt *
      Matrix.of (fun i j : Fin 6 ↦ if G.Adj i j then (1 : ℤ) else 0) = 1 := by decide
  have hmulInvR : thm9CtrexInvInt.map Int.cast * G.adjMatrix ℝ = 1 := by
    rw [hGInt]
    change ((Int.castRingHom ℝ).mapMatrix thm9CtrexInvInt) *
      ((Int.castRingHom ℝ).mapMatrix _) = 1
    rw [← map_mul, hmulInv, map_one]
  have hinv : IsUnit (G.adjMatrix ℝ).det := by
    have hdet1 := congrArg Matrix.det hmulInvR
    rw [Matrix.det_mul, Matrix.det_one] at hdet1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero))
  have hnullG : G.adjNullity = 0 := by
    by_contra h0; exact (adjNullity_pos_iff G).mp (Nat.pos_of_ne_zero h0) hinv
  have hkerG : ∀ x : Fin 6 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have hbot : LinearMap.ker (G.adjMatrix ℝ).mulVecLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← adjNullity_eq_finrank_ker]; exact hnullG
    have hx_mem : x ∈ LinearMap.ker (G.adjMatrix ℝ).mulVecLin := hx
    rwa [hbot, Submodule.mem_bot] at hx_mem
  have hnondup : IsNonDuplicateSubset G S := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    intro u; fin_cases u <;> decide
  have hy_ker : H.adjMatrix ℝ *ᵥ y = 0 := by
    rw [addVertex_adjMatrix_mulVec_eq_zero_iff]; refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_six, adjMatrix_apply, charVec_apply,
          S, y, G, thm9CtrexEdges]
    · rw [charVec_dotProduct]
      simp [Finset.sum_insert, S, y]
  have hy_none : y none = -1 := rfl
  have hy_dot : charVec (S.map ⟨Option.some, Option.some_injective (Fin 6)⟩) ⬝ᵥ y = -1 := by
    rw [charVec_dotProduct, Finset.sum_map]
    simp [Finset.sum_insert, S, y]
  have hH_ker : ∀ z : Option (Fin 6) → ℝ, H.adjMatrix ℝ *ᵥ z = 0 → ∃ c : ℝ, z = c • y := by
    intro z hz
    obtain ⟨h1, h2⟩ := (addVertex_adjMatrix_mulVec_eq_zero_iff G (insert 0 S) z).mp hz
    have hzs : (fun v ↦ z (some v)) =
        -(z none) • ((G.adjMatrix ℝ)⁻¹ *ᵥ charVec (insert 0 S)) := by
      calc (fun v ↦ z (some v)) = ((G.adjMatrix ℝ)⁻¹ * G.adjMatrix ℝ) *ᵥ (fun v ↦ z (some v)) := by
            rw [Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]
        _ = (G.adjMatrix ℝ)⁻¹ *ᵥ (G.adjMatrix ℝ *ᵥ (fun v ↦ z (some v))) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (G.adjMatrix ℝ)⁻¹ *ᵥ (-(z none) • charVec (insert 0 S)) := by
            rw [eq_neg_of_add_eq_zero_left h1, neg_smul]
        _ = -(z none) • ((G.adjMatrix ℝ)⁻¹ *ᵥ charVec (insert 0 S)) := by
            rw [Matrix.mulVec_smul]
    have hu_pre :
        G.adjMatrix ℝ *ᵥ (![1, -1, -1, 1, 1, 1] : Fin 6 → ℝ) = charVec (insert 0 S) := by
      ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_six, adjMatrix_apply, charVec_apply,
          S, G, thm9CtrexEdges]
    have hu_eq : (G.adjMatrix ℝ)⁻¹ *ᵥ charVec (insert 0 S) = ![1, -1, -1, 1, 1, 1] := by
      rw [← hu_pre, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]
    refine ⟨-(z none), funext fun a ↦ ?_⟩
    rcases a with _ | v
    · simp [y]
    · have hv := congrFun hzs v
      rw [Pi.smul_apply, hu_eq] at hv; simpa [y] using hv
  have hnullH : H.adjNullity = 1 := by
    have hy_ne : (⟨y, hy_ker⟩ : LinearMap.ker (H.adjMatrix ℝ).mulVecLin) ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg Subtype.val h0) none; norm_num [hy_none] at this
    rw [adjNullity_eq_finrank_ker, finrank_eq_one_iff_of_ne_zero' ⟨y, hy_ker⟩ hy_ne]
    rintro ⟨z, hz⟩; obtain ⟨c, hc⟩ := hH_ker z hz; exact ⟨c, Subtype.ext hc.symm⟩
  exact ⟨huniv, hinv, ⟨1, by simp [S]⟩, by decide, hnondup, fun x hx ↦ by rw [hkerG x hx]; rfl,
    fun x hx ↦ by rw [hkerG x hx, dotProduct_zero], hy_ker, hy_none, hy_dot, hnullH⟩

/-- **Counterexample to unguarded diameter-`2` and non-duplicate claims in Theorem 9**: for
`G = ⊤ : SimpleGraph (Fin 3)`, `r = 0`, and `S = Finset.univ`, `G.IsUniversal 0`, `A_G` is
invertible, `S` is nonempty and non-duplicate in `G`, yet `H = addVertex G (insert 0 S)` has
`H.diam = 1 ≠ 2` and `S.map .some = H.neighborFinset none` (duplicate). -/
theorem single_vertex_addition_complete_diam_one_and_dup :
    let G : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := Finset.univ
    let H := addVertex G (insert 0 S)
    G.IsUniversal 0 ∧ IsUnit (G.adjMatrix ℝ).det ∧ S.Nonempty ∧ IsNonDuplicateSubset G S ∧
      H.diam = 1 ∧
      ¬ IsNonDuplicateSubset H (S.map ⟨Option.some, Option.some_injective (Fin 3)⟩) := by
  classical
  intro G S H
  have huniv : G.IsUniversal 0 := fun _ hv ↦ by rw [top_adj]; tauto
  have hGInt : G.adjMatrix ℝ =
      (Matrix.of fun i j : Fin 3 ↦ if G.Adj i j then (1 : ℤ) else 0).map Int.cast := by
    ext i j; simp [adjMatrix_apply]
  have hdetInt : (Matrix.of fun i j : Fin 3 ↦ if G.Adj i j then (1 : ℤ) else 0).det = 2 := by
    decide
  have hdet : (G.adjMatrix ℝ).det = 2 := by
    rw [hGInt]; change ((Int.castRingHom ℝ).mapMatrix _).det = 2
    rw [← RingHom.map_det, hdetInt]; norm_num
  have hinv : IsUnit (G.adjMatrix ℝ).det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
  have hnondup : IsNonDuplicateSubset G S :=
    isNonDuplicateSubset_of_forall_card_ne_degree G fun v ↦ by
      have hcard : S.card = 3 := Fintype.card_fin 3
      have hdeg : G.degree v = 2 := by
        rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
      omega
  have htop : H = ⊤ := by
    ext a b; rcases a with _ | u <;> rcases b with _ | v <;>
      simp [H, G, S, top_adj, eq_comm]
  have hdiam : H.diam = 1 := by
    rw [htop]; exact SimpleGraph.diam_eq_one.mpr rfl
  have hdup : ¬ IsNonDuplicateSubset H (S.map ⟨Option.some, Option.some_injective (Fin 3)⟩) := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]; push Not
    refine ⟨none, ?_⟩
    rw [addVertex_neighborFinset_none, Finset.insert_eq_of_mem (Finset.mem_univ (0 : Fin 3))]
  exact ⟨huniv, hinv, Finset.univ_nonempty, hnondup, hdiam, hdup⟩

/-- **Nut-graph reduction for unguarded Theorem 9**: for any nut graph `H` with a universal
vertex `r` and any non-universal vertex `v_a ≠ r`, `G := H.induce {u | u ≠ v_a}` has universal
vertex `r' = ⟨r, _⟩` and invertible `adjMatrix`; `S := N_H(v_a) \ {r}` is nonempty, avoids `r'`,
is non-duplicate in `G`, and satisfies `charVec S ⊥ ker A_G`; and `addVertex G (insert r' S) ≃g H`
(where `H.adjNullity = 1` and every nonzero kernel vector of `H` is nonzero at `v_a`). -/
theorem nutGraph_universal_vertex_reduction {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsNutGraph) {r v_a : V}
    (hr : H.IsUniversal r) (hva_ne : v_a ≠ r) (hva_nonuniv : ¬ H.IsUniversal v_a) :
    let V' := {u : V | u ≠ v_a}
    let G : SimpleGraph V' := H.induce V'
    let r' : V' := ⟨r, hva_ne.symm⟩
    let S : Finset V' := Finset.univ.filter (fun u ↦ H.Adj v_a u.1 ∧ u.1 ≠ r)
    G.IsUniversal r' ∧ IsUnit (G.adjMatrix ℝ).det ∧ S.Nonempty ∧ r' ∉ S ∧
      IsNonDuplicateSubset G S ∧ Nonempty (addVertex G (insert r' S) ≃g H) ∧
      H.adjNullity = 1 := by
  classical
  intro V' G r' S
  have huniv : G.IsUniversal r' := fun u hu ↦ hr fun h ↦ hu (Subtype.ext h)
  have hdet : IsUnit (G.adjMatrix ℝ).det := hH.isUnit_det_induce_ne v_a
  have hdeg : 2 ≤ (H.neighborFinset v_a).card := hH.two_le_degree v_a
  have hpos : 0 < ((H.neighborFinset v_a).erase r).card := by
    by_cases hr_mem : r ∈ H.neighborFinset v_a
    · have := Finset.card_erase_add_one hr_mem; omega
    · rw [Finset.erase_eq_of_notMem hr_mem]; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwr, hw_nbr⟩ := Finset.mem_erase.mp hw₀
  have hvw₀ : H.Adj v_a w₀ := (mem_neighborFinset H v_a w₀).mp hw_nbr
  have hS_ne : S.Nonempty :=
    ⟨⟨w₀, hvw₀.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀, hwr⟩⟩
  have hrS : r' ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
  have hnondup : IsNonDuplicateSubset G S := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    intro u heq
    by_cases hur : u = r'
    · subst hur; apply hva_nonuniv; intro w hw
      by_cases hwr' : w = r
      · subst hwr'; exact (hr hva_ne.symm).symm
      · have hmem : (⟨w, hw.symm⟩ : V') ∈ G.neighborFinset r' :=
          (mem_neighborFinset G r' ⟨w, hw.symm⟩).mpr (hr fun h ↦ hwr' h.symm)
        rw [← heq, Finset.mem_filter] at hmem; exact hmem.2.1
    · have hmem : r' ∈ G.neighborFinset u :=
        (mem_neighborFinset G u r').mpr (hr fun h ↦ hur (Subtype.ext h.symm)).symm
      rw [← heq] at hmem; exact hrS hmem
  let e : addVertex G (insert r' S) ≃g H :=
    { toFun := fun a ↦ Option.elim a v_a Subtype.val
      invFun := fun w ↦ if hw : w = v_a then none else some ⟨w, hw⟩
      left_inv := fun
        | none => by simp
        | some u => by dsimp; split_ifs with h <;> first | exact absurd h u.2 | rfl
      right_inv := fun w ↦ by by_cases hw : w = v_a <;> simp [hw]
      map_rel_iff' := by
        rintro (_ | u₁) (_ | u₂)
        · simp
        · change H.Adj v_a u₂.1 ↔ (addVertex G (insert r' S)).Adj none (some u₂)
          simp only [addVertex_adj_none_some, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_univ, true_and, S]
          constructor
          · intro hadj; by_cases hu2r : u₂.1 = r
            · exact Or.inl (Subtype.ext (show u₂.1 = r'.1 from hu2r))
            · exact Or.inr ⟨hadj, hu2r⟩
          · rintro (rfl | ⟨hadj, -⟩)
            · exact (hr hva_ne.symm).symm
            · exact hadj
        · change H.Adj u₁.1 v_a ↔ (addVertex G (insert r' S)).Adj (some u₁) none
          simp only [addVertex_adj_some_none, Finset.mem_insert, Finset.mem_filter,
            Finset.mem_univ, true_and, S]
          constructor
          · intro hadj; by_cases hu1r : u₁.1 = r
            · exact Or.inl (Subtype.ext (show u₁.1 = r'.1 from hu1r))
            · exact Or.inr ⟨hadj.symm, hu1r⟩
          · rintro (rfl | ⟨hadj, -⟩)
            · exact hr hva_ne.symm
            · exact hadj.symm
        · simp [G] }
  exact ⟨huniv, hdet, hS_ne, hrS, hnondup, ⟨e⟩, ((isNutGraph_iff H).mp hH).2.1⟩

/-! ### 3. Remark 5.3: Simultaneous Vertex Addition -/

/-- When `G` has universal vertex `r` and `0 < k`, `addVertices G (fun i ↦ insert r (S i))`
has diameter `2` whenever `G ≠ ⊤`. -/
theorem diam_addVertices_insert_eq_two {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 0 < k) {G : SimpleGraph V} {r : V} (hr : G.IsUniversal r) (hne_top : G ≠ ⊤)
    (S : Fin k → Finset V) :
    (addVertices G (fun i ↦ insert r (S i))).diam = 2 := by
  classical
  let F := addVertices G (fun i ↦ insert r (S i))
  have _ : Nontrivial (V ⊕ Fin k) := ⟨⟨.inl r, .inr ⟨0, hk⟩, Sum.inl_ne_inr⟩⟩
  have hru : F.IsUniversal (.inl r) := by
    rintro (v | i) hne
    · exact (addVertices_adj_inl_inl G _ r v).mpr (hr fun h ↦ hne (congrArg Sum.inl h))
    · exact (addVertices_adj_inl_inr G _ r i).mpr (Finset.mem_insert_self r (S i))
  have hecc : F.eccent (.inl r) = 1 := (F.eccent_eq_one_iff (.inl r)).mpr fun a ha ↦ hru ha
  have hed_le : F.ediam ≤ 2 := (F.ediam_le_two_mul_eccent (.inl r)).trans (by rw [hecc, mul_one])
  have hed_ne_top : F.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hed_le
  have hdiam_le : F.diam ≤ 2 :=
    Nat.cast_le.mp ((F.natCast_diam_eq_ediam_iff.mpr hed_ne_top).symm ▸ hed_le)
  have hdiam_ne0 : F.diam ≠ 0 := F.diam_ne_zero_of_ediam_ne_top hed_ne_top
  have hF_ne_top : F ≠ ⊤ := fun htop ↦ hne_top (by
    ext u v; simp only [top_adj]; refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
    have hadj : F.Adj (.inl u) (.inl v) := by
      rw [htop, top_adj]; exact fun h ↦ huv (Sum.inl.inj h)
    exact (addVertices_adj_inl_inl G _ u v).mp hadj)
  have hdiam_ne1 : F.diam ≠ 1 := F.diam_eq_one.not.mpr hF_ne_top
  change F.diam = 2; omega

/-- **Repaired Remark 5.3 (via vanishing new kernel coordinates)**: when `0 < k`, every kernel
vector of `G` vanishes at `r`, each `S i` is nonempty, avoids `r`, is non-duplicate in `G`,
`charVec (S i) ⊥ ker A_G`, and every kernel vector of `F := addVertices G (fun i ↦ insert r (S i))`
vanishes on all `.inr i`, `F` preserves nullity and satisfies ACK via `(S i₀).map .inl`. -/
theorem multi_vertex_addition_repaired_of_ker_inr_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hr0 : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0)
    (S : Fin k → Finset V) (hS_ne : ∀ i : Fin k, (S i).Nonempty)
    (hrS : ∀ i : Fin k, r ∉ S i) (hS_nondup : ∀ i : Fin k, IsNonDuplicateSubset G (S i))
    (hS_orth : ∀ i : Fin k, ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec (S i) ⬝ᵥ x = 0)
    (hinr : ∀ z : V ⊕ Fin k → ℝ,
      ((by classical exact (addVertices G (fun i ↦ insert r (S i))).adjMatrix ℝ) :
        Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) *ᵥ z = 0 → ∀ i : Fin k, z (.inr i) = 0) :
    let F := addVertices G (fun i ↦ insert r (S i))
    let i₀ : Fin k := ⟨0, hk⟩
    let T := (S i₀).map ⟨Sum.inl, Sum.inl_injective⟩
    F.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset F T ∧
      (∀ z : V ⊕ Fin k → ℝ,
        ((by classical exact F.adjMatrix ℝ) : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) *ᵥ z = 0 →
          charVec T ⬝ᵥ z = 0) ∧ F.HasAckRowSpaceVec := by
  classical
  intro F i₀ T
  let emb : V ↪ V ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  have hker : ∀ z : V ⊕ Fin k → ℝ, F.adjMatrix ℝ *ᵥ z = 0 ↔
      (∀ i : Fin k, z (.inr i) = 0) ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v)) = 0 := fun z ↦ by
    refine ⟨fun hz ↦ ⟨hinr z hz, ?_⟩, fun ⟨hzr, hzG⟩ ↦ ?_⟩
    · have h1 := ((addVertices_adjMatrix_mulVec_eq_zero_iff G (fun i ↦ insert r (S i)) z).mp hz).1
      simpa [hinr z hz] using h1
    · rw [addVertices_adjMatrix_mulVec_eq_zero_iff]
      refine ⟨by simpa [hzr] using hzG, fun i ↦ ?_⟩
      rw [charVec_dotProduct, Finset.sum_insert (hrS i), ← charVec_dotProduct,
        hr0 _ hzG, hS_orth i _ hzG, zero_add]
  have hnull : F.adjNullity = G.adjNullity := by
    let φ : LinearMap.ker (F.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ]
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨fun v ↦ z (.inl v), ((hker z).mp hz).2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨Sum.elim x 0, (hker _).mpr ⟨fun _ ↦ rfl, hx⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun
          | .inl _ => rfl | .inr i => (((hker z).mp hz).1 i).symm)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]; exact φ.finrank_eq
  have hT_nondup : IsNonDuplicateSubset F T := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    rintro (v | j) heq
    · by_cases hv : ∃ j : Fin k, v ∈ insert r (S j)
      · obtain ⟨j, hj⟩ := hv
        have hmem : (.inr j : V ⊕ Fin k) ∈ T := by
          rw [heq, mem_neighborFinset]; exact (addVertices_adj_inl_inr G _ v j).mpr hj
        rcases Finset.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      · have hiff : ∀ w : V, w ∈ S i₀ ↔ G.Adj v w := fun w ↦ by
          have hw : (.inl w : V ⊕ Fin k) ∈ T ↔
              (.inl w : V ⊕ Fin k) ∈ F.neighborFinset (.inl v) := by rw [heq]
          simpa [T, emb, F, mem_neighborFinset] using hw
        apply (isNonDuplicateSubset_iff_ne_neighborFinset G (S i₀)).mp (hS_nondup i₀) v
        ext w; exact (hiff w).trans (mem_neighborFinset G v w).symm
    · have hmem : (.inl r : V ⊕ Fin k) ∈ T := by
        rw [heq, mem_neighborFinset]
        exact (addVertices_adj_inr_inl G _ j r).mpr (Finset.mem_insert_self r (S j))
      obtain ⟨w, hw, hwr⟩ := Finset.mem_map.mp hmem
      exact hrS i₀ ((Sum.inl.inj hwr) ▸ hw)
  have hT_orth : ∀ z : V ⊕ Fin k → ℝ, F.adjMatrix ℝ *ᵥ z = 0 → charVec T ⬝ᵥ z = 0 := fun z hz ↦ by
    rw [charVec_dotProduct, Finset.sum_map]
    simpa [emb, charVec_dotProduct] using hS_orth i₀ (fun v ↦ z (.inl v)) ((hker z).mp hz).2
  have hack : F.HasAckRowSpaceVec :=
    (hasAckRowSpaceVec_iff_exists_nondup_orth_ker F).mpr
      ⟨T, (hS_ne i₀).map (f := emb), hT_nondup, hT_orth⟩
  exact ⟨hnull, hT_nondup, hT_orth, hack⟩

/-- **Repaired Remark 5.3 (with explicit preimage witnesses `u`)**: when `0 < k`, each `S i` is
nonempty, avoids `r`, is non-duplicate in `G`, `charVec (S i) ⊥ ker A_G`, and explicit solutions
`u i` to `A_G *ᵥ u i = charVec (insert r (S i))` have trivial Schur kernel,
`F := addVertices G (fun i ↦ insert r (S i))` preserves nullity, satisfies ACK via
`(S i₀).map .inl`, and has trivial new-vertex kernel coordinates. -/
theorem multi_vertex_addition_repaired_of_schur_witness {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (S : Fin k → Finset V) (hS_ne : ∀ i : Fin k, (S i).Nonempty)
    (hrS : ∀ i : Fin k, r ∉ S i) (hS_nondup : ∀ i : Fin k, IsNonDuplicateSubset G (S i))
    (hS_orth : ∀ i : Fin k, ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec (S i) ⬝ᵥ x = 0)
    (u : Fin k → (V → ℝ)) (hu : ∀ i : Fin k, G.adjMatrix ℝ *ᵥ u i = charVec (insert r (S i)))
    (hM : ∀ α : Fin k → ℝ,
      (Matrix.of fun i j : Fin k ↦ charVec (insert r (S i)) ⬝ᵥ u j) *ᵥ α = 0 → α = 0) :
    let F := addVertices G (fun i ↦ insert r (S i))
    let i₀ : Fin k := ⟨0, hk⟩
    let T := (S i₀).map ⟨Sum.inl, Sum.inl_injective⟩
    (∀ z : V ⊕ Fin k → ℝ,
      ((by classical exact F.adjMatrix ℝ) : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) *ᵥ z = 0 →
        (∀ i : Fin k, z (.inr i) = 0) ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v)) = 0) ∧
      F.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset F T ∧
      (∀ z : V ⊕ Fin k → ℝ,
        ((by classical exact F.adjMatrix ℝ) : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) *ᵥ z = 0 →
          charVec T ⬝ᵥ z = 0) ∧ F.HasAckRowSpaceVec := by
  classical
  intro F i₀ T
  let emb : V ↪ V ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ charVec (insert r (S i)) ⬝ᵥ u j
  have hker : ∀ z : V ⊕ Fin k → ℝ, F.adjMatrix ℝ *ᵥ z = 0 ↔
      (∀ i : Fin k, z (.inr i) = 0) ∧ G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v)) = 0 := fun z ↦ by
    rw [addVertices_adjMatrix_mulVec_eq_zero_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hzr, hzG⟩ ↦ ?_⟩
    · have hMα : M *ᵥ (fun j ↦ z (.inr j)) = 0 := by
        ext i; rw [mulVec, dotProduct, Pi.zero_apply]
        have hdot := congrArg (u i ⬝ᵥ ·) h1
        rw [dotProduct_zero, dotProduct_add, dotProduct_sum] at hdot
        have hAu : u i ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v))) = 0 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq, hu i]; exact h2 i
        have hsymm : ∀ x : Fin k, u i ⬝ᵥ charVec (insert r (S x)) =
            charVec (insert r (S i)) ⬝ᵥ u x := fun x ↦ by
          rw [← hu x, dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq, hu i]
        rw [hAu, zero_add] at hdot
        simpa [M, dotProduct_smul, smul_eq_mul, hsymm, mul_comm] using hdot
      have hα0 := hM (fun j ↦ z (.inr j)) hMα
      have hzr : ∀ i : Fin k, z (.inr i) = 0 := fun i ↦ congrFun hα0 i
      exact ⟨hzr, by simpa [hzr] using h1⟩
    · refine ⟨by simpa [hzr] using hzG, fun i ↦ ?_⟩
      rw [← hu i, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, G.isSymm_adjMatrix.eq,
        hzG, zero_dotProduct]
  have hnull : F.adjNullity = G.adjNullity := by
    let φ : LinearMap.ker (F.adjMatrix ℝ).mulVecLin ≃ₗ[ℝ]
        LinearMap.ker (G.adjMatrix ℝ).mulVecLin :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨fun v ↦ z (.inl v), ((hker z).mp hz).2⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨Sum.elim x 0, (hker _).mpr ⟨fun _ ↦ rfl, hx⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun
          | .inl _ => rfl | .inr i => (((hker z).mp hz).1 i).symm)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    rw [adjNullity_eq_finrank_ker, adjNullity_eq_finrank_ker]; exact φ.finrank_eq
  have hT_nondup : IsNonDuplicateSubset F T := by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    rintro (v | j) heq
    · by_cases hv : ∃ j : Fin k, v ∈ insert r (S j)
      · obtain ⟨j, hj⟩ := hv
        have hmem : (.inr j : V ⊕ Fin k) ∈ T := by
          rw [heq, mem_neighborFinset]; exact (addVertices_adj_inl_inr G _ v j).mpr hj
        rcases Finset.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      · have hiff : ∀ w : V, w ∈ S i₀ ↔ G.Adj v w := fun w ↦ by
          have hw : (.inl w : V ⊕ Fin k) ∈ T ↔
              (.inl w : V ⊕ Fin k) ∈ F.neighborFinset (.inl v) := by rw [heq]
          simpa [T, emb, F, mem_neighborFinset] using hw
        apply (isNonDuplicateSubset_iff_ne_neighborFinset G (S i₀)).mp (hS_nondup i₀) v
        ext w; exact (hiff w).trans (mem_neighborFinset G v w).symm
    · have hmem : (.inl r : V ⊕ Fin k) ∈ T := by
        rw [heq, mem_neighborFinset]
        exact (addVertices_adj_inr_inl G _ j r).mpr (Finset.mem_insert_self r (S j))
      obtain ⟨w, hw, hwr⟩ := Finset.mem_map.mp hmem
      exact hrS i₀ ((Sum.inl.inj hwr) ▸ hw)
  have hT_orth : ∀ z : V ⊕ Fin k → ℝ, F.adjMatrix ℝ *ᵥ z = 0 → charVec T ⬝ᵥ z = 0 := fun z hz ↦ by
    rw [charVec_dotProduct, Finset.sum_map]
    simpa [emb, charVec_dotProduct] using hS_orth i₀ (fun v ↦ z (.inl v)) ((hker z).mp hz).2
  have hack : F.HasAckRowSpaceVec :=
    (hasAckRowSpaceVec_iff_exists_nondup_orth_ker F).mpr
      ⟨T, (hS_ne i₀).map (f := emb), hT_nondup, hT_orth⟩
  exact ⟨fun z hz ↦ (hker z).mp hz, hnull, hT_nondup, hT_orth, hack⟩

/-- **Repaired Remark 5.3 (Schur invertibility condition)**: under `G.IsUniversal r`, vanishing of
all `ker A_G` vectors at `r`, `0 < k`, nonempty non-duplicate `S i` avoiding `r` with
`charVec (S i) ⊥ ker A_G`, and Schur-matrix trivial kernel for preimages solving
`A_G *ᵥ u i = charVec (insert r (S i))` (which exist by `hr0` and `hS_orth`), `F := addVertices G
(fun i ↦ insert r (S i))` preserves nullity, keeps `(S i₀).map .inl` non-duplicate and orthogonal
to `ker A_F`, satisfies `HasAckRowSpaceVec`, and has `diam = 2` whenever `G ≠ ⊤`. -/
theorem multi_vertex_addition_repaired_of_schur {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 0 < k) (G : SimpleGraph V) [DecidableRel G.Adj] {r : V}
    (hr : G.IsUniversal r) (hr0 : ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x r = 0)
    (S : Fin k → Finset V) (hS_ne : ∀ i : Fin k, (S i).Nonempty)
    (hrS : ∀ i : Fin k, r ∉ S i) (hS_nondup : ∀ i : Fin k, IsNonDuplicateSubset G (S i))
    (hS_orth : ∀ i : Fin k, ∀ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec (S i) ⬝ᵥ x = 0)
    (hM : ∀ u : Fin k → (V → ℝ),
      (∀ i : Fin k, G.adjMatrix ℝ *ᵥ u i = charVec (insert r (S i))) →
      ∀ α : Fin k → ℝ,
        (Matrix.of fun i j : Fin k ↦ charVec (insert r (S i)) ⬝ᵥ u j) *ᵥ α = 0 → α = 0) :
    let F := addVertices G (fun i ↦ insert r (S i))
    let i₀ : Fin k := ⟨0, hk⟩
    let T := (S i₀).map ⟨Sum.inl, Sum.inl_injective⟩
    F.adjNullity = G.adjNullity ∧ IsNonDuplicateSubset F T ∧
      (∀ z : V ⊕ Fin k → ℝ,
        ((by classical exact F.adjMatrix ℝ) : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) *ᵥ z = 0 →
          charVec T ⬝ᵥ z = 0) ∧ F.HasAckRowSpaceVec ∧ (G ≠ ⊤ → F.diam = 2) := by
  have hex : ∀ i : Fin k, ∃ ui : V → ℝ, G.adjMatrix ℝ *ᵥ ui = charVec (insert r (S i)) := by
    intro i
    have hmem : charVec (insert r (S i)) ∈ G.adjRowSpace :=
      charVec_insert_mem_adjRowSpace_of_forall_ker_eq_zero hr0 (hS_orth i)
    rw [adjRowSpace_eq_range_mulVecLin] at hmem
    exact hmem
  let u : Fin k → (V → ℝ) := fun i ↦ (hex i).choose
  have hu : ∀ i : Fin k, G.adjMatrix ℝ *ᵥ u i = charVec (insert r (S i)) :=
    fun i ↦ (hex i).choose_spec
  have hres := multi_vertex_addition_repaired_of_schur_witness hk G r S hS_ne hrS hS_nondup
    hS_orth u hu (hM u hu)
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2,
    fun hne ↦ diam_addVertices_insert_eq_two hk hr hne S⟩

/-- Edge finset of the `5`-vertex counterexample graph for the Remark 5.3 decoupling claim. -/
def rem53Edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(2, 3)}

/-- The `5`-vertex base graph for the Remark 5.3 decoupling counterexample. -/
def rem53Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet (rem53Edges : Set (Sym2 (Fin 5)))

/-- Definitional expansion of `rem53Graph`. -/
theorem rem53Graph_def :
    rem53Graph = SimpleGraph.fromEdgeSet (rem53Edges : Set (Sym2 (Fin 5))) := by rfl

/-- Adjacency characterization for `rem53Graph`. -/
@[simp] theorem rem53Graph_adj (u v : Fin 5) :
    rem53Graph.Adj u v ↔ s(u, v) ∈ rem53Edges ∧ u ≠ v := by
  rw [rem53Graph_def, fromEdgeSet_adj]; rfl

/-- Decidable adjacency instance for `rem53Graph`. -/
instance instDecidableRelRem53GraphAdj : DecidableRel rem53Graph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ rem53Edges ∧ u ≠ v) (rem53Graph_adj u v).symm

/-- **Counterexample to Remark 5.3 decoupling claim**: on the `5`-vertex invertible graph
`rem53Graph` with universal vertex `0`, disjoint subsets `S₀ = {1}`, `S₁ = {2}` are nonempty,
avoid `0`, are non-duplicate, and are orthogonal to `ker A_G`, yet `F = addVertices G
(fun i ↦ insert 0 (![S₀, S₁] i))` admits a kernel vector with `z (.inr 0) = 1` and
`z (.inr 1) = 1`. -/
theorem remark53_decoupling_counterexample :
    let G := rem53Graph
    let S : Fin 2 → Finset (Fin 5) := ![{1}, {2}]
    let F := addVertices G (fun i ↦ insert 0 (S i))
    let z : Fin 5 ⊕ Fin 2 → ℝ := Sum.elim ![0, 0, 0, -1, -1] ![1, 1]
    G.IsUniversal 0 ∧ IsUnit (G.adjMatrix ℝ).det ∧ (∀ i : Fin 2, (S i).Nonempty) ∧
      (∀ i : Fin 2, (0 : Fin 5) ∉ S i) ∧ Disjoint (S 0) (S 1) ∧
      (∀ i : Fin 2, IsNonDuplicateSubset G (S i)) ∧
      (∀ x : Fin 5 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x 0 = 0) ∧
      (∀ i : Fin 2, ∀ x : Fin 5 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → charVec (S i) ⬝ᵥ x = 0) ∧
      F.adjMatrix ℝ *ᵥ z = 0 ∧ z (.inr 0) ≠ 0 ∧ z (.inr 1) ≠ 0 := by
  intro G S F z
  have huniv : G.IsUniversal 0 := fun v hv ↦ by
    fin_cases v <;> first | exact absurd rfl hv | decide
  have hGInt : G.adjMatrix ℝ =
      (Matrix.of fun i j : Fin 5 ↦ if G.Adj i j then (1 : ℤ) else 0).map Int.cast := by
    ext i j; simp [adjMatrix_apply]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    ![![ 0,  0,  0,  0,  2],
      ![ 0, -1,  1,  1, -1],
      ![ 0,  1, -1,  1, -1],
      ![ 0,  1,  1, -1, -1],
      ![ 2, -1, -1, -1,  3]]
  have hmul2 : B * Matrix.of (fun i j : Fin 5 ↦ if G.Adj i j then (1 : ℤ) else 0) = 2 • 1 := by
    decide
  have hmul2R : (B.map Int.cast : Matrix (Fin 5) (Fin 5) ℝ) * G.adjMatrix ℝ = (2 : ℝ) • 1 := by
    rw [hGInt]
    change ((Int.castRingHom ℝ).mapMatrix B) * ((Int.castRingHom ℝ).mapMatrix _) = (2 : ℝ) • 1
    rw [← map_mul, hmul2, two_smul, map_add, map_one, ← two_smul ℝ]
  have hinv : IsUnit (G.adjMatrix ℝ).det := by
    have hdet2 := congrArg Matrix.det hmul2R
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hdet2
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet2]; norm_num))
  have hnullG : G.adjNullity = 0 := by
    by_contra h0; exact (adjNullity_pos_iff G).mp (Nat.pos_of_ne_zero h0) hinv
  have hkerG : ∀ x : Fin 5 → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have hbot : LinearMap.ker (G.adjMatrix ℝ).mulVecLin = ⊥ := by
      rw [← Submodule.finrank_eq_zero, ← adjNullity_eq_finrank_ker]; exact hnullG
    have hx_mem : x ∈ LinearMap.ker (G.adjMatrix ℝ).mulVecLin := hx
    rwa [hbot, Submodule.mem_bot] at hx_mem
  have hS_ne : ∀ i : Fin 2, (S i).Nonempty := fun i ↦ by
    fin_cases i <;> [exact ⟨1, by simp [S]⟩; exact ⟨2, by simp [S]⟩]
  have hnondup : ∀ i : Fin 2, IsNonDuplicateSubset G (S i) := fun i ↦ by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    intro u; fin_cases i <;> fin_cases u <;> decide
  have hz_ker : F.adjMatrix ℝ *ᵥ z = 0 := by
    rw [addVertices_adjMatrix_mulVec_eq_zero_iff]; refine ⟨?_, ?_⟩
    · ext v; fin_cases v <;>
        simp [mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, adjMatrix_apply,
          charVec_apply, S, z, G, rem53Edges]
    · intro i; fin_cases i <;>
        simp [charVec_dotProduct, Finset.sum_insert, S, z]
  exact ⟨huniv, hinv, hS_ne, fun i ↦ by fin_cases i <;> decide, by decide, hnondup,
    fun x hx ↦ by rw [hkerG x hx]; rfl, fun i x hx ↦ by rw [hkerG x hx, dotProduct_zero],
    hz_ker, by simp [z], by simp [z]⟩

/-! ### 4. Example 5.2 (`fig:F18a`) -/

/-- The two disjoint subsets `S₁ = {2, 4}` (paper `{3, 5}`) and `S₂ = {12, 14}` (paper `{13, 15}`)
of `fig6F18b` used in Example 5.2. -/
def ex52S : Fin 2 → Finset (Fin 18) := ![{2, 4}, {12, 14}]

/-- Definitional expansion of `ex52S`. -/
theorem ex52S_def : ex52S = ![{2, 4}, {12, 14}] := by rfl

/-- The `20`-vertex graph `F` of Example 5.2 (`fig:F18a`), obtained by adjoining vertices `18, 19`
(paper `19, 20`) to `fig6F18b` with neighborhoods `{0, 2, 4}` and `{0, 12, 14}`. -/
def ex52Graph : SimpleGraph (Fin 18 ⊕ Fin 2) :=
  addVertices fig6F18b (fun i ↦ insert 0 (ex52S i))

/-- Definitional expansion of `ex52Graph`. -/
theorem ex52Graph_def : ex52Graph = addVertices fig6F18b (fun i ↦ insert 0 (ex52S i)) := by rfl

/-- Adjacency characterization for `ex52Graph`. -/
@[simp] theorem ex52Graph_adj (a b : Fin 18 ⊕ Fin 2) :
    ex52Graph.Adj a b ↔ (addVertices fig6F18b (fun i ↦ insert 0 (ex52S i))).Adj a b := by
  rw [ex52Graph_def]

/-- Decidable adjacency instance for `ex52Graph`. -/
instance instDecidableRelEx52GraphAdj : DecidableRel ex52Graph.Adj :=
  fun a b ↦ decidable_of_iff ((addVertices fig6F18b (fun i ↦ insert 0 (ex52S i))).Adj a b)
    (ex52Graph_adj a b).symm

/-- Vertex `0` is universal (dominating) in `fig6F18b`. -/
theorem fig6F18b_isUniversal_zero : fig6F18b.IsUniversal 0 := by
  intro v hv; simp only [fig6F18b_adj, fig6F18bEdges_def]
  fin_cases v <;> first | exact absurd rfl hv | decide

private def ex52BaseNbrs : Fin 18 → Finset (Fin 18) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17},
    {0, 2, 11, 12}, {0, 1, 3}, {0, 2, 4, 5, 13}, {0, 3, 5}, {0, 3, 4, 6, 8, 14},
    {0, 5, 7, 10}, {0, 6, 8, 15}, {0, 5, 7, 9}, {0, 8, 10, 16}, {0, 6, 9, 11},
    {0, 1, 10, 17}, {0, 1}, {0, 3, 15}, {0, 5}, {0, 7, 13}, {0, 9}, {0, 11}]

private lemma ex52Base_neighborFinset (v : Fin 18) :
    fig6F18b.neighborFinset v = ex52BaseNbrs v := by
  have h18 : ∀ a b : Fin 18,
      (s(a, b) ∈ ({ s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(0, 7), s(0, 8),
        s(0, 9), s(0, 10), s(0, 11), s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17),
        s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 10),
        s(10, 11), s(11, 1), s(1, 12), s(3, 13), s(5, 14), s(7, 15), s(9, 16), s(11, 17), s(5, 8),
        s(3, 5), s(6, 10), s(13, 15) } : Finset (Sym2 (Fin 18))) ∧ a ≠ b) ↔
        b ∈ ex52BaseNbrs a :=
    @of_decide_eq_true _
      (@Nat.decidableForallFin 18 _ fun _ ↦ @Nat.decidableForallFin 18 _ fun _ ↦ inferInstance)
      rfl
  ext w
  rw [mem_neighborFinset, fig6F18b_adj, fig6F18bEdges_def]
  exact h18 v w

private def ex52U0Int : Fin 18 → ℤ :=
  ![-1, 1, 0, 2, -2, 1, -1, -1, 3, 1, 1, 1, 0, 2, -1, -1, -3, -1]

private def ex52U1Int : Fin 18 → ℤ :=
  ![1, 2, 0, -3, -4, 2, 1, -2, -4, -1, -1, -1, 0, 1, 9, 2, 4, -2]

private noncomputable def ex52U0 : Fin 18 → ℝ := (1 / 2 : ℝ) • fun j ↦ (ex52U0Int j : ℝ)

private noncomputable def ex52U1 : Fin 18 → ℝ := (1 / 3 : ℝ) • fun j ↦ (ex52U1Int j : ℝ)

private lemma fig6F18b_mulVec_ex52U0 :
    fig6F18b.adjMatrix ℝ *ᵥ ex52U0 = charVec (insert 0 (ex52S 0)) := by
  have hint : ∀ i : Fin 18,
      (∑ j ∈ ex52BaseNbrs i, ex52U0Int j) =
        if i ∈ ({0, 2, 4} : Finset (Fin 18)) then 2 else 0 := by decide
  ext i
  rw [adjMatrix_mulVec_apply, ex52Base_neighborFinset i, charVec_apply]
  have hsum : (∑ j ∈ ex52BaseNbrs i, ex52U0 j) =
      (1 / 2 : ℝ) * (((∑ j ∈ ex52BaseNbrs i, ex52U0Int j : ℤ)) : ℝ) := by
    simp only [ex52U0, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Int.cast_sum]
  rw [hsum, hint i]
  have hset : insert (0 : Fin 18) (ex52S 0) = {0, 2, 4} := by simp [ex52S]
  rw [hset]
  split_ifs <;> norm_num

private lemma fig6F18b_mulVec_ex52U1 :
    fig6F18b.adjMatrix ℝ *ᵥ ex52U1 = charVec (insert 0 (ex52S 1)) := by
  have hint : ∀ i : Fin 18,
      (∑ j ∈ ex52BaseNbrs i, ex52U1Int j) =
        if i ∈ ({0, 12, 14} : Finset (Fin 18)) then 3 else 0 := by decide
  ext i
  rw [adjMatrix_mulVec_apply, ex52Base_neighborFinset i, charVec_apply]
  have hsum : (∑ j ∈ ex52BaseNbrs i, ex52U1 j) =
      (1 / 3 : ℝ) * (((∑ j ∈ ex52BaseNbrs i, ex52U1Int j : ℤ)) : ℝ) := by
    simp only [ex52U1, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Int.cast_sum]
  rw [hsum, hint i]
  have hset : insert (0 : Fin 18) (ex52S 1) = {0, 12, 14} := by simp [ex52S]
  rw [hset]
  split_ifs <;> norm_num

private lemma ex52_props :
    (∀ z : Fin 18 ⊕ Fin 2 → ℝ, ex52Graph.adjMatrix ℝ *ᵥ z = 0 →
      (∀ i : Fin 2, z (.inr i) = 0) ∧ fig6F18b.adjMatrix ℝ *ᵥ (fun v ↦ z (.inl v)) = 0) ∧
      ex52Graph.adjNullity = fig6F18b.adjNullity ∧ ex52Graph.HasAckRowSpaceVec := by
  have hS_ne : ∀ i : Fin 2, (ex52S i).Nonempty := fun i ↦ by
    fin_cases i <;> [exact ⟨2, by simp [ex52S]⟩; exact ⟨12, by simp [ex52S]⟩]
  have h0S : ∀ i : Fin 2, (0 : Fin 18) ∉ ex52S i := fun i ↦ by fin_cases i <;> decide
  have hS_nondup : ∀ i : Fin 2, IsNonDuplicateSubset fig6F18b (ex52S i) := fun i ↦ by
    rw [isNonDuplicateSubset_iff_ne_neighborFinset]
    intro v; rw [ex52Base_neighborFinset v]
    fin_cases i <;> fin_cases v <;> decide
  have hS_orth : ∀ i : Fin 2, ∀ x : Fin 18 → ℝ,
      fig6F18b.adjMatrix ℝ *ᵥ x = 0 → charVec (ex52S i) ⬝ᵥ x = 0 := fun i x hx ↦ by
    obtain ⟨c, rfl⟩ := (fig6F18b_ker_iff x).mp hx
    rw [charVec_dotProduct]
    fin_cases i <;> simp [ex52S, Finset.sum_insert, fig6F18bKerVec_def]
  let u : Fin 2 → Fin 18 → ℝ := ![ex52U0, ex52U1]
  have hu : ∀ i : Fin 2, fig6F18b.adjMatrix ℝ *ᵥ u i = charVec (insert 0 (ex52S i)) := fun i ↦ by
    fin_cases i <;> [exact fig6F18b_mulVec_ex52U0; exact fig6F18b_mulVec_ex52U1]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ charVec (insert 0 (ex52S i)) ⬝ᵥ u j
  have hM_eq : M = ![ ![-3 / 2, -1], ![-1, 10 / 3] ] := by
    ext i j; dsimp only [M]; rw [Matrix.of_apply, charVec_dotProduct]
    fin_cases i <;> fin_cases j <;>
    · simp [u, ex52S, ex52U0, ex52U1, ex52U0Int, ex52U1Int]
      norm_num
  have hM : ∀ α : Fin 2 → ℝ, M *ᵥ α = 0 → α = 0 := fun α hα ↦ by
    rw [hM_eq] at hα
    have h0 := congrFun hα 0
    have h1 := congrFun hα 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hres := multi_vertex_addition_repaired_of_schur_witness (by decide : 0 < 2)
    fig6F18b 0 ex52S hS_ne h0S hS_nondup hS_orth u hu hM
  exact ⟨hres.1, hres.2.1, hres.2.2.2.2⟩

/-- **Example 5.2 (`fig:F18a`) kernel characterization**: the real adjacency kernel of `ex52Graph`
is spanned by `Sum.elim fig6F18bKerVec 0`. -/
theorem ex52Graph_ker_iff (z : Fin 18 ⊕ Fin 2 → ℝ) :
    ex52Graph.adjMatrix ℝ *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • Sum.elim fig6F18bKerVec 0 := by
  constructor
  · intro hz
    obtain ⟨hzr, hzG⟩ := ex52_props.1 z hz
    obtain ⟨c, hc⟩ := (fig6F18b_ker_iff _).mp hzG
    refine ⟨c, funext fun a ↦ ?_⟩
    rcases a with v | i
    · simpa using congrFun hc v
    · simp [hzr i]
  · rintro ⟨c, rfl⟩
    have hmat : ex52Graph.adjMatrix ℝ =
        (addVertices fig6F18b (fun i ↦ insert 0 (ex52S i))).adjMatrix ℝ := by rfl
    rw [hmat, addVertices_adjMatrix_mulVec_eq_zero_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hker : fig6F18b.adjMatrix ℝ *ᵥ (c • fig6F18bKerVec) = 0 :=
        (fig6F18b_ker_iff _).mpr ⟨c, rfl⟩
      have hinl : (fun v ↦ (c • Sum.elim fig6F18bKerVec (0 : Fin 2 → ℝ)) (.inl v)) =
          c • fig6F18bKerVec := rfl
      have hinr : ∀ i : Fin 2,
          (c • Sum.elim fig6F18bKerVec (0 : Fin 2 → ℝ)) (.inr i) = 0 := fun i ↦ by simp
      simp only [hinr, zero_smul, Finset.sum_const_zero, add_zero]
      rw [hinl, hker]
    · rw [charVec_dotProduct]
      fin_cases i <;> simp [ex52S, Finset.sum_insert, fig6F18bKerVec_def]

/-- **Example 5.2 (`fig:F18a`)**: `ex52Graph` has real adjacency nullity `1`. -/
theorem ex52Graph_adjNullity : ex52Graph.adjNullity = 1 :=
  ex52_props.2.1.trans fig6F18b_adjNullity

/-- **Example 5.2 (`fig:F18a`)**: `ex52Graph` satisfies the ACK row-space property. -/
theorem ex52Graph_hasAckRowSpaceVec : ex52Graph.HasAckRowSpaceVec :=
  ex52_props.2.2

/-- **Example 5.2 (`fig:F18a`)**: `ex52Graph` has diameter `2`. -/
theorem ex52Graph_diam : ex52Graph.diam = 2 := by
  have h13 : ¬ fig6F18b.Adj 1 3 := by
    rw [← mem_neighborFinset, ex52Base_neighborFinset 1]; decide
  have hne : fig6F18b ≠ ⊤ := fun htop ↦ h13 (by rw [htop, top_adj]; decide)
  exact diam_addVertices_insert_eq_two (by decide : 0 < 2) fig6F18b_isUniversal_zero hne ex52S

/-- **Example 5.2 erratum (neighborhood typo)**: vertex `19` (paper `20`) has neighborhood
`{0, 12, 14}` (`{1, 13, 15}`), which differs from `fig6F18b`'s neighborhood of vertex `4`
(paper `5`), `{0, 3, 5}` (`{1, 4, 6}`). -/
theorem ex52Graph_neighborFinset_inr_one_ne_inl :
    ex52Graph.neighborFinset (.inr 1) ≠
      (fig6F18b.neighborFinset 4).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  intro heq
  have h12 : (.inl 12 : Fin 18 ⊕ Fin 2) ∈ ex52Graph.neighborFinset (.inr 1) := by
    rw [mem_neighborFinset, ex52Graph_adj]; simp [ex52S]
  rw [heq, Finset.mem_map] at h12
  rcases h12 with ⟨w, hw, hw12⟩
  have h12' : (12 : Fin 18) ∈ fig6F18b.neighborFinset 4 := (Sum.inl.inj hw12) ▸ hw
  rw [ex52Base_neighborFinset 4] at h12'
  revert h12'; decide

/-- **Example 5.2 erratum (vertex-count typo)**: `fig6F18b` has `18` vertices (referred to as
`"16 vertices"` in the prose of Example 5.2). -/
theorem fig6F18b_card_eq_eighteen : Fintype.card (Fin 18) = 18 :=
  Fintype.card_fin 18

end Papers.arxiv_2601_02746
