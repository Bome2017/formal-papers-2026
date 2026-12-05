module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai,
   "On the Greedoid Tutte Polynomial for simple rooted graphs", arXiv:2608.20843,
   https://arxiv.org/abs/2608.20843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20843.RootedGraph

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Parametric Multigraph Counterexamples to the Root-Leaf $x$-Order Identity

This module constructs and analyzes under standard Lean axioms the two infinite parametric
families of connected rooted multigraphs from `arXiv:2608.20843` showing that the Gordon–McMahon
root-leaf $x$-order identity $\mathrm{ord}_x T(\Gamma(G); x, y) = \ell_r(G)$
(`RootedGraph.RootLeafOrderIdentity`) fails on general rooted multigraphs once vertex loops are
permitted:

1. **Star-with-loops multigraph family** (`starLoopRootedGraph`): for $q \ge 1$, nonempty
   $I \subseteq \{0, \dots, q - 1\}$, and loop multiplicities $t_i \ge 1$ ($i \in I$), the rooted
   multigraph on $q + 1$ vertices with spoke edges $E_0$ and $t_i$ loops at $v_i$ ($i \in I$) has
   $T(\Gamma(G); x, y) = x^q y^{\sum_{i \in I} t_i}$, $\mathrm{ord}_x T = q$, and
   $\ell_r(G) = q - |I| < q$.
2. **Path-and-star-with-loops multigraph family** (`pathLoopRootedGraph`): for $n \ge 4$,
   $q \ge 1$, nonempty $I$, and $t_i \ge 1$ ($i \in I$), extending a rooted path $P_n$ at $v_2$
   by star neighbors and loops yields
   $T(\Gamma(G); x, y) = x^q y^{\sum_{i \in I} t_i} R_{n-2}(x, y)$ (`pathTailPoly`) with
   $[Y^1] R_{n-2}(0, Y) = 1$, $\mathrm{ord}_x T = q$, and $\ell_r(G) = q - |I| < q$.
3. **Explicit multigraph refutations**: concrete and universally quantified negations of
   `RootedGraph.RootLeafOrderIdentity` on finite connected rooted multigraphs.

## Main declarations

* `Papers.arxiv_2608_20843.starLoopRootedGraph`,
  `Papers.arxiv_2608_20843.greedoidTuttePoly_starLoopRootedGraph`,
  `Papers.arxiv_2608_20843.ordX_greedoidTuttePoly_starLoopRootedGraph`,
  `Papers.arxiv_2608_20843.rootLeafCount_starLoopRootedGraph`,
  `Papers.arxiv_2608_20843.not_rootLeafOrderIdentity_starLoopRootedGraph`.
* `Papers.arxiv_2608_20843.PathLoopVert`, `Papers.arxiv_2608_20843.PathLoopEdge`,
  `Papers.arxiv_2608_20843.pathLoopRootedGraph`, `Papers.arxiv_2608_20843.starCount`,
  `Papers.arxiv_2608_20843.pathPrefixLen`, `Papers.arxiv_2608_20843.pathTailPoly`,
  `Papers.arxiv_2608_20843.greedoidTuttePoly_pathLoopRootedGraph`,
  `Papers.arxiv_2608_20843.ordX_greedoidTuttePoly_pathLoopRootedGraph`,
  `Papers.arxiv_2608_20843.rootLeafCount_pathLoopRootedGraph`,
  `Papers.arxiv_2608_20843.not_rootLeafOrderIdentity_pathLoopRootedGraph`.
* `Papers.arxiv_2608_20843.exists_connected_multigraph_not_rootLeafOrderIdentity`,
  `Papers.arxiv_2608_20843.exists_pathLoop_connected_multigraph_not_rootLeafOrderIdentity`,
  `Papers.arxiv_2608_20843.not_forall_rootLeafOrderIdentity`.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

*  (multigraph refutation):
  `exists_connected_multigraph_not_rootLeafOrderIdentity`,
  `exists_pathLoop_connected_multigraph_not_rootLeafOrderIdentity`,
  `not_forall_rootLeafOrderIdentity`.
* : `starLoopRootedGraph`,
  `starLoopRootedGraph_connected`, `ncard_vertexSet_starLoopRootedGraph`,
  `ncard_edgeSet_starLoopRootedGraph`, `isGreedoidLoop_starLoopRootedGraph_inr`,
  `greedoidRank_starLoopRootedGraph`, `fullGreedoidRank_starLoopRootedGraph`,
  `greedoidTuttePoly_starLoopRootedGraph`, `ordX_greedoidTuttePoly_starLoopRootedGraph`,
  `degree_starLoopRootedGraph_some_of_mem`, `degree_starLoopRootedGraph_some_of_notMem`,
  `rootLeafSet_starLoopRootedGraph`, `rootLeafCount_starLoopRootedGraph`,
  `starLoopRootedGraph_rootLeafCount_lt_ordX`, `not_rootLeafOrderIdentity_starLoopRootedGraph`.
* : `PathLoopVert`, `PathLoopEdge`,
  `pathLoopVertEquiv`, `pathLoopEdgeEquiv`, `pathEdgeLeft`, `pathLoopRootedGraph`,
  `pathLoopRootedGraph_connected`, `ncard_vertexSet_pathLoopRootedGraph`,
  `ncard_edgeSet_pathLoopRootedGraph`, `exists_isPath_length_pathLoopRootedGraph`, `starCount`,
  `pathPrefixLen`, `greedoidRank_pathLoopRootedGraph`, `fullGreedoidRank_pathLoopRootedGraph`,
  `pathTailPoly`, `pathTailPoly_eq_sum_pathEdge_powerset`,
  `greedoidTuttePoly_pathLoopRootedGraph`, `coeff_one_evalXZero_pathTailPoly`,
  `evalXZero_pathTailPoly_ne_zero`, `ordX_pathTailPoly`,
  `ordX_greedoidTuttePoly_pathLoopRootedGraph`, `degree_pathLoopRootedGraph_star_of_mem`,
  `degree_pathLoopRootedGraph_star_of_notMem`, `degree_pathLoopRootedGraph_path_last`,
  `not_adj_root_path_last_pathLoopRootedGraph`, `degree_pathLoopRootedGraph_path_of_lt`,
  `rootLeafSet_pathLoopRootedGraph`, `rootLeafCount_pathLoopRootedGraph`,
  `pathLoopRootedGraph_rootLeafCount_lt_ordX`, `not_rootLeafOrderIdentity_pathLoopRootedGraph`.

## Formalization Notes

None.
-/

public section

open Set Function PaperLib
open scoped BigOperators Graph

namespace Papers.arxiv_2608_20843

/-! ### Part 1: Private Multigraph and Powerset-Sum Helpers -/

section PrivateHelpers

private def mkFullGraph {α β : Type*} (ends : β → α × α) : Graph α β where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm _ _ :=
    { symm := fun _ _ h ↦ h.symm.imp (fun ⟨hx, hy⟩ ↦ ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ ⟨hy, hx⟩) }
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first | exact Or.inl rfl | exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [mem_univ, true_iff]; exact ⟨(ends e).1, (ends e).2, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] private theorem vertexSet_mkFullGraph {α β : Type*} (ends : β → α × α) :
    V(mkFullGraph ends) = Set.univ := rfl
@[simp] private theorem edgeSet_mkFullGraph {α β : Type*} (ends : β → α × α) :
    E(mkFullGraph ends) = Set.univ := rfl
@[simp] private theorem mkFullGraph_isLink {α β : Type*} (ends : β → α × α) (e : β) (x y : α) :
    (mkFullGraph ends).IsLink e x y ↔
      (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1) := Iff.rfl

private theorem mkFullGraph_inc {α β : Type*} (ends : β → α × α) (e : β) (x : α) :
    (mkFullGraph ends).Inc e x ↔ x = (ends e).1 ∨ x = (ends e).2 :=
  ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [Or.inl rfl, Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]⟩

private theorem mkFullGraph_isLoopAt {α β : Type*} (ends : β → α × α) (e : β) (x : α) :
    (mkFullGraph ends).IsLoopAt e x ↔ x = (ends e).1 ∧ x = (ends e).2 := by
  rw [← Graph.isLink_self_iff, mkFullGraph_isLink, and_comm (b := x = (ends e).1), or_self]

private theorem degree_mkFullGraph {α β : Type*} [DecidableEq α] [Fintype β] (ends : β → α × α)
    (v : α) :
    (mkFullGraph ends).degree v =
      (Finset.univ.filter fun e ↦ v = (ends e).1).card +
        (Finset.univ.filter fun e ↦ v = (ends e).2).card := by
  have hE : Finite E(mkFullGraph ends) := by rw [edgeSet_mkFullGraph]; infer_instance
  rw [@Graph.degree_eq_ncard_add_ncard_of_finite _ _ (mkFullGraph ends) hE v]
  have hinc : (mkFullGraph ends).incidenceSet v =
      ((Finset.univ.filter fun e ↦ v = (ends e).1 ∨ v = (ends e).2 : Finset β) : Set β) := by
    ext e; simp [mkFullGraph_inc]
  have hloop : (mkFullGraph ends).loopSet v =
      ((Finset.univ.filter fun e ↦ v = (ends e).1 ∧ v = (ends e).2 : Finset β) : Set β) := by
    ext e; simp [mkFullGraph_isLoopAt]
  rw [hinc, hloop, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h1 : v = (ends e).1 <;> by_cases h2 : v = (ends e).2 <;> simp [h1, h2]; omega

private theorem greedoidTuttePoly_eq_sum {α β : Type*} (G : RootedGraph α β) [Finite E(G.graph)] :
    G.greedoidTuttePoly =
      ∑ S ∈ G.edgeFinset.powerset,
        (MvPolynomial.X 0 - 1) ^ (G.fullGreedoidRank - G.greedoidRank S) *
          (MvPolynomial.X 1 - 1) ^ (S.card - G.greedoidRank S) := by
  rw [G.greedoidTuttePoly_def, Greedoid.greedoidTuttePoly_def]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [← G.greedoidRank_def, ← G.greedoidRank_def, ← G.fullGreedoidRank_def]

private theorem sum_powerset_insert {α M : Type*} [DecidableEq α] [AddCommMonoid M] {a : α}
    {s : Finset α} (ha : a ∉ s) (f : Finset α → M) :
    ∑ X ∈ (insert a s).powerset, f X =
      ∑ X ∈ s.powerset, f X + ∑ X ∈ s.powerset, f (insert a X) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1; refine Finset.sum_image fun X₁ hX₁ X₂ hX₂ heq ↦ ?_
    have ha₁ : a ∉ X₁ := fun h ↦ ha (Finset.mem_powerset.mp hX₁ h)
    have ha₂ : a ∉ X₂ := fun h ↦ ha (Finset.mem_powerset.mp hX₂ h)
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
      congrArg (fun Y : Finset α ↦ Y.erase a) heq
  · rw [Finset.disjoint_left]; rintro X hX himg
    rcases Finset.mem_image.mp himg with ⟨Y, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hX (Finset.mem_insert_self a Y))

private theorem sum_powerset_sub_one_pow_card {α R : Type*} [CommRing R] (E : Finset α) (r : R) :
    ∑ B ∈ E.powerset, (r - 1) ^ B.card = r ^ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [sum_powerset_insert has, Finset.card_insert_of_notMem has]
    have hstep : ∑ B ∈ s.powerset, (r - 1) ^ (insert a B).card =
        (r - 1) * ∑ B ∈ s.powerset, (r - 1) ^ B.card := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.card_insert_of_notMem fun h ↦ has (Finset.mem_powerset.mp hB h), pow_succ']
    rw [hstep, ih]; ring

private theorem sum_powerset_sub_one_pow_card_sub {α R : Type*} [CommRing R] (E : Finset α)
    (r : R) :
    ∑ A ∈ E.powerset, (r - 1) ^ (E.card - A.card) = r ^ E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [sum_powerset_insert has, Finset.card_insert_of_notMem has]
    have hleft : ∑ A ∈ s.powerset, (r - 1) ^ (s.card + 1 - A.card) =
        (r - 1) * ∑ A ∈ s.powerset, (r - 1) ^ (s.card - A.card) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hA)
      rw [show s.card + 1 - A.card = (s.card - A.card) + 1 by omega, pow_succ']
    have hright : ∑ A ∈ s.powerset, (r - 1) ^ (s.card + 1 - (insert a A).card) =
        ∑ A ∈ s.powerset, (r - 1) ^ (s.card - A.card) :=
      Finset.sum_congr rfl fun A hA ↦ by
        rw [Finset.card_insert_of_notMem fun h ↦ has (Finset.mem_powerset.mp hA h),
          Nat.add_sub_add_right]
    rw [hleft, hright, ih]; ring

private theorem sum_powerset_map {α β M : Type*} [AddCommMonoid M] (U : Finset α)
    (emb : α ↪ β) (f : Finset β → M) :
    ∑ B ∈ (U.map emb).powerset, f B = ∑ D ∈ U.powerset, f (D.map emb) := by
  classical
  refine Finset.sum_nbij' (fun B ↦ U.filter fun x ↦ emb x ∈ B) (fun D ↦ D.map emb)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ U))
    (fun _ hD ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hD)))
    ?_ ?_ ?_
  · intro B hB; ext y; simp only [Finset.mem_map, Finset.mem_filter]
    exact ⟨fun ⟨x, ⟨_, hxB⟩, hxy⟩ ↦ hxy ▸ hxB, fun hyB ↦
      let ⟨x, hxU, hxy⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hB hyB)
      ⟨x, ⟨hxU, hxy.symm ▸ hyB⟩, hxy⟩⟩
  · intro D hD; ext x; simp only [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨_, a, ha, heq⟩ ↦ emb.inj' heq ▸ ha,
      fun hx ↦ ⟨Finset.mem_powerset.mp hD hx, x, hx, rfl⟩⟩
  · intro B hB; congr 1; ext y; simp only [Finset.mem_map, Finset.mem_filter]
    exact ⟨fun hyB ↦
      let ⟨x, hxU, hxy⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hB hyB)
      ⟨x, ⟨hxU, hxy.symm ▸ hyB⟩, hxy⟩, fun ⟨x, ⟨_, hxB⟩, hxy⟩ ↦ hxy ▸ hxB⟩

private theorem sum_powerset_union_disjoint {β M : Type*} [DecidableEq β] [AddCommMonoid M]
    {E₀ E₁ : Finset β} (hdisj : Disjoint E₀ E₁) (f : Finset β → M) :
    ∑ S ∈ (E₀ ∪ E₁).powerset, f S = ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset, f (A ∪ B) := by
  have hunion : ∀ {S : Finset β}, S ∈ (E₀ ∪ E₁).powerset → (S ∩ E₀) ∪ (S ∩ E₁) = S := fun hS ↦ by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun S ↦ (S ∩ E₀, S ∩ E₁)) (fun p ↦ p.1 ∪ p.2)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun _ hp ↦ let ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hp₁)
        (Finset.mem_powerset.mp hp₂)))
    (fun _ hS ↦ hunion hS) ?_ (fun _ hS ↦ congrArg f (hunion hS).symm)
  rintro ⟨A, B⟩ hp
  rcases Finset.mem_product.mp hp with ⟨hA, hB⟩; dsimp at hA hB ⊢
  have hA' := Finset.mem_powerset.mp hA; have hB' := Finset.mem_powerset.mp hB
  refine Prod.ext ?_ ?_
  · change (A ∪ B) ∩ E₀ = A
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA',
      Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB' hdisj.symm),
      Finset.union_empty]
  · change (A ∪ B) ∩ E₁ = B
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA' hdisj),
      Finset.inter_eq_left.mpr hB', Finset.empty_union]

private theorem card_sigma_loop {q : ℕ} (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Fintype.card (Σ i : {i // i ∈ I}, Fin (t i.1)) = ∑ i ∈ I, t i := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact Finset.sum_attach I t

private theorem card_fin_filter_lt {m j : ℕ} (hj : j ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ k.1 < j).card = j := by
  have hmap : (Finset.univ.filter fun k : Fin m ↦ k.1 < j).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.range j := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    dsimp; exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ⟨⟨x, hx.trans_le hj⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has _ => simp [Finset.sum_insert has]

private theorem card_filter_sigma_eq_of_mem {q : ℕ} {I : Finset (Fin q)} (t : Fin q → ℕ)
    {i : Fin q} (hi : i ∈ I) :
    ((Finset.univ : Finset (Σ r : {r // r ∈ I}, Fin (t r.1))).filter fun p ↦ i = p.1.1).card =
      t i := by
  let emb : Fin (t i) ↪ Σ r : {r // r ∈ I}, Fin (t r.1) :=
    ⟨fun j ↦ ⟨⟨i, hi⟩, j⟩, fun ⦃_ _⦄ h ↦ by cases h; rfl⟩
  have hmap :
      ((Finset.univ : Finset (Σ r : {r // r ∈ I}, Fin (t r.1))).filter fun p ↦ i = p.1.1) =
        (Finset.univ : Finset (Fin (t i))).map emb := by
    ext ⟨⟨r, hr⟩, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    dsimp [emb]; exact ⟨fun h ↦ by subst h; exact ⟨j, rfl⟩, fun ⟨_, hj'⟩ ↦ by cases hj'; rfl⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end PrivateHelpers

/-! ### Part 2: Star-with-Loops Parametric Multigraph Family -/

section StarLoopFamily

private def starLoopEnds (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1))) → Option (Fin q) × Option (Fin q)
  | Sum.inl i => (none, some i)
  | Sum.inr ⟨⟨i, _⟩, _⟩ => (some i, some i)

@[simp] private theorem starLoopEnds_inl {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : Fin q) : starLoopEnds q I t (Sum.inl i) = (none, some i) := rfl

@[simp] private theorem starLoopEnds_inr {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (p : Σ i : {i // i ∈ I}, Fin (t i.1)) :
    starLoopEnds q I t (Sum.inr p) = (some p.1.1, some p.1.1) := by
  rcases p with ⟨⟨_, _⟩, _⟩; rfl

/-- The star-with-loops rooted multigraph on vertex set `Option (Fin q)` with root `none`, spoke
edges `Sum.inl i` joining `none` to `some i` (`i : Fin q`), and `t i` loops `Sum.inr ⟨⟨i, hi⟩, j⟩`
incident to `some i` for each `i ∈ I`. -/
def starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    RootedGraph (Option (Fin q)) (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1))) where
  graph := mkFullGraph (starLoopEnds q I t)
  root := none
  root_mem := mem_univ none

/-- Root projection for `starLoopRootedGraph`. -/
@[simp] theorem starLoopRootedGraph_root (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (starLoopRootedGraph q I t).root = none := by rw [starLoopRootedGraph]

/-- Vertex-set characterization for `starLoopRootedGraph`. -/
@[simp] theorem vertexSet_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    V((starLoopRootedGraph q I t).graph) = Set.univ := by
  rw [starLoopRootedGraph, vertexSet_mkFullGraph]
/-- Edge-set characterization for `starLoopRootedGraph`. -/
@[simp] theorem edgeSet_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    E((starLoopRootedGraph q I t).graph) = Set.univ := by
  rw [starLoopRootedGraph, edgeSet_mkFullGraph]
/-- Incidence relation for spoke edges `Sum.inl i` in `starLoopRootedGraph`. -/
@[simp] theorem starLoopRootedGraph_isLink_inl {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : Fin q) (x y : Option (Fin q)) :
    (starLoopRootedGraph q I t).graph.IsLink (Sum.inl i) x y ↔
      (x = none ∧ y = some i) ∨ (x = some i ∧ y = none) := by
  rw [starLoopRootedGraph, mkFullGraph_isLink, starLoopEnds_inl]
/-- Incidence relation for loop edges `Sum.inr p` in `starLoopRootedGraph`. -/
@[simp] theorem starLoopRootedGraph_isLink_inr {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (p : Σ i : {i // i ∈ I}, Fin (t i.1)) (x y : Option (Fin q)) :
    (starLoopRootedGraph q I t).graph.IsLink (Sum.inr p) x y ↔
      x = some p.1.1 ∧ y = some p.1.1 := by
  rw [starLoopRootedGraph, mkFullGraph_isLink, starLoopEnds_inr, or_self]
/-- Finite vertex-set instance for `starLoopRootedGraph`. -/
instance instFiniteVertexSetStarLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Finite V((starLoopRootedGraph q I t).graph) := by
  rw [vertexSet_starLoopRootedGraph]; infer_instance
/-- Finite edge-set instance for `starLoopRootedGraph`. -/
instance instFiniteEdgeSetStarLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Finite E((starLoopRootedGraph q I t).graph) := by
  rw [edgeSet_starLoopRootedGraph]; infer_instance

/-- Every star-with-loops multigraph `starLoopRootedGraph q I t` is connected. -/
theorem starLoopRootedGraph_connected (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (starLoopRootedGraph q I t).graph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hr : (none : Option (Fin q)) ∈ V((starLoopRootedGraph q I t).graph) := by simp
  have hreach : ∀ v : Option (Fin q), (starLoopRootedGraph q I t).graph.Reachable none v := by
    rintro (_ | i)
    · exact Graph.Reachable.refl hr
    · exact ((starLoopRootedGraph_isLink_inl i none (some i)).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  exact ⟨⟨none, hr⟩, fun u v _ _ ↦ (hreach u).symm.trans (hreach v)⟩

/-- The vertex set of `starLoopRootedGraph q I t` has cardinality `q + 1`. -/
theorem ncard_vertexSet_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    V((starLoopRootedGraph q I t).graph).ncard = q + 1 := by
  rw [vertexSet_starLoopRootedGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]

/-- The edge set of `starLoopRootedGraph q I t` has cardinality `q + ∑ i ∈ I, t i`. -/
theorem ncard_edgeSet_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    E((starLoopRootedGraph q I t).graph).ncard = q + ∑ i ∈ I, t i := by
  rw [edgeSet_starLoopRootedGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, card_sigma_loop]

/-- Every vertex loop `Sum.inr p` in `starLoopRootedGraph q I t` is a greedoid loop of its
branching greedoid. -/
theorem isGreedoidLoop_starLoopRootedGraph_inr {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (p : Σ i : {i // i ∈ I}, Fin (t i.1)) :
    Greedoid.IsGreedoidLoop (starLoopRootedGraph q I t).feasibleFinsets (Sum.inr p) := by
  rw [Greedoid.isGreedoidLoop_iff]; intro F hF hpF
  have hfeas := ((starLoopRootedGraph q I t).mem_feasibleFinsets_iff F).mp hF
  have htree := ((starLoopRootedGraph q I t).isFeasible_iff _).mp hfeas |>.2.1
  have he_mem : Sum.inr p ∈ E((starLoopRootedGraph q I t).rootComp (F : Set _)) := by
    rw [hfeas.edgeSet_rootComp_eq, Finset.mem_coe]; exact hpF
  have hloop_G := (starLoopRootedGraph_isLink_inr (q := q) (t := t) p _ _).mpr ⟨rfl, rfl⟩
  have hlink_rc :=
    (((starLoopRootedGraph q I t).rootComp_le_graph (F : Set _)).isLink_iff he_mem).mpr hloop_G
  have := htree.loopless; exact hlink_rc.ne rfl

private theorem mem_vertexSet_rootComp_starLoopRootedGraph {q : ℕ} {I : Finset (Fin q)}
    {t : Fin q → ℕ} (S : Finset (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1))))
    (v : Option (Fin q)) :
    v ∈ V((starLoopRootedGraph q I t).rootComp (S : Set _)) ↔
      v = none ∨ ∃ i : Fin q, Sum.inl i ∈ S ∧ v = some i := by
  let G := starLoopRootedGraph q I t
  rw [G.mem_vertexSet_rootComp_iff, starLoopRootedGraph_root]
  constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    suffices hwalk : ∀ {x y}, (G.graph.restrict (S : Set _)).Walk x y →
        (x = none ∨ ∃ i, Sum.inl i ∈ S ∧ x = some i) →
        (y = none ∨ ∃ i, Sum.inl i ∈ S ∧ y = some i) from hwalk p (Or.inl rfl)
    intro x y w hx
    induction w with
    | nil => exact hx
    | @cons a b c e he _ ih =>
      apply ih; rw [Graph.restrict_isLink] at he; rcases he with ⟨heS, hlink⟩
      rw [Finset.mem_coe] at heS
      rcases e with i | p'
      · rw [starLoopRootedGraph_isLink_inl] at hlink
        rcases hlink with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [Or.inr ⟨i, heS, rfl⟩, Or.inl rfl]
      · rw [starLoopRootedGraph_isLink_inr] at hlink; rcases hlink with ⟨rfl, rfl⟩; exact hx
  · rintro (rfl | ⟨i, hiS, rfl⟩)
    · exact Graph.Reachable.refl (by simp [G])
    · exact ((Graph.restrict_isLink _ _ _ _ _).mpr ⟨hiS, by simp [G]⟩).reachable

/-- Rank formula for `starLoopRootedGraph`: for every edge subset `S`, its greedoid rank equals
the number `(S.filter (·.isLeft)).card` of spoke edges in `S`. -/
theorem greedoidRank_starLoopRootedGraph {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1)))) :
    (starLoopRootedGraph q I t).greedoidRank S = (S.filter (·.isLeft)).card := by
  rw [(starLoopRootedGraph q I t).greedoidRank_eq_ncard_vertexSet_rootComp_sub_one]
  let A₀ : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ Sum.inl i ∈ S
  let W : Finset (Option (Fin q)) := insert none (A₀.map ⟨Option.some, Option.some_injective _⟩)
  have hVW : V((starLoopRootedGraph q I t).rootComp (S : Set _)) = (W : Set _) := by
    ext v; rw [mem_vertexSet_rootComp_starLoopRootedGraph]
    simp only [W, A₀, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and]; dsimp; simp [eq_comm]
  have hnone : none ∉ A₀.map ⟨Option.some, Option.some_injective _⟩ := by simp
  have hfilter : S.filter (·.isLeft) = A₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (i | p) <;> simp [A₀]
  rw [hVW, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnone, Finset.card_map, hfilter,
    Finset.card_map, Nat.add_sub_cancel]

/-- Full greedoid rank of `starLoopRootedGraph q I t` equals `q`. -/
@[simp] theorem fullGreedoidRank_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q))
    (t : Fin q → ℕ) : (starLoopRootedGraph q I t).fullGreedoidRank = q := by
  rw [(starLoopRootedGraph q I t).fullGreedoidRank_eq_ncard_vertexSet_sub_one
      (starLoopRootedGraph_connected q I t),
    ncard_vertexSet_starLoopRootedGraph, Nat.add_sub_cancel]

/-- Greedoid Tutte polynomial of `starLoopRootedGraph q I t`:
$T(\Gamma(G); x, y) = x^q y^{\sum_{i \in I} t_i}$. -/
theorem greedoidTuttePoly_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (starLoopRootedGraph q I t).greedoidTuttePoly =
      MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ (∑ i ∈ I, t i) := by
  classical
  let E₀ : Finset (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1))) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let E₁ : Finset (Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1))) :=
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint E₀ E₁ := by rw [Finset.disjoint_left]; simp [E₀, E₁]
  have hedge : (starLoopRootedGraph q I t).edgeFinset = E₀ ∪ E₁ := by
    ext (i | p) <;> simp [E₀, E₁]
  have hcard₀ : E₀.card = q := by simp [E₀]
  have hcard₁ : E₁.card = ∑ i ∈ I, t i := by
    rw [Finset.card_map, Finset.card_univ, card_sigma_loop]
  rw [greedoidTuttePoly_eq_sum, hedge, sum_powerset_union_disjoint hdisj,
    fullGreedoidRank_starLoopRootedGraph]
  have hcongr :
      ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset,
          (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
              (q - (starLoopRootedGraph q I t).greedoidRank (A ∪ B)) *
            (MvPolynomial.X 1 - 1) ^
              ((A ∪ B).card - (starLoopRootedGraph q I t).greedoidRank (A ∪ B)) =
        ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset,
          (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (E₀.card - A.card) *
            (MvPolynomial.X 1 - 1) ^ B.card := by
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    have hA' := Finset.mem_powerset.mp hA; have hB' := Finset.mem_powerset.mp hB
    have hfilt : (A ∪ B).filter (·.isLeft) = A := by
      ext (i | p)
      · simp [show Sum.inl i ∉ B from fun hm ↦ by simpa [E₁] using hB' hm]
      · simp [show Sum.inr p ∉ A from fun hm ↦ by simpa [E₀] using hA' hm]
    rw [greedoidRank_starLoopRootedGraph, hfilt,
      Finset.card_union_of_disjoint (Disjoint.mono hA' hB' hdisj),
      Nat.add_sub_cancel_left, hcard₀]
  rw [hcongr, ← Finset.sum_mul_sum, sum_powerset_sub_one_pow_card_sub,
    sum_powerset_sub_one_pow_card, hcard₀, hcard₁]

/-- The $x$-order of the greedoid Tutte polynomial of `starLoopRootedGraph q I t` equals `q`. -/
theorem ordX_greedoidTuttePoly_starLoopRootedGraph (q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    ordX (starLoopRootedGraph q I t).greedoidTuttePoly = q := by
  rw [greedoidTuttePoly_starLoopRootedGraph,
    ordX_mul (pow_ne_zero q (MvPolynomial.X_ne_zero 0))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)),
    ordX_X_zero_pow, ordX_X_one_pow, add_zero]

/-- For `i ∈ I`, vertex `some i` in `starLoopRootedGraph q I t` has degree `1 + 2 * t i` because
each of its `t i` loops contributes `2` to `Graph.degree`. -/
theorem degree_starLoopRootedGraph_some_of_mem {q : ℕ} {I : Finset (Fin q)} (t : Fin q → ℕ)
    {i : Fin q} (hi : i ∈ I) :
    (starLoopRootedGraph q I t).graph.degree (some i) = 1 + 2 * t i := by
  rw [starLoopRootedGraph, degree_mkFullGraph]
  let L : Finset (Fin q ⊕ (Σ r : {r // r ∈ I}, Fin (t r.1))) :=
    ((Finset.univ : Finset (Σ r : {r // r ∈ I}, Fin (t r.1))).filter fun p ↦ i = p.1.1).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have h1 : (Finset.univ.filter fun e ↦ some i = (starLoopEnds q I t e).1) = L := by
    ext (k | p) <;> simp [L]
  have h2 : (Finset.univ.filter fun e ↦ some i = (starLoopEnds q I t e).2) =
      insert (Sum.inl i) L := by ext (k | p) <;> simp [L, eq_comm]
  rw [h1, h2, Finset.card_insert_of_notMem (by simp [L]), Finset.card_map,
    card_filter_sigma_eq_of_mem t hi]; omega

/-- For `i ∉ I`, vertex `some i` in `starLoopRootedGraph q I t` is a leaf of degree `1`. -/
theorem degree_starLoopRootedGraph_some_of_notMem {q : ℕ} {I : Finset (Fin q)} (t : Fin q → ℕ)
    {i : Fin q} (hi : i ∉ I) :
    (starLoopRootedGraph q I t).graph.degree (some i) = 1 := by
  rw [starLoopRootedGraph, degree_mkFullGraph]
  have h1 : (Finset.univ.filter fun e ↦ some i = (starLoopEnds q I t e).1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro (k | ⟨⟨r, hr⟩, _⟩) _; · simp
    · simp only [starLoopEnds_inr, Option.some.injEq]; rintro rfl; exact hi hr
  have h2 : (Finset.univ.filter fun e ↦ some i = (starLoopEnds q I t e).2) = {Sum.inl i} := by
    ext (k | ⟨⟨r, hr⟩, _⟩); · simp [eq_comm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, starLoopEnds_inr,
        Option.some.injEq, Finset.mem_singleton, reduceCtorEq, iff_false]; rintro rfl; exact hi hr
  rw [h1, h2, Finset.card_empty, Finset.card_singleton, zero_add]

/-- When `1 ≤ t i` for every `i ∈ I`, the root-adjacent leaf set of `starLoopRootedGraph q I t`
consists precisely of `some i` for `i ∉ I`. -/
theorem rootLeafSet_starLoopRootedGraph {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (ht : ∀ i ∈ I, 1 ≤ t i) :
    (starLoopRootedGraph q I t).rootLeafSet = {v | ∃ i : Fin q, i ∉ I ∧ v = some i} := by
  ext v; rw [(starLoopRootedGraph q I t).mem_rootLeafSet_iff, starLoopRootedGraph_root]
  rcases v with _ | i; · simp
  · have hadj : (starLoopRootedGraph q I t).graph.Adj none (some i) := ⟨Sum.inl i, by simp⟩
    by_cases hi : i ∈ I
    · have hdeg := degree_starLoopRootedGraph_some_of_mem t hi; have hge := ht i hi
      exact ⟨fun ⟨_, _, hdeg1⟩ ↦ by rw [hdeg] at hdeg1; omega,
        fun ⟨j, hj, hjeq⟩ ↦ by injection hjeq with hji; exact (hj (hji.symm ▸ hi)).elim⟩
    · simp [hadj, degree_starLoopRootedGraph_some_of_notMem t hi, hi]

/-- When `1 ≤ t i` for every `i ∈ I`, `starLoopRootedGraph q I t` has `q - I.card` root-adjacent
leaves. -/
theorem rootLeafCount_starLoopRootedGraph {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (ht : ∀ i ∈ I, 1 ≤ t i) :
    (starLoopRootedGraph q I t).rootLeafCount = q - I.card := by
  rw [(starLoopRootedGraph q I t).rootLeafCount_def, rootLeafSet_starLoopRootedGraph ht]
  let F : Finset (Option (Fin q)) := (Finset.univ \ I).map ⟨Option.some, Option.some_injective _⟩
  have hset : {v : Option (Fin q) | ∃ i : Fin q, i ∉ I ∧ v = some i} = (F : Set _) := by
    ext v; simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    dsimp; simp [eq_comm]
  rw [hset, Set.ncard_coe_finset, Finset.card_map]
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  simp only [Finset.card_univ, Fintype.card_fin] at hadd; omega

/-- Strict inequality $\ell_r(G) < \mathrm{ord}_x T(\Gamma(G); x, y)$ for the star-with-loops
multigraph family whenever `1 ≤ q`, `I.Nonempty`, and `∀ i ∈ I, 1 ≤ t i`. -/
theorem starLoopRootedGraph_rootLeafCount_lt_ordX {q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hq : 1 ≤ q) (hI : I.Nonempty) (ht : ∀ i ∈ I, 1 ≤ t i) :
    (starLoopRootedGraph q I t).rootLeafCount <
      ordX (starLoopRootedGraph q I t).greedoidTuttePoly := by
  rw [rootLeafCount_starLoopRootedGraph ht, ordX_greedoidTuttePoly_starLoopRootedGraph]
  exact Nat.sub_lt hq hI.card_pos

/-- Every member of the star-with-loops multigraph family violates
`RootedGraph.RootLeafOrderIdentity`. -/
theorem not_rootLeafOrderIdentity_starLoopRootedGraph {q : ℕ} {I : Finset (Fin q)}
    {t : Fin q → ℕ} (hq : 1 ≤ q) (hI : I.Nonempty) (ht : ∀ i ∈ I, 1 ≤ t i) :
    ¬ (starLoopRootedGraph q I t).RootLeafOrderIdentity := by
  rw [(starLoopRootedGraph q I t).rootLeafOrderIdentity_iff]
  exact ne_of_gt (starLoopRootedGraph_rootLeafCount_lt_ordX hq hI ht)

end StarLoopFamily

/-! ### Part 3: Path-and-Star-with-Loops Parametric Multigraph Family -/

section PathLoopFamily

/-- Vertex type of the path-and-star-with-loops rooted multigraph family: the distinguished root
`root` ($= v_2$), star neighbors `star i` ($= w_1, \dots, w_q$ with $w_1 = v_1$), and forward path
vertices `path k` ($= v_3, \dots, v_n$ for $0 \le k < n - 2$). -/
inductive PathLoopVert (n q : ℕ) : Type
  | root : PathLoopVert n q
  | star (i : Fin q) : PathLoopVert n q
  | path (k : Fin (n - 2)) : PathLoopVert n q
  deriving DecidableEq

/-- Edge type of the path-and-star-with-loops rooted multigraph family: forward path edges
`pathEdge k` ($e_2, \dots, e_{n-1}$), root-to-star edges `starEdge i` ($f_1, \dots, f_q$), and
loops `loopEdge i j` ($C_1^{ij}$) at `PathLoopVert.star i.1` for `i ∈ I`. -/
inductive PathLoopEdge (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) : Type
  | pathEdge (k : Fin (n - 2)) : PathLoopEdge n q I t
  | starEdge (i : Fin q) : PathLoopEdge n q I t
  | loopEdge (i : {i // i ∈ I}) (j : Fin (t i.1)) : PathLoopEdge n q I t

/-- Canonical equivalence decomposing `PathLoopVert n q` into `Unit ⊕ Fin q ⊕ Fin (n - 2)`. -/
def pathLoopVertEquiv (n q : ℕ) : PathLoopVert n q ≃ Unit ⊕ Fin q ⊕ Fin (n - 2) where
  toFun | .root => Sum.inl () | .star i => Sum.inr (Sum.inl i) | .path k => Sum.inr (Sum.inr k)
  invFun | Sum.inl () => .root | Sum.inr (Sum.inl i) => .star i | Sum.inr (Sum.inr k) => .path k
  left_inv := by rintro (_ | i | k) <;> rfl
  right_inv := by rintro (⟨⟩ | i | k) <;> rfl

/-- Finite-type instance on `PathLoopVert n q`. -/
instance instFintypePathLoopVert (n q : ℕ) : Fintype (PathLoopVert n q) :=
  Fintype.ofEquiv _ (pathLoopVertEquiv n q).symm

/-- Canonical equivalence decomposing `PathLoopEdge n q I t` into path, star, and loop edges. -/
def pathLoopEdgeEquiv (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    PathLoopEdge n q I t ≃ Fin (n - 2) ⊕ Fin q ⊕ (Σ i : {i // i ∈ I}, Fin (t i.1)) where
  toFun
    | .pathEdge k => Sum.inl k
    | .starEdge i => Sum.inr (Sum.inl i)
    | .loopEdge i j => Sum.inr (Sum.inr ⟨i, j⟩)
  invFun
    | Sum.inl k => .pathEdge k
    | Sum.inr (Sum.inl i) => .starEdge i
    | Sum.inr (Sum.inr ⟨i, j⟩) => .loopEdge i j
  left_inv := by rintro (k | i | ⟨i, j⟩) <;> rfl
  right_inv := by rintro (k | i | ⟨i, j⟩) <;> rfl

/-- Decidable equality on `PathLoopEdge n q I t`. -/
instance instDecidableEqPathLoopEdge (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    DecidableEq (PathLoopEdge n q I t) := (pathLoopEdgeEquiv n q I t).decidableEq

/-- Finite-type instance on `PathLoopEdge n q I t`. -/
instance instFintypePathLoopEdge (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Fintype (PathLoopEdge n q I t) := Fintype.ofEquiv _ (pathLoopEdgeEquiv n q I t).symm

/-- Left endpoint of `PathLoopEdge.pathEdge k`: `PathLoopVert.root` when `k.1 = 0`, and
`PathLoopVert.path ⟨k.1 - 1, _⟩` when `0 < k.1`. -/
def pathEdgeLeft {n q : ℕ} (k : Fin (n - 2)) : PathLoopVert n q :=
  if k.1 = 0 then .root else .path ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

/-- Unfolding characterization of `pathEdgeLeft`. -/
theorem pathEdgeLeft_def {n q : ℕ} (k : Fin (n - 2)) :
    pathEdgeLeft (q := q) k =
      if k.1 = 0 then .root else .path ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ := by
  rw [pathEdgeLeft]

/-- Value of `pathEdgeLeft k` when `k.1 = 0`. -/
@[simp] theorem pathEdgeLeft_of_val_eq_zero {n q : ℕ} {k : Fin (n - 2)} (hk : k.1 = 0) :
    pathEdgeLeft (q := q) k = .root := by
  rw [pathEdgeLeft_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Value of `pathEdgeLeft ⟨m + 1, hm⟩` on successor indices. -/
@[simp] theorem pathEdgeLeft_succ {n q m : ℕ} (hm : m + 1 < n - 2) :
    pathEdgeLeft (n := n) (q := q) ⟨m + 1, hm⟩ = .path ⟨m, by omega⟩ := by
  rw [pathEdgeLeft_def]; simp

private def pathLoopEnds (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    PathLoopEdge n q I t → PathLoopVert n q × PathLoopVert n q
  | .pathEdge k => (pathEdgeLeft k, .path k)
  | .starEdge i => (.root, .star i)
  | .loopEdge i _ => (.star i.1, .star i.1)

@[simp] private theorem pathLoopEnds_pathEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (k : Fin (n - 2)) : pathLoopEnds n q I t (.pathEdge k) = (pathEdgeLeft k, .path k) := rfl
@[simp] private theorem pathLoopEnds_starEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : Fin q) : pathLoopEnds n q I t (.starEdge i) = (.root, .star i) := rfl
@[simp] private theorem pathLoopEnds_loopEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : {i // i ∈ I}) (j : Fin (t i.1)) :
    pathLoopEnds n q I t (.loopEdge i j) = (.star i.1, .star i.1) := rfl

/-- The path-and-star-with-loops rooted multigraph on `PathLoopVert n q` and
`PathLoopEdge n q I t`, rooted at `PathLoopVert.root`. -/
def pathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    RootedGraph (PathLoopVert n q) (PathLoopEdge n q I t) where
  graph := mkFullGraph (pathLoopEnds n q I t)
  root := PathLoopVert.root
  root_mem := mem_univ PathLoopVert.root

/-- Root projection for `pathLoopRootedGraph`. -/
@[simp] theorem pathLoopRootedGraph_root (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).root = PathLoopVert.root := by rw [pathLoopRootedGraph]

/-- Vertex-set characterization for `pathLoopRootedGraph`. -/
@[simp] theorem vertexSet_pathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    V((pathLoopRootedGraph n q I t).graph) = Set.univ := by
  rw [pathLoopRootedGraph, vertexSet_mkFullGraph]

/-- Edge-set characterization for `pathLoopRootedGraph`. -/
@[simp] theorem edgeSet_pathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    E((pathLoopRootedGraph n q I t).graph) = Set.univ := by
  rw [pathLoopRootedGraph, edgeSet_mkFullGraph]

/-- Incidence relation for `PathLoopEdge.pathEdge k` in `pathLoopRootedGraph`. -/
@[simp] theorem pathLoopRootedGraph_isLink_pathEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (k : Fin (n - 2)) (x y : PathLoopVert n q) :
    (pathLoopRootedGraph n q I t).graph.IsLink (.pathEdge k) x y ↔
      (x = pathEdgeLeft k ∧ y = .path k) ∨ (x = .path k ∧ y = pathEdgeLeft k) := by
  rw [pathLoopRootedGraph, mkFullGraph_isLink, pathLoopEnds_pathEdge]

/-- Incidence relation for `PathLoopEdge.starEdge i` in `pathLoopRootedGraph`. -/
@[simp] theorem pathLoopRootedGraph_isLink_starEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : Fin q) (x y : PathLoopVert n q) :
    (pathLoopRootedGraph n q I t).graph.IsLink (.starEdge i) x y ↔
      (x = .root ∧ y = .star i) ∨ (x = .star i ∧ y = .root) := by
  rw [pathLoopRootedGraph, mkFullGraph_isLink, pathLoopEnds_starEdge]

/-- Incidence relation for `PathLoopEdge.loopEdge i j` in `pathLoopRootedGraph`. -/
@[simp] theorem pathLoopRootedGraph_isLink_loopEdge {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (i : {i // i ∈ I}) (j : Fin (t i.1)) (x y : PathLoopVert n q) :
    (pathLoopRootedGraph n q I t).graph.IsLink (.loopEdge i j) x y ↔
      x = .star i.1 ∧ y = .star i.1 := by
  rw [pathLoopRootedGraph, mkFullGraph_isLink, pathLoopEnds_loopEdge, or_self]

/-- Finite vertex-set instance for `pathLoopRootedGraph`. -/
instance instFiniteVertexSetPathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Finite V((pathLoopRootedGraph n q I t).graph) := by
  rw [vertexSet_pathLoopRootedGraph]; infer_instance

/-- Finite edge-set instance for `pathLoopRootedGraph`. -/
instance instFiniteEdgeSetPathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    Finite E((pathLoopRootedGraph n q I t).graph) := by
  rw [edgeSet_pathLoopRootedGraph]; infer_instance

/-- Every `pathLoopRootedGraph n q I t` is connected. -/
theorem pathLoopRootedGraph_connected (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).graph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  let G := (pathLoopRootedGraph n q I t).graph
  have hr : PathLoopVert.root ∈ V(G) := by simp [G]
  have hpath : ∀ (m : ℕ) (hm : m < n - 2), G.Reachable .root (.path ⟨m, hm⟩) := by
    intro m; induction m with
    | zero =>
      intro hm
      exact ((pathLoopRootedGraph_isLink_pathEdge ⟨0, hm⟩ .root _).mpr
        (Or.inl ⟨by simp, rfl⟩)).reachable
    | succ m ih =>
      intro hm
      have hlink :
          G.IsLink (.pathEdge ⟨m + 1, hm⟩) (.path ⟨m, by omega⟩) (.path ⟨m + 1, hm⟩) := by
        simp [G]
      exact (ih (by omega)).trans hlink.reachable
  have hreach : ∀ v : PathLoopVert n q, G.Reachable .root v := by
    rintro (_ | i | ⟨m, hm⟩)
    · exact Graph.Reachable.refl hr
    · exact ((pathLoopRootedGraph_isLink_starEdge i .root _).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    · exact hpath m hm
  exact ⟨⟨.root, hr⟩, fun u v _ _ ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `2 ≤ n`, the vertex set of `pathLoopRootedGraph n q I t` has cardinality `n + q - 1`. -/
theorem ncard_vertexSet_pathLoopRootedGraph {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (I : Finset (Fin q))
    (t : Fin q → ℕ) :
    V((pathLoopRootedGraph n q I t).graph).ncard = n + q - 1 := by
  rw [vertexSet_pathLoopRootedGraph, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_congr (pathLoopVertEquiv n q), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]; omega

/-- The edge set of `pathLoopRootedGraph n q I t` has cardinality `(n - 2) + q + ∑ i ∈ I, t i`. -/
theorem ncard_edgeSet_pathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    E((pathLoopRootedGraph n q I t).graph).ncard = (n - 2) + q + ∑ i ∈ I, t i := by
  rw [edgeSet_pathLoopRootedGraph, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_congr (pathLoopEdgeEquiv n q I t), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, card_sigma_loop, Nat.add_assoc]

private def pathSuffixWalk {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ} (hn : 3 ≤ n) :
    (d : ℕ) → (hd : d ≤ n - 3) →
      (pathLoopRootedGraph n q I t).graph.Walk
        (.path ⟨n - 3 - d, by omega⟩) (.path ⟨n - 3, by omega⟩)
  | 0, _ => Graph.Walk.nil
  | d + 1, hd =>
    have hstep :
        (pathLoopRootedGraph n q I t).graph.IsLink (.pathEdge ⟨n - 3 - d, by omega⟩)
          (.path ⟨n - 3 - (d + 1), by omega⟩) (.path ⟨n - 3 - d, by omega⟩) := by
      have hm : n - 3 - d = (n - 3 - (d + 1)) + 1 := by omega
      have hfin : (⟨n - 3 - d, by omega⟩ : Fin (n - 2)) = ⟨(n - 3 - (d + 1)) + 1, by omega⟩ :=
        Fin.ext hm
      rw [hfin, pathLoopRootedGraph_isLink_pathEdge, pathEdgeLeft_succ]; exact Or.inl ⟨rfl, rfl⟩
    Graph.Walk.cons (.pathEdge ⟨n - 3 - d, by omega⟩) hstep (pathSuffixWalk hn d (by omega))

private theorem pathSuffixWalk_length_and_support {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hn : 3 ≤ n) (d : ℕ) (hd : d ≤ n - 3) :
    (pathSuffixWalk (I := I) (t := t) hn d hd).length = d ∧
      (∀ z ∈ (pathSuffixWalk (I := I) (t := t) hn d hd).support,
        ∃ r : Fin (n - 2), n - 3 - d ≤ r.1 ∧ z = .path r) ∧
      (pathSuffixWalk (I := I) (t := t) hn d hd).IsPath := by
  induction d with
  | zero =>
    refine ⟨by simp [pathSuffixWalk], fun z hz ↦ ?_,
      by rw [pathSuffixWalk, Graph.Walk.isPath_def]; simp⟩
    simp only [pathSuffixWalk, Graph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨⟨n - 3 - 0, by omega⟩, le_rfl, hz⟩
  | succ d ih =>
    obtain ⟨hlen, hsupp, hpath⟩ := ih (by omega)
    refine ⟨by simp [pathSuffixWalk, hlen], fun z hz ↦ ?_, ?_⟩
    · simp only [pathSuffixWalk, Graph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨⟨n - 3 - (d + 1), by omega⟩, le_rfl, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := hsupp z hz'; exact ⟨r, by omega, rfl⟩
    · simp only [pathSuffixWalk, Graph.Walk.isPath_cons]
      refine ⟨hpath, fun hmem ↦ ?_⟩
      obtain ⟨r, hr, heq⟩ := hsupp _ hmem; injection heq with hfin
      have hval : n - 3 - (d + 1) = r.1 := congrArg Fin.val hfin; omega

/-- Explicit simple path $P_n$ on $n$ vertices (`length = n - 1`, `support.length = n`) in
`pathLoopRootedGraph n q I t` from `star ⟨0, hq⟩` through `root` and `path 0, ..., path (n - 3)`
whenever `4 ≤ n` and `1 ≤ q`. -/
theorem exists_isPath_length_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hn : 4 ≤ n) (hq : 1 ≤ q) :
    ∃ p : (pathLoopRootedGraph n q I t).graph.Walk (.star ⟨0, hq⟩) (.path ⟨n - 3, by omega⟩),
      p.IsPath ∧ p.length = n - 1 ∧ p.support.length = n ∧ PathLoopVert.root ∈ p.support := by
  have hn3 : 3 ≤ n := by omega
  let zeroIdx : Fin (n - 2) := ⟨0, by omega⟩
  have hcopy : PathLoopVert.path (q := q) ⟨n - 3 - (n - 3), by omega⟩ = .path zeroIdx := by
    congr 1; ext; simp [zeroIdx]
  let wTail := (pathSuffixWalk (I := I) (t := t) hn3 (n - 3) le_rfl).copy hcopy rfl
  obtain ⟨hlen_t, hsupp_t, hpath_t⟩ :=
    pathSuffixWalk_length_and_support (I := I) (t := t) hn3 (n - 3) le_rfl
  have hlink0 :
      (pathLoopRootedGraph n q I t).graph.IsLink (.pathEdge zeroIdx) .root (.path zeroIdx) := by
    simp [zeroIdx]
  let wRoot := Graph.Walk.cons (.pathEdge zeroIdx) hlink0 wTail
  have hroot_notMem : PathLoopVert.root ∉ wTail.support := fun hm ↦ by
    rw [Graph.Walk.support_copy] at hm; obtain ⟨_, -, heq⟩ := hsupp_t _ hm; cases heq
  have hwRoot_path : wRoot.IsPath :=
    (Graph.Walk.isPath_cons _ _ _).mpr ⟨(Graph.Walk.isPath_copy _ _ _).mpr hpath_t, hroot_notMem⟩
  have hlinkStar :
      (pathLoopRootedGraph n q I t).graph.IsLink (.starEdge ⟨0, hq⟩) (.star ⟨0, hq⟩) .root := by
    simp
  let p := Graph.Walk.cons (.starEdge ⟨0, hq⟩) hlinkStar wRoot
  have hstar_notMem : PathLoopVert.star ⟨0, hq⟩ ∉ wRoot.support := by
    simp only [wRoot, Graph.Walk.support_cons, List.mem_cons, reduceCtorEq, false_or]
    intro hm; rw [Graph.Walk.support_copy] at hm; obtain ⟨_, -, heq⟩ := hsupp_t _ hm; cases heq
  have hp_len : p.length = n - 1 := by
    simp only [p, wRoot, wTail, Graph.Walk.length_cons, Graph.Walk.length_copy, hlen_t]; omega
  exact ⟨p, (Graph.Walk.isPath_cons _ _ _).mpr ⟨hwRoot_path, hstar_notMem⟩, hp_len,
    by rw [p.length_support, hp_len]; omega, by simp [p, wRoot]⟩

/-- Number of root-to-star edges `PathLoopEdge.starEdge i` belonging to `S`. -/
def starCount {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) : ℕ :=
  (Finset.univ.filter fun i : Fin q ↦ PathLoopEdge.starEdge i ∈ S).card

/-- Unfolding characterization of `starCount`. -/
theorem starCount_def {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) :
    starCount S = (Finset.univ.filter fun i : Fin q ↦ PathLoopEdge.starEdge i ∈ S).card := by
  rw [starCount]

/-- Maximum consecutive path-prefix length $\lambda(S) \in \{0, \dots, n - 2\}$ such that every
edge `PathLoopEdge.pathEdge k` with `k.1 < j` belongs to `S`. -/
def pathPrefixLen {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) : ℕ :=
  ((Finset.range (n - 2 + 1)).filter fun j ↦
    ∀ k : Fin (n - 2), k.1 < j → PathLoopEdge.pathEdge k ∈ S).max' ⟨0, by simp⟩

/-- Unfolding characterization of `pathPrefixLen`. -/
theorem pathPrefixLen_def {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) :
    pathPrefixLen S =
      ((Finset.range (n - 2 + 1)).filter fun j ↦
        ∀ k : Fin (n - 2), k.1 < j → PathLoopEdge.pathEdge k ∈ S).max' ⟨0, by simp⟩ := by
  rw [pathPrefixLen]

/-- Upper bound `pathPrefixLen S ≤ n - 2`. -/
theorem pathPrefixLen_le {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) : pathPrefixLen S ≤ n - 2 := by
  rw [pathPrefixLen_def]
  have hmem := Finset.max'_mem
    ((Finset.range (n - 2 + 1)).filter fun j ↦
      ∀ k : Fin (n - 2), k.1 < j → PathLoopEdge.pathEdge k ∈ S) ⟨0, by simp⟩
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; omega

/-- Every path edge `pathEdge k` with `k.1 < pathPrefixLen S` belongs to `S`. -/
theorem mem_of_lt_pathPrefixLen {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    {S : Finset (PathLoopEdge n q I t)} {k : Fin (n - 2)} (hk : k.1 < pathPrefixLen S) :
    PathLoopEdge.pathEdge k ∈ S := by
  have hmem := Finset.max'_mem
    ((Finset.range (n - 2 + 1)).filter fun j ↦
      ∀ r : Fin (n - 2), r.1 < j → PathLoopEdge.pathEdge r ∈ S) ⟨0, by simp⟩
  rw [← pathPrefixLen_def] at hmem; exact (Finset.mem_filter.mp hmem).2 k hk

/-- Galois characterization of `j ≤ pathPrefixLen S` for `j ≤ n - 2`. -/
theorem le_pathPrefixLen_iff {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    {S : Finset (PathLoopEdge n q I t)} {j : ℕ} (hj : j ≤ n - 2) :
    j ≤ pathPrefixLen S ↔ ∀ k : Fin (n - 2), k.1 < j → PathLoopEdge.pathEdge k ∈ S :=
  ⟨fun h _ hk ↦ mem_of_lt_pathPrefixLen (hk.trans_le h), fun hall ↦ by
    rw [pathPrefixLen_def]
    exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)⟩

/-- Whenever `pathPrefixLen S < n - 2`, the next path edge `pathEdge ⟨pathPrefixLen S, h⟩` is
absent from `S`. -/
theorem notMem_pathEdge_pathPrefixLen {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    {S : Finset (PathLoopEdge n q I t)} (h : pathPrefixLen S < n - 2) :
    PathLoopEdge.pathEdge ⟨pathPrefixLen S, h⟩ ∉ S := fun hm ↦ by
  have hle : pathPrefixLen S + 1 ≤ pathPrefixLen S :=
    (le_pathPrefixLen_iff (by omega)).mpr fun k hk ↦
      (Nat.lt_succ_iff_lt_or_eq.mp hk).elim mem_of_lt_pathPrefixLen fun heq ↦ by
        rwa [show k = ⟨pathPrefixLen S, h⟩ from Fin.ext heq]
  omega

/-- `pathPrefixLen S` depends only on which `pathEdge` elements lie in `S`. -/
theorem pathPrefixLen_congr {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    {S₁ S₂ : Finset (PathLoopEdge n q I t)}
    (h : ∀ k : Fin (n - 2), PathLoopEdge.pathEdge k ∈ S₁ ↔ PathLoopEdge.pathEdge k ∈ S₂) :
    pathPrefixLen S₁ = pathPrefixLen S₂ := by simp only [pathPrefixLen_def, h]

private theorem mem_vertexSet_rootComp_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)}
    {t : Fin q → ℕ} (S : Finset (PathLoopEdge n q I t)) (v : PathLoopVert n q) :
    v ∈ V((pathLoopRootedGraph n q I t).rootComp (S : Set _)) ↔
      v = .root ∨ (∃ i : Fin q, PathLoopEdge.starEdge i ∈ S ∧ v = .star i) ∨
        (∃ k : Fin (n - 2), k.1 < pathPrefixLen S ∧ v = .path k) := by
  let G := pathLoopRootedGraph n q I t
  let P : PathLoopVert n q → Prop := fun x ↦
    x = .root ∨ (∃ i : Fin q, PathLoopEdge.starEdge i ∈ S ∧ x = .star i) ∨
      (∃ k : Fin (n - 2), k.1 < pathPrefixLen S ∧ x = .path k)
  rw [G.mem_vertexSet_rootComp_iff, pathLoopRootedGraph_root]
  change (G.graph.restrict (S : Set _)).Reachable .root v ↔ P v
  constructor
  · intro hr; obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    suffices hwalk : ∀ {x y}, (G.graph.restrict (S : Set _)).Walk x y → P x → P y from
      hwalk w (Or.inl rfl)
    intro x y p hx; induction p with
    | nil => exact hx
    | @cons a b c e he _ ih =>
      apply ih; rw [Graph.restrict_isLink] at he; rcases he with ⟨heS, hlink⟩
      rw [Finset.mem_coe] at heS
      rcases e with k | i | ⟨i, j⟩
      · rw [pathLoopRootedGraph_isLink_pathEdge] at hlink
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · rw [pathEdgeLeft_of_val_eq_zero hk0] at hlink
          have h1 : 1 ≤ pathPrefixLen S := (le_pathPrefixLen_iff (by have := k.2; omega)).mpr
            fun r hr ↦ by rwa [show r = k from Fin.ext (by omega)]
          rcases hlink with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
          · exact Or.inl rfl
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
          have hmk_lt : m + 1 < n - 2 := by have := k.2; omega
          have hmk : k = ⟨m + 1, hmk_lt⟩ := Fin.ext hm_eq
          rw [hmk, pathEdgeLeft_succ] at hlink
          rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hx with h | ⟨_, _, h⟩ | ⟨r, hr, h⟩; · cases h
            · cases h
            · injection h with hr_eq
              have hval : m = r.1 := congrArg Fin.val hr_eq
              have hne : pathPrefixLen S ≠ m + 1 := fun heq ↦ by
                have hp_lt : pathPrefixLen S < n - 2 := by omega
                have hfeq : (⟨pathPrefixLen S, hp_lt⟩ : Fin (n - 2)) = k :=
                  Fin.ext (by simp [heq, hm_eq])
                exact notMem_pathEdge_pathPrefixLen hp_lt (hfeq.symm ▸ heS)
              refine Or.inr (Or.inr ⟨⟨m + 1, hmk_lt⟩, ?_, rfl⟩); simp only; omega
          · rcases hx with h | ⟨_, _, h⟩ | ⟨r, hr, h⟩; · cases h
            · cases h
            · injection h with hr_eq
              have hval : m + 1 = r.1 := congrArg Fin.val hr_eq
              refine Or.inr (Or.inr ⟨⟨m, by omega⟩, ?_, rfl⟩); simp only; omega
      · rw [pathLoopRootedGraph_isLink_starEdge] at hlink
        rcases hlink with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨i, heS, rfl⟩)
        · exact Or.inl rfl
      · rw [pathLoopRootedGraph_isLink_loopEdge] at hlink; rcases hlink with ⟨rfl, rfl⟩; exact hx
  · have hpath_reach : ∀ (m : ℕ) (hm : m < pathPrefixLen S),
        (G.graph.restrict (S : Set _)).Reachable .root
          (.path ⟨m, hm.trans_le (pathPrefixLen_le S)⟩) := by
      intro m; induction m with
      | zero =>
        intro hm
        have hlink : (G.graph.restrict (S : Set _)).IsLink
            (.pathEdge ⟨0, hm.trans_le (pathPrefixLen_le S)⟩) .root
            (.path ⟨0, hm.trans_le (pathPrefixLen_le S)⟩) :=
          (Graph.restrict_isLink _ _ _ _ _).mpr ⟨mem_of_lt_pathPrefixLen hm, by simp [G]⟩
        exact hlink.reachable
      | succ m ih =>
        intro hm; have hm' : m < pathPrefixLen S := by omega
        have hlink : (G.graph.restrict (S : Set _)).IsLink
            (.pathEdge ⟨m + 1, hm.trans_le (pathPrefixLen_le S)⟩)
            (.path ⟨m, hm'.trans_le (pathPrefixLen_le S)⟩)
            (.path ⟨m + 1, hm.trans_le (pathPrefixLen_le S)⟩) :=
          (Graph.restrict_isLink _ _ _ _ _).mpr ⟨mem_of_lt_pathPrefixLen hm, by simp [G]⟩
        exact (ih hm').trans hlink.reachable
    rintro (rfl | ⟨i, hiS, rfl⟩ | ⟨⟨m, _⟩, hm, rfl⟩)
    · exact Graph.Reachable.refl (by simp [G])
    · have hlink : (G.graph.restrict (S : Set _)).IsLink (.starEdge i) .root (.star i) :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨hiS, by simp [G]⟩
      exact hlink.reachable
    · exact hpath_reach m hm

/-- Rank formula for `pathLoopRootedGraph`: for every edge subset `S`,
$\rho_{\Gamma(G)}(S) = \mathrm{starCount}(S) + \lambda(S)$. -/
theorem greedoidRank_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (S : Finset (PathLoopEdge n q I t)) :
    (pathLoopRootedGraph n q I t).greedoidRank S = starCount S + pathPrefixLen S := by
  rw [(pathLoopRootedGraph n q I t).greedoidRank_eq_ncard_vertexSet_rootComp_sub_one]
  let W_star : Finset (PathLoopVert n q) :=
    (Finset.univ.filter fun i : Fin q ↦ PathLoopEdge.starEdge i ∈ S).map
      ⟨PathLoopVert.star, fun ⦃_ _⦄ h ↦ by injection h⟩
  let W_path : Finset (PathLoopVert n q) :=
    (Finset.univ.filter fun k : Fin (n - 2) ↦ k.1 < pathPrefixLen S).map
      ⟨PathLoopVert.path, fun ⦃_ _⦄ h ↦ by injection h⟩
  let W : Finset (PathLoopVert n q) := insert .root (W_star ∪ W_path)
  have hVW :
      V((pathLoopRootedGraph n q I t).rootComp (S : Set _)) = (W : Set (PathLoopVert n q)) := by
    ext v; rw [mem_vertexSet_rootComp_pathLoopRootedGraph]
    simp only [W, W_star, W_path, Finset.coe_insert, mem_insert_iff, Finset.coe_union, mem_union,
      Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr_right (or_congr
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm))
  have hdisj : Disjoint W_star W_path := by rw [Finset.disjoint_left]; simp [W_star, W_path]
  have hcard_star : W_star.card = starCount S := by simp [W_star, starCount_def]
  have hcard_path : W_path.card = pathPrefixLen S := by
    rw [Finset.card_map, card_fin_filter_lt (pathPrefixLen_le S)]
  rw [hVW, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [W_star, W_path]),
    Finset.card_union_of_disjoint hdisj, hcard_star, hcard_path]; omega

/-- For `2 ≤ n`, the full greedoid rank of `pathLoopRootedGraph n q I t` equals `n + q - 2`. -/
theorem fullGreedoidRank_pathLoopRootedGraph {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (I : Finset (Fin q))
    (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).fullGreedoidRank = n + q - 2 := by
  rw [(pathLoopRootedGraph n q I t).fullGreedoidRank_eq_ncard_vertexSet_sub_one
      (pathLoopRootedGraph_connected n q I t), ncard_vertexSet_pathLoopRootedGraph hn]; omega

private theorem fullGreedoidRank_pathLoopRootedGraph_eq_add (n q : ℕ) (I : Finset (Fin q))
    (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).fullGreedoidRank = q + (n - 2) := by
  rw [(pathLoopRootedGraph n q I t).fullGreedoidRank_eq_ncard_vertexSet_sub_one
      (pathLoopRootedGraph_connected n q I t), vertexSet_pathLoopRootedGraph, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_congr (pathLoopVertEquiv n q), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]; omega

/-- Path rank-generating polynomial
$R_m(x, y) = 1 + \sum_{h = 1}^m (x - 1)^h y^{h - 1} \in \mathbb{Z}[x, y]$. -/
noncomputable def pathTailPoly (m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  1 + ∑ h ∈ Finset.Icc 1 m, (MvPolynomial.X 0 - 1) ^ h * MvPolynomial.X 1 ^ (h - 1)

/-- Unfolding characterization of `pathTailPoly`. -/
theorem pathTailPoly_def (m : ℕ) :
    pathTailPoly m =
      1 + ∑ h ∈ Finset.Icc 1 m, (MvPolynomial.X 0 - 1) ^ h * MvPolynomial.X 1 ^ (h - 1) := by
  rw [pathTailPoly]

private def finPrefixLen {m : ℕ} (D : Finset (Fin m)) : ℕ :=
  ((Finset.range (m + 1)).filter fun j ↦ ∀ k : Fin m, k.1 < j → k ∈ D).max' ⟨0, by simp⟩

private theorem finPrefixLen_eq_zero_of_zero_notMem {m : ℕ} {D : Finset (Fin (m + 1))}
    (h0 : (0 : Fin (m + 1)) ∉ D) : finPrefixLen D = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.max'_le _ _ 0 fun j hj ↦ ?_)
  rcases Finset.mem_filter.mp hj with ⟨_, hall⟩
  by_contra hpos; exact h0 (hall 0 (by simp only [Fin.val_zero]; omega))

private theorem finPrefixLen_insert_zero_map_succ {m : ℕ} (D' : Finset (Fin m)) :
    finPrefixLen (insert (0 : Fin (m + 1)) (D'.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
      finPrefixLen D' + 1 := by
  let D : Finset (Fin (m + 1)) :=
    insert (0 : Fin (m + 1)) (D'.map ⟨Fin.succ, Fin.succ_injective _⟩)
  change finPrefixLen D = finPrefixLen D' + 1
  have hpred : ∀ j : ℕ,
      (∀ k : Fin (m + 1), k.1 < j + 1 → k ∈ D) ↔ (∀ r : Fin m, r.1 < j → r ∈ D') := fun j ↦
    ⟨fun hall r hr ↦ by
      have hmem := hall r.succ (Nat.succ_lt_succ hr)
      simp only [D, Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map] at hmem
      rcases hmem with ⟨a, ha, heq⟩; exact Fin.succ_injective _ heq ▸ ha,
     fun hall k hk ↦ by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · exact Finset.mem_insert_self _ _
      · simp only [Fin.val_succ] at hk
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, hall r (by omega), rfl⟩)⟩
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) ?_
  · rcases Finset.mem_filter.mp hj with ⟨hjr, hall⟩; rw [Finset.mem_range] at hjr
    rcases Nat.eq_zero_or_pos j with rfl | hjpos; · omega
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hj'_le : j' ≤ finPrefixLen D' := Finset.le_max' _ j'
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hpred j').mp hall⟩)
      omega
  · have hmem' := Finset.max'_mem
      ((Finset.range (m + 1)).filter fun j ↦ ∀ r : Fin m, r.1 < j → r ∈ D') ⟨0, by simp⟩
    change finPrefixLen D' ∈ _ at hmem'; rcases Finset.mem_filter.mp hmem' with ⟨hjr, hall⟩
    rw [Finset.mem_range] at hjr
    exact Finset.le_max' _ (finPrefixLen D' + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hpred _).mpr hall⟩)

private theorem sum_fin_powerset_eq_pathTailPoly (m : ℕ) :
    ∑ D ∈ (Finset.univ : Finset (Fin m)).powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (m - finPrefixLen D) *
          (MvPolynomial.X 1 - 1) ^ (D.card - finPrefixLen D) = pathTailPoly m := by
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := by ext k; exact Fin.elim0 k
    rw [huniv, Finset.powerset_empty, Finset.sum_singleton, pathTailPoly_def,
      show (Finset.Icc 1 0 : Finset ℕ) = ∅ by simp]; simp [finPrefixLen]
  | succ m ih =>
    let S_tail : Finset (Fin (m + 1)) :=
      (Finset.univ : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective _⟩
    have h0_notMem : (0 : Fin (m + 1)) ∉ S_tail := by simp [S_tail]
    have huniv : (Finset.univ : Finset (Fin (m + 1))) = insert 0 S_tail := by
      ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · simp [S_tail]
      · simp only [Finset.mem_univ, Finset.mem_insert, Fin.succ_ne_zero, false_or, S_tail,
          Finset.mem_map, true_and, true_iff]; exact ⟨r, rfl⟩
    rw [huniv, sum_powerset_insert h0_notMem]
    have hno0 : ∑ D ∈ S_tail.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (m + 1 - finPrefixLen D) *
          (MvPolynomial.X 1 - 1) ^ (D.card - finPrefixLen D) =
        (MvPolynomial.X 0 - 1) ^ (m + 1) * MvPolynomial.X 1 ^ m := by
      have hzero : ∑ D ∈ S_tail.powerset,
          (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (m + 1 - finPrefixLen D) *
            (MvPolynomial.X 1 - 1) ^ (D.card - finPrefixLen D) =
          (MvPolynomial.X 0 - 1) ^ (m + 1) *
            ∑ D ∈ S_tail.powerset, (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ) ^ D.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD ↦ ?_
        rw [finPrefixLen_eq_zero_of_zero_notMem fun hm ↦ h0_notMem (Finset.mem_powerset.mp hD hm),
          Nat.sub_zero, Nat.sub_zero]
      rw [hzero, sum_powerset_sub_one_pow_card, show S_tail.card = m by simp [S_tail]]
    have hwith0 : ∑ D ∈ S_tail.powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (m + 1 - finPrefixLen (insert 0 D)) *
          (MvPolynomial.X 1 - 1) ^ ((insert 0 D).card - finPrefixLen (insert 0 D)) =
        pathTailPoly m := by
      rw [sum_powerset_map (Finset.univ : Finset (Fin m)) ⟨Fin.succ, Fin.succ_injective _⟩, ← ih]
      refine Finset.sum_congr rfl fun D' _ ↦ ?_
      rw [finPrefixLen_insert_zero_map_succ, Finset.card_insert_of_notMem (by simp),
        Finset.card_map, Nat.add_sub_add_right, Nat.add_sub_add_right]
    have hicc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hno0, hwith0, pathTailPoly_def (m + 1), hicc, Finset.sum_insert (by simp),
      Nat.add_sub_cancel, pathTailPoly_def m]; ring

/-- Path rank-generating identity
$\sum_{A \subseteq E_0} (x - 1)^{n - 2 - \lambda(A)} (y - 1)^{|A| - \lambda(A)} = R_{n-2}$. -/
theorem pathTailPoly_eq_sum_pathEdge_powerset (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    ∑ A ∈ ((Finset.univ : Finset (Fin (n - 2))).map
        ⟨PathLoopEdge.pathEdge (q := q) (I := I) (t := t),
          fun ⦃_ _⦄ h ↦ by injection h⟩).powerset,
        (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ ((n - 2) - pathPrefixLen A) *
          (MvPolynomial.X 1 - 1) ^ (A.card - pathPrefixLen A) = pathTailPoly (n - 2) := by
  let emb : Fin (n - 2) ↪ PathLoopEdge n q I t :=
    ⟨PathLoopEdge.pathEdge, fun ⦃_ _⦄ h ↦ by injection h⟩
  rw [sum_powerset_map (Finset.univ : Finset (Fin (n - 2))) emb,
    ← sum_fin_powerset_eq_pathTailPoly (n - 2)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hpref : pathPrefixLen (D.map emb) = finPrefixLen D := by
    rw [pathPrefixLen_def, finPrefixLen]; congr 2; ext j; simp only [Finset.mem_map]
    exact forall_congr' fun k ↦ imp_congr_right fun _ ↦
      ⟨fun ⟨a, ha, heq⟩ ↦ by injection heq with h; exact h ▸ ha, fun hk ↦ ⟨k, hk, rfl⟩⟩
  rw [hpref, Finset.card_map]

/-- Greedoid Tutte polynomial of `pathLoopRootedGraph n q I t`:
$T(\Gamma(G); x, y) = x^q y^{\sum_{i \in I} t_i} R_{n-2}(x, y)$. -/
theorem greedoidTuttePoly_pathLoopRootedGraph (n q : ℕ) (I : Finset (Fin q)) (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).greedoidTuttePoly =
      MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ (∑ i ∈ I, t i) * pathTailPoly (n - 2) := by
  classical
  let emb₀ : Fin (n - 2) ↪ PathLoopEdge n q I t :=
    ⟨PathLoopEdge.pathEdge, fun ⦃_ _⦄ h ↦ by injection h⟩
  let emb₁ : Fin q ↪ PathLoopEdge n q I t :=
    ⟨PathLoopEdge.starEdge, fun ⦃_ _⦄ h ↦ by injection h⟩
  let emb₂ : (Σ i : {i // i ∈ I}, Fin (t i.1)) ↪ PathLoopEdge n q I t :=
    ⟨fun p ↦ PathLoopEdge.loopEdge p.1 p.2,
      fun ⦃p₁ p₂⦄ h ↦ by rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; cases h; rfl⟩
  let E₀ := (Finset.univ : Finset (Fin (n - 2))).map emb₀
  let E₁ := (Finset.univ : Finset (Fin q)).map emb₁
  let E₂ := (Finset.univ : Finset (Σ i : {i // i ∈ I}, Fin (t i.1))).map emb₂
  have hdisj₀₁ : Disjoint E₀ E₁ := by rw [Finset.disjoint_left]; simp [E₀, E₁, emb₀, emb₁]
  have hdisj₀₂ : Disjoint E₀ E₂ := by rw [Finset.disjoint_left]; simp [E₀, E₂, emb₀, emb₂]
  have hdisj₁₂ : Disjoint E₁ E₂ := by rw [Finset.disjoint_left]; simp [E₁, E₂, emb₁, emb₂]
  have hdisj₀₁_₂ : Disjoint (E₀ ∪ E₁) E₂ := Finset.disjoint_union_left.mpr ⟨hdisj₀₂, hdisj₁₂⟩
  have hedge : (pathLoopRootedGraph n q I t).edgeFinset = (E₀ ∪ E₁) ∪ E₂ := by
    ext e; simp only [RootedGraph.mem_edgeFinset, edgeSet_pathLoopRootedGraph, mem_univ,
      Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, true_iff, E₀, E₁, E₂]
    dsimp [emb₀, emb₁, emb₂]
    rcases e with k | i | ⟨i, j⟩
    · exact Or.inl (Or.inl ⟨k, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨⟨i, j⟩, rfl⟩
  have hcard₁ : E₁.card = q := by simp [E₁]
  have hcard₂ : E₂.card = ∑ i ∈ I, t i := by
    rw [Finset.card_map, Finset.card_univ, card_sigma_loop]
  let f₀ : Finset (PathLoopEdge n q I t) → MvPolynomial (Fin 2) ℤ := fun A ↦
    (MvPolynomial.X 0 - 1) ^ ((n - 2) - pathPrefixLen A) *
      (MvPolynomial.X 1 - 1) ^ (A.card - pathPrefixLen A)
  let f₁ : Finset (PathLoopEdge n q I t) → MvPolynomial (Fin 2) ℤ := fun B ↦
    (MvPolynomial.X 0 - 1) ^ (E₁.card - B.card)
  let f₂ : Finset (PathLoopEdge n q I t) → MvPolynomial (Fin 2) ℤ := fun C ↦
    (MvPolynomial.X 1 - 1) ^ C.card
  rw [greedoidTuttePoly_eq_sum, hedge, sum_powerset_union_disjoint hdisj₀₁_₂,
    sum_powerset_union_disjoint hdisj₀₁, fullGreedoidRank_pathLoopRootedGraph_eq_add]
  have hsplit :
      ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset, ∑ C ∈ E₂.powerset,
          (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
              (q + (n - 2) - (pathLoopRootedGraph n q I t).greedoidRank (A ∪ B ∪ C)) *
            (MvPolynomial.X 1 - 1) ^
              ((A ∪ B ∪ C).card - (pathLoopRootedGraph n q I t).greedoidRank (A ∪ B ∪ C)) =
        ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset, ∑ C ∈ E₂.powerset, (f₁ B * f₂ C) * f₀ A := by
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦
      Finset.sum_congr rfl fun C hC ↦ ?_
    have hA' := Finset.mem_powerset.mp hA; have hB' := Finset.mem_powerset.mp hB
    have hC' := Finset.mem_powerset.mp hC
    have hcard_union : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
      rw [Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.union_subset_union hA' hB') hC' hdisj₀₁_₂),
        Finset.card_union_of_disjoint (Disjoint.mono hA' hB' hdisj₀₁)]
    have hstar : starCount (A ∪ B ∪ C) = B.card := by
      have hmapB :
          (Finset.univ.filter fun i : Fin q ↦ PathLoopEdge.starEdge i ∈ A ∪ B ∪ C).map emb₁ = B :=
        by
        ext e; constructor
        · intro hm; rcases Finset.mem_map.mp hm with ⟨i, hi, rfl⟩
          have hi' : emb₁ i ∈ A ∪ B ∪ C := (Finset.mem_filter.mp hi).2
          have hnotA : emb₁ i ∉ A := fun h ↦ by simpa [E₀, emb₀, emb₁] using hA' h
          have hnotC : emb₁ i ∉ C := fun h ↦ by simpa [E₂, emb₂, emb₁] using hC' h
          simpa [hnotA, hnotC] using hi'
        · intro heB; rcases Finset.mem_map.mp (hB' heB) with ⟨i, _, rfl⟩
          exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            Finset.mem_union_left C (Finset.mem_union_right A heB)⟩, rfl⟩
      rw [starCount_def, ← Finset.card_map emb₁, hmapB]
    have hpref : pathPrefixLen (A ∪ B ∪ C) = pathPrefixLen A :=
      pathPrefixLen_congr fun k ↦ by
        simp [show PathLoopEdge.pathEdge k ∉ B from fun h ↦ by simpa [E₁, emb₁] using hB' h,
          show PathLoopEdge.pathEdge k ∉ C from fun h ↦ by simpa [E₂, emb₂] using hC' h]
    have hpref_le_card : pathPrefixLen A ≤ A.card := by
      let P := (Finset.univ.filter fun k : Fin (n - 2) ↦ k.1 < pathPrefixLen A).map emb₀
      have hPA : P ⊆ A := fun e he ↦ by
        rcases Finset.mem_map.mp he with ⟨k, hk, rfl⟩
        exact mem_of_lt_pathPrefixLen (Finset.mem_filter.mp hk).2
      have hPcard : P.card = pathPrefixLen A := by
        rw [Finset.card_map, card_fin_filter_lt (pathPrefixLen_le A)]
      have hle := Finset.card_le_card hPA; omega
    have hB_le := Finset.card_le_card hB'; have hpref_le_n := pathPrefixLen_le A
    rw [greedoidRank_pathLoopRootedGraph, hstar, hpref, hcard_union,
      show q + (n - 2) - (B.card + pathPrefixLen A) =
        (E₁.card - B.card) + ((n - 2) - pathPrefixLen A) by omega,
      show A.card + B.card + C.card - (B.card + pathPrefixLen A) =
        C.card + (A.card - pathPrefixLen A) by omega,
      pow_add, pow_add]
    dsimp only [f₀, f₁, f₂]; ring
  have hfactor :
      ∑ A ∈ E₀.powerset, ∑ B ∈ E₁.powerset, ∑ C ∈ E₂.powerset, (f₁ B * f₂ C) * f₀ A =
        ((∑ B ∈ E₁.powerset, f₁ B) * ∑ C ∈ E₂.powerset, f₂ C) * ∑ A ∈ E₀.powerset, f₀ A := by
    calc
      _ = ∑ A ∈ E₀.powerset, (((∑ B ∈ E₁.powerset, f₁ B) * ∑ C ∈ E₂.powerset, f₂ C) * f₀ A) :=
        Finset.sum_congr rfl fun A _ ↦ by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun B _ ↦ (Finset.sum_mul _ _ _).symm
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hsplit, hfactor]
  dsimp only [f₀, f₁, f₂]
  rw [sum_powerset_sub_one_pow_card_sub, sum_powerset_sub_one_pow_card, hcard₁, hcard₂,
    pathTailPoly_eq_sum_pathEdge_powerset]

/-- For `2 ≤ m` (corresponding to `4 ≤ n` via `m = n - 2`), the $Y^1$-coefficient of
$R_m(0, Y) = \mathrm{evalXZero}(\mathrm{pathTailPoly}\ m)$ equals `1`. -/
theorem coeff_one_evalXZero_pathTailPoly {m : ℕ} (hm : 2 ≤ m) :
    (evalXZero (pathTailPoly m)).coeff 1 = 1 := by
  have hc1 : (1 : Polynomial ℤ).coeff 1 = 0 := by rw [Polynomial.coeff_one]; norm_num
  have hterm : ∀ h : ℕ,
      (evalXZero ((MvPolynomial.X 0 - 1) ^ h * MvPolynomial.X 1 ^ (h - 1))).coeff 1 =
        if 1 = h - 1 then (-1 : ℤ) ^ h else 0 := fun h ↦ by
    have hC : (-1 : Polynomial ℤ) ^ h = Polynomial.C ((-1 : ℤ) ^ h) := by
      rw [map_pow, map_neg, map_one]
    rw [evalXZero_mul, evalXZero_pow, evalXZero_sub, evalXZero_X_zero, evalXZero_one,
      evalXZero_pow, evalXZero_X_one, zero_sub, hC, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_boole]
  rw [pathTailPoly_def, evalXZero_add, evalXZero_one, evalXZero_sum, Polynomial.coeff_add, hc1,
    zero_add, coeff_finset_sum, Finset.sum_eq_single 2]
  · rw [hterm 2]; norm_num
  · intro h hh hne; have hh1 := (Finset.mem_Icc.mp hh).1
    rw [hterm h, ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)]
  · exact fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, hm⟩)).elim

/-- For `2 ≤ m`, $R_m(0, Y) = \mathrm{evalXZero}(\mathrm{pathTailPoly}\ m)$ is nonzero. -/
theorem evalXZero_pathTailPoly_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    evalXZero (pathTailPoly m) ≠ 0 := fun h0 ↦ by
  have hc := coeff_one_evalXZero_pathTailPoly hm; rw [h0, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

/-- For `2 ≤ m`, `pathTailPoly m` is nonzero and has $x$-order `0`. -/
theorem ordX_pathTailPoly {m : ℕ} (hm : 2 ≤ m) : ordX (pathTailPoly m) = 0 :=
  (ordX_eq_zero_iff fun h0 ↦ evalXZero_pathTailPoly_ne_zero hm (by rw [h0, evalXZero_zero])).mpr
    (evalXZero_pathTailPoly_ne_zero hm)

/-- For `4 ≤ n`, the $x$-order of the greedoid Tutte polynomial of `pathLoopRootedGraph n q I t`
equals `q`. -/
theorem ordX_greedoidTuttePoly_pathLoopRootedGraph {n : ℕ} (hn : 4 ≤ n) (q : ℕ)
    (I : Finset (Fin q)) (t : Fin q → ℕ) :
    ordX (pathLoopRootedGraph n q I t).greedoidTuttePoly = q := by
  have hm : 2 ≤ n - 2 := by omega
  have htail_ne : pathTailPoly (n - 2) ≠ 0 := fun h0 ↦
    evalXZero_pathTailPoly_ne_zero hm (by rw [h0, evalXZero_zero])
  have hX0_ne : (MvPolynomial.X 0 ^ q : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
    pow_ne_zero q (MvPolynomial.X_ne_zero 0)
  have hX1_ne : (MvPolynomial.X 1 ^ (∑ i ∈ I, t i) : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero 1)
  rw [greedoidTuttePoly_pathLoopRootedGraph, ordX_mul (mul_ne_zero hX0_ne hX1_ne) htail_ne,
    ordX_mul hX0_ne hX1_ne, ordX_X_zero_pow, ordX_X_one_pow, ordX_pathTailPoly hm, add_zero,
    add_zero]

private theorem pathEdgeLeft_ne_star {n q : ℕ} (k : Fin (n - 2)) (i : Fin q) :
    pathEdgeLeft (q := q) k ≠ .star i := by rw [pathEdgeLeft_def]; split_ifs <;> simp

/-- For `i ∈ I`, vertex `PathLoopVert.star i` in `pathLoopRootedGraph n q I t` has degree
`1 + 2 * t i`. -/
theorem degree_pathLoopRootedGraph_star_of_mem {n q : ℕ} {I : Finset (Fin q)} (t : Fin q → ℕ)
    {i : Fin q} (hi : i ∈ I) :
    (pathLoopRootedGraph n q I t).graph.degree (.star i) = 1 + 2 * t i := by
  rw [pathLoopRootedGraph, degree_mkFullGraph]
  let embL : (Σ r : {r // r ∈ I}, Fin (t r.1)) ↪ PathLoopEdge n q I t :=
    ⟨fun p ↦ PathLoopEdge.loopEdge p.1 p.2,
      fun ⦃p₁ p₂⦄ h ↦ by rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; cases h; rfl⟩
  let L := ((Finset.univ : Finset (Σ r : {r // r ∈ I}, Fin (t r.1))).filter
    fun p ↦ i = p.1.1).map embL
  have h1 :
      (Finset.univ.filter fun e ↦ PathLoopVert.star i = (pathLoopEnds n q I t e).1) = L := by
    ext (k | r | ⟨r, j⟩)
    · simp [L, embL, (pathEdgeLeft_ne_star k i).symm]
    · simp [L, embL]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathLoopEnds_loopEdge,
        PathLoopVert.star.injEq, Finset.mem_map, L]; dsimp [embL]
      exact ⟨fun hir ↦ ⟨⟨r, j⟩, hir, rfl⟩, fun ⟨⟨_, _⟩, hir', heq⟩ ↦ by cases heq; exact hir'⟩
  have h2 : (Finset.univ.filter fun e ↦ PathLoopVert.star i = (pathLoopEnds n q I t e).2) =
      insert (.starEdge i) L := by
    ext (k | r | ⟨r, j⟩)
    · simp [L, embL]
    · simp [L, embL, eq_comm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathLoopEnds_loopEdge,
        PathLoopVert.star.injEq, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_map, L]
      dsimp [embL]
      exact ⟨fun hir ↦ ⟨⟨r, j⟩, hir, rfl⟩, fun ⟨⟨_, _⟩, hir', heq⟩ ↦ by cases heq; exact hir'⟩
  rw [h1, h2, Finset.card_insert_of_notMem (by simp [L, embL]), Finset.card_map,
    card_filter_sigma_eq_of_mem t hi]; omega

/-- For `i ∉ I`, vertex `PathLoopVert.star i` in `pathLoopRootedGraph n q I t` has degree `1`. -/
theorem degree_pathLoopRootedGraph_star_of_notMem {n q : ℕ} {I : Finset (Fin q)} (t : Fin q → ℕ)
    {i : Fin q} (hi : i ∉ I) :
    (pathLoopRootedGraph n q I t).graph.degree (.star i) = 1 := by
  rw [pathLoopRootedGraph, degree_mkFullGraph]
  have h1 :
      (Finset.univ.filter fun e ↦ PathLoopVert.star i = (pathLoopEnds n q I t e).1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro (k | r | ⟨⟨r, hr⟩, _⟩) _
    · exact (pathEdgeLeft_ne_star k i).symm
    · simp
    · simp only [pathLoopEnds_loopEdge, PathLoopVert.star.injEq]; rintro rfl; exact hi hr
  have h2 : (Finset.univ.filter fun e ↦ PathLoopVert.star i = (pathLoopEnds n q I t e).2) =
      {PathLoopEdge.starEdge i} := by
    ext (k | r | ⟨⟨r, hr⟩, _⟩); · simp
    · simp [eq_comm]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathLoopEnds_loopEdge,
        PathLoopVert.star.injEq, Finset.mem_singleton, reduceCtorEq, iff_false]
      rintro rfl; exact hi hr
  rw [h1, h2, Finset.card_empty, Finset.card_singleton, zero_add]

/-- For `3 ≤ n` (in particular `4 ≤ n`), the terminal path vertex `path ⟨n - 3, _⟩` ($= v_n$) has
degree `1`. -/
theorem degree_pathLoopRootedGraph_path_last {n q : ℕ} (hn : 3 ≤ n) (I : Finset (Fin q))
    (t : Fin q → ℕ) :
    (pathLoopRootedGraph n q I t).graph.degree (.path ⟨n - 3, by omega⟩) = 1 := by
  let kLast : Fin (n - 2) := ⟨n - 3, by omega⟩
  change (pathLoopRootedGraph n q I t).graph.degree (.path kLast) = 1
  rw [pathLoopRootedGraph, degree_mkFullGraph]
  have h1 : (Finset.univ.filter fun e ↦ PathLoopVert.path kLast = (pathLoopEnds n q I t e).1) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro (k | r | ⟨r, _⟩) _
    · simp only [pathLoopEnds_pathEdge, pathEdgeLeft_def]; split_ifs with hk0; · simp
      · intro heq; injection heq with hfin
        have hval := congrArg Fin.val hfin; simp only [kLast] at hval; have := k.2; omega
    · simp
    · simp
  have h2 : (Finset.univ.filter fun e ↦ PathLoopVert.path kLast = (pathLoopEnds n q I t e).2) =
      {PathLoopEdge.pathEdge kLast} := by ext (k | r | ⟨r, _⟩) <;> simp [eq_comm]
  rw [h1, h2, Finset.card_empty, Finset.card_singleton, zero_add]

/-- For `4 ≤ n`, the terminal path leaf `path ⟨n - 3, _⟩` ($= v_n$) is not adjacent to `root`. -/
theorem not_adj_root_path_last_pathLoopRootedGraph {n q : ℕ} (hn : 4 ≤ n) (I : Finset (Fin q))
    (t : Fin q → ℕ) :
    ¬ (pathLoopRootedGraph n q I t).graph.Adj .root (.path ⟨n - 3, by omega⟩) := by
  rintro ⟨e, hlink⟩; rcases e with k | r | ⟨r, j⟩
  · rw [pathLoopRootedGraph_isLink_pathEdge] at hlink
    rcases hlink with ⟨hleft, hright⟩ | ⟨hleft, _⟩
    · injection hright with hk; have hk_val : n - 3 = k.1 := congrArg Fin.val hk
      rw [pathEdgeLeft_def] at hleft; split_ifs at hleft with hk0; omega
    · cases hleft
  · rw [pathLoopRootedGraph_isLink_starEdge] at hlink
    rcases hlink with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  · rw [pathLoopRootedGraph_isLink_loopEdge] at hlink; cases hlink.1

/-- Every intermediate path vertex `path k` with `k.1 < n - 3` has degree `2` in
`pathLoopRootedGraph n q I t`. -/
theorem degree_pathLoopRootedGraph_path_of_lt {n q : ℕ} (I : Finset (Fin q)) (t : Fin q → ℕ)
    {k : Fin (n - 2)} (hk : k.1 < n - 3) :
    (pathLoopRootedGraph n q I t).graph.degree (.path k) = 2 := by
  rw [pathLoopRootedGraph, degree_mkFullGraph]
  let kNext : Fin (n - 2) := ⟨k.1 + 1, by omega⟩
  have h1 : (Finset.univ.filter fun e ↦ PathLoopVert.path k = (pathLoopEnds n q I t e).1) =
      {PathLoopEdge.pathEdge kNext} := by
    ext (m | r | ⟨r, _⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathLoopEnds_pathEdge,
        Finset.mem_singleton, PathLoopEdge.pathEdge.injEq]
      refine ⟨fun hleft ↦ ?_, fun h ↦ by subst h; simp [kNext]⟩
      rw [pathEdgeLeft_def] at hleft; split_ifs at hleft with hm0
      injection hleft with hfin; have hval := congrArg Fin.val hfin
      simp only at hval; exact Fin.ext (by simp only [kNext]; omega)
    · simp
    · simp
  have h2 : (Finset.univ.filter fun e ↦ PathLoopVert.path k = (pathLoopEnds n q I t e).2) =
      {PathLoopEdge.pathEdge k} := by ext (m | r | ⟨r, _⟩) <;> simp [eq_comm]
  rw [h1, h2, Finset.card_singleton, Finset.card_singleton]

/-- For `4 ≤ n` and `∀ i ∈ I, 1 ≤ t i`, the root-adjacent leaf set of
`pathLoopRootedGraph n q I t` equals `{v | ∃ i : Fin q, i ∉ I ∧ v = .star i}`. -/
theorem rootLeafSet_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hn : 4 ≤ n) (ht : ∀ i ∈ I, 1 ≤ t i) :
    (pathLoopRootedGraph n q I t).rootLeafSet = {v | ∃ i : Fin q, i ∉ I ∧ v = .star i} := by
  ext v; rw [(pathLoopRootedGraph n q I t).mem_rootLeafSet_iff, pathLoopRootedGraph_root]
  rcases v with _ | i | k; · simp
  · have hadj : (pathLoopRootedGraph n q I t).graph.Adj .root (.star i) := ⟨.starEdge i, by simp⟩
    by_cases hi : i ∈ I
    · have hdeg := degree_pathLoopRootedGraph_star_of_mem (n := n) t hi; have hge := ht i hi
      exact ⟨fun ⟨_, _, hdeg1⟩ ↦ by rw [hdeg] at hdeg1; omega,
        fun ⟨j, hj, hjeq⟩ ↦ by injection hjeq with hji; exact (hj (hji.symm ▸ hi)).elim⟩
    · simp [hadj, degree_pathLoopRootedGraph_star_of_notMem (n := n) t hi, hi]
  · refine ⟨fun ⟨_, hadj, hdeg1⟩ ↦ ?_, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
    by_cases hk : k.1 < n - 3
    · rw [degree_pathLoopRootedGraph_path_of_lt I t hk] at hdeg1; omega
    · have hk2 := k.2; have hlast : k = ⟨n - 3, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hlast] at hadj; exact (not_adj_root_path_last_pathLoopRootedGraph hn I t hadj).elim

/-- For `4 ≤ n` and `∀ i ∈ I, 1 ≤ t i`, `pathLoopRootedGraph n q I t` has `q - I.card`
root-adjacent leaves. -/
theorem rootLeafCount_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hn : 4 ≤ n) (ht : ∀ i ∈ I, 1 ≤ t i) :
    (pathLoopRootedGraph n q I t).rootLeafCount = q - I.card := by
  rw [(pathLoopRootedGraph n q I t).rootLeafCount_def, rootLeafSet_pathLoopRootedGraph hn ht]
  let F : Finset (PathLoopVert n q) :=
    (Finset.univ \ I).map ⟨PathLoopVert.star, fun ⦃_ _⦄ h ↦ by injection h⟩
  have hset : {v : PathLoopVert n q | ∃ i : Fin q, i ∉ I ∧ v = .star i} = (F : Set _) := by
    ext v; simp only [F, Finset.mem_coe, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  rw [hset, Set.ncard_coe_finset, Finset.card_map]
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  simp only [Finset.card_univ, Fintype.card_fin] at hadd; omega

/-- Strict inequality $\ell_r(G) < \mathrm{ord}_x T(\Gamma(G); x, y)$ for the
path-and-star-with-loops multigraph family whenever `4 ≤ n`, `1 ≤ q`, `I.Nonempty`, and
`∀ i ∈ I, 1 ≤ t i`. -/
theorem pathLoopRootedGraph_rootLeafCount_lt_ordX {n q : ℕ} {I : Finset (Fin q)} {t : Fin q → ℕ}
    (hn : 4 ≤ n) (hq : 1 ≤ q) (hI : I.Nonempty) (ht : ∀ i ∈ I, 1 ≤ t i) :
    (pathLoopRootedGraph n q I t).rootLeafCount <
      ordX (pathLoopRootedGraph n q I t).greedoidTuttePoly := by
  rw [rootLeafCount_pathLoopRootedGraph hn ht, ordX_greedoidTuttePoly_pathLoopRootedGraph hn]
  exact Nat.sub_lt hq hI.card_pos

/-- Every member of the path-and-star-with-loops multigraph family (`4 ≤ n`, `1 ≤ q`,
`I.Nonempty`, `∀ i ∈ I, 1 ≤ t i`) violates `RootedGraph.RootLeafOrderIdentity`. -/
theorem not_rootLeafOrderIdentity_pathLoopRootedGraph {n q : ℕ} {I : Finset (Fin q)}
    {t : Fin q → ℕ} (hn : 4 ≤ n) (hq : 1 ≤ q) (hI : I.Nonempty) (ht : ∀ i ∈ I, 1 ≤ t i) :
    ¬ (pathLoopRootedGraph n q I t).RootLeafOrderIdentity := by
  rw [(pathLoopRootedGraph n q I t).rootLeafOrderIdentity_iff]
  exact ne_of_gt (pathLoopRootedGraph_rootLeafCount_lt_ordX hn hq hI ht)

end PathLoopFamily

/-! ### Part 4: Explicit Refutation of the Unrestricted Multigraph Statement -/

section MultigraphRefutation

/-- Minimal connected rooted multigraph ($q = 1$, one spoke edge and one vertex loop) refuting
`RootedGraph.RootLeafOrderIdentity`. -/
theorem exists_connected_multigraph_not_rootLeafOrderIdentity :
    ∃ (G : RootedGraph (Option (Fin 1))
        (Fin 1 ⊕ (Σ _ : {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))}, Fin 1))),
      G.graph.Connected ∧ ¬ G.RootLeafOrderIdentity :=
  ⟨starLoopRootedGraph 1 {0} (fun _ ↦ 1),
    starLoopRootedGraph_connected 1 {0} (fun _ ↦ 1),
    not_rootLeafOrderIdentity_starLoopRootedGraph (le_refl 1) (Finset.singleton_nonempty 0)
      (fun _ _ ↦ le_refl 1)⟩

/-- Minimal path-extension connected rooted multigraph ($n = 4$, $q = 1$, one loop) refuting
`RootedGraph.RootLeafOrderIdentity`. -/
theorem exists_pathLoop_connected_multigraph_not_rootLeafOrderIdentity :
    ∃ (G : RootedGraph (PathLoopVert 4 1) (PathLoopEdge 4 1 {0} (fun _ ↦ 1))),
      G.graph.Connected ∧ ¬ G.RootLeafOrderIdentity :=
  ⟨pathLoopRootedGraph 4 1 {0} (fun _ ↦ 1),
    pathLoopRootedGraph_connected 4 1 {0} (fun _ ↦ 1),
    not_rootLeafOrderIdentity_pathLoopRootedGraph (le_refl 4) (le_refl 1)
      (Finset.singleton_nonempty 0) (fun _ _ ↦ le_refl 1)⟩

/-- The Gordon–McMahon root-leaf $x$-order identity `RootedGraph.RootLeafOrderIdentity` does not
hold universally across finite rooted multigraphs. -/
theorem not_forall_rootLeafOrderIdentity :
    ¬ ∀ (α β : Type) (G : RootedGraph α β) [Finite V(G.graph)] [Finite E(G.graph)],
        G.RootLeafOrderIdentity := by
  intro hall
  obtain ⟨G, -, hnot⟩ := exists_connected_multigraph_not_rootLeafOrderIdentity
  exact hnot (hall _ _ G)

end MultigraphRefutation

end Papers.arxiv_2608_20843
