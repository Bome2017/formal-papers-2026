module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My Hanh Pham, Thanh Vu, "Contractible
   independence complexes of trees", arXiv:2604.10269, https://arxiv.org/abs/2604.10269.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10269.Defs
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Reducibility of Trees to Path Graphs

This module proves Lemma 2.7 (`lem_reducible_trees`) of Pham and Vu,
*Contractible independence complexes of trees* (`arXiv:2604.10269`):
- removing one or finitely many pure branches at a branching point of a tree preserves
  being a tree (`PureBranch.isTree_remove_single`, `PureBranch.isTree_remove_finset`);
- every finite tree with at least one branching point has a branching point admitting at
  least two distinct pure branches (`exists_branchingPoint_two_pureBranches`);
- every finite tree is reducible to a path graph `pathGraph n` for some `n ≥ 1`
  (`lemma_reducible_trees`).
-/

universe u

namespace Papers.arxiv_2604_10269

open SimpleGraph

public section

/-! ### Removing pure branches preserves being a tree -/

private theorem isAcyclic_induce {V : Type u} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (S : Set V) : (G.induce S).IsAcyclic := by
  intro v c hc
  exact hG (c.map (Embedding.induce S).toHom) (hc.map Subtype.val_injective)

/-- Removing any finite family of pure branches at a branching point `u` from a tree `G`
leaves a tree. -/
theorem PureBranch.isTree_remove_finset {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    {u : V} (R : Finset (PureBranch G u)) :
    (G.induce (⋃ P ∈ R, P.tailVerts)ᶜ).IsTree := by
  set S : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  have hNonempty : Nonempty S := by
    refine ⟨⟨u, ?_⟩⟩
    simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro P _ hmem
    rw [PureBranch.mem_tailVerts_iff] at hmem
    exact hmem.2 rfl
  refine ⟨⟨?_,⟩, isAcyclic_induce hG.isAcyclic S⟩
  intro a b
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path a.1 b.1
  have hmem : ∀ x ∈ p.support, x ∈ S := by
    intro x hx
    by_contra hnot
    have hx_in : x ∈ ⋃ P ∈ R, P.tailVerts := by
      simpa only [S, Set.mem_compl_iff, not_not] using hnot
    simp only [Set.mem_iUnion] at hx_in
    rcases hx_in with ⟨P, hPR, hxP⟩
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    have hi_le : i ≤ p.length := by omega
    have hi_get : p.getVert i = p.support[i] := Walk.getVert_eq_support_getElem p hi_le
    rw [← hi_get] at hxP
    have ha_not : a.1 ∉ P.tailVerts := by
      have haS : a.1 ∈ S := a.2
      simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at haS
      exact haS P hPR
    have hb_not : b.1 ∉ P.tailVerts := by
      have hbS : b.1 ∈ S := b.2
      simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hbS
      exact hbS P hPR
    have hleft : ∀ k, k ≤ p.length → p.getVert k ∈ P.tailVerts →
        ∃ j < k, p.getVert j = u := by
      intro k
      induction k with
      | zero =>
        intro _ h0
        rw [Walk.getVert_zero] at h0
        exact absurd h0 ha_not
      | succ m ih =>
        intro hm hmem'
        have hadj : G.Adj (p.getVert (m + 1)) (p.getVert m) :=
          (p.adj_getVert_succ (by omega)).symm
        have hin : p.getVert m ∈ insert u P.tailVerts := by
          by_contra hout
          exact P.not_adj_tailVerts_outside hmem' hout hadj
        rcases Set.mem_insert_iff.mp hin with hu | hP
        · exact ⟨m, Nat.lt_succ_self m, hu⟩
        · obtain ⟨j, hj, hju⟩ := ih (by omega) hP
          exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
    have hright : ∀ d, d ≤ p.length → p.getVert (p.length - d) ∈ P.tailVerts →
        ∃ j, p.length - d < j ∧ j ≤ p.length ∧ p.getVert j = u := by
      intro d
      induction d with
      | zero =>
        intro _ h0
        rw [Nat.sub_zero, Walk.getVert_length] at h0
        exact absurd h0 hb_not
      | succ m ih =>
        intro hm hmem'
        have hidx : p.length - (m + 1) + 1 = p.length - m := by omega
        have hadj : G.Adj (p.getVert (p.length - (m + 1))) (p.getVert (p.length - m)) := by
          have h := p.adj_getVert_succ (show p.length - (m + 1) < p.length by omega)
          rwa [hidx] at h
        have hin : p.getVert (p.length - m) ∈ insert u P.tailVerts := by
          by_contra hout
          exact P.not_adj_tailVerts_outside hmem' hout hadj
        rcases Set.mem_insert_iff.mp hin with hu | hP
        · exact ⟨p.length - m, by omega, Nat.sub_le _ _, hu⟩
        · obtain ⟨j, hj1, hj2, hju⟩ := ih (by omega) hP
          exact ⟨j, by omega, hj2, hju⟩
    obtain ⟨j₁, hj₁_lt, hj₁_u⟩ := hleft i hi_le hxP
    have hsub : p.length - (p.length - i) = i := by omega
    obtain ⟨j₂, hj₂_gt, hj₂_le, hj₂_u⟩ :=
      hright (p.length - i) (Nat.sub_le _ _) (by rwa [hsub])
    have hj₁_le : j₁ ≤ p.length := by omega
    have hget₁ : p.support[j₁]'(by omega) = u := by
      rw [← Walk.getVert_eq_support_getElem p hj₁_le]; exact hj₁_u
    have hget₂ : p.support[j₂]'(by omega) = u := by
      rw [← Walk.getVert_eq_support_getElem p hj₂_le]; exact hj₂_u
    have heq : j₁ = j₂ :=
      (List.Nodup.getElem_inj_iff hp.support_nodup).mp (hget₁.trans hget₂.symm)
    omega
  exact ⟨p.induce S hmem⟩

/-- Removing a single pure branch `P` from a tree `G` leaves a tree. -/
theorem PureBranch.isTree_remove_single {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    {u : V} (P : PureBranch G u) : (G.induce P.tailVertsᶜ).IsTree := by
  have h := PureBranch.isTree_remove_finset hG ({P} : Finset (PureBranch G u))
  have hEq : (⋃ Q ∈ ({P} : Finset (PureBranch G u)), Q.tailVerts)ᶜ = P.tailVertsᶜ := by
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  rwa [hEq] at h

/-! ### Neighbor-set comparison and lifting pure branches across branch removal -/

private theorem neighborSet_induce_compl_eq {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (z : (P.tailVertsᶜ : Set V)) (hz : z.1 ≠ u) :
    Subtype.val '' (G.induce P.tailVertsᶜ).neighborSet z = G.neighborSet z.1 := by
  ext y
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨⟨x, _⟩, hadj, rfl⟩
    exact hadj
  · intro hadj
    have hyS : y ∈ P.tailVertsᶜ := by
      intro hyP
      have hin : z.1 ∈ insert u P.tailVerts := by
        by_contra hout
        exact P.not_adj_tailVerts_outside hyP hout hadj.symm
      rcases Set.mem_insert_iff.mp hin with hu | hP
      · exact hz hu
      · exact z.2 hP
    exact ⟨⟨y, hyS⟩, hadj, rfl⟩

private theorem encard_neighborSet_induce_compl_eq {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (z : (P.tailVertsᶜ : Set V)) (hz : z.1 ≠ u) :
    ((G.induce P.tailVertsᶜ).neighborSet z).encard = (G.neighborSet z.1).encard := by
  rw [← Subtype.val_injective.encard_image, neighborSet_induce_compl_eq P z hz]

private theorem neighborSet_induce_compl_root_eq {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (huS : u ∈ P.tailVertsᶜ) :
    Subtype.val '' (G.induce P.tailVertsᶜ).neighborSet ⟨u, huS⟩ =
      G.neighborSet u \ {P.firstVertex} := by
  ext y
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj]
  constructor
  · rintro ⟨⟨x, hx⟩, hadj, rfl⟩
    refine ⟨hadj, fun h => ?_⟩
    subst h
    exact hx P.firstVertex_mem_tailVerts
  · rintro ⟨hadj, hne⟩
    have hyS : y ∈ P.tailVertsᶜ := fun hyP =>
      P.not_adj_root_of_ne_firstVertex hyP hne hadj
    exact ⟨⟨y, hyS⟩, hadj, rfl⟩

private theorem two_le_encard_neighborSet_root_induce {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (huS : u ∈ P.tailVertsᶜ) :
    2 ≤ ((G.induce P.tailVertsᶜ).neighborSet ⟨u, huS⟩).encard := by
  have hEq := neighborSet_induce_compl_root_eq P huS
  have hmem : P.firstVertex ∈ G.neighborSet u := P.adj_firstVertex
  have hunion : insert P.firstVertex (G.neighborSet u \ {P.firstVertex}) = G.neighborSet u :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hmem)
  have hnotmem : P.firstVertex ∉ G.neighborSet u \ {P.firstVertex} := fun h => h.2 rfl
  have hadd : (G.neighborSet u \ {P.firstVertex}).encard + 1 = (G.neighborSet u).encard := by
    rw [← Set.encard_insert_of_notMem hnotmem, hunion]
  rw [← Subtype.val_injective.encard_image, hEq]
  have hb : (2 : ENat) < (G.neighborSet u).encard := (isBranchingPoint_iff G u).mp P.isBranching
  rw [← hadd] at hb
  by_contra hlt
  push Not at hlt
  have hle1 : (G.neighborSet u \ {P.firstVertex}).encard ≤ 1 :=
    Order.le_of_lt_add_one hlt
  have hle2 : (G.neighborSet u \ {P.firstVertex}).encard + 1 ≤ 2 := by
    calc (G.neighborSet u \ {P.firstVertex}).encard + 1 ≤ 1 + 1 := add_le_add hle1 le_rfl
    _ = 2 := by decide
  exact not_le_of_gt hb hle2

private theorem lift_branch_at_root {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (huS : u ∈ P.tailVertsᶜ)
    {vH : (P.tailVertsᶜ : Set V)} (hv_leaf : IsLeaf (G.induce P.tailVertsᶜ) vH)
    (q : (G.induce P.tailVertsᶜ).Walk ⟨u, huS⟩ vH) (hq : q.IsPath)
    (hdeg : ∀ z ∈ q.support, z ≠ ⟨u, huS⟩ →
      ((G.induce P.tailVertsᶜ).neighborSet z).encard ≤ 2) :
    ∃ P' : PureBranch G u, P' ≠ P := by
  have hv_ne : vH.1 ≠ u := by
    intro h
    have hEq : vH = ⟨u, huS⟩ := Subtype.ext h
    rw [hEq, isLeaf_iff] at hv_leaf
    have hge := two_le_encard_neighborSet_root_induce P huS
    rw [hv_leaf] at hge
    exact absurd hge (by decide)
  have hsupp_map : (q.map (Embedding.induce P.tailVertsᶜ).toHom).support =
      q.support.map Subtype.val :=
    Walk.support_map (Embedding.induce P.tailVertsᶜ).toHom q
  let P' : PureBranch G u :=
    { leaf := vH.1
      walk := q.map (Embedding.induce P.tailVertsᶜ).toHom
      isBranching := P.isBranching
      isLeaf := by
        rw [isLeaf_iff, ← encard_neighborSet_induce_compl_eq P vH hv_ne]
        exact (isLeaf_iff _ _).mp hv_leaf
      isPath := hq.map Subtype.val_injective
      deg_le_two := by
        intro w hw hne
        have hw' : w ∈ q.support.map Subtype.val := hsupp_map ▸ hw
        rw [List.mem_map] at hw'
        rcases hw' with ⟨z, hz, rfl⟩
        have hzne : z ≠ ⟨u, huS⟩ := fun h => hne (congrArg Subtype.val h)
        rw [← encard_neighborSet_induce_compl_eq P z hne]
        exact hdeg z hz hzne }
  refine ⟨P', ?_⟩
  intro hEq
  have hmem : P'.firstVertex ∈ q.support.map Subtype.val :=
    hsupp_map ▸ Walk.getVert_mem_support P'.walk 1
  rw [List.mem_map] at hmem
  rcases hmem with ⟨z, _, hz⟩
  have hnotP : P'.firstVertex ∉ P.tailVerts := by
    rw [← hz]
    exact z.2
  rw [hEq] at hnotP
  exact hnotP P.firstVertex_mem_tailVerts

private theorem lift_branch_away_from_root {V : Type u} {G : SimpleGraph V}
    {u : V} (P : PureBranch G u) (huS : u ∈ P.tailVertsᶜ)
    {w₁ : (P.tailVertsᶜ : Set V)} (hw₁ : w₁ ≠ ⟨u, huS⟩)
    (Q : PureBranch (G.induce P.tailVertsᶜ) w₁)
    (havoid : ⟨u, huS⟩ ∉ Q.walk.support) :
    ∃ Q' : PureBranch G w₁.1, Q'.firstVertex = Q.firstVertex.1 := by
  have hw₁_val : w₁.1 ≠ u := fun h => hw₁ (Subtype.ext h)
  have hleaf_val : Q.leaf.1 ≠ u := by
    intro h
    have hEq : Q.leaf = ⟨u, huS⟩ := Subtype.ext h
    exact havoid (hEq ▸ Walk.end_mem_support Q.walk)
  have hsupp_map : (Q.walk.map (Embedding.induce P.tailVertsᶜ).toHom).support =
      Q.walk.support.map Subtype.val :=
    Walk.support_map (Embedding.induce P.tailVertsᶜ).toHom Q.walk
  let Q' : PureBranch G w₁.1 :=
    { leaf := Q.leaf.1
      walk := Q.walk.map (Embedding.induce P.tailVertsᶜ).toHom
      isBranching := by
        rw [isBranchingPoint_iff, ← encard_neighborSet_induce_compl_eq P w₁ hw₁_val]
        exact (isBranchingPoint_iff _ _).mp Q.isBranching
      isLeaf := by
        rw [isLeaf_iff, ← encard_neighborSet_induce_compl_eq P Q.leaf hleaf_val]
        exact (isLeaf_iff _ _).mp Q.isLeaf
      isPath := Q.isPath.map Subtype.val_injective
      deg_le_two := by
        intro w hw hne
        have hw' : w ∈ Q.walk.support.map Subtype.val := hsupp_map ▸ hw
        rw [List.mem_map] at hw'
        rcases hw' with ⟨z, hz, rfl⟩
        have hzu : z.1 ≠ u := by
          intro h
          have hEq : z = ⟨u, huS⟩ := Subtype.ext h
          exact havoid (hEq ▸ hz)
        have hzw₁ : z ≠ w₁ := fun h => hne (congrArg Subtype.val h)
        rw [← encard_neighborSet_induce_compl_eq P z hzu]
        exact Q.deg_le_two z hz hzw₁ }
  refine ⟨Q', ?_⟩
  exact Walk.getVert_map (Embedding.induce P.tailVertsᶜ).toHom Q.walk 1

private theorem start_not_mem_support_dropUntil {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {a b c : V} {w : G.Walk a b} (hw : w.IsPath)
    (hc : c ∈ w.support) (hne : a ≠ c) :
    a ∉ (w.dropUntil c hc).support := by
  intro ha
  have hspec := Walk.take_spec w hc
  have hnodup := hw.support_nodup
  rw [← hspec, Walk.support_append] at hnodup
  have ha_take : a ∈ (w.takeUntil c hc).support := Walk.start_mem_support _
  have ha_tail : a ∈ (w.dropUntil c hc).support.tail := by
    cases hsupp : (w.dropUntil c hc).support with
    | nil => exact absurd hsupp (Walk.support_ne_nil _)
    | cons x xs =>
      have hx : x = c := by
        have hget := Walk.getVert_eq_support_getElem (w.dropUntil c hc) (Nat.zero_le _)
        simp only [Walk.getVert_zero, hsupp, List.getElem_cons_zero] at hget
        exact hget.symm
      rw [hsupp, List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact absurd hx hne
      · exact hmem
  exact (List.nodup_append.mp hnodup).2.2 a ha_take a ha_tail rfl

private theorem exists_pureBranch_of_leaf_and_branching {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) {v u₀ : V} (hv : IsLeaf G v) (hu₀ : IsBranchingPoint G u₀) :
    ∃ (w : V) (P : PureBranch G w), P.leaf = v := by
  classical
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path v u₀
  have hex : ∃ i, i ≤ p.length ∧ IsBranchingPoint G (p.getVert i) :=
    ⟨p.length, le_refl _, by rwa [Walk.getVert_length]⟩
  let k := Nat.find hex
  have hk_spec : k ≤ p.length ∧ IsBranchingPoint G (p.getVert k) := Nat.find_spec hex
  have hk_min : ∀ i < k, ¬ IsBranchingPoint G (p.getVert i) := by
    intro i hi hbr
    exact Nat.find_min hex hi ⟨by omega, hbr⟩
  let w := p.getVert k
  have hw_mem : w ∈ p.support := Walk.getVert_mem_support p k
  let q := (p.takeUntil w hw_mem).reverse
  have htake_len : (p.takeUntil w hw_mem).length = k := by
    have hspec := Walk.take_spec p hw_mem
    have hle : (p.takeUntil w hw_mem).length ≤ p.length := by
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      omega
    have hget : p.getVert (p.takeUntil w hw_mem).length = w := by
      have h1 : p.getVert (p.takeUntil w hw_mem).length =
          ((p.takeUntil w hw_mem).append (p.dropUntil w hw_mem)).getVert
            (p.takeUntil w hw_mem).length := by rw [hspec]
      rw [h1, Walk.getVert_append]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Walk.getVert_zero]
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have h1 : p.support[(p.takeUntil w hw_mem).length]'(by omega) = w := by
      rw [← Walk.getVert_eq_support_getElem p hle]; exact hget
    have h2 : p.support[k]'(by omega) = w := by
      rw [← Walk.getVert_eq_support_getElem p hk_spec.1]
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp (h1.trans h2.symm)
  refine ⟨w,
    { leaf := v
      walk := q
      isBranching := hk_spec.2
      isLeaf := hv
      isPath := (hp.takeUntil hw_mem).reverse
      deg_le_two := by
        intro x hx hne
        rw [Walk.support_reverse, List.mem_reverse, List.mem_iff_getElem] at hx
        rcases hx with ⟨i, hi, rfl⟩
        have hlen_t : (p.takeUntil w hw_mem).support.length =
            (p.takeUntil w hw_mem).length + 1 := Walk.length_support _
        have hi_le : i ≤ (p.takeUntil w hw_mem).length := by omega
        have hx_eq : (p.takeUntil w hw_mem).getVert i =
            (p.takeUntil w hw_mem).support[i] :=
          Walk.getVert_eq_support_getElem _ hi_le
        have hi_lt : i < k := by
          by_contra hge
          have heq : i = (p.takeUntil w hw_mem).length := by omega
          subst heq
          rw [← hx_eq, Walk.getVert_length] at hne
          exact hne rfl
        have hget_p : p.getVert i = (p.takeUntil w hw_mem).getVert i := by
          have hspec := Walk.take_spec p hw_mem
          have h1 : p.getVert i =
              ((p.takeUntil w hw_mem).append (p.dropUntil w hw_mem)).getVert i := by rw [hspec]
          have hi_lt' : i < (p.takeUntil w hw_mem).length := by omega
          rw [h1, Walk.getVert_append]
          simp only [hi_lt', ↓reduceIte]
        have hnotb : ¬ IsBranchingPoint G (p.getVert i) := hk_min i hi_lt
        rw [isBranchingPoint_iff, not_lt] at hnotb
        rwa [← hx_eq, ← hget_p] }, rfl⟩

/-! ### Existence of a branching point with two pure branches -/

private theorem card_subtype_lt_of_notMem {V : Type u} [Fintype V] (S : Set V)
    [DecidablePred (· ∈ S)] {x : V} (hx : x ∉ S) :
    Fintype.card S < Fintype.card V := by
  have hne_univ : Set.toFinset S ≠ Finset.univ := by
    intro hEq
    have hmem : x ∈ Set.toFinset S := hEq ▸ Finset.mem_univ x
    rw [Set.mem_toFinset] at hmem
    exact hx hmem
  have hlt : (Set.toFinset S).card < (Finset.univ : Finset V).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
  simpa only [Set.toFinset_card, Finset.card_univ] using hlt

private theorem exists_branchingPoint_two_pureBranches_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsTree → (∃ u : V, IsBranchingPoint G u) →
      ∃ (u : V) (P Q : PureBranch G u), P ≠ Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hcard hG hb
    classical
    rcases hb with ⟨u₀, hu₀⟩
    have hNontriv : Nontrivial V := by
      have hpos : (0 : ENat) < (G.neighborSet u₀).encard :=
        lt_trans (by decide : (0 : ENat) < 2) ((isBranchingPoint_iff G u₀).mp hu₀)
      rcases Set.encard_pos.mp hpos with ⟨x, hx⟩
      exact ⟨⟨u₀, x, G.ne_of_adj hx⟩⟩
    obtain ⟨v, _, _, hv_deg, _⟩ := hG.exists_ne_and_degree_eq_one
    have hv_leaf : IsLeaf G v := (isLeaf_iff_degree G v).mpr hv_deg
    obtain ⟨w, P, _⟩ := exists_pureBranch_of_leaf_and_branching hG hv_leaf hu₀
    let S : Set V := P.tailVertsᶜ
    let H : SimpleGraph S := G.induce S
    have hwS : w ∈ S := fun h => (PureBranch.mem_tailVerts_iff P).mp h |>.2 rfl
    let wH : S := ⟨w, hwS⟩
    have hH_tree : H.IsTree := P.isTree_remove_single hG
    have hcard_lt : Fintype.card S < n := by
      rw [← hcard]
      exact card_subtype_lt_of_notMem S (fun h => h P.firstVertex_mem_tailVerts)
    by_cases hHb : ∃ z : S, IsBranchingPoint H z
    · obtain ⟨w₁, Q₁, Q₂, hQne⟩ := ih (Fintype.card S) hcard_lt rfl hH_tree hHb
      by_cases hw₁ : w₁ = wH
      · subst hw₁
        obtain ⟨P', hP'ne⟩ :=
          lift_branch_at_root P hwS Q₁.isLeaf Q₁.walk Q₁.isPath Q₁.deg_le_two
        exact ⟨w, P', P, hP'ne⟩
      · by_cases h1 : wH ∈ Q₁.walk.support
        · let q := Q₁.walk.dropUntil wH h1
          have hw₁_not : w₁ ∉ q.support :=
            start_not_mem_support_dropUntil Q₁.isPath h1 hw₁
          have hdeg_q : ∀ z ∈ q.support, z ≠ wH → (H.neighborSet z).encard ≤ 2 := by
            intro z hz _
            have hzw₁ : z ≠ w₁ := fun h => hw₁_not (h ▸ hz)
            exact Q₁.deg_le_two z (Walk.support_dropUntil_subset_support Q₁.walk h1 hz) hzw₁
          obtain ⟨P', hP'ne⟩ :=
            lift_branch_at_root P hwS Q₁.isLeaf q (Q₁.isPath.dropUntil h1) hdeg_q
          exact ⟨w, P', P, hP'ne⟩
        · by_cases h2 : wH ∈ Q₂.walk.support
          · let q := Q₂.walk.dropUntil wH h2
            have hw₁_not : w₁ ∉ q.support :=
              start_not_mem_support_dropUntil Q₂.isPath h2 hw₁
            have hdeg_q : ∀ z ∈ q.support, z ≠ wH → (H.neighborSet z).encard ≤ 2 := by
              intro z hz _
              have hzw₁ : z ≠ w₁ := fun h => hw₁_not (h ▸ hz)
              exact Q₂.deg_le_two z (Walk.support_dropUntil_subset_support Q₂.walk h2 hz) hzw₁
            obtain ⟨P', hP'ne⟩ :=
              lift_branch_at_root P hwS Q₂.isLeaf q (Q₂.isPath.dropUntil h2) hdeg_q
            exact ⟨w, P', P, hP'ne⟩
          · obtain ⟨Q₁', hQ₁'⟩ := lift_branch_away_from_root P hwS hw₁ Q₁ h1
            obtain ⟨Q₂', hQ₂'⟩ := lift_branch_away_from_root P hwS hw₁ Q₂ h2
            refine ⟨w₁.1, Q₁', Q₂', ?_⟩
            intro hEq
            have hf : Q₁'.firstVertex = Q₂'.firstVertex := congrArg PureBranch.firstVertex hEq
            rw [hQ₁', hQ₂'] at hf
            exact hQne (PureBranch.eq_of_firstVertex_eq (Subtype.ext hf))
    · have hH_nontriv : Nontrivial S := by
        have hge := two_le_encard_neighborSet_root_induce P hwS
        have hpos : (0 : ENat) < (H.neighborSet wH).encard :=
          lt_of_lt_of_le (by decide : (0 : ENat) < 2) hge
        rcases Set.encard_pos.mp hpos with ⟨x, hx⟩
        exact ⟨⟨wH, x, H.ne_of_adj hx⟩⟩
      obtain ⟨vH, _, _, hvH_deg, _⟩ := hH_tree.exists_ne_and_degree_eq_one
      have hvH_leaf : IsLeaf H vH := (isLeaf_iff_degree H vH).mpr hvH_deg
      obtain ⟨q, hq, _⟩ := hH_tree.existsUnique_path wH vH
      have hdeg_q : ∀ z ∈ q.support, z ≠ wH → (H.neighborSet z).encard ≤ 2 := by
        intro z _ _
        have hnotb : ¬ IsBranchingPoint H z := fun h => hHb ⟨z, h⟩
        rw [isBranchingPoint_iff, not_lt] at hnotb
        exact hnotb
      obtain ⟨P', hP'ne⟩ := lift_branch_at_root P hwS hvH_leaf q hq hdeg_q
      exact ⟨w, P', P, hP'ne⟩

/-- Every finite tree with at least one branching point contains a branching point with
at least two distinct pure branches. -/
theorem exists_branchingPoint_two_pureBranches {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTree) (hb : ∃ u : V, IsBranchingPoint G u) :
    ∃ (u : V) (P Q : PureBranch G u), P ≠ Q := by
  have : Fintype V := Fintype.ofFinite V
  exact exists_branchingPoint_two_pureBranches_aux (Fintype.card V) rfl hG hb

/-! ### Lemma 2.7: Every tree is reducible to a path graph -/

private theorem lemma_reducible_trees_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsTree → ∃ m : ℕ, 1 ≤ m ∧ Reducible G (pathGraph m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hcard hG
    classical
    by_cases hb : ∃ u : V, IsBranchingPoint G u
    · obtain ⟨u, P, Q, hne⟩ := exists_branchingPoint_two_pureBranches hG hb
      have hP_lt : P.branchType < 3 := Nat.mod_lt P.length (by decide)
      have hQ_lt : Q.branchType < 3 := Nat.mod_lt Q.length (by decide)
      by_cases hP0 : P.branchType = 0
      · let R : Finset (PureBranch G u) := {P}
        have hm : MoveStep G (⋃ B ∈ R, B.tailVerts)ᶜ
            (decide (Odd (R.filter fun B => B.length % 6 = 3).card)) :=
          MoveStep.type0 u R (Finset.singleton_nonempty P) (by
            intro B hB
            rw [Finset.mem_singleton] at hB
            subst hB
            exact hP0)
        set S : Set V := (⋃ B ∈ R, B.tailVerts)ᶜ
        have hS_tree : (G.induce S).IsTree := PureBranch.isTree_remove_finset hG R
        have hS_card : Fintype.card S < n := by
          rw [← hcard]
          refine card_subtype_lt_of_notMem S (x := P.firstVertex) ?_
          simp only [S, R, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
            Set.mem_compl_iff, not_not]
          exact P.firstVertex_mem_tailVerts
        obtain ⟨m, hm1, hred⟩ := ih (Fintype.card S) hS_card rfl hS_tree
        exact ⟨m, hm1, Reducible.step hm hred⟩
      · by_cases hQ0 : Q.branchType = 0
        · let R : Finset (PureBranch G u) := {Q}
          have hm : MoveStep G (⋃ B ∈ R, B.tailVerts)ᶜ
              (decide (Odd (R.filter fun B => B.length % 6 = 3).card)) :=
            MoveStep.type0 u R (Finset.singleton_nonempty Q) (by
              intro B hB
              rw [Finset.mem_singleton] at hB
              subst hB
              exact hQ0)
          set S : Set V := (⋃ B ∈ R, B.tailVerts)ᶜ
          have hS_tree : (G.induce S).IsTree := PureBranch.isTree_remove_finset hG R
          have hS_card : Fintype.card S < n := by
            rw [← hcard]
            refine card_subtype_lt_of_notMem S (x := Q.firstVertex) ?_
            simp only [S, R, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
              Set.mem_compl_iff, not_not]
            exact Q.firstVertex_mem_tailVerts
          obtain ⟨m, hm1, hred⟩ := ih (Fintype.card S) hS_card rfl hS_tree
          exact ⟨m, hm1, Reducible.step hm hred⟩
        · by_cases hsame : P.branchType = Q.branchType
          · have hc : P.branchType = 1 ∨ P.branchType = 2 := by omega
            have : Finite (PureBranch G u) :=
              Finite.of_injective PureBranch.firstVertex
                (fun _ _ h => PureBranch.eq_of_firstVertex_eq h)
            have : Fintype (PureBranch G u) := Fintype.ofFinite _
            let R : Finset (PureBranch G u) :=
              Finset.univ.filter fun B => B.branchType = P.branchType ∧ B ≠ P
            have hQR : Q ∈ R :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hsame.symm, hne.symm⟩
            have hm : MoveStep G (⋃ B ∈ R, B.tailVerts)ᶜ
                (decide (Odd (R.filter fun B =>
                  if P.branchType = 1 then B.length % 6 = 4 else B.length % 6 = 2).card)) :=
              MoveStep.sameType u P.branchType hc P R ⟨Q, hQR⟩
                (fun h => (Finset.mem_filter.mp h).2.2 rfl) rfl
                (fun B hB => (Finset.mem_filter.mp hB).2.1)
                (fun B hB => by
                  by_cases hBP : B = P
                  · exact Or.inl hBP
                  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB, hBP⟩))
            set S : Set V := (⋃ B ∈ R, B.tailVerts)ᶜ
            have hS_tree : (G.induce S).IsTree := PureBranch.isTree_remove_finset hG R
            have hS_card : Fintype.card S < n := by
              rw [← hcard]
              refine card_subtype_lt_of_notMem S (x := Q.firstVertex) ?_
              simp only [S, Set.mem_compl_iff, Set.mem_iUnion, not_not]
              exact ⟨Q, hQR, Q.firstVertex_mem_tailVerts⟩
            obtain ⟨m, hm1, hred⟩ := ih (Fintype.card S) hS_card rfl hS_tree
            exact ⟨m, hm1, Reducible.step hm hred⟩
          · have hmix : (P.branchType = 1 ∧ Q.branchType = 2) ∨
                (P.branchType = 2 ∧ Q.branchType = 1) := by omega
            rcases hmix with ⟨hP1, hQ2⟩ | ⟨hP2, hQ1⟩
            · have hm := MoveStep.mix12 u P Q hP1 hQ2
              have hiso := PureBranch.iso_pathGraph_union hne
              exact ⟨P.length + Q.length + 1, by omega,
                Reducible.step hm (Reducible.of_iso hiso)⟩
            · have hm := MoveStep.mix12 u Q P hQ1 hP2
              have hiso := PureBranch.iso_pathGraph_union hne.symm
              exact ⟨Q.length + P.length + 1, by omega,
                Reducible.step hm (Reducible.of_iso hiso)⟩
    · have hdeg : ∀ x : V, G.degree x ≤ 2 := by
        intro x
        have hnotb : ¬ IsBranchingPoint G x := fun h => hb ⟨x, h⟩
        rw [isBranchingPoint_iff_degree, not_lt] at hnotb
        exact hnotb
      have hiso : Nonempty (G ≃g pathGraph (Fintype.card V)) :=
        hG.nonempty_iso_pathGraph_of_degree_le_two hdeg
      have : Nonempty V := hG.connected.nonempty
      exact ⟨Fintype.card V, Fintype.card_pos, Reducible.of_iso hiso⟩

/-- **Lemma 2.7** (`lem_reducible_trees`): Every finite tree `G` is reducible to a path graph
`P_n` for some `n ≥ 1`. -/
theorem lemma_reducible_trees {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ n : ℕ, 1 ≤ n ∧ Reducible G (pathGraph n) := by
  have : Fintype V := Fintype.ofFinite V
  exact lemma_reducible_trees_aux (Fintype.card V) rfl hG

end

end Papers.arxiv_2604_10269
