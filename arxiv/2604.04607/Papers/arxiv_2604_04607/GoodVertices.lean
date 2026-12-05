module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.AlmostFullDegree

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Good Vertices and Clique Pairs

Observation 3.4 (`obs_manyCenterEdges_good`) and the first two stages of Lemma 3.5: greedy
selection of `t` disjoint `ℓ`-sets `W_1, ..., W_t` of good vertices (`exists_good_sets`) and
completion of all cross-pair edges `w_i w_j u` at step `m + 3` (`pair_mem_edges_of_good_sets`).

## Main declarations

* `Papers.arxiv_2604_04607.obs_manyCenterEdges_good`: a good vertex admits `c` disjoint
  `(k - 2)`-sets with almost-full link at the next step.
* `Papers.arxiv_2604_04607.exists_good_sets`: greedy extraction of `r` disjoint `ℓ`-sets
  `W_i ⊆ Vgood` linked forward in `H_1`.
* `Papers.arxiv_2604_04607.pair_mem_edges_of_good_sets`: every cross-pair `{w_i, w_j}` with
  `(k - 2)`-extension `u` becomes a hyperedge in `H_{m + 3}`.

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 3, Observation 3.4 (`obs:manycenteredges->good`): `obs_manyCenterEdges_good`.
  - Section 3, Lemma 3.5 (`lem:good+6`), first half (`eq:edgescliqueextension`):
    `exists_good_sets`, `pair_mem_edges_of_good_sets`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

section GoodVertices

/-- **Observation 3.4**: If `v` is `(c, H_m)`-good (with `3 ≤ k` and `c` above the size of a
copy), there exists a family `T` of `c` pairwise disjoint `(k - 2)`-sets not containing `v` such
that each `insert v u` (`u ∈ T`) has link size at least `|V| - c` in `H_{m + 1}`. -/
theorem obs_manyCenterEdges_good {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k c m : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k V)
    (hc : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + (k - 3) < c)
    (hn : Fintype.card U + (Fintype.card U).choose 2 * (k - 2) + c + c * (k - 3) ≤
      Fintype.card V)
    {v : V}
    (hv : IsGoodVertex G k (Nat.le_of_succ_le hk) c
      (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H m) v) :
    ∃ T : Finset (Finset V), #T = c ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ u ∈ T, #u = k - 2 ∧ v ∉ u ∧
        Fintype.card V - c ≤
          #(hyperLink (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H (m + 1))
            (insert v u))) := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  let H_m := bootstrapProcess (kExtension G k hk2) H m
  let H_m1 := bootstrapProcess (kExtension G k hk2) H (m + 1)
  let W₀ : Finset V := Finset.univ.filter fun w : V ↦ ({v, w} : Finset V) ∈ centerEdges G k hk2 H_m
  have hv_card : c ≤ #W₀ := by
    have hv' := isGoodVertex_iff.mp hv
    convert hv'
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hv_card
  have hW_mem : ∀ w ∈ W, ({v, w} : Finset V) ∈ centerEdges G k hk2 H_m := fun w hw ↦
    (Finset.mem_filter.mp (hW_sub hw)).2
  have hv_not_mem_W : v ∉ W := fun hvW ↦ by
    have h2 := card_eq_two_of_mem_centerEdges (hW_mem v hvW)
    simp at h2
  have hcopy : ∀ w : V, w ∈ W →
      ∃ (F_w : MarkedCopy G k hk2 H_m) (e_w : ↥G.edgeFinset),
        e_w.1.toFinset.image F_w.centerVertex = {v, w} := fun w hw ↦ by
    obtain ⟨F_w, hp⟩ := mem_centerEdges_iff_markedCopy.mp (hW_mem w hw)
    obtain ⟨e_w, he_w⟩ := F_w.mem_centerGraph_edgeFinset_iff.mp hp
    refine ⟨F_w, e_w, ?_⟩
    simpa [Finset.map_eq_image] using he_w
  have hw_ne : W.Nonempty := Finset.card_pos.mp (by omega : 0 < #W)
  obtain ⟨w₀, hw₀⟩ := hw_ne
  let F_def : MarkedCopy G k hk2 H_m := (hcopy w₀ hw₀).choose
  let e_def : ↥G.edgeFinset := (hcopy w₀ hw₀).choose_spec.choose
  let F_choice : V → MarkedCopy G k hk2 H_m := fun w ↦
    if hw : w ∈ W then (hcopy w hw).choose else F_def
  let e_choice : V → ↥G.edgeFinset := fun w ↦
    if hw : w ∈ W then (hcopy w hw).choose_spec.choose else e_def
  have he_eq : ∀ w (hw : w ∈ W),
      (e_choice w).1.toFinset.image (F_choice w).centerVertex = {v, w} := fun w hw ↦ by
    simp only [F_choice, e_choice, hw, ↓reduceDIte]
    exact (hcopy w hw).choose_spec.choose_spec
  have hsz : ∀ w ∈ W, #(F_choice w).sub.verts + #W + ∑ _ ∈ W, (k - 3) ≤ Fintype.card V :=
    fun w _ ↦ by
      rw [Finset.sum_const, smul_eq_mul, hW_card]
      have h1 := (F_choice w).card_sub_verts_le
      omega
  obtain ⟨x, hx_mem, hx_disj⟩ := exists_pairwiseDisjoint_finsets_avoid W
    (fun w ↦ (F_choice w).sub.verts) W (fun _ ↦ k - 3) hsz
  let u : V → Finset V := fun w ↦ insert w (x w)
  let T : Finset (Finset V) := W.image u
  have hu_card : ∀ w ∈ W, #(u w) = k - 2 := fun w hw ↦ by
    have hw_not : w ∉ x w := fun h ↦
      Finset.disjoint_left.mp (hx_mem w hw).2.1 h hw
    rw [show u w = insert w (x w) from rfl, Finset.card_insert_of_notMem hw_not,
      (hx_mem w hw).2.2]
    omega
  have hu_disj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (u w₁) (u w₂) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_insert.mp hz₁ with rfl | hzx₁ <;>
        rcases Finset.mem_insert.mp hz₂ with hzw₂ | hzx₂
      · exact hne hzw₂
      · exact Finset.disjoint_left.mp (hx_mem w₂ hw₂).2.1 hzx₂ hw₁
      · exact Finset.disjoint_left.mp (hx_mem w₁ hw₁).2.1 (hzw₂ ▸ hzx₁) hw₂
      · exact Finset.disjoint_left.mp (hx_disj hw₁ hw₂ hne) hzx₁ hzx₂
  have hu_inj : Set.InjOn u W := fun w₁ hw₁ w₂ hw₂ h ↦ by
    by_contra hne
    have hdisj := hu_disj w₁ hw₁ w₂ hw₂ hne
    rw [h, Finset.disjoint_self_iff_empty] at hdisj
    have hcard := hu_card w₂ hw₂
    rw [hdisj, Finset.card_empty] at hcard
    omega
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [show T = W.image u from rfl, Finset.card_image_of_injOn hu_inj, hW_card]
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp hs₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨w₂, hw₂, rfl⟩
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg u h)
    exact hu_disj w₁ hw₁ w₂ hw₂ hw_ne
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    have hv_in_Fw : v ∈ (F_choice w).sub.verts := by
      have hmem : v ∈ ({v, w} : Finset V) := Finset.mem_insert_self v {w}
      rw [← he_eq w hw] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      exact ha ▸ (F_choice w).centerVertex_mem_verts a
    have hw_in_Fw : w ∈ (F_choice w).sub.verts := by
      have hmem : w ∈ ({v, w} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
      rw [← he_eq w hw] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      have hmemF := (F_choice w).centerVertex_mem_verts a
      rwa [ha] at hmemF
    have hv_not_uw : v ∉ u w := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hvx
      · exact hv_not_mem_W hw
      · exact Finset.disjoint_left.mp (hx_mem w hw).1 hvx hv_in_Fw
    refine ⟨hu_card w hw, hv_not_uw, ?_⟩
    have hsub_link : Finset.univ \ ((F_choice w).sub.verts ∪ x w) ⊆
        hyperLink H_m1 (insert v (u w)) := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨_, hy_not⟩
      have hy_not_F : y ∉ (F_choice w).sub.verts := fun h ↦
        hy_not (Finset.mem_union_left (x w) h)
      have hy_not_x : y ∉ x w := fun h ↦
        hy_not (Finset.mem_union_right (F_choice w).sub.verts h)
      have hy_not_S : y ∉ insert v (u w) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hy_not_F hv_in_Fw
        · rcases Finset.mem_insert.mp hmem' with rfl | hyx
          · exact hy_not_F hw_in_Fw
          · exact hy_not_x hyx
      have hyx_card : #(insert y (x w)) = k - 2 := by
        rw [Finset.card_insert_of_notMem hy_not_x, (hx_mem w hw).2.2]
        omega
      have hyx_disj : Disjoint (insert y (x w)) (F_choice w).sub.verts := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hy_not_F, (hx_mem w hw).1⟩
      have hedge := obs_almostFullDegree_one hk2 H (F_choice w) (e := e_choice w)
        hyx_card hyx_disj
      have hedge_eq : (e_choice w).1.toFinset.image (F_choice w).centerVertex ∪
          insert y (x w) = insert y (insert v (u w)) := by
        rw [he_eq w hw]
        ext z
        simp only [u, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hedge_eq] at hedge
      exact mem_hyperLink_iff.mpr ⟨hy_not_S, hedge⟩
    have hcard_avail : Fintype.card V - c ≤
        #(Finset.univ \ ((F_choice w).sub.verts ∪ x w)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h1 := (F_choice w).card_sub_verts_le
      have h2 : #((F_choice w).sub.verts ∪ x w) ≤ #(F_choice w).sub.verts + #(x w) :=
        Finset.card_union_le _ _
      have h3 : #(x w) = k - 3 := (hx_mem w hw).2.2
      omega
    exact hcard_avail.trans (Finset.card_le_card hsub_link)

/-- Greedy extraction of `r` pairwise disjoint `ℓ`-sets `W_i ⊆ Vgood` linked forward in `H₁`. -/
lemma exists_good_sets {V : Type*} [Fintype V] [DecidableEq V] {k c ℓ : ℕ}
    (H₁ : UniformHypergraph k V) (Vgood : Finset V) (T : V → Finset (Finset V))
    (hT : ∀ v ∈ Vgood, #(T v) = c ∧ ∀ u ∈ T v, Fintype.card V - c ≤ #(hyperLink H₁ (insert v u)))
    (r : ℕ) (hr : r * ℓ * (c ^ 2 + 1) ≤ #Vgood) :
    ∃ W : Fin r → Finset V,
      (∀ i, W i ⊆ Vgood ∧ #(W i) = ℓ) ∧
      (Set.univ : Set (Fin r)).PairwiseDisjoint W ∧
      (∀ i j : Fin r, i < j → ∀ v ∈ W i, ∀ x ∈ W j, ∀ u ∈ T v,
        x ∈ hyperLink H₁ (insert v u)) := by
  classical
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    have hr_le : r * ℓ * (c ^ 2 + 1) ≤ #Vgood :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hr
    obtain ⟨W₀, hW₀_sub, hW₀_disj, hW₀_link⟩ := ih hr_le
    let S : Finset V := (Finset.univ : Finset (Fin r)).biUnion W₀
    have hS_sub : S ⊆ Vgood := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact (hW₀_sub i).1 hvi
    have hS_card : #S ≤ r * ℓ := by
      calc #S ≤ ∑ i : Fin r, #(W₀ i) := Finset.card_biUnion_le
        _ = r * ℓ := by
          simp_rw [fun i ↦ (hW₀_sub i).2]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    let Bad : Finset V :=
      S ∪ S.biUnion fun v ↦ (T v).biUnion fun u ↦ Finset.univ \ hyperLink H₁ (insert v u)
    have hBad_card : #Bad ≤ r * ℓ * (c ^ 2 + 1) := by
      have h1 : #Bad ≤ #S + #(S.biUnion fun v ↦
          (T v).biUnion fun u ↦ Finset.univ \ hyperLink H₁ (insert v u)) :=
        Finset.card_union_le _ _
      have h2 : #(S.biUnion fun v ↦
          (T v).biUnion fun u ↦ Finset.univ \ hyperLink H₁ (insert v u)) ≤ #S * (c * c) := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ v ∈ S, #((T v).biUnion fun u ↦ Finset.univ \ hyperLink H₁ (insert v u))
            ≤ ∑ v ∈ S, ∑ u ∈ T v, #(Finset.univ \ hyperLink H₁ (insert v u)) :=
              Finset.sum_le_sum fun v _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ v ∈ S, ∑ _u ∈ T v, c := by
              refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun u hu ↦ ?_
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
              have hlink := (hT v (hS_sub hv)).2 u hu
              omega
          _ = ∑ v ∈ S, c * c := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              rw [Finset.sum_const, smul_eq_mul, (hT v (hS_sub hv)).1]
          _ = #S * (c * c) := by rw [Finset.sum_const, smul_eq_mul]
      have hc2 : c * c = c ^ 2 := (sq c).symm
      have hmul : #S + #S * (c * c) = #S * (c ^ 2 + 1) := by
        rw [hc2, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      calc #Bad ≤ #S + #S * (c * c) := by omega
        _ = #S * (c ^ 2 + 1) := hmul
        _ ≤ r * ℓ * (c ^ 2 + 1) := Nat.mul_le_mul_right _ hS_card
    have hcard_avail : ℓ ≤ #(Vgood \ Bad) := by
      have hle : #(Vgood \ Bad) ≥ #Vgood - #Bad := by
        have h1 := Finset.card_sdiff_add_card_inter Vgood Bad
        have h2 : #(Vgood ∩ Bad) ≤ #Bad := Finset.card_le_card Finset.inter_subset_right
        omega
      have hexp : (r + 1) * ℓ * (c ^ 2 + 1) = r * ℓ * (c ^ 2 + 1) + ℓ * (c ^ 2 + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hℓ_le : ℓ ≤ ℓ * (c ^ 2 + 1) := by
        conv_lhs => rw [← Nat.mul_one ℓ]
        exact Nat.mul_le_mul_left ℓ (Nat.le_add_left 1 (c ^ 2))
      omega
    obtain ⟨Wr, hWr_sub, hWr_card⟩ := Finset.exists_subset_card_eq hcard_avail
    let W : Fin (r + 1) → Finset V := fun i ↦ if hi : i.1 < r then W₀ ⟨i.1, hi⟩ else Wr
    refine ⟨W, fun i ↦ ?_, fun i _ j _ hij ↦ ?_, fun i j hij v hv x hx u hu ↦ ?_⟩
    · by_cases hi : i.1 < r
      · simp only [W, hi, ↓reduceDIte]
        exact hW₀_sub ⟨i.1, hi⟩
      · simp only [W, hi, ↓reduceDIte]
        exact ⟨hWr_sub.trans Finset.sdiff_subset, hWr_card⟩
    · rw [Function.onFun]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
      · simp only [W, hi, hj, ↓reduceDIte]
        exact hW₀_disj (Set.mem_univ _) (Set.mem_univ _)
          (Fin.ne_of_val_ne fun h ↦ hij (Fin.ext h))
      · simp only [W, hi, hj, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro z hzi hzj
        have hzS : z ∈ S := Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hzi⟩
        exact (Finset.mem_sdiff.mp (hWr_sub hzj)).2 (Finset.mem_union_left _ hzS)
      · simp only [W, hi, hj, ↓reduceDIte]
        rw [Finset.disjoint_left]
        intro z hzi hzj
        have hzS : z ∈ S := Finset.mem_biUnion.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hzj⟩
        exact (Finset.mem_sdiff.mp (hWr_sub hzi)).2 (Finset.mem_union_left _ hzS)
      · exact False.elim (hij (Fin.ext (by omega)))
    · have hi : i.1 < r := by omega
      simp only [W, hi, ↓reduceDIte] at hv
      by_cases hj : j.1 < r
      · simp only [W, hj, ↓reduceDIte] at hx
        exact hW₀_link ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij v hv x hx u hu
      · simp only [W, hj, ↓reduceDIte] at hx
        have hx_not_Bad : x ∉ Bad := (Finset.mem_sdiff.mp (hWr_sub hx)).2
        have hvS : v ∈ S := Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hv⟩
        by_contra hx_not_link
        apply hx_not_Bad
        refine Finset.mem_union_right S (Finset.mem_biUnion.mpr ⟨v, hvS, ?_⟩)
        refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_link⟩

private lemma edge_toFinset_eq_min_max {t : ℕ}
    (e : ↥(⊤ : SimpleGraph (Fin t)).edgeFinset) :
    ∃ a b : Fin t, a < b ∧ e.1.toFinset = {a, b} := by
  obtain ⟨x, y, hne, he⟩ := edge_toFinset_eq_two e
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, h, he⟩
  · exact ⟨y, x, h, by rw [he, Finset.pair_comm]⟩

/-- From the good sets `W : Fin (Fintype.card U) → Finset V`, every cross-pair `{w_i, w_j}`
with a disjoint `(k - 2)`-set `u` becomes a hyperedge in `H_{m + 3}`. -/
lemma pair_mem_edges_of_good_sets {U V : Type*} [DecidableEq U] [Fintype U] [DecidableEq V]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k c ℓ m : ℕ} (hk : 3 ≤ k)
    (hG_ne : G.edgeFinset.Nonempty) (H : UniformHypergraph k V)
    (hc1 : Fintype.card U * ℓ + (Fintype.card U).choose 2 * (k - 2) < c)
    (hℓ : Fintype.card U + k ≤ ℓ)
    (hn : Fintype.card U + 2 * (Fintype.card U).choose 2 * (k - 2) + (k - 2) ≤ Fintype.card V)
    (W : Fin (Fintype.card U) → Finset V) (hW_card : ∀ i, #(W i) = ℓ)
    (hW_disj : (Set.univ : Set (Fin (Fintype.card U))).PairwiseDisjoint W)
    (T : V → Finset (Finset V))
    (hT : ∀ i v, v ∈ W i → #(T v) = c ∧ (T v : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ u ∈ T v, #u = k - 2)
    (hW_link : ∀ i j : Fin (Fintype.card U), i < j → ∀ v ∈ W i, ∀ x ∈ W j, ∀ u ∈ T v,
      x ∈ hyperLink (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H (m + 1))
        (insert v u))
    {i j : Fin (Fintype.card U)} (hij : i ≠ j) {w_i w_j : V} (hwi : w_i ∈ W i)
    (hwj : w_j ∈ W j) {u : Finset V} (hu_card : #u = k - 2)
    (hu_disj : Disjoint u {w_i, w_j}) :
    {w_i, w_j} ∪ u ∈
      (bootstrapProcess (kExtension G k (Nat.le_of_succ_le hk)) H (m + 3)).edges := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  have hw_pick : ∀ r : Fin (Fintype.card U),
      ∃ x ∈ W r, (r = i → x = w_i) ∧ (r = j → x = w_j) ∧
        (r ≠ i → r ≠ j → x ∉ u) := fun r ↦ by
    by_cases hri : r = i
    · subst hri; exact ⟨w_i, hwi, fun _ ↦ rfl, fun h ↦ (hij h).elim, fun h _ ↦ (h rfl).elim⟩
    · by_cases hrj : r = j
      · subst hrj; exact ⟨w_j, hwj, fun h ↦ (hri h).elim, fun _ ↦ rfl, fun _ h ↦ (h rfl).elim⟩
      · have hpos : 0 < #(W r \ u) := by
          have h1 := Finset.card_sdiff_add_card_inter (W r) u
          have h2 : #(W r ∩ u) ≤ #u := Finset.card_le_card Finset.inter_subset_right
          rw [hW_card r] at h1
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_sdiff.mp hx with ⟨hxW, hxu⟩
        exact ⟨x, hxW, fun h ↦ (hri h).elim, fun h ↦ (hrj h).elim, fun _ _ ↦ hxu⟩
  let w : Fin (Fintype.card U) → V := fun r ↦ (hw_pick r).choose
  have hw_mem : ∀ r, w r ∈ W r := fun r ↦ (hw_pick r).choose_spec.1
  have hw_i : w i = w_i := (hw_pick i).choose_spec.2.1 rfl
  have hw_j : w j = w_j := (hw_pick j).choose_spec.2.2.1 rfl
  have hw_not_u : ∀ r, r ≠ i → r ≠ j → w r ∉ u := fun r h1 h2 ↦
    (hw_pick r).choose_spec.2.2.2 h1 h2
  have hw_inj : Function.Injective w := fun r₁ r₂ h ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ r₁) (Set.mem_univ r₂) hne)
      (hw_mem r₁) (h ▸ hw_mem r₂)
  let K := (⊤ : SimpleGraph (Fin (Fintype.card U)))
  let B : Finset V := Finset.univ.biUnion W
  have hB_card : #B ≤ Fintype.card U * ℓ := by
    calc #B ≤ ∑ r : Fin (Fintype.card U), #(W r) := Finset.card_biUnion_le
      _ = Fintype.card U * ℓ := by
        simp_rw [hW_card]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let a_min : ↥K.edgeFinset → Fin (Fintype.card U) := fun e ↦
    (edge_toFinset_eq_min_max e).choose
  let b_max : ↥K.edgeFinset → Fin (Fintype.card U) := fun e ↦
    (edge_toFinset_eq_min_max e).choose_spec.choose
  have hab_lt : ∀ e : ↥K.edgeFinset, a_min e < b_max e := fun e ↦
    (edge_toFinset_eq_min_max e).choose_spec.choose_spec.1
  have hab_eq : ∀ e : ↥K.edgeFinset, e.1.toFinset = {a_min e, b_max e} := fun e ↦
    (edge_toFinset_eq_min_max e).choose_spec.choose_spec.2
  let M : ↥K.edgeFinset → Finset (Finset V) := fun e ↦ T (w (a_min e))
  have hM_disj : ∀ e ∈ (Finset.univ : Finset ↥K.edgeFinset),
      (M e : Set (Finset V)).PairwiseDisjoint id := fun e _ ↦
    (hT (a_min e) (w (a_min e)) (hw_mem (a_min e))).2.1
  have hM_card : ∀ e ∈ (Finset.univ : Finset ↥K.edgeFinset),
      ∀ z ∈ M e, z.Nonempty ∧ #z ≤ k - 2 := fun e _ z hz ↦ by
    have hz_card := (hT (a_min e) (w (a_min e)) (hw_mem (a_min e))).2.2 z hz
    exact ⟨Finset.card_pos.mp (by omega), le_of_eq hz_card⟩
  have hM_size : ∀ e ∈ (Finset.univ : Finset ↥K.edgeFinset),
      #B + #(Finset.univ : Finset ↥K.edgeFinset) * (k - 2) < #(M e) := fun e _ ↦ by
    have hK_card : #(Finset.univ : Finset ↥K.edgeFinset) = (Fintype.card U).choose 2 := by
      rw [Finset.card_univ, Fintype.card_coe,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [hK_card, (hT (a_min e) (w (a_min e)) (hw_mem (a_min e))).1]
    omega
  obtain ⟨y_top, hy_top_mem, hy_top_disj⟩ := exists_pairwiseDisjoint_from_matchings
    B (Finset.univ : Finset ↥K.edgeFinset) (k - 2) M hM_disj hM_card hM_size
  obtain ⟨e₀_val, he₀_mem⟩ := hG_ne
  let e₀ : ↥G.edgeFinset := ⟨e₀_val, he₀_mem⟩
  obtain ⟨u₀, v₀, huv₀, he₀_eq⟩ := edge_toFinset_eq_two e₀
  obtain ⟨σ, hσu, hσv⟩ := exists_equiv_map_two huv₀ (rfl : Fintype.card U = Fintype.card U) hij
  let π : U → V := w ∘ σ
  have hπ_inj : Function.Injective π := hw_inj.comp σ.injective
  let e_top : ↥G.edgeFinset → ↥K.edgeFinset := fun e ↦ ⟨e.1.map σ, by
    rw [SimpleGraph.mem_edgeFinset]
    have hnd : ¬ e.1.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.2)
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ x y
    have hxy : x ≠ y := by simpa using hnd
    simpa [K] using σ.injective.ne hxy⟩
  have he_top_inj : Function.Injective e_top := fun e₁ e₂ h ↦ by
    apply Subtype.ext
    have h1 : e₁.1.map σ = e₂.1.map σ := congrArg Subtype.val h
    have hinv : ∀ f : Sym2 U, (f.map σ).map σ.symm = f := fun f ↦ by
      induction f using Sym2.ind with | _ a b
      simp
    rw [← hinv e₁.1, ← hinv e₂.1, h1]
  let y : ↥G.edgeFinset → Finset V := fun e ↦ y_top (e_top e)
  have hy_card : ∀ e : ↥G.edgeFinset, #(y e) = k - 2 := fun e ↦
    (hT _ _ (hw_mem _)).2.2 _ (hy_top_mem (e_top e) (Finset.mem_univ _)).1
  have hy_disj_center : ∀ e : ↥G.edgeFinset,
      Disjoint (y e) (Finset.univ.image π) := fun e ↦ by
    refine (hy_top_mem (e_top e) (Finset.mem_univ _)).2.mono_right ?_
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨σ x, Finset.mem_univ _, hw_mem (σ x)⟩
  have hy_disj : (Set.univ : Set ↥G.edgeFinset).PairwiseDisjoint y := fun e₁ _ e₂ _ hne ↦
    hy_top_disj (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hne (he_top_inj h))
  have hy_edges : ∀ e : ↥G.edgeFinset, e.1.toFinset.image π ∪ y e ∈
      (bootstrapProcess (kExtension G k hk2) H (m + 1)).edges := fun e ↦ by
    have himg : e.1.toFinset.image π = {w (a_min (e_top e)), w (b_max (e_top e))} := by
      have hsub_map : (e_top e).1.toFinset = e.1.toFinset.image σ := by
        ext r
        simp [e_top, Sym2.mem_toFinset]
      rw [hab_eq (e_top e)] at hsub_map
      have himg_eq :
          ({a_min (e_top e), b_max (e_top e)} : Finset (Fin (Fintype.card U))).image w =
            {w (a_min (e_top e)), w (b_max (e_top e))} := by simp
      rw [← himg_eq, hsub_map, Finset.image_image]
    rw [himg]
    have hlink := hW_link (a_min (e_top e)) (b_max (e_top e)) (hab_lt (e_top e))
      (w (a_min (e_top e))) (hw_mem _) (w (b_max (e_top e))) (hw_mem _)
      (y e) (hy_top_mem (e_top e) (Finset.mem_univ _)).1
    have hmem := (mem_hyperLink_iff.mp hlink).2
    have hset : insert (w (b_max (e_top e))) (insert (w (a_min (e_top e))) (y e)) =
        {w (a_min (e_top e)), w (b_max (e_top e))} ∪ y e := by
      ext z; simp [Finset.mem_insert]; tauto
    rwa [← hset]
  let F := markedCopyOfCenter hk2 π hπ_inj y hy_card hy_disj_center hy_disj hy_edges
  have hu_disj_center : Disjoint u F.centerGraph.verts := by
    rw [Finset.disjoint_left]
    intro z hzu hzF
    have hz_img : z ∈ Finset.univ.image π := by
      rwa [← markedCopyOfCenter_centerGraph_verts hk2 π hπ_inj y hy_card hy_disj_center
        hy_disj hy_edges]
    rcases Finset.mem_image.mp hz_img with ⟨x, _, rfl⟩
    by_cases hxi : σ x = i
    · have hzx : w (σ x) = w_i := by rw [hxi, hw_i]
      exact Finset.disjoint_left.mp hu_disj (hzx ▸ hzu) (Finset.mem_insert_self w_i _)
    · by_cases hxj : σ x = j
      · have hzx : w (σ x) = w_j := by rw [hxj, hw_j]
        exact Finset.disjoint_left.mp hu_disj (hzx ▸ hzu)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w_j))
      · exact hw_not_u (σ x) hxi hxj hzu
  have hres := obs_almostFullDegree_two hk2 H hn F (e := e₀) hu_card hu_disj_center
  have he₀_img : e₀.1.toFinset.image F.centerVertex = {w_i, w_j} := by
    have hcv : F.centerVertex = π := funext fun x ↦
      markedCopyOfCenter_centerVertex hk2 π hπ_inj y hy_card hy_disj_center hy_disj hy_edges x
    rw [hcv, he₀_eq]
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, π, Function.comp_apply]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl (by rw [hσu, hw_i])
      · exact Or.inr (by rw [hσv, hw_j])
    · rintro (rfl | rfl)
      · exact ⟨u₀, Or.inl rfl, by rw [hσu, hw_i]⟩
      · exact ⟨v₀, Or.inr rfl, by rw [hσv, hw_j]⟩
  rwa [he₀_img, show m + 1 + 2 = m + 3 by omega] at hres

end GoodVertices

end Papers.arxiv_2604_04607
