module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28060.DistanceThree.Basic

/-!
# Triangle-Free Distance-Three Graphs: Even Order, Case 1 (`|X₃| ≥ 1`)

Eliminates Case 1 (`Even n` and `|X₃| ≥ 1`) in the proof of the Turán upper bound for
triangle-free distance-three graphs on `n ≥ 18` vertices under standard Lean axioms:

- Using `card_X2_X3_eq_one_and_eq_of_pos`, reduces to `X₂ = X₃ = {a}` for a unique `a ∈ X`.
- Shows `v₁` cannot be adjacent to `a` in `G.distGraph 3` (which would force `ℓ = 0` and violate
  `eq_X_1_large`), forcing `ℓ = 2`, `v₁v₂, v₁v₃ ∈ E(G₃)`, and `X₁ = X \ {v, a}`.
- Derives a contradiction by chasing a shortest `v`–`u` path `v - w₁ - w₂ - u` (with
  `{w₁, w₂} = {v₂, v₃}`) and a shortest `v₁`–`w₁` path `v₁ - a₁ - a₂ - w₁`, forcing `a₁ = v = a₂`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

private theorem even_case1_exact_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ a : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 18 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u = {a})
    (hX3 : (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u = {a}) :
    (G.distGraph 3).Adj v₁ v₂ ∧ (G.distGraph 3).Adj v₁ v₃ ∧
      (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u =
        (((G.distGraph 3).neighborFinset u).erase v).erase a := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set X₃ := (G.distGraph 3).neighborFinset v₃ ∩ X
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXind := neighborFinset_indep_of_cliqueFree_three hcf u
  have hYind := neighborFinset_indep_of_cliqueFree_three hcf v
  have hpart : #X + #Y + 3 = Fintype.card V := by
    have hc := congrArg Finset.card hcov
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
      Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair h23, Finset.card_univ] at hc
    omega
  have hYdeg : ∀ y ∈ Y, (G.distGraph 3).degree y ≤ #X := fun y hy ↦ by
    have hle := deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy
    have hYv : #Y = (G.distGraph 3).degree v :=
      SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v
    omega
  obtain ⟨k, hk⟩ := heven
  have hΔ2 : Fintype.card V - 2 ≤ 2 * #Y := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hXle : #X ≤ k - 2 := by omega
  have hlarge : (Fintype.card V + 1) / 2 ≤ #X₁ + #X₂ + #X₃ + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    eq_X_1_large (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he hΔ2
  have haX2 : a ∈ X₂ := by rw [hX2]; exact Finset.mem_singleton_self a
  have haX3 : a ∈ X₃ := by rw [hX3]; exact Finset.mem_singleton_self a
  have haX : a ∈ X := (Finset.mem_inter.mp haX2).2
  have hv2a : (G.distGraph 3).Adj v₂ a :=
    ((G.distGraph 3).mem_neighborFinset v₂ a).mp (Finset.mem_inter.mp haX2).1
  have hv3a : (G.distGraph 3).Adj v₃ a :=
    ((G.distGraph 3).mem_neighborFinset v₃ a).mp (Finset.mem_inter.mp haX3).1
  have h23_not_adj : ¬ (G.distGraph 3).Adj v₂ v₃ :=
    not_adj_of_cliqueFree_three hcf hv2a.symm hv3a.symm
  have hv_not_adj : ∀ w ∈ ({v₁, v₂, v₃} : Finset V), ¬ (G.distGraph 3).Adj w v :=
    fun w hw hadj ↦ Finset.disjoint_left.mp hYV
      (((G.distGraph 3).mem_neighborFinset v w).mpr hadj.symm) hw
  have hav : a ≠ v := fun heq ↦
    hv_not_adj v₂ (by simp) (heq ▸ hv2a)
  have hv_not_X1 : v ∉ X₁ := fun hv1 ↦ hv_not_adj v₁ (by simp)
    (((G.distGraph 3).mem_neighborFinset v₁ v).mp (Finset.mem_inter.mp hv1).1)
  have hX1_sub_v : X₁ ⊆ X.erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hv_not_X1 (heq ▸ hx), (Finset.mem_inter.mp hx).2⟩
  have hX2_card : #X₂ = 1 := by rw [hX2, Finset.card_singleton]
  have hX3_card : #X₃ = 1 := by rw [hX3, Finset.card_singleton]
  have ha_not_X1 : a ∉ X₁ := by
    intro ha1
    have hv1a : (G.distGraph 3).Adj v₁ a :=
      ((G.distGraph 3).mem_neighborFinset v₁ a).mp (Finset.mem_inter.mp ha1).1
    have h12_not : ¬ (G.distGraph 3).Adj v₁ v₂ :=
      not_adj_of_cliqueFree_three hcf hv1a.symm hv2a.symm
    have h13_not : ¬ (G.distGraph 3).Adj v₁ v₃ :=
      not_adj_of_cliqueFree_three hcf hv1a.symm hv3a.symm
    have hrem0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0 := by
      rw [remEdges_def]
      simp only [h12_not, h13_not, h23_not_adj, ↓reduceIte]
    have hX1_card : #X₁ ≤ #X - 1 := by
      have := Finset.card_le_card hX1_sub_v
      rwa [Finset.card_erase_of_mem hvX] at this
    omega
  have hX1_sub_va : X₁ ⊆ (X.erase v).erase a := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ ha_not_X1 (heq ▸ hx), hX1_sub_v hx⟩
  have ha_mem_ev : a ∈ X.erase v := Finset.mem_erase.mpr ⟨hav, haX⟩
  have hcard_va : #((X.erase v).erase a) = #X - 2 := by
    rw [Finset.card_erase_of_mem ha_mem_ev, Finset.card_erase_of_mem hvX]; omega
  have hX1_le : #X₁ ≤ #((X.erase v).erase a) := Finset.card_le_card hX1_sub_va
  have hrem_le : remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 2 :=
    remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hrem_eq : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2 := by omega
  have hX1_eq : X₁ = (X.erase v).erase a :=
    Finset.eq_of_subset_of_card_le hX1_sub_va (by omega)
  rw [remEdges_def] at hrem_eq
  have h12_adj : (G.distGraph 3).Adj v₁ v₂ := by
    by_contra hnot
    simp only [hnot, h23_not_adj, ↓reduceIte] at hrem_eq
    split_ifs at hrem_eq <;> omega
  have h13_adj : (G.distGraph 3).Adj v₁ v₃ := by
    by_contra hnot
    simp only [h12_adj, hnot, h23_not_adj, ↓reduceIte] at hrem_eq
    omega
  exact ⟨h12_adj, h13_adj, hX1_eq⟩

private theorem even_case1_path_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ a : V}
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hv2a : (G.distGraph 3).Adj v₂ a) (hv3a : (G.distGraph 3).Adj v₃ a)
    (h12_adj : (G.distGraph 3).Adj v₁ v₂) (h13_adj : (G.distGraph 3).Adj v₁ v₃)
    (hX1_eq : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u =
      (((G.distGraph 3).neighborFinset u).erase v).erase a) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  obtain ⟨w₁, w₂, hvw1, hw1w2, _, hed_vw1, hed_vw2, hed_w1u, hed_w2u⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hvu).2
  have hw1_mem : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := by
    have hm : w₁ ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ w₁
    simp only [Finset.mem_union] at hm
    rcases hm with (hX | hY) | hV
    · exact absurd (((G.distGraph 3).mem_neighborFinset u w₁).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hed_w1u]))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v w₁).mp hY)
        (not_adj_distGraph_three_of_edist_le_two (by rw [hed_vw1]; decide))
    · exact hV
  have hw2_mem : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := by
    have hm : w₂ ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ w₂
    simp only [Finset.mem_union] at hm
    rcases hm with (hX | hY) | hV
    · exact absurd (((G.distGraph 3).mem_neighborFinset u w₂).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hed_w2u]; decide))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v w₂).mp hY)
        (not_adj_distGraph_three_of_edist_le_two hed_vw2.le)
    · exact hV
  have hw1w2_not3 : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2
  have hw_cases : (w₁ = v₂ ∧ w₂ = v₃) ∨ (w₁ = v₃ ∧ w₂ = v₂) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_mem hw2_mem
    rcases hw1_mem with rfl | rfl | rfl <;> rcases hw2_mem with rfl | rfl | rfl
    · exact absurd rfl hw1w2.ne
    · exact absurd h12_adj hw1w2_not3
    · exact absurd h13_adj hw1w2_not3
    · exact absurd h12_adj.symm hw1w2_not3
    · exact absurd rfl hw1w2.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h13_adj.symm hw1w2_not3
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hw1w2.ne
  have h1w1 : (G.distGraph 3).Adj v₁ w₁ := by
    rcases hw_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have h1w2 : (G.distGraph 3).Adj v₁ w₂ := by
    rcases hw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hw1a : (G.distGraph 3).Adj w₁ a := by
    rcases hw_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hpart_mem : ∀ z : V, z ∈ X ∨ z ∈ Y ∨ z = v₁ ∨ z = w₁ ∨ z = w₂ := fun z ↦ by
    have hm : z ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hX_eq_v : ∀ x ∈ X, ¬ (G.distGraph 3).Adj v₁ x → ¬ (G.distGraph 3).Adj w₁ x → x = v := by
    intro x hx hnv1 hnw1
    have hnotX1 : x ∉ (G.distGraph 3).neighborFinset v₁ ∩ X := fun h ↦
      hnv1 (((G.distGraph 3).mem_neighborFinset v₁ x).mp (Finset.mem_inter.mp h).1)
    rw [hX1_eq, Finset.mem_erase, Finset.mem_erase] at hnotX1
    have hxa : x ≠ a := fun heq ↦ hnw1 (heq ▸ hw1a)
    by_contra hxv
    exact hnotX1 ⟨hxa, hxv, hx⟩
  obtain ⟨a₁, a₂, hv1a1, ha1a2, ha2w1, _, hed_v1a2, hed_a1w1, _⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp h1w1).2
  have ha2X : a₂ ∈ X := by
    rcases hpart_mem a₂ with hX | hY | rfl | rfl | rfl
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v a₂).mp hY)
        (not_adj_distGraph_three_of_common_adj hvw1 ha2w1.symm)
    · exact absurd h1w1 (not_adj_distGraph_three_of_adj ha2w1)
    · exact absurd rfl ha2w1.ne
    · exact absurd h1w2 (not_adj_distGraph_three_of_edist_le_two hed_v1a2.le)
  have ha2_eq_v : a₂ = v := hX_eq_v a₂ ha2X
    (not_adj_distGraph_three_of_edist_le_two hed_v1a2.le)
    (not_adj_distGraph_three_of_adj ha2w1.symm)
  have ha1X : a₁ ∈ X := by
    rcases hpart_mem a₁ with hX | hY | rfl | rfl | rfl
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v a₁).mp hY)
        (not_adj_distGraph_three_of_adj (ha2_eq_v ▸ ha1a2.symm))
    · exact absurd rfl hv1a1.ne
    · exact absurd h1w1 (not_adj_distGraph_three_of_adj hv1a1)
    · exact absurd h1w2 (not_adj_distGraph_three_of_adj hv1a1)
  have ha1_eq_v : a₁ = v := hX_eq_v a₁ ha1X
    (not_adj_distGraph_three_of_adj hv1a1)
    (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hed_a1w1]))
  exact ha1a2.ne (ha1_eq_v.trans ha2_eq_v.symm)

/-- Case 1 (`Even n` and `|X₃| ≥ 1`): no triangle-free distance-three graph on `n ≥ 18` even
vertices with at least `(n - 2)² / 4 + 1` edges can admit a canonical partition with
`|X₁| ≥ |X₂| ≥ |X₃| ≥ 1`. -/
theorem even_case1_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 18 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hord12 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hord23 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3pos : 1 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u)) :
    False := by
  obtain ⟨hX2_card, _, hX23_eq⟩ := card_X2_X3_eq_one_and_eq_of_pos G hcf hn he hmax huY
    h12 h13 h23 hXV hYV hcov hord12 hord23 hX3pos
  obtain ⟨a, hX2⟩ := Finset.card_eq_one.mp hX2_card
  have hX3 : (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u = {a} :=
    hX23_eq.symm.trans hX2
  obtain ⟨h12_adj, h13_adj, hX1_eq⟩ := even_case1_exact_structure G hcf hn heven he hmax huY
    h12 h13 h23 hXV hYV hcov hX2 hX3
  have hv2a : (G.distGraph 3).Adj v₂ a :=
    ((G.distGraph 3).mem_neighborFinset v₂ a).mp
      (Finset.mem_inter.mp (hX2 ▸ Finset.mem_singleton_self a)).1
  have hv3a : (G.distGraph 3).Adj v₃ a :=
    ((G.distGraph 3).mem_neighborFinset v₃ a).mp
      (Finset.mem_inter.mp (hX3 ▸ Finset.mem_singleton_self a)).1
  exact even_case1_path_contradiction G huY hcov hv2a hv3a h12_adj h13_adj hX1_eq

end Papers.arxiv_2604_28060
