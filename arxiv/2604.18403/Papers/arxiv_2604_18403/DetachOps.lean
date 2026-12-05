module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.MergeOps

/-!
# Child Detachment (`removeChild`) and Invariants

Detachment of a direct child named `u₁` from component `w` (`NestedSequent.removeChild`),
preserving well-namedness, restricting names, vertices, edges, and free variables, and commuting
with substitution, name renaming, and `NodeEqv` (`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.removeChild`: detach direct child `u₁` from node `w`.
- `Papers.arxiv_2604_18403.NestedSequent.WellNamed.removeChild`,
  `mem_names_removeChild_iff`, `edges_removeChild_subset`,
  `mem_edges_removeChild_of_notMem`, `mem_vertices_removeChild_iff`: structural invariants.
- `Papers.arxiv_2604_18403.NestedSequent.subst_removeChild`, `renameName_removeChild`,
  `NodeEqv.removeChild`: substitution, renaming, and multiset-equivalence congruences.

## Source correspondence

- `body-proof-prop2.tex:58-137` (`fig:admiss-rules`): child detachment building block for `ec`
  and `shift`.

## Formalization Notes

None in child detachment helpers.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section RemoveChildSection

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem flatMap_names_sublist_filter [DecidableEq Name] (u₁ : Name)
    (cs : List (NestedSequent Name Var Con Rel)) :
    ((cs.filter (fun K ↦ decide (K.name ≠ u₁))).flatMap NestedSequent.names).Sublist
      (cs.flatMap NestedSequent.names) := by
  induction cs with
  | nil => simp
  | cons K rest ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split_ifs
    · rw [List.flatMap_cons]; exact ih.append_left K.names
    · exact ih.trans (List.sublist_append_right K.names _)

private theorem list_map_filter_congr {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool) :
    ∀ {l : List α}, (∀ a ∈ l, q (f a) = p a) → (l.filter p).map f = (l.map f).filter q
  | [], _ => rfl
  | a :: rest, h => by
    rw [List.filter_cons, List.map_cons, List.filter_cons, h a List.mem_cons_self]
    have hrest := list_map_filter_congr f p q fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    cases p a <;> simp [hrest]

private theorem forall₂_filter_nodeEqv [DecidableEq Name] (u₁ : Name) :
    ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
      List.Forall₂ NodeEqv l₁ l₂ →
      List.Forall₂ NodeEqv
        (l₁.filter (fun K ↦ decide (K.name ≠ u₁)))
        (l₂.filter (fun K ↦ decide (K.name ≠ u₁)))
  | [], [], .nil => .nil
  | a :: _, b :: _, .cons hab hr => by
    rw [List.filter_cons, List.filter_cons, hab.name]
    split_ifs
    · exact .cons hab (forall₂_filter_nodeEqv u₁ hr)
    · exact forall₂_filter_nodeEqv u₁ hr

private theorem nodup_children_of_node {u : Name} {sg : List (Term Var Con)}
    {fs : List (Formula Var Con Rel 0)} {cs : List (NestedSequent Name Var Con Rel)}
    (hwn : (NestedSequent.node u sg fs cs).WellNamed) :
    u ∉ cs.flatMap NestedSequent.names ∧ (cs.flatMap NestedSequent.names).Nodup := by
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
  exact hwn

public section

/-- Detach the direct child named `u₁` from node `w` in `G`. -/
def NestedSequent.removeChild [DecidableEq Name] (w u₁ : Name)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapNode w (fun sg fs cs ↦ (sg, fs, cs.filter (fun K ↦ decide (K.name ≠ u₁))))

theorem NestedSequent.removeChild_def [DecidableEq Name] (w u₁ : Name)
    (G : NestedSequent Name Var Con Rel) :
    G.removeChild w u₁ =
      G.mapNode w (fun sg fs cs ↦ (sg, fs, cs.filter (fun K ↦ decide (K.name ≠ u₁)))) := by
  conv_lhs => unfold NestedSequent.removeChild

@[simp] theorem NestedSequent.name_removeChild [DecidableEq Name] (w u₁ : Name)
    (G : NestedSequent Name Var Con Rel) : (G.removeChild w u₁).name = G.name := by
  rw [removeChild_def, name_mapNode]

theorem NestedSequent.removeChild_eq_self_of_not_mem_edges [DecidableEq Name] {w u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, (w, u₁) ∉ G.edges → G.removeChild w u₁ = G
  | .node u sg fs cs, hnot => by
    have ih : ∀ K ∈ cs, (w, u₁) ∉ K.edges → K.removeChild w u₁ = K :=
      fun K _ ↦ removeChild_eq_self_of_not_mem_edges
    by_cases huw : u = w
    · subst huw
      rw [removeChild_def, mapNode_node_self]
      have hfilt : cs.filter (fun K ↦ decide (K.name ≠ u₁)) = cs := by
        rw [List.filter_eq_self]
        intro K hK
        simp only [decide_eq_true_eq]
        exact fun h ↦ hnot (by rw [mem_edges_node]; exact Or.inl ⟨rfl, K, hK, h⟩)
      rw [hfilt]
    · rw [removeChild_def, mapNode_node_ne huw]
      congr 1
      rw [show (NestedSequent.mapNode w (fun sg fs cs ↦
          (sg, fs, cs.filter (fun K ↦ decide (K.name ≠ u₁))))) =
          fun K ↦ K.removeChild w u₁ from funext fun K ↦ (K.removeChild_def w u₁).symm]
      exact (List.map_congr_left fun K hK ↦ ih K hK fun hKedge ↦
        hnot (by rw [mem_edges_node]; exact Or.inr ⟨K, hK, hKedge⟩)).trans (List.map_id' cs)

private theorem names_sublist_removeChild [DecidableEq Name] (w u₁ : Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.removeChild w u₁).names.Sublist G.names
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.removeChild w u₁).names.Sublist K.names :=
      fun K _ ↦ names_sublist_removeChild w u₁ K
    by_cases huw : u = w
    · subst huw
      rw [NestedSequent.removeChild_def, NestedSequent.mapNode_node_self,
        NestedSequent.names_node, NestedSequent.names_node]
      exact (flatMap_names_sublist_filter u₁ cs).cons_cons u
    · rw [NestedSequent.removeChild_def, NestedSequent.mapNode_node_ne huw,
        NestedSequent.names_node, NestedSequent.names_node]
      refine List.Sublist.cons_cons u ?_
      clear huw
      induction cs with
      | nil => simp
      | cons K rest ih_c =>
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
        exact (ih K List.mem_cons_self).append
          (ih_c fun A hA ↦ ih A (List.mem_cons_of_mem K hA))

private theorem removeChild_eq_self_of_ne_child [DecidableEq Name] {u w u₁ : Name}
    {sg₀ : List (Term Var Con)} {fs₀ : List (Formula Var Con Rel 0)}
    {cs₀ : List (NestedSequent Name Var Con Rel)}
    (hwn : (NestedSequent.node u sg₀ fs₀ cs₀).WellNamed)
    {K₀ K : NestedSequent Name Var Con Rel} (hK₀ : K₀ ∈ cs₀) (hK : K ∈ cs₀) (hne : K ≠ K₀)
    {sg fs cs} (hK₀w : K₀.findNode? w = some (sg, fs, cs)) :
    K.removeChild w u₁ = K := by
  have hwK₀ : w ∈ K₀.names :=
    NestedSequent.fst_mem_names_of_mem_vertices (K₀.findNode?_mem_vertices hK₀w)
  have hw_not_K : w ∉ K.names :=
    NestedSequent.WellNamed.child_notMem_names_of_ne (nodup_children_of_node hwn).2 hK₀ hK
      (Ne.symm hne) hwK₀
  exact NestedSequent.removeChild_eq_self_of_not_mem_edges fun hwe ↦
    hw_not_K (K.mem_names_of_mem_edges hwe).1

private theorem child_name_ne_of_notMem_names {u u₁ : Name} {sg₀ : List (Term Var Con)}
    {fs₀ : List (Formula Var Con Rel 0)} {cs₀ : List (NestedSequent Name Var Con Rel)}
    (hwn : (NestedSequent.node u sg₀ fs₀ cs₀).WellNamed)
    {H K : NestedSequent Name Var Con Rel} (hH : H ∈ cs₀) (hK : K ∈ cs₀) (hHu : H.name = u₁)
    {z : Name} (hzK : z ∈ K.names) (hzH : z ∉ H.names) : K.name ≠ u₁ := by
  have hKH : K ≠ H := fun heq ↦ hzH (heq ▸ hzK)
  exact fun heq ↦ NestedSequent.WellNamed.child_notMem_names_of_ne (nodup_children_of_node hwn).2
    hK hH hKH K.name_mem_names (heq.trans hHu.symm ▸ H.name_mem_names)

private theorem notMem_names_of_other_child [DecidableEq Name] {u w : Name}
    {sg₀ : List (Term Var Con)} {fs₀ : List (Formula Var Con Rel 0)}
    {cs₀ : List (NestedSequent Name Var Con Rel)}
    (hwn : (NestedSequent.node u sg₀ fs₀ cs₀).WellNamed)
    {K₀ K H : NestedSequent Name Var Con Rel} (hK₀ : K₀ ∈ cs₀) (hK : K ∈ cs₀) (hne : K ≠ K₀)
    {sg fs cs} (hK₀w : K₀.findNode? w = some (sg, fs, cs)) (hH : H ∈ cs)
    {z : Name} (hzK : z ∈ K.names) : z ∉ H.names :=
  fun hzH ↦ NestedSequent.WellNamed.child_notMem_names_of_ne (nodup_children_of_node hwn).2
    hK hK₀ hne hzK (NestedSequent.findNode?_mem_children_names_subset hK₀w H hH z hzH)

theorem NestedSequent.WellNamed.removeChild [DecidableEq Name] (w u₁ : Name)
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) :
    (G.removeChild w u₁).WellNamed := by
  rw [wellNamed_iff] at hwn ⊢
  exact hwn.sublist (names_sublist_removeChild w u₁ G)

theorem NestedSequent.mem_names_removeChild_iff [DecidableEq Name] {w u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg fs cs H}, G.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
      ∀ {z : Name}, z ∈ (G.removeChild w u₁).names ↔ z ∈ G.names ∧ z ∉ H.names
  | .node u sg₀ fs₀ cs₀, hwn, sg, fs, cs, H, hfind, hH, hHu, z => by
    have ih : ∀ K ∈ cs₀, K.WellNamed → ∀ {sg fs cs H},
        K.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
        ∀ {z : Name}, z ∈ (K.removeChild w u₁).names ↔ z ∈ K.names ∧ z ∉ H.names :=
      fun K _ ↦ mem_names_removeChild_iff
    have hnd := nodup_children_of_node hwn
    by_cases huw : u = w
    · subst huw
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [removeChild_def, mapNode_node_self, names_node, names_node]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨K, ⟨hK, hKne⟩, hzK⟩)
        · exact ⟨Or.inl rfl, fun huH ↦ hnd.1 (List.mem_flatMap.mpr ⟨H, hH, huH⟩)⟩
        · exact ⟨Or.inr ⟨K, hK, hzK⟩, WellNamed.child_notMem_names_of_ne hnd.2 hK hH
            (fun heq ↦ hKne (heq ▸ hHu)) hzK⟩
      · rintro ⟨rfl | ⟨K, hK, hzK⟩, hzH⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨K, ⟨hK, child_name_ne_of_notMem_names hwn hH hK hHu hzK hzH⟩, hzK⟩
    · rw [findNode?_node_ne huw] at hfind
      obtain ⟨K₀, hK₀, hK₀w⟩ := findNodeList?_eq_some_mem hfind
      rw [removeChild_def, mapNode_node_ne huw, names_node, names_node]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨K, hK, rfl⟩, hz⟩)
        · exact ⟨Or.inl rfl, fun hzH ↦ hnd.1 (List.mem_flatMap.mpr
            ⟨K₀, hK₀, findNode?_mem_children_names_subset hK₀w H hH z hzH⟩)⟩
        · rw [← removeChild_def] at hz
          by_cases hKK₀ : K = K₀
          · subst hKK₀
            obtain ⟨hzK, hzH⟩ := (ih K hK (hwn.children K hK) hK₀w hH hHu).mp hz
            exact ⟨Or.inr ⟨K, hK, hzK⟩, hzH⟩
          · have hzK : z ∈ K.names := (names_sublist_removeChild w u₁ K).mem hz
            exact ⟨Or.inr ⟨K, hK, hzK⟩,
              notMem_names_of_other_child hwn hK₀ hK hKK₀ hK₀w hH hzK⟩
      · rintro ⟨rfl | ⟨K, hK, hzK⟩, hzH⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨K.removeChild w u₁, ⟨K, hK, rfl⟩, ?_⟩
          by_cases hKK₀ : K = K₀
          · subst hKK₀; exact (ih K hK (hwn.children K hK) hK₀w hH hHu).mpr ⟨hzK, hzH⟩
          · rw [removeChild_eq_self_of_ne_child hwn hK₀ hK hKK₀ hK₀w]
            exact hzK

theorem NestedSequent.edges_removeChild_subset [DecidableEq Name] (w u₁ : Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.removeChild w u₁).edges ⊆ G.edges
  | .node u sg fs cs, ⟨a, b⟩, hab => by
    have ih : ∀ K ∈ cs, (K.removeChild w u₁).edges ⊆ K.edges :=
      fun K _ ↦ edges_removeChild_subset w u₁ K
    by_cases huw : u = w
    · subst huw
      rw [removeChild_def, mapNode_node_self, mem_edges_node] at hab
      rw [mem_edges_node]
      rcases hab with ⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hKab⟩
      · exact Or.inl ⟨rfl, K, List.mem_of_mem_filter hK, rfl⟩
      · exact Or.inr ⟨K, List.mem_of_mem_filter hK, hKab⟩
    · rw [removeChild_def, mapNode_node_ne huw, mem_edges_node] at hab
      simp only [List.mem_map] at hab
      rw [mem_edges_node]
      rcases hab with ⟨rfl, _, ⟨K, hK, rfl⟩, rfl⟩ | ⟨_, ⟨K, hK, rfl⟩, hKab⟩
      · exact Or.inl ⟨rfl, K, hK, by rw [← removeChild_def, name_removeChild]⟩
      · exact Or.inr ⟨K, hK, ih K hK hKab⟩

theorem NestedSequent.mem_edges_removeChild_of_notMem [DecidableEq Name] {w u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg fs cs H}, G.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
      ∀ {a b}, (a, b) ∈ G.edges → a ∉ H.names → (a, b) ≠ (w, u₁) →
      (a, b) ∈ (G.removeChild w u₁).edges
  | .node u sg₀ fs₀ cs₀, hwn, sg, fs, cs, H, hfind, hH, hHu, a, b, hab, haH, hne => by
    have ih : ∀ K ∈ cs₀, K.WellNamed → ∀ {sg fs cs H},
        K.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
        ∀ {a b}, (a, b) ∈ K.edges → a ∉ H.names → (a, b) ≠ (w, u₁) →
        (a, b) ∈ (K.removeChild w u₁).edges :=
      fun K _ ↦ mem_edges_removeChild_of_notMem
    by_cases huw : u = w
    · subst huw
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [removeChild_def, mapNode_node_self, mem_edges_node]
      rw [mem_edges_node] at hab
      rcases hab with ⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hKab⟩
      · have hKne : K.name ≠ u₁ := fun heq ↦ hne (congrArg (a, ·) heq)
        exact Or.inl ⟨rfl, K, List.mem_filter.mpr ⟨hK, decide_eq_true hKne⟩, rfl⟩
      · have hKne := child_name_ne_of_notMem_names hwn hH hK hHu
          (K.mem_names_of_mem_edges hKab).1 haH
        exact Or.inr ⟨K, List.mem_filter.mpr ⟨hK, decide_eq_true hKne⟩, hKab⟩
    · rw [findNode?_node_ne huw] at hfind
      obtain ⟨K₀, hK₀, hK₀w⟩ := findNodeList?_eq_some_mem hfind
      rw [removeChild_def, mapNode_node_ne huw, mem_edges_node]
      simp only [List.mem_map]
      rw [mem_edges_node] at hab
      rcases hab with ⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hKab⟩
      · exact Or.inl ⟨rfl, K.mapNode w _, ⟨K, hK, rfl⟩, by rw [← removeChild_def, name_removeChild]⟩
      · refine Or.inr ⟨K.mapNode w _, ⟨K, hK, rfl⟩, ?_⟩
        rw [← removeChild_def]
        by_cases hKK₀ : K = K₀
        · subst hKK₀; exact ih K hK (hwn.children K hK) hK₀w hH hHu hKab haH hne
        · rw [removeChild_eq_self_of_ne_child hwn hK₀ hK hKK₀ hK₀w]
          exact hKab

theorem NestedSequent.mem_vertices_removeChild_iff [DecidableEq Name] {w u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {sg fs cs H}, G.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
      ∀ {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)},
        v ∈ (G.removeChild w u₁).vertices ↔ v ∈ G.vertices ∧ v.1 ∉ H.names
  | .node u sg₀ fs₀ cs₀, hwn, sg, fs, cs, H, hfind, hH, hHu, ⟨a, sga, fsa⟩ => by
    have ih : ∀ K ∈ cs₀, K.WellNamed → ∀ {sg fs cs H},
        K.findNode? w = some (sg, fs, cs) → H ∈ cs → H.name = u₁ →
        ∀ {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)},
          v ∈ (K.removeChild w u₁).vertices ↔ v ∈ K.vertices ∧ v.1 ∉ H.names :=
      fun K _ ↦ mem_vertices_removeChild_iff
    have hnd := nodup_children_of_node hwn
    by_cases huw : u = w
    · subst huw
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [removeChild_def, mapNode_node_self, mem_vertices_node, mem_vertices_node]
      simp only [List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨K, ⟨hK, hKne⟩, hvK⟩)
        · exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun huH ↦ hnd.1 (List.mem_flatMap.mpr ⟨H, hH, huH⟩)⟩
        · exact ⟨Or.inr ⟨K, hK, hvK⟩, WellNamed.child_notMem_names_of_ne hnd.2 hK hH
            (fun heq ↦ hKne (heq ▸ hHu)) (fst_mem_names_of_mem_vertices hvK)⟩
      · rintro ⟨⟨rfl, rfl, rfl⟩ | ⟨K, hK, hvK⟩, haH⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · have hKne := child_name_ne_of_notMem_names hwn hH hK hHu
            (fst_mem_names_of_mem_vertices hvK) haH
          exact Or.inr ⟨K, ⟨hK, hKne⟩, hvK⟩
    · rw [findNode?_node_ne huw] at hfind
      obtain ⟨K₀, hK₀, hK₀w⟩ := findNodeList?_eq_some_mem hfind
      rw [removeChild_def, mapNode_node_ne huw, mem_vertices_node, mem_vertices_node]
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, ⟨K, hK, rfl⟩, hv⟩)
        · exact ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun haH ↦ hnd.1 (List.mem_flatMap.mpr
            ⟨K₀, hK₀, findNode?_mem_children_names_subset hK₀w H hH a haH⟩)⟩
        · rw [← removeChild_def] at hv
          by_cases hKK₀ : K = K₀
          · subst hKK₀
            obtain ⟨hvK, haH⟩ := (ih K hK (hwn.children K hK) hK₀w hH hHu).mp hv
            exact ⟨Or.inr ⟨K, hK, hvK⟩, haH⟩
          · rw [removeChild_eq_self_of_ne_child hwn hK₀ hK hKK₀ hK₀w] at hv
            exact ⟨Or.inr ⟨K, hK, hv⟩, notMem_names_of_other_child hwn hK₀ hK hKK₀ hK₀w hH
              (fst_mem_names_of_mem_vertices hv)⟩
      · rintro ⟨⟨rfl, rfl, rfl⟩ | ⟨K, hK, hvK⟩, haH⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · refine Or.inr ⟨K.removeChild w u₁, ⟨K, hK, rfl⟩, ?_⟩
          by_cases hKK₀ : K = K₀
          · subst hKK₀; exact (ih K hK (hwn.children K hK) hK₀w hH hHu).mpr ⟨hvK, haH⟩
          · rw [removeChild_eq_self_of_ne_child hwn hK₀ hK hKK₀ hK₀w]
            exact hvK

theorem NestedSequent.freeVars_removeChild_subset [DecidableEq Name] (w u₁ : Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.removeChild w u₁).freeVars ⊆ G.freeVars
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.removeChild w u₁).freeVars ⊆ K.freeVars :=
      fun K _ ↦ freeVars_removeChild_subset w u₁ K
    by_cases huw : u = w
    · subst huw
      rw [removeChild_def, mapNode_node_self, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_filter] at hx ⊢
      rcases hx with hxloc | ⟨K, ⟨hK, _⟩, hxK⟩
      · exact Or.inl hxloc
      · exact Or.inr ⟨K, hK, hxK⟩
    · rw [removeChild_def, mapNode_node_ne huw, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map] at hx ⊢
      rcases hx with hxloc | ⟨_, ⟨K, hK, rfl⟩, hxK⟩
      · exact Or.inl hxloc
      · exact Or.inr ⟨K, hK, ih K hK (by simpa [removeChild_def] using hxK)⟩

theorem NestedSequent.subst_removeChild [DecidableEq Name] (w u₁ : Name) (x : Var)
    (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.removeChild w u₁).subst x t = (G.subst x t).removeChild w u₁
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.removeChild w u₁).subst x t = (K.subst x t).removeChild w u₁ :=
      fun K _ ↦ subst_removeChild w u₁ x t K
    by_cases huw : u = w
    · subst huw
      simp only [removeChild_def, mapNode_node_self, subst_node, List.filter_map]
      congr 1
      simp only [Function.comp_def, name_subst]
    · rw [removeChild_def, mapNode_node_ne huw, subst_node, subst_node, removeChild_def,
        mapNode_node_ne huw, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun K hK ↦ ih K hK

theorem NestedSequent.renameName_removeChild [DecidableEq Name] (g : Name → Name) (w u₁ : Name) :
    ∀ {G : NestedSequent Name Var Con Rel},
      Set.InjOn g {z | z ∈ G.names} → w ∈ G.names → u₁ ∈ G.names →
      (G.removeChild w u₁).renameName g = (G.renameName g).removeChild (g w) (g u₁)
  | .node u sg fs cs, hinj, hw, hu₁ => by
    have ih : ∀ K ∈ cs, Set.InjOn g {z | z ∈ K.names} → w ∈ K.names → u₁ ∈ K.names →
        (K.removeChild w u₁).renameName g = (K.renameName g).removeChild (g w) (g u₁) :=
      fun K _ ↦ renameName_removeChild g w u₁
    have hinjK : ∀ K ∈ cs, Set.InjOn g {z | z ∈ K.names} := fun K hK ↦ hinj.mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      rw [names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
    by_cases huw : u = w
    · subst huw
      simp only [removeChild_def, mapNode_node_self, renameName_node]
      congr 1
      refine list_map_filter_congr (renameName g) _ _ fun K hK ↦ ?_
      have hK_in : K.name ∈ (NestedSequent.node u sg fs cs).names := by
        rw [names_node]
        exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, K.name_mem_names⟩)
      simp only [name_renameName, decide_eq_decide]
      exact not_congr ⟨fun h ↦ hinj hK_in hu₁ h, fun h ↦ congrArg g h⟩
    · have hguw : g u ≠ g w := fun heq ↦ huw (hinj (by simp) hw heq)
      rw [removeChild_def, mapNode_node_ne huw, renameName_node, renameName_node, removeChild_def,
        mapNode_node_ne hguw, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [← removeChild_def]
      by_cases hwK : w ∈ K.names
      · by_cases huK : u₁ ∈ K.names
        · exact ih K hK (hinjK K hK) hwK huK
        · have hu_not : g u₁ ∉ (K.renameName g).names := by
            rw [names_renameName, List.mem_map]
            rintro ⟨z, hz, hgz⟩
            have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
              rw [names_node]; exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
            exact huK (hinj hzG hu₁ hgz ▸ hz)
          rw [removeChild_eq_self_of_not_mem_edges fun h ↦ huK (K.mem_names_of_mem_edges h).2,
            removeChild_eq_self_of_not_mem_edges fun h ↦
              hu_not ((K.renameName g).mem_names_of_mem_edges h).2]
      · have hw_not : g w ∉ (K.renameName g).names := by
          rw [names_renameName, List.mem_map]
          rintro ⟨z, hz, hgz⟩
          have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
            rw [names_node]; exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
          exact hwK (hinj hzG hw hgz ▸ hz)
        rw [removeChild_eq_self_of_not_mem_edges fun h ↦ hwK (K.mem_names_of_mem_edges h).1,
          removeChild_eq_self_of_not_mem_edges fun h ↦
            hw_not ((K.renameName g).mem_names_of_mem_edges h).1]

theorem NodeEqv.removeChild [DecidableEq Name] (w u₁ : Name) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
      NodeEqv G₁ G₂ → NodeEqv (G₁.removeChild w u₁) (G₂.removeChild w u₁)
  | .node u sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm => by
    have ih : ∀ K₁ ∈ cs₁, ∀ K₂, NodeEqv K₁ K₂ →
        NodeEqv (K₁.removeChild w u₁) (K₂.removeChild w u₁) :=
      fun K₁ _ _ h ↦ NodeEqv.removeChild w u₁ h
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.removeChild_def, NestedSequent.mapNode_node_self]
      exact NodeEqv.node u hsg hfs (forall₂_filter_nodeEqv u₁ hcs) (hperm.filter _)
    · simp only [NestedSequent.removeChild_def, NestedSequent.mapNode_node_ne huw]
      have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
          (∀ K₁ ∈ l₁, ∀ K₂, NodeEqv K₁ K₂ →
            NodeEqv (K₁.removeChild w u₁) (K₂.removeChild w u₁)) →
          List.Forall₂ NodeEqv l₁ l₂ →
          List.Forall₂ NodeEqv (l₁.map fun K ↦ K.removeChild w u₁)
            (l₂.map fun K ↦ K.removeChild w u₁) := by
        intro l₁ l₂ ih' hf
        induction hf with
        | nil => exact .nil
        | @cons a b r₁ r₂ hab _ ih_f =>
          exact .cons (ih' a List.mem_cons_self b hab)
            (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
      have aux' := aux ih hcs
      simp only [NestedSequent.removeChild_def] at aux'
      exact NodeEqv.node u hsg hfs aux' (hperm.map _)

end

end RemoveChildSection

end Papers.arxiv_2604_18403
