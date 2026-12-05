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

public import Papers.arxiv_2604_18403.SequentOps

/-!
# Nested Sequent Child Attachment, Removal, Merging, and Shifting

Tree-level structural edits on `NestedSequent` for `arXiv:2604.18403v1`: `addChild` (appending
a nested sub-sequent at node `w`), along with invariants for names, well-namedness, edges,
vertices, free variables, substitution, and name renaming.

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.addChild`: attach a nested sub-sequent at node `w`.

## Source correspondence

- `body-nested-systems2.tex:329-347` (`def:nested-systems`): child nesting operation `addChild`.

## Formalization Notes

None in `addChild`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section ChildEdits

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Prepend a child sub-sequent `H` to node `w` in `G`. -/
def NestedSequent.addChild [DecidableEq Name] (w : Name)
    (G H : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapNode w (fun sg fs cs ↦ (sg, fs, H :: cs))

theorem NestedSequent.addChild_def [DecidableEq Name] (w : Name)
    (G H : NestedSequent Name Var Con Rel) :
    G.addChild w H = G.mapNode w (fun sg fs cs ↦ (sg, fs, H :: cs)) := by
  conv_lhs => unfold NestedSequent.addChild

@[simp] theorem NestedSequent.addChild_node_self [DecidableEq Name] (w : Name)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) (H : NestedSequent Name Var Con Rel) :
    (NestedSequent.node w sg fs cs).addChild w H = .node w sg fs (H :: cs) := by
  rw [addChild_def, mapNode_node_self]

theorem NestedSequent.addChild_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) (H : NestedSequent Name Var Con Rel) :
    (NestedSequent.node u sg fs cs).addChild w H =
      .node u sg fs (cs.map (fun K ↦ K.addChild w H)) := by
  rw [addChild_def, mapNode_node_ne hne]
  rfl

@[simp] theorem NestedSequent.name_addChild [DecidableEq Name] (w : Name)
    (G H : NestedSequent Name Var Con Rel) : (G.addChild w H).name = G.name := by
  rw [addChild_def, name_mapNode]

theorem NestedSequent.mem_names_addChild [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ (G : NestedSequent Name Var Con Rel) {z : Name},
      z ∈ (G.addChild w H).names ↔ z ∈ G.names ∨ (w ∈ G.names ∧ z ∈ H.names)
  | .node u sg fs cs, z => by
    have ih : ∀ K ∈ cs, ∀ {y},
        y ∈ (K.addChild w H).names ↔ y ∈ K.names ∨ (w ∈ K.names ∧ y ∈ H.names) :=
      fun K _ ↦ mem_names_addChild w H K
    by_cases h : u = w
    · subst h
      rw [addChild_node_self, names_node, names_node, List.flatMap_cons, List.mem_cons,
        List.mem_cons, List.mem_append]
      tauto
    · rw [addChild_node_ne h, names_node, names_node]
      simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨K, hK, rfl⟩, hz⟩)
        · exact Or.inl (Or.inl rfl)
        · rw [ih K hK] at hz
          rcases hz with hzK | ⟨hwK, hzH⟩
          · exact Or.inl (Or.inr ⟨K, hK, hzK⟩)
          · exact Or.inr ⟨Or.inr ⟨K, hK, hwK⟩, hzH⟩
      · rintro ((rfl | ⟨K, hK, hzK⟩) | ⟨hmem, hzH⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨K.addChild w H, ⟨K, hK, rfl⟩,
            by rw [ih K hK]; exact Or.inl hzK⟩
        · rcases hmem with rfl | ⟨K, hK, hwK⟩
          · exact absurd rfl h
          · exact Or.inr ⟨K.addChild w H, ⟨K, hK, rfl⟩,
              by rw [ih K hK]; exact Or.inr ⟨hwK, hzH⟩⟩

theorem NestedSequent.WellNamed.addChild [DecidableEq Name] {w : Name}
    {H : NestedSequent Name Var Con Rel} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed → H.WellNamed →
      (∀ z ∈ H.names, z ∉ G.names) → (G.addChild w H).WellNamed
  | .node u sg fs cs, hG, hH, hdisj => by
    have ih : ∀ K ∈ cs, K.WellNamed → H.WellNamed →
        (∀ z ∈ H.names, z ∉ K.names) → (K.addChild w H).WellNamed :=
      fun K _ ↦ WellNamed.addChild
    rw [wellNamed_iff] at hH
    by_cases h : u = w
    · subst h
      rw [addChild_node_self, wellNamed_iff, names_node, List.nodup_cons, List.flatMap_cons,
        List.nodup_append]
      rw [wellNamed_iff, names_node, List.nodup_cons] at hG
      refine ⟨?_, hH, hG.2, ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with huH | hucs
        · exact hdisj u huH (by rw [names_node]; exact List.mem_cons_self)
        · exact hG.1 hucs
      · intro a ha b hb heq
        subst heq
        exact hdisj a ha (by rw [names_node]; exact List.mem_cons_of_mem u hb)
    · rw [addChild_node_ne h, wellNamed_iff, names_node, List.nodup_cons]
      have hG' := hG
      rw [wellNamed_iff, names_node, List.nodup_cons] at hG'
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨K', hK', huK'⟩ := hmem
        rw [List.mem_map] at hK'
        obtain ⟨K, hK, rfl⟩ := hK'
        rw [mem_names_addChild] at huK'
        rcases huK' with huK | ⟨_, huH⟩
        · exact hG'.1 (List.mem_flatMap.mpr ⟨K, hK, huK⟩)
        · exact hdisj u huH (by rw [names_node]; exact List.mem_cons_self)
      · clear h
        have hnd : (cs.flatMap names).Nodup := hG'.2
        have hH' : H.WellNamed := (wellNamed_iff H).mpr hH
        have hdisjK : ∀ K ∈ cs, ∀ z ∈ H.names, z ∉ K.names := by
          intro K hK z hz hzK
          have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
            rw [names_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hzK⟩)
          exact hdisj z hz hzG
        have ihK : ∀ K ∈ cs, (K.addChild w H).names.Nodup := fun K hK ↦
          (wellNamed_iff _).mp (ih K hK (hG.children K hK) hH' (hdisjK K hK))
        have hw_unique : ∀ K₁ ∈ cs, ∀ K₂ ∈ cs, w ∈ K₁.names → w ∈ K₂.names → K₁ = K₂ := by
          clear ih ihK hdisjK hG hG' hdisj hH hH'
          induction cs with
          | nil => intro _ h₁; simp at h₁
          | cons A rest ih_c =>
            intro K₁ hK₁ K₂ hK₂ hw₁ hw₂
            rw [List.flatMap_cons, List.nodup_append] at hnd
            rcases List.mem_cons.mp hK₁ with rfl | hK₁'
            · rcases List.mem_cons.mp hK₂ with rfl | hK₂'
              · rfl
              · exact absurd rfl (hnd.2.2 _ hw₁ _ (List.mem_flatMap.mpr ⟨K₂, hK₂', hw₂⟩))
            · rcases List.mem_cons.mp hK₂ with rfl | hK₂'
              · exact absurd rfl (hnd.2.2 _ hw₂ _ (List.mem_flatMap.mpr ⟨K₁, hK₁', hw₁⟩))
              · exact ih_c hnd.2.1 K₁ hK₁' K₂ hK₂' hw₁ hw₂
        clear hG hG' ih hH hH' hdisj
        induction cs with
        | nil => simp
        | cons A rest ih_cs =>
          rw [List.map_cons, List.flatMap_cons, List.nodup_append]
          rw [List.flatMap_cons, List.nodup_append] at hnd
          refine ⟨ihK A List.mem_cons_self,
            ih_cs hnd.2.1 (fun K hK ↦ hdisjK K (List.mem_cons_of_mem A hK))
              (fun K hK ↦ ihK K (List.mem_cons_of_mem A hK))
              (fun K₁ h₁ K₂ h₂ ↦ hw_unique K₁ (List.mem_cons_of_mem A h₁) K₂
                (List.mem_cons_of_mem A h₂)), ?_⟩
          intro a ha b hb heq
          subst heq
          rw [mem_names_addChild] at ha
          rw [List.mem_flatMap] at hb
          obtain ⟨B', hB', haB'⟩ := hb
          rw [List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          rw [mem_names_addChild] at haB'
          rcases ha with haA | ⟨hwA, haH⟩
          · rcases haB' with haB | ⟨_, haH⟩
            · exact hnd.2.2 a haA a (List.mem_flatMap.mpr ⟨B, hB, haB⟩) rfl
            · exact hdisjK A List.mem_cons_self a haH haA
          · rcases haB' with haB | ⟨hwB, _⟩
            · exact hdisjK B (List.mem_cons_of_mem A hB) a haH haB
            · have hAB : A = B := hw_unique A List.mem_cons_self B (List.mem_cons_of_mem A hB)
                hwA hwB
              subst hAB
              exact hnd.2.2 w hwA w (List.mem_flatMap.mpr ⟨A, hB, hwB⟩) rfl

theorem NestedSequent.edges_addChild [DecidableEq Name] {w : Name}
    {H : NestedSequent Name Var Con Rel} :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names →
      (G.addChild w H).edges = insert (w, H.name) (G.edges ∪ H.edges)
  | .node u sg fs cs, hw => by
    have ih : ∀ K ∈ cs, w ∈ K.names →
        (K.addChild w H).edges = insert (w, H.name) (K.edges ∪ H.edges) :=
      fun K _ ↦ edges_addChild
    by_cases h : u = w
    · subst h
      rw [addChild_node_self]
      ext ⟨a, b⟩
      simp only [mem_edges_node, List.mem_cons, Set.mem_insert_iff, Set.mem_union, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, K, rfl | hK, rfl⟩ | ⟨K, rfl | hK, hab⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, K, hK, rfl⟩))
        · exact Or.inr (Or.inr hab)
        · exact Or.inr (Or.inl (Or.inr ⟨K, hK, hab⟩))
      · rintro (⟨rfl, rfl⟩ | (⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hab⟩) | hab)
        · exact Or.inl ⟨rfl, H, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨rfl, K, Or.inr hK, rfl⟩
        · exact Or.inr ⟨K, Or.inr hK, hab⟩
        · exact Or.inr ⟨H, Or.inl rfl, hab⟩
    · rw [addChild_node_ne h]
      rw [names_node, List.mem_cons] at hw
      obtain ⟨K₀, hK₀, hwK₀⟩ := List.mem_flatMap.mp (hw.resolve_left (Ne.symm h))
      ext ⟨a, b⟩
      simp only [mem_edges_node, List.mem_map, Set.mem_insert_iff, Set.mem_union, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, _, ⟨K, hK, rfl⟩, rfl⟩ | ⟨_, ⟨K, hK, rfl⟩, hab⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, K, hK, by simp⟩))
        · by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK] at hab
            rcases hab with hab | hab | hab
            · rw [Prod.ext_iff] at hab
              exact Or.inl hab
            · exact Or.inr (Or.inl (Or.inr ⟨K, hK, hab⟩))
            · exact Or.inr (Or.inr hab)
          · rw [addChild_def, mapNode_eq_self_of_notMem _ hwK] at hab
            exact Or.inr (Or.inl (Or.inr ⟨K, hK, hab⟩))
      · rintro (⟨haw, hbn⟩ | (⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hab⟩) | hab)
        · refine Or.inr ⟨K₀.addChild w H, ⟨K₀, hK₀, rfl⟩, ?_⟩
          rw [ih K₀ hK₀ hwK₀]; exact Or.inl (Prod.ext haw hbn)
        · exact Or.inl ⟨rfl, K.addChild w H, ⟨K, hK, rfl⟩, by simp⟩
        · refine Or.inr ⟨K.addChild w H, ⟨K, hK, rfl⟩, ?_⟩
          by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK]; exact Or.inr (Or.inl hab)
          · rw [addChild_def, mapNode_eq_self_of_notMem _ hwK]; exact hab
        · refine Or.inr ⟨K₀.addChild w H, ⟨K₀, hK₀, rfl⟩, ?_⟩
          rw [ih K₀ hK₀ hwK₀]; exact Or.inr (Or.inr hab)

theorem NestedSequent.mem_vertices_addChild [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ (G : NestedSequent Name Var Con Rel)
      {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)},
      v ∈ (G.addChild w H).vertices ↔ v ∈ G.vertices ∨ (w ∈ G.names ∧ v ∈ H.vertices)
  | .node u sg fs cs, v => by
    have ih : ∀ K ∈ cs, ∀ {y},
        y ∈ (K.addChild w H).vertices ↔ y ∈ K.vertices ∨ (w ∈ K.names ∧ y ∈ H.vertices) :=
      fun K _ ↦ mem_vertices_addChild w H K
    by_cases h : u = w
    · subst h
      rw [addChild_node_self, mem_vertices_node, mem_vertices_node, names_node]
      simp only [List.mem_cons, List.mem_flatMap, exists_eq_or_imp, true_or, true_and]
      constructor
      · rintro (rfl | h | ⟨K, hK, hv⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨K, hK, hv⟩)
      · rintro ((rfl | ⟨K, hK, hv⟩) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨K, hK, hv⟩)
        · exact Or.inr (Or.inl h)
    · rw [addChild_node_ne h, mem_vertices_node, mem_vertices_node, names_node]
      simp only [List.mem_map, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨_, ⟨K, hK, rfl⟩, hv⟩)
        · exact Or.inl (Or.inl rfl)
        · rw [ih K hK] at hv
          rcases hv with hvK | ⟨hwK, hvH⟩
          · exact Or.inl (Or.inr ⟨K, hK, hvK⟩)
          · exact Or.inr ⟨Or.inr ⟨K, hK, hwK⟩, hvH⟩
      · rintro ((rfl | ⟨K, hK, hvK⟩) | ⟨rfl | ⟨K, hK, hwK⟩, hvH⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨K.addChild w H, ⟨K, hK, rfl⟩, (ih K hK).mpr (Or.inl hvK)⟩
        · exact absurd rfl h
        · exact Or.inr ⟨K.addChild w H, ⟨K, hK, rfl⟩, (ih K hK).mpr (Or.inr ⟨hwK, hvH⟩)⟩

theorem NestedSequent.freeVars_addChild_subset [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ G : NestedSequent Name Var Con Rel, (G.addChild w H).freeVars ⊆ G.freeVars ∪ H.freeVars
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.addChild w H).freeVars ⊆ K.freeVars ∪ H.freeVars :=
      fun K _ ↦ freeVars_addChild_subset w H K
    by_cases h : u = w
    · subst h
      rw [addChild_node_self, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons] at hx ⊢
      rcases hx with hxloc | ⟨K, rfl | hK, hxK⟩
      · exact Or.inl (Or.inl hxloc)
      · exact Or.inr hxK
      · exact Or.inl (Or.inr ⟨K, hK, hxK⟩)
    · rw [addChild_node_ne h, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map] at hx ⊢
      rcases hx with hxloc | ⟨_, ⟨K, hK, rfl⟩, hxK⟩
      · exact Or.inl (Or.inl hxloc)
      · rcases ih K hK hxK with hxK' | hxH
        · exact Or.inl (Or.inr ⟨K, hK, hxK'⟩)
        · exact Or.inr hxH

theorem NestedSequent.subst_addChild [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) (x : Var) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.addChild w H).subst x t = (G.subst x t).addChild w (H.subst x t)
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.addChild w H).subst x t = (K.subst x t).addChild w (H.subst x t) :=
      fun K _ ↦ subst_addChild w H x t K
    by_cases h : u = w
    · subst h; simp
    · rw [addChild_node_ne h, subst_node, subst_node, addChild_node_ne h, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      exact ih K hK

theorem NestedSequent.renameName_addChild [DecidableEq Name] (g : Name → Name) (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ {G : NestedSequent Name Var Con Rel},
      Set.InjOn g {z | z ∈ G.names} → w ∈ G.names →
      (G.addChild w H).renameName g = (G.renameName g).addChild (g w) (H.renameName g)
  | .node u sg fs cs, hinj, hw => by
    have ih : ∀ K ∈ cs, Set.InjOn g {z | z ∈ K.names} → w ∈ K.names →
        (K.addChild w H).renameName g = (K.renameName g).addChild (g w) (H.renameName g) :=
      fun K _ ↦ renameName_addChild g w H
    by_cases h : u = w
    · subst h; simp
    · have hguw : g u ≠ g w := fun heq ↦ h (hinj (by simp) hw heq)
      rw [addChild_node_ne h, renameName_node, renameName_node, addChild_node_ne hguw, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hwK : w ∈ K.names
      · have hinjK : Set.InjOn g {z | z ∈ K.names} := hinj.mono fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          rw [names_node]
          exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
        exact ih K hK hinjK hwK
      · have hnot : g w ∉ (K.renameName g).names := by
          rw [names_renameName, List.mem_map]
          rintro ⟨z, hz, hgz⟩
          have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
            rw [names_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
          exact hwK (hinj hzG hw hgz ▸ hz)
        rw [addChild_def, mapNode_eq_self_of_notMem _ hwK,
          addChild_def, mapNode_eq_self_of_notMem _ hnot]

end

end ChildEdits

end Papers.arxiv_2604_18403
