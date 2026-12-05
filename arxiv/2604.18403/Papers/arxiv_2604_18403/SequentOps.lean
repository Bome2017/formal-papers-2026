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

public import Papers.arxiv_2604_18403.NestedSequent

/-!
# Nested Sequent Local Node Editing Operations

Node-level local editing operations (`mapNode`, `mapLocal`, `addForm`, `addTerm`, `setForms`,
`setSig`) on `NestedSequent` trees for `arXiv:2604.18403v1`, with preservation of names,
well-namedness, tree edges, vertices, free variables, lookup `findNode?`, substitution `subst`,
and name renaming `renameName`.

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.mapNode`: arbitrary node-level rewrite at name `w`.
- `Papers.arxiv_2604_18403.NestedSequent.mapLocal`, `addForm`, `addTerm`, `setForms`, `setSig`:
  local signature/formula edits at node `w` preserving names and tree structure.

## Source correspondence

- `body-nested-systems2.tex:7-25`, `body-nested-systems2.tex:329-347` (`def:nested-systems`):
  component-level local edits (`mapLocal`, `addForm`, `addTerm`, `setForms`, `setSig`).

## Formalization Notes

None in local node editing operations.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section MapNodeAndEdits

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Map the signature, formula list, and child list of node `w` in `G`. -/
def NestedSequent.mapNode [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel)) :
    NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel
  | .node u sg fs cs =>
    if u = w then
      let res := f sg fs cs
      .node u res.1 res.2.1 res.2.2
    else
      .node u sg fs (cs.map (mapNode w f))

@[simp] theorem NestedSequent.name_mapNode [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel))
    (G : NestedSequent Name Var Con Rel) : (G.mapNode w f).name = G.name := by
  cases G with
  | node u sg fs cs =>
    rw [NestedSequent.mapNode]
    split_ifs <;> simp

theorem NestedSequent.mapNode_node_self [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel))
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).mapNode w f =
      .node w (f sg fs cs).1 (f sg fs cs).2.1 (f sg fs cs).2.2 := by
  simp [NestedSequent.mapNode]

theorem NestedSequent.mapNode_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel))
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).mapNode w f = .node u sg fs (cs.map (mapNode w f)) := by
  simp [NestedSequent.mapNode, hne]

private theorem list_map_eq_self_of_mem {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: rest, h => by
    rw [List.map_cons, h a List.mem_cons_self,
      list_map_eq_self_of_mem fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

theorem NestedSequent.mapNode_eq_self_of_notMem [DecidableEq Name] {w : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (NestedSequent Name Var Con Rel) →
      List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel)) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∉ G.names → G.mapNode w f = G
  | .node u sg fs cs, hmem => by
    have ih : ∀ H ∈ cs, w ∉ H.names → H.mapNode w f = H :=
      fun H _ ↦ mapNode_eq_self_of_notMem f
    simp only [names_node, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hmem
    rw [mapNode_node_ne (Ne.symm hmem.1)]
    congr 1
    exact list_map_eq_self_of_mem fun H hH ↦ ih H hH (hmem.2 H hH)

/-- Update only the signature and formulas at node `w`, preserving its children. -/
def NestedSequent.mapLocal [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapNode w (fun sg fs cs ↦ ((f sg fs).1, (f sg fs).2, cs))

theorem NestedSequent.mapLocal_def [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) :
    G.mapLocal w f = G.mapNode w (fun sg fs cs ↦ ((f sg fs).1, (f sg fs).2, cs)) := by
  conv_lhs => unfold NestedSequent.mapLocal

@[simp] theorem NestedSequent.mapLocal_node_self [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).mapLocal w f = .node w (f sg fs).1 (f sg fs).2 cs := by
  rw [mapLocal_def, mapNode_node_self]

theorem NestedSequent.mapLocal_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).mapLocal w f =
      .node u sg fs (cs.map (mapLocal w f)) := by
  rw [mapLocal_def, mapNode_node_ne hne]
  rfl

@[simp] theorem NestedSequent.name_mapLocal [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) : (G.mapLocal w f).name = G.name := by
  rw [mapLocal_def, name_mapNode]

theorem NestedSequent.mapLocal_eq_self_of_notMem [DecidableEq Name] {w : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    {G : NestedSequent Name Var Con Rel} (hmem : w ∉ G.names) : G.mapLocal w f = G := by
  rw [mapLocal_def]
  exact mapNode_eq_self_of_notMem _ hmem

private theorem flatMap_map_congr_ops {α β : Type*} {l : List α} {f : α → α} {g : α → List β}
    (h : ∀ a ∈ l, g (f a) = g a) : (l.map f).flatMap g = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

@[simp] theorem NestedSequent.names_mapLocal [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ G : NestedSequent Name Var Con Rel, (G.mapLocal w f).names = G.names
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.mapLocal w f).names = H.names := fun H _ ↦ names_mapLocal w f H
    by_cases h : u = w
    · subst h; rw [mapLocal_node_self]; simp
    · rw [mapLocal_node_ne h, names_node, names_node]
      exact congrArg (u :: ·) (flatMap_map_congr_ops ih)

@[simp] theorem NestedSequent.wellNamed_mapLocal_iff [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) : (G.mapLocal w f).WellNamed ↔ G.WellNamed := by
  rw [wellNamed_iff, wellNamed_iff, names_mapLocal]

@[simp] theorem NestedSequent.edges_mapLocal [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ G : NestedSequent Name Var Con Rel, (G.mapLocal w f).edges = G.edges
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.mapLocal w f).edges = H.edges := fun H _ ↦ edges_mapLocal w f H
    by_cases h : u = w
    · subst h; rw [mapLocal_node_self]; ext ⟨a, b⟩; simp
    · rw [mapLocal_node_ne h]
      ext ⟨a, b⟩
      rw [mem_edges_node, mem_edges_node]
      simp only [List.mem_map]
      constructor
      · rintro (⟨rfl, _, ⟨H, hH, rfl⟩, rfl⟩ | ⟨_, ⟨H, hH, rfl⟩, hab⟩)
        · exact Or.inl ⟨rfl, H, hH, by simp⟩
        · exact Or.inr ⟨H, hH, by rwa [ih H hH] at hab⟩
      · rintro (⟨rfl, H, hH, rfl⟩ | ⟨H, hH, hab⟩)
        · exact Or.inl ⟨rfl, H.mapLocal w f, ⟨H, hH, rfl⟩, by simp⟩
        · exact Or.inr ⟨H.mapLocal w f, ⟨H, hH, rfl⟩, by rwa [ih H hH]⟩

theorem NestedSequent.mem_vertices_mapLocal_ne [DecidableEq Name] {w u : Name} (hne : u ≠ w)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs},
      (u, sg, fs) ∈ (G.mapLocal w f).vertices ↔ (u, sg, fs) ∈ G.vertices
  | .node a sg₀ fs₀ cs, sg, fs => by
    have ih : ∀ H ∈ cs, ∀ {sg fs},
        (u, sg, fs) ∈ (H.mapLocal w f).vertices ↔ (u, sg, fs) ∈ H.vertices :=
      fun H _ ↦ mem_vertices_mapLocal_ne hne f
    by_cases haw : a = w
    · subst haw
      rw [mapLocal_node_self, mem_vertices_node, mem_vertices_node]
      simp [hne]
    · rw [mapLocal_node_ne haw, mem_vertices_node, mem_vertices_node]
      simp only [List.mem_map]
      exact or_congr_right ⟨fun ⟨_, ⟨H, hH, rfl⟩, hmem⟩ ↦ ⟨H, hH, (ih H hH).mp hmem⟩,
        fun ⟨H, hH, hmem⟩ ↦ ⟨H.mapLocal w f, ⟨H, hH, rfl⟩, (ih H hH).mpr hmem⟩⟩

theorem NestedSequent.mem_vertices_mapLocal_iff [DecidableEq Name] {w : Name}
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed → ∀ {u sg fs},
      (u, sg, fs) ∈ (G.mapLocal w f).vertices ↔
        (u ≠ w ∧ (u, sg, fs) ∈ G.vertices) ∨
        (u = w ∧ ∃ sg₀ fs₀, (w, sg₀, fs₀) ∈ G.vertices ∧
          sg = (f sg₀ fs₀).1 ∧ fs = (f sg₀ fs₀).2)
  | .node a sg₀ fs₀ cs, hwn, u, sg, fs => by
    have ih : ∀ H ∈ cs, H.WellNamed → ∀ {u sg fs},
        (u, sg, fs) ∈ (H.mapLocal w f).vertices ↔
          (u ≠ w ∧ (u, sg, fs) ∈ H.vertices) ∨
          (u = w ∧ ∃ sg₁ fs₁, (w, sg₁, fs₁) ∈ H.vertices ∧
            sg = (f sg₁ fs₁).1 ∧ fs = (f sg₁ fs₁).2) :=
      fun H _ ↦ mem_vertices_mapLocal_iff f
    by_cases haw : a = w
    · subst haw
      rw [mapLocal_node_self]
      have hnd := hwn
      rw [wellNamed_iff, names_node, List.nodup_cons] at hnd
      have hnot : ∀ H ∈ cs, ∀ {sg' fs'}, (a, sg', fs') ∉ H.vertices :=
        fun H hH _ _ hv ↦ hnd.1 (List.mem_flatMap.mpr ⟨H, hH, fst_mem_names_of_mem_vertices hv⟩)
      simp only [mem_vertices_node, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨H, hH, hv⟩)
        · exact Or.inr ⟨rfl, sg₀, fs₀, Or.inl (by simp), rfl, rfl⟩
        · by_cases hua : u = a
          · subst hua; exact absurd hv (hnot H hH)
          · exact Or.inl ⟨hua, Or.inr ⟨H, hH, hv⟩⟩
      · rintro (⟨hne, ⟨rfl, _⟩ | ⟨H, hH, hv⟩⟩ |
          ⟨rfl, sg₁, fs₁, ⟨_, rfl, rfl⟩ | ⟨H, hH, hv⟩, rfl, rfl⟩)
        · exact absurd rfl hne
        · exact Or.inr ⟨H, hH, hv⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact absurd hv (hnot H hH)
    · rw [mapLocal_node_ne haw]
      simp only [mem_vertices_node, Prod.mk.injEq, List.mem_map]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, ⟨H, hH, rfl⟩, hv⟩)
        · exact Or.inl ⟨haw, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rcases (ih H hH (hwn.children H hH)).mp hv with
            ⟨hne, hmem⟩ | ⟨rfl, sg₁, fs₁, hmem, h1, h2⟩
          · exact Or.inl ⟨hne, Or.inr ⟨H, hH, hmem⟩⟩
          · exact Or.inr ⟨rfl, sg₁, fs₁, Or.inr ⟨H, hH, hmem⟩, h1, h2⟩
      · rintro (⟨hne, ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hv⟩⟩ |
          ⟨huw, sg₁, fs₁, ⟨hEq, _⟩ | ⟨H, hH, hv⟩, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr ⟨H.mapLocal w f, ⟨H, hH, rfl⟩,
            (ih H hH (hwn.children H hH)).mpr (Or.inl ⟨hne, hv⟩)⟩
        · exact absurd hEq.symm haw
        · subst huw
          exact Or.inr ⟨H.mapLocal u f, ⟨H, hH, rfl⟩,
            (ih H hH (hwn.children H hH)).mpr (Or.inr ⟨rfl, sg₁, fs₁, hv, rfl, rfl⟩)⟩

theorem NestedSequent.freeVars_mapLocal_subset [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (S : Set Var)
    (hf : ∀ sg fs, (⋃ t ∈ (f sg fs).1, t.freeVars) ∪ (⋃ φ ∈ (f sg fs).2, φ.freeVars) ⊆
      (⋃ t ∈ sg, t.freeVars) ∪ (⋃ φ ∈ fs, φ.freeVars) ∪ S) :
    ∀ G : NestedSequent Name Var Con Rel, (G.mapLocal w f).freeVars ⊆ G.freeVars ∪ S
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.mapLocal w f).freeVars ⊆ H.freeVars ∪ S :=
      fun H _ ↦ freeVars_mapLocal_subset w f S hf H
    by_cases h : u = w
    · subst h
      rw [mapLocal_node_self, freeVars_node, freeVars_node]
      intro x hx
      rcases hx with hxloc | hxcs
      · rcases hf sg fs hxloc with hx0 | hxS
        · exact Or.inl (Or.inl hx0)
        · exact Or.inr hxS
      · exact Or.inl (Or.inr hxcs)
    · rw [mapLocal_node_ne h, freeVars_node, freeVars_node]
      intro x hx
      rcases hx with hxloc | hxcs
      · exact Or.inl (Or.inl hxloc)
      · simp only [Set.mem_iUnion, exists_prop, List.mem_map] at hxcs
        obtain ⟨_, ⟨H, hH, rfl⟩, hxH⟩ := hxcs
        rcases ih H hH hxH with hxH' | hxS
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, hxH'⟩))
        · exact Or.inr hxS

theorem NestedSequent.findNode?_mapLocal_self [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mapLocal w f).findNode? w = (G.findNode? w).map fun p ↦
        ((f p.1 p.2.1).1, (f p.1 p.2.1).2, p.2.2)
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.mapLocal w f).findNode? w = (H.findNode? w).map fun p ↦
        ((f p.1 p.2.1).1, (f p.1 p.2.1).2, p.2.2) :=
      fun H _ ↦ findNode?_mapLocal_self w f H
    by_cases h : u = w
    · subst h; rw [mapLocal_node_self]; simp
    · rw [mapLocal_node_ne h, findNode?_node_ne h, findNode?_node_ne h]
      induction cs with
      | nil => simp
      | cons H rest ih_cs =>
        rw [List.map_cons, findNodeList?_cons, findNodeList?_cons, ih H List.mem_cons_self]
        cases H.findNode? w with
        | none => exact ih_cs fun K hK ↦ ih K (List.mem_cons_of_mem H hK)
        | some p => simp

private theorem findNode?_child_names_subset [DecidableEq Name] {v : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? v = some (sg, fs, cs) → ∀ K ∈ cs, ∀ z ∈ K.names, z ∈ G.names
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hfind, K, hK, z, hz => by
    by_cases huv : u = v
    · subst huv
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
    · rw [NestedSequent.findNode?_node_ne huv] at hfind
      have aux : ∀ {l : List (NestedSequent Name Var Con Rel)},
          (∀ H ∈ l, H.findNode? v = some (sg, fs, cs) →
            ∀ K ∈ cs, ∀ z ∈ K.names, z ∈ H.names) →
          NestedSequent.findNodeList? v l = some (sg, fs, cs) →
          ∃ H ∈ l, ∀ K ∈ cs, ∀ z ∈ K.names, z ∈ H.names := by
        intro l hl hfl
        induction l with
        | nil => simp at hfl
        | cons H rest ih_l =>
          rw [NestedSequent.findNodeList?_cons] at hfl
          cases hHv : H.findNode? v with
          | some p =>
            rw [hHv, Option.some.injEq] at hfl
            subst hfl
            exact ⟨H, List.mem_cons_self, hl H List.mem_cons_self hHv⟩
          | none =>
            rw [hHv] at hfl
            obtain ⟨H', hH', hsub⟩ :=
              ih_l (fun M hM ↦ hl M (List.mem_cons_of_mem H hM)) hfl
            exact ⟨H', List.mem_cons_of_mem H hH', hsub⟩
      obtain ⟨H, hH, hsub⟩ := aux (fun H _ ↦ findNode?_child_names_subset) hfind
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨H, hH, hsub K hK z hz⟩)

theorem NestedSequent.findNode?_mapLocal_ne [DecidableEq Name] {w v : Name} (hne : v ≠ w)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      (G.mapLocal w f).findNode? v = (G.findNode? v).map fun p ↦
        (p.1, p.2.1, p.2.2.map (mapLocal w f))
  | .node u sg fs cs, hwn => by
    have ih : ∀ H ∈ cs, H.WellNamed → (H.mapLocal w f).findNode? v = (H.findNode? v).map fun p ↦
        (p.1, p.2.1, p.2.2.map (mapLocal w f)) :=
      fun H _ ↦ findNode?_mapLocal_ne hne f
    by_cases hw : u = w
    · subst hw
      rw [mapLocal_node_self, findNode?_node_ne hne.symm, findNode?_node_ne hne.symm]
      have hnd := hwn
      rw [wellNamed_iff, names_node, List.nodup_cons] at hnd
      have hnot : ∀ H ∈ cs, u ∉ H.names := fun H hH huH ↦
        hnd.1 (List.mem_flatMap.mpr ⟨H, hH, huH⟩)
      clear ih hwn hnd
      induction cs with
      | nil => simp
      | cons H rest ih_cs =>
        rw [findNodeList?_cons]
        cases hHv : H.findNode? v with
        | none =>
          exact ih_cs fun K hK ↦ hnot K (List.mem_cons_of_mem H hK)
        | some p =>
          simp only [Option.map_some, Option.some.injEq]
          symm
          congr 2
          exact list_map_eq_self_of_mem fun K hK ↦
            mapLocal_eq_self_of_notMem f fun huK ↦
              hnot H List.mem_cons_self (findNode?_child_names_subset hHv K hK u huK)
    · rw [mapLocal_node_ne hw]
      by_cases hv : u = v
      · subst hv; simp
      · rw [findNode?_node_ne hv, findNode?_node_ne hv]
        have hch : ∀ H ∈ cs, H.WellNamed := hwn.children
        clear hwn hw hv
        induction cs with
        | nil => simp
        | cons H rest ih_cs =>
          rw [List.map_cons, findNodeList?_cons, findNodeList?_cons,
            ih H List.mem_cons_self (hch H List.mem_cons_self)]
          cases H.findNode? v with
          | none =>
            exact ih_cs (fun K hK ↦ ih K (List.mem_cons_of_mem H hK))
              (fun K hK ↦ hch K (List.mem_cons_of_mem H hK))
          | some p => simp

theorem NestedSequent.subst_mapLocal [DecidableEq Name] (w : Name) (x : Var) (t : Term Var Con)
    (f₁ f₂ : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf : ∀ sg fs,
      ((f₁ sg fs).1.map (fun r ↦ r.subst x t), (f₁ sg fs).2.map (Formula.subst x t)) =
        f₂ (sg.map (fun r ↦ r.subst x t)) (fs.map (Formula.subst x t))) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mapLocal w f₁).subst x t = (G.subst x t).mapLocal w f₂
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.mapLocal w f₁).subst x t = (H.subst x t).mapLocal w f₂ :=
      fun H _ ↦ subst_mapLocal w x t f₁ f₂ hf H
    by_cases h : u = w
    · subst h
      rw [mapLocal_node_self, subst_node, subst_node, mapLocal_node_self]
      have h' := hf sg fs
      rw [Prod.ext_iff] at h'
      dsimp only at h'
      rw [h'.1, h'.2]
    · rw [mapLocal_node_ne h, subst_node, subst_node, mapLocal_node_ne h, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun H hH ↦ ?_
      dsimp only [Function.comp_apply]
      exact ih H hH

theorem NestedSequent.renameName_mapLocal [DecidableEq Name] (g : Name → Name) (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel},
      Set.InjOn g {z | z ∈ G.names} → w ∈ G.names →
      (G.mapLocal w f).renameName g = (G.renameName g).mapLocal (g w) f
  | .node u sg fs cs, hinj, hw => by
    have ih : ∀ H ∈ cs, Set.InjOn g {z | z ∈ H.names} → w ∈ H.names →
        (H.mapLocal w f).renameName g = (H.renameName g).mapLocal (g w) f :=
      fun H _ ↦ renameName_mapLocal g w f
    by_cases h : u = w
    · subst h; simp
    · have hguw : g u ≠ g w := fun heq ↦ h (hinj (by simp) hw heq)
      rw [mapLocal_node_ne h, renameName_node, renameName_node, mapLocal_node_ne hguw, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left fun H hH ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hwH : w ∈ H.names
      · have hinjH : Set.InjOn g {z | z ∈ H.names} := hinj.mono fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          rw [names_node]
          exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨H, hH, hz⟩)
        exact ih H hH hinjH hwH
      · have hnot : g w ∉ (H.renameName g).names := by
          rw [names_renameName, List.mem_map]
          rintro ⟨z, hz, hgz⟩
          have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
            rw [names_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨H, hH, hz⟩)
          exact hwH (hinj hzG hw hgz ▸ hz)
        rw [mapLocal_eq_self_of_notMem f hwH, mapLocal_eq_self_of_notMem f hnot]

/-- Prepend a formula `φ` to node `w` in `G`. -/
def NestedSequent.addForm [DecidableEq Name] (w : Name) (φ : Formula Var Con Rel 0)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun sg fs ↦ (sg, φ :: fs))

/-- Prepend a term `t` to the signature of node `w` in `G`. -/
def NestedSequent.addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun sg fs ↦ (t :: sg, fs))

/-- Replace the formula list at node `w` in `G`. -/
def NestedSequent.setForms [DecidableEq Name] (w : Name) (fs' : List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun sg _ ↦ (sg, fs'))

/-- Replace the signature list at node `w` in `G`. -/
def NestedSequent.setSig [DecidableEq Name] (w : Name) (sg' : List (Term Var Con))
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun _ fs ↦ (sg', fs))

theorem NestedSequent.addForm_def [DecidableEq Name] (w : Name) (φ : Formula Var Con Rel 0)
    (G : NestedSequent Name Var Con Rel) :
    G.addForm w φ = G.mapLocal w (fun sg fs ↦ (sg, φ :: fs)) := by
  conv_lhs => unfold NestedSequent.addForm

theorem NestedSequent.addTerm_def [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    G.addTerm w t = G.mapLocal w (fun sg fs ↦ (t :: sg, fs)) := by
  conv_lhs => unfold NestedSequent.addTerm

theorem NestedSequent.setForms_def [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (G : NestedSequent Name Var Con Rel) :
    G.setForms w fs' = G.mapLocal w (fun sg _ ↦ (sg, fs')) := by
  conv_lhs => unfold NestedSequent.setForms

theorem NestedSequent.setSig_def [DecidableEq Name] (w : Name) (sg' : List (Term Var Con))
    (G : NestedSequent Name Var Con Rel) :
    G.setSig w sg' = G.mapLocal w (fun _ fs ↦ (sg', fs)) := by
  conv_lhs => unfold NestedSequent.setSig

@[simp] theorem NestedSequent.name_addForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).name = G.name := by rw [addForm_def, name_mapLocal]

@[simp] theorem NestedSequent.name_addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) : (G.addTerm w t).name = G.name := by
  rw [addTerm_def, name_mapLocal]

@[simp] theorem NestedSequent.name_setForms [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (G : NestedSequent Name Var Con Rel) :
    (G.setForms w fs').name = G.name := by rw [setForms_def, name_mapLocal]

@[simp] theorem NestedSequent.name_setSig [DecidableEq Name] (w : Name)
    (sg' : List (Term Var Con)) (G : NestedSequent Name Var Con Rel) :
    (G.setSig w sg').name = G.name := by rw [setSig_def, name_mapLocal]

@[simp] theorem NestedSequent.names_addForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).names = G.names := by rw [addForm_def, names_mapLocal]

@[simp] theorem NestedSequent.names_addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    (G.addTerm w t).names = G.names := by rw [addTerm_def, names_mapLocal]

@[simp] theorem NestedSequent.names_setForms [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (G : NestedSequent Name Var Con Rel) :
    (G.setForms w fs').names = G.names := by rw [setForms_def, names_mapLocal]

@[simp] theorem NestedSequent.names_setSig [DecidableEq Name] (w : Name)
    (sg' : List (Term Var Con)) (G : NestedSequent Name Var Con Rel) :
    (G.setSig w sg').names = G.names := by rw [setSig_def, names_mapLocal]

@[simp] theorem NestedSequent.edges_addForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).edges = G.edges := by rw [addForm_def, edges_mapLocal]

@[simp] theorem NestedSequent.edges_addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    (G.addTerm w t).edges = G.edges := by rw [addTerm_def, edges_mapLocal]

@[simp] theorem NestedSequent.edges_setForms [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (G : NestedSequent Name Var Con Rel) :
    (G.setForms w fs').edges = G.edges := by rw [setForms_def, edges_mapLocal]

@[simp] theorem NestedSequent.edges_setSig [DecidableEq Name] (w : Name)
    (sg' : List (Term Var Con)) (G : NestedSequent Name Var Con Rel) :
    (G.setSig w sg').edges = G.edges := by rw [setSig_def, edges_mapLocal]

@[simp] theorem NestedSequent.wellNamed_addForm_iff [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).WellNamed ↔ G.WellNamed := by rw [addForm_def, wellNamed_mapLocal_iff]

@[simp] theorem NestedSequent.wellNamed_addTerm_iff [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    (G.addTerm w t).WellNamed ↔ G.WellNamed := by rw [addTerm_def, wellNamed_mapLocal_iff]

@[simp] theorem NestedSequent.wellNamed_setForms_iff [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (G : NestedSequent Name Var Con Rel) :
    (G.setForms w fs').WellNamed ↔ G.WellNamed := by rw [setForms_def, wellNamed_mapLocal_iff]

@[simp] theorem NestedSequent.wellNamed_setSig_iff [DecidableEq Name] (w : Name)
    (sg' : List (Term Var Con)) (G : NestedSequent Name Var Con Rel) :
    (G.setSig w sg').WellNamed ↔ G.WellNamed := by rw [setSig_def, wellNamed_mapLocal_iff]

theorem NestedSequent.freeVars_addForm_subset [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).freeVars ⊆ G.freeVars ∪ φ.freeVars := by
  rw [addForm_def]
  refine freeVars_mapLocal_subset w _ φ.freeVars (fun sg fs x hx ↦ ?_) G
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons] at hx ⊢
  rcases hx with hsg | ⟨ψ, rfl | hfs, hxψ⟩
  · exact Or.inl (Or.inl hsg)
  · exact Or.inr hxψ
  · exact Or.inl (Or.inr ⟨ψ, hfs, hxψ⟩)

theorem NestedSequent.freeVars_addTerm_subset [DecidableEq Name] (w : Name)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.addTerm w t).freeVars ⊆ G.freeVars ∪ t.freeVars := by
  rw [addTerm_def]
  refine freeVars_mapLocal_subset w _ t.freeVars (fun sg fs x hx ↦ ?_) G
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons] at hx ⊢
  rcases hx with ⟨r, rfl | hsg, hxr⟩ | hfs
  · exact Or.inr hxr
  · exact Or.inl (Or.inl ⟨r, hsg, hxr⟩)
  · exact Or.inl (Or.inr hfs)

theorem NestedSequent.subst_addForm [DecidableEq Name] (w : Name) (φ : Formula Var Con Rel 0)
    (x : Var) (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).subst x t = (G.subst x t).addForm w (φ.subst x t) := by
  rw [addForm_def, addForm_def]
  exact subst_mapLocal w x t _ _ (fun _ _ ↦ rfl) G

theorem NestedSequent.subst_addTerm [DecidableEq Name] (w : Name) (r : Term Var Con)
    (x : Var) (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.addTerm w r).subst x t = (G.subst x t).addTerm w (r.subst x t) := by
  rw [addTerm_def, addTerm_def]
  exact subst_mapLocal w x t _ _ (fun _ _ ↦ rfl) G

theorem NestedSequent.subst_setForms [DecidableEq Name] (w : Name)
    (fs' : List (Formula Var Con Rel 0)) (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    (G.setForms w fs').subst x t = (G.subst x t).setForms w (fs'.map (Formula.subst x t)) := by
  rw [setForms_def, setForms_def]
  exact subst_mapLocal w x t _ _ (fun _ _ ↦ rfl) G

theorem NestedSequent.subst_setSig [DecidableEq Name] (w : Name) (sg' : List (Term Var Con))
    (x : Var) (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.setSig w sg').subst x t = (G.subst x t).setSig w (sg'.map (fun r ↦ r.subst x t)) := by
  rw [setSig_def, setSig_def]
  exact subst_mapLocal w x t _ _ (fun _ _ ↦ rfl) G

theorem NestedSequent.renameName_addForm [DecidableEq Name] (g : Name → Name) (w : Name)
    (φ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel}
    (hinj : Set.InjOn g {z | z ∈ G.names}) (hw : w ∈ G.names) :
    (G.addForm w φ).renameName g = (G.renameName g).addForm (g w) φ := by
  rw [addForm_def, addForm_def]
  exact renameName_mapLocal g w _ hinj hw

theorem NestedSequent.renameName_addTerm [DecidableEq Name] (g : Name → Name) (w : Name)
    (t : Term Var Con) {G : NestedSequent Name Var Con Rel}
    (hinj : Set.InjOn g {z | z ∈ G.names}) (hw : w ∈ G.names) :
    (G.addTerm w t).renameName g = (G.renameName g).addTerm (g w) t := by
  rw [addTerm_def, addTerm_def]
  exact renameName_mapLocal g w _ hinj hw

theorem NestedSequent.renameName_setForms [DecidableEq Name] (g : Name → Name) (w : Name)
    (fs' : List (Formula Var Con Rel 0)) {G : NestedSequent Name Var Con Rel}
    (hinj : Set.InjOn g {z | z ∈ G.names}) (hw : w ∈ G.names) :
    (G.setForms w fs').renameName g = (G.renameName g).setForms (g w) fs' := by
  rw [setForms_def, setForms_def]
  exact renameName_mapLocal g w _ hinj hw

theorem NestedSequent.renameName_setSig [DecidableEq Name] (g : Name → Name) (w : Name)
    (sg' : List (Term Var Con)) {G : NestedSequent Name Var Con Rel}
    (hinj : Set.InjOn g {z | z ∈ G.names}) (hw : w ∈ G.names) :
    (G.setSig w sg').renameName g = (G.renameName g).setSig (g w) sg' := by
  rw [setSig_def, setSig_def]
  exact renameName_mapLocal g w _ hinj hw

end

end MapNodeAndEdits

end Papers.arxiv_2604_18403
