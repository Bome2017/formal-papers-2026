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

public import Papers.arxiv_2604_18403.SequentTreeOps

/-!
# Node-Wise Multiset Equivalence on Nested Sequents

Recursive node-wise multiset equivalence `NodeEqv` on `NestedSequent` trees (`List.Perm` on
node signatures, formulas, and child sub-sequents), together with equivalence laws (`refl`, `symm`,
`trans`), invariance of structural invariants (`name`, `names_perm`, `wellNamed_iff`, `edges_eq`,
`freeVars_eq`, `mem_vertices`), and congruence under substitution, name renaming, and node edits.

## Main declarations

- `Papers.arxiv_2604_18403.NodeEqv`: node-wise multiset equivalence on `NestedSequent`.
- `Papers.arxiv_2604_18403.NodeEqv.refl`, `symm`, `trans`: equivalence relation laws.
- `Papers.arxiv_2604_18403.NodeEqv.mem_vertices`, `edges_eq`, `freeVars_eq`, `wellNamed_iff`:
  preservation of vertices, tree edges, free variables, and well-namedness.
- `Papers.arxiv_2604_18403.NodeEqv.subst`, `renameName`, `mapLocal`, `addChild`: congruences.

## Source correspondence

- `body-nested-systems2.tex:7-25`, `body-nested-systems2.tex:329-347` (`def:nested-systems`):
  component multiset equivalence congruence `NodeEqv`.

## Formalization Notes

None in node-wise multiset equivalence.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section NodeEquivalence

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Node-wise multiset equivalence (`Perm` of signatures, formulas, and children recursively). -/
inductive NodeEqv : NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel → Prop
  | node (w : Name) {sg₁ sg₂ : List (Term Var Con)}
      {fs₁ fs₂ : List (Formula Var Con Rel 0)}
      {cs₁ cs₁' cs₂ : List (NestedSequent Name Var Con Rel)} :
      sg₁.Perm sg₂ → fs₁.Perm fs₂ →
      List.Forall₂ NodeEqv cs₁ cs₁' → cs₁'.Perm cs₂ →
      NodeEqv (.node w sg₁ fs₁ cs₁) (.node w sg₂ fs₂ cs₂)

theorem NodeEqv.refl : ∀ G : NestedSequent Name Var Con Rel, NodeEqv G G
  | .node w sg fs cs =>
    NodeEqv.node w List.Perm.rfl List.Perm.rfl
      (List.forall₂_same.mpr fun H _ ↦ NodeEqv.refl H) List.Perm.rfl

private theorem forall₂_perm_swap {α : Type*} {R : α → α → Prop} {l₁ l₂ l₃ : List α}
    (h₁₂ : List.Forall₂ R l₁ l₂) (h₂₃ : l₂.Perm l₃) :
    ∃ l₁', l₁.Perm l₁' ∧ List.Forall₂ R l₁' l₃ := by
  induction h₂₃ generalizing l₁ with
  | nil =>
    cases h₁₂
    exact ⟨[], .nil, .nil⟩
  | @cons x l₂ l₃ _ ih =>
    cases h₁₂ with
    | cons hxy hrest =>
      obtain ⟨l₁', hp, hf⟩ := ih hrest
      exact ⟨_ :: l₁', hp.cons _, hf.cons hxy⟩
  | @swap x y l =>
    cases h₁₂ with
    | cons hy hrest =>
      cases hrest with
      | cons hx hrest' =>
        exact ⟨_, List.Perm.swap _ _ _, (hrest'.cons hy).cons hx⟩
  | @trans l₂ l₂' l₃ _ _ ih₁ ih₂ =>
    obtain ⟨l₁', hp₁, hf₁⟩ := ih₁ h₁₂
    obtain ⟨l₁'', hp₂, hf₂⟩ := ih₂ hf₁
    exact ⟨l₁'', hp₁.trans hp₂, hf₂⟩

private theorem perm_forall₂_swap {α : Type*} {R : α → α → Prop} {l₁ l₁' l₂ : List α}
    (hp : l₁.Perm l₁') (hf : List.Forall₂ R l₁' l₂) :
    ∃ l₂', List.Forall₂ R l₁ l₂' ∧ l₂'.Perm l₂ := by
  induction hp generalizing l₂ with
  | nil =>
    cases hf
    exact ⟨[], .nil, .nil⟩
  | @cons x l₁ l₁' _ ih =>
    cases hf with
    | cons hxy hrest =>
      obtain ⟨l₂', hf', hp'⟩ := ih hrest
      exact ⟨_ :: l₂', hf'.cons hxy, hp'.cons _⟩
  | @swap x y l =>
    cases hf with
    | cons hy hrest =>
      cases hrest with
      | cons hx hrest' =>
        exact ⟨_, (hrest'.cons hy).cons hx, List.Perm.swap _ _ _⟩
  | @trans l₁ l₁' l₁'' _ _ ih₁ ih₂ =>
    obtain ⟨l₂', hf₁, hp₁⟩ := ih₂ hf
    obtain ⟨l₂'', hf₂, hp₂⟩ := ih₁ hf₁
    exact ⟨l₂'', hf₂, hp₂.trans hp₁⟩

private theorem forall₂_flip_mem {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, ∀ b, R a b → R b a) → List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₁
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hs, .cons h r =>
    .cons (hs _ List.mem_cons_self _ h)
      (forall₂_flip_mem (fun a ha ↦ hs a (List.mem_cons_of_mem _ ha)) r)

private theorem forall₂_trans_mem {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ l₃ : List α}, (∀ a ∈ l₁, ∀ b c, R a b → R b c → R a c) →
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | [], [], [], _, .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, ht, .cons h₁ r₁, .cons h₂ r₂ =>
    .cons (ht _ List.mem_cons_self _ _ h₁ h₂)
      (forall₂_trans_mem (fun a ha ↦ ht a (List.mem_cons_of_mem _ ha)) r₁ r₂)

theorem NodeEqv.symm : ∀ {G₁ G₂ : NestedSequent Name Var Con Rel}, NodeEqv G₁ G₂ → NodeEqv G₂ G₁
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm => by
    obtain ⟨cs₁', hp, hf⟩ := forall₂_perm_swap hcs hperm
    have ih : ∀ a ∈ cs₁', ∀ b, NodeEqv a b → NodeEqv b a := by
      intro a ha b hab
      have ha₁ : a ∈ cs₁ := hp.mem_iff.mpr ha
      have : sizeOf a < sizeOf (NestedSequent.node w sg₁ fs₁ cs₁) := by
        have hlt := List.sizeOf_lt_of_mem ha₁
        simp only [NestedSequent.node.sizeOf_spec]
        omega
      exact NodeEqv.symm hab
    exact NodeEqv.node w hsg.symm hfs.symm (forall₂_flip_mem ih hf) hp.symm
termination_by G₁ => sizeOf G₁

theorem NodeEqv.trans : ∀ {G₁ G₂ G₃ : NestedSequent Name Var Con Rel},
    NodeEqv G₁ G₂ → NodeEqv G₂ G₃ → NodeEqv G₁ G₃
  | .node w sg₁ fs₁ cs₁, .node _ _ _ _, .node _ _ _ _,
      .node _ hsg₁ hfs₁ hcs₁ hp₁, .node _ hsg₂ hfs₂ hcs₂ hp₂ => by
    obtain ⟨cs₁'', hp₁'', hf₁''⟩ := forall₂_perm_swap hcs₁ hp₁
    have ih : ∀ a ∈ cs₁'', ∀ b c, NodeEqv a b → NodeEqv b c → NodeEqv a c := by
      intro a ha b c hab hbc
      have ha₁ : a ∈ cs₁ := hp₁''.mem_iff.mpr ha
      have : sizeOf a < sizeOf (NestedSequent.node w sg₁ fs₁ cs₁) := by
        have hlt := List.sizeOf_lt_of_mem ha₁
        simp only [NestedSequent.node.sizeOf_spec]
        omega
      exact NodeEqv.trans hab hbc
    obtain ⟨cs₁''', hf_final, hp_final⟩ :=
      perm_forall₂_swap hp₁'' (forall₂_trans_mem ih hf₁'' hcs₂)
    exact NodeEqv.node w (hsg₁.trans hsg₂) (hfs₁.trans hfs₂) hf_final (hp_final.trans hp₂)
termination_by G₁ => sizeOf G₁

theorem NodeEqv.name {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    G₁.name = G₂.name := by
  cases h; simp

private theorem perm_flatMap_of_forall₂ {α β : Type*} {R : α → α → Prop}
    {f : α → List β} :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, ∀ b, R a b → (f a).Perm (f b)) →
      List.Forall₂ R l₁ l₂ → (l₁.flatMap f).Perm (l₂.flatMap f)
  | [], [], _, .nil => .nil
  | a :: _, b :: _, hf, .cons h r => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hf a List.mem_cons_self b h).append
      (perm_flatMap_of_forall₂ (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) r)

private theorem perm_flatMap_of_perm {α β : Type*} {f : α → List β} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap _ _ _ =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem NodeEqv.names_perm : ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
    NodeEqv G₁ G₂ → G₁.names.Perm G₂.names
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ _ _ hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ → H₁.names.Perm H₂.names :=
      fun H₁ _ _ h ↦ names_perm h
    rw [NestedSequent.names_node, NestedSequent.names_node]
    exact ((perm_flatMap_of_forall₂ ih hcs).trans (perm_flatMap_of_perm hperm)).cons w

theorem NodeEqv.wellNamed_iff {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    G₁.WellNamed ↔ G₂.WellNamed := by
  rw [NestedSequent.wellNamed_iff, NestedSequent.wellNamed_iff]
  exact h.names_perm.nodup_iff

theorem NodeEqv.edges_eq : ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
    NodeEqv G₁ G₂ → G₁.edges = G₂.edges
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ _ _ hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ → H₁.edges = H₂.edges :=
      fun H₁ _ _ h ↦ edges_eq h
    have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
        (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ → H₁.edges = H₂.edges) →
        List.Forall₂ NodeEqv l₁ l₂ →
        ∀ a b, ((a = w ∧ ∃ H ∈ l₁, H.name = b) ∨ ∃ H ∈ l₁, (a, b) ∈ H.edges) ↔
          ((a = w ∧ ∃ H ∈ l₂, H.name = b) ∨ ∃ H ∈ l₂, (a, b) ∈ H.edges) := by
      intro l₁ l₂ ih' hf a b
      induction hf with
      | nil => simp
      | @cons H₁ H₂ t₁ t₂ h₁₂ ht ih_f =>
        have hname := h₁₂.name
        have hedge := ih' H₁ List.mem_cons_self H₂ h₁₂
        have ih_t := ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem H₁ hK)
        simp only [List.mem_cons]
        constructor
        · rintro (⟨haw, K, rfl | hK, hKb⟩ | ⟨K, rfl | hK, hab⟩)
          · exact Or.inl ⟨haw, H₂, Or.inl rfl, hname ▸ hKb⟩
          · obtain ⟨haw', K', hK', hK'b⟩ | ⟨K', hK', hab'⟩ :=
              ih_t.mp (Or.inl ⟨haw, K, hK, hKb⟩)
            · exact Or.inl ⟨haw', K', Or.inr hK', hK'b⟩
            · exact Or.inr ⟨K', Or.inr hK', hab'⟩
          · exact Or.inr ⟨H₂, Or.inl rfl, hedge ▸ hab⟩
          · rcases ih_t.mp (Or.inr ⟨K, hK, hab⟩) with
              ⟨haw', K', hK', hK'b⟩ | ⟨K', hK', hab'⟩
            · exact Or.inl ⟨haw', K', Or.inr hK', hK'b⟩
            · exact Or.inr ⟨K', Or.inr hK', hab'⟩
        · rintro (⟨haw, K, rfl | hK, hKb⟩ | ⟨K, rfl | hK, hab⟩)
          · exact Or.inl ⟨haw, H₁, Or.inl rfl, hname.symm ▸ hKb⟩
          · rcases ih_t.mpr (Or.inl ⟨haw, K, hK, hKb⟩) with
              ⟨haw', K', hK', hK'b⟩ | ⟨K', hK', hab'⟩
            · exact Or.inl ⟨haw', K', Or.inr hK', hK'b⟩
            · exact Or.inr ⟨K', Or.inr hK', hab'⟩
          · exact Or.inr ⟨H₁, Or.inl rfl, hedge ▸ hab⟩
          · rcases ih_t.mpr (Or.inr ⟨K, hK, hab⟩) with
              ⟨haw', K', hK', hK'b⟩ | ⟨K', hK', hab'⟩
            · exact Or.inl ⟨haw', K', Or.inr hK', hK'b⟩
            · exact Or.inr ⟨K', Or.inr hK', hab'⟩
    ext ⟨a, b⟩
    rw [NestedSequent.mem_edges_node, NestedSequent.mem_edges_node, aux ih hcs a b]
    constructor
    · rintro (⟨rfl, H, hH, rfl⟩ | ⟨H, hH, hab⟩)
      · exact Or.inl ⟨rfl, H, hperm.mem_iff.mp hH, rfl⟩
      · exact Or.inr ⟨H, hperm.mem_iff.mp hH, hab⟩
    · rintro (⟨rfl, H, hH, rfl⟩ | ⟨H, hH, hab⟩)
      · exact Or.inl ⟨rfl, H, hperm.mem_iff.mpr hH, rfl⟩
      · exact Or.inr ⟨H, hperm.mem_iff.mpr hH, hab⟩

theorem NodeEqv.freeVars_eq : ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
    NodeEqv G₁ G₂ → G₁.freeVars = G₂.freeVars
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂,
      .node _ (cs₁' := cs₁') hsg hfs hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ → H₁.freeVars = H₂.freeVars :=
      fun H₁ _ _ h ↦ freeVars_eq h
    have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
        (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ → H₁.freeVars = H₂.freeVars) →
        List.Forall₂ NodeEqv l₁ l₂ →
        (⋃ H ∈ l₁, H.freeVars) = (⋃ H ∈ l₂, H.freeVars) := by
      intro l₁ l₂ ih' hf
      induction hf with
      | nil => simp
      | @cons H₁ H₂ t₁ t₂ h₁₂ ht ih_f =>
        have hfv := ih' H₁ List.mem_cons_self H₂ h₁₂
        have iht := ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem H₁ hK)
        ext x
        simp only [Set.mem_iUnion, exists_prop, List.mem_cons]
        constructor
        · rintro ⟨K, rfl | hK, hx⟩
          · exact ⟨H₂, Or.inl rfl, hfv ▸ hx⟩
          · obtain ⟨K', hK', hx'⟩ := Set.mem_iUnion₂.mp
              ((Set.ext_iff.mp iht x).mp (Set.mem_iUnion₂.mpr ⟨K, hK, hx⟩))
            exact ⟨K', Or.inr hK', hx'⟩
        · rintro ⟨K, rfl | hK, hx⟩
          · exact ⟨H₁, Or.inl rfl, hfv ▸ hx⟩
          · obtain ⟨K', hK', hx'⟩ := Set.mem_iUnion₂.mp
              ((Set.ext_iff.mp iht x).mpr (Set.mem_iUnion₂.mpr ⟨K, hK, hx⟩))
            exact ⟨K', Or.inr hK', hx'⟩
    rw [NestedSequent.freeVars_node, NestedSequent.freeVars_node]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    have hts : (∃ t ∈ sg₁, x ∈ t.freeVars) ↔ ∃ t ∈ sg₂, x ∈ t.freeVars :=
      exists_congr fun t ↦ and_congr_left fun _ ↦ hsg.mem_iff
    have hfs' : (∃ φ ∈ fs₁, x ∈ φ.freeVars) ↔ ∃ φ ∈ fs₂, x ∈ φ.freeVars :=
      exists_congr fun φ ↦ and_congr_left fun _ ↦ hfs.mem_iff
    have hcs₁ : (⋃ H ∈ cs₁, H.freeVars) = ⋃ H ∈ cs₁', H.freeVars := aux ih hcs
    have hcs₂ : (∃ H ∈ cs₁', x ∈ H.freeVars) ↔ ∃ H ∈ cs₂, x ∈ H.freeVars :=
      exists_congr fun H ↦ and_congr_left fun _ ↦ hperm.mem_iff
    have hcs' : (∃ H ∈ cs₁, x ∈ H.freeVars) ↔ ∃ H ∈ cs₂, x ∈ H.freeVars := by
      have h1 := Set.ext_iff.mp hcs₁ x
      simp only [Set.mem_iUnion, exists_prop] at h1
      exact h1.trans hcs₂
    exact (hts.or hfs').or hcs'

theorem NodeEqv.mem_vertices : ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
    NodeEqv G₁ G₂ → ∀ {u sg₁ fs₁}, (u, sg₁, fs₁) ∈ G₁.vertices →
      ∃ sg₂ fs₂, sg₁.Perm sg₂ ∧ fs₁.Perm fs₂ ∧ (u, sg₂, fs₂) ∈ G₂.vertices
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm, u, sg, fs, hv => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ → ∀ {u sg' fs'},
        (u, sg', fs') ∈ H₁.vertices →
          ∃ sg'' fs'', sg'.Perm sg'' ∧ fs'.Perm fs'' ∧ (u, sg'', fs'') ∈ H₂.vertices :=
      fun H₁ _ _ h ↦ mem_vertices h
    rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H₁, hH₁, hvH⟩
    · exact ⟨sg₂, fs₂, hsg, hfs, by simp⟩
    · have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
          (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ → ∀ {u sg' fs'},
            (u, sg', fs') ∈ H₁.vertices →
              ∃ sg'' fs'', sg'.Perm sg'' ∧ fs'.Perm fs'' ∧ (u, sg'', fs'') ∈ H₂.vertices) →
          List.Forall₂ NodeEqv l₁ l₂ →
          ∀ {H₁}, H₁ ∈ l₁ → (u, sg, fs) ∈ H₁.vertices →
            ∃ H₂ ∈ l₂, ∃ sg'' fs'',
              sg.Perm sg'' ∧ fs.Perm fs'' ∧ (u, sg'', fs'') ∈ H₂.vertices := by
        intro l₁ l₂ ih' hf H hH hmem
        induction hf with
        | nil => simp at hH
        | @cons a b t₁ t₂ hab _ ih_f =>
          rcases List.mem_cons.mp hH with rfl | hH'
          · obtain ⟨sg'', fs'', hp1, hp2, hm⟩ := ih' H List.mem_cons_self b hab hmem
            exact ⟨b, List.mem_cons_self, sg'', fs'', hp1, hp2, hm⟩
          · obtain ⟨H₂, hH₂, sg'', fs'', hp1, hp2, hm⟩ :=
              ih_f (fun K hK ↦ ih' K (List.mem_cons_of_mem _ hK)) hH'
            exact ⟨H₂, List.mem_cons_of_mem b hH₂, sg'', fs'', hp1, hp2, hm⟩
      obtain ⟨H₂, hH₂, sg'', fs'', hp1, hp2, hm⟩ := aux ih hcs hH₁ hvH
      refine ⟨sg'', fs'', hp1, hp2, ?_⟩
      rw [NestedSequent.mem_vertices_node]
      exact Or.inr ⟨H₂, hperm.mem_iff.mp hH₂, hm⟩

theorem NodeEqv.subst (x : Var) (t : Term Var Con) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel}, NodeEqv G₁ G₂ →
      NodeEqv (G₁.subst x t) (G₂.subst x t)
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ → NodeEqv (H₁.subst x t) (H₂.subst x t) :=
      fun H₁ _ _ h ↦ subst x t h
    have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
        (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ → NodeEqv (H₁.subst x t) (H₂.subst x t)) →
        List.Forall₂ NodeEqv l₁ l₂ →
        List.Forall₂ NodeEqv (l₁.map (NestedSequent.subst x t))
          (l₂.map (NestedSequent.subst x t)) := by
      intro l₁ l₂ ih' hf
      induction hf with
      | nil => exact .nil
      | @cons a b r₁ r₂ hab _ ih_f =>
        exact .cons (ih' a List.mem_cons_self b hab)
          (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
    simp only [NestedSequent.subst_node]
    exact NodeEqv.node w (hsg.map _) (hfs.map _) (aux ih hcs) (hperm.map _)

theorem NodeEqv.renameName (f : Name → Name) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel}, NodeEqv G₁ G₂ →
      NodeEqv (G₁.renameName f) (G₂.renameName f)
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ →
        NodeEqv (H₁.renameName f) (H₂.renameName f) :=
      fun H₁ _ _ h ↦ renameName f h
    have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
        (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ →
          NodeEqv (H₁.renameName f) (H₂.renameName f)) →
        List.Forall₂ NodeEqv l₁ l₂ →
        List.Forall₂ NodeEqv (l₁.map (NestedSequent.renameName f))
          (l₂.map (NestedSequent.renameName f)) := by
      intro l₁ l₂ ih' hf
      induction hf with
      | nil => exact .nil
      | @cons a b r₁ r₂ hab _ ih_f =>
        exact .cons (ih' a List.mem_cons_self b hab)
          (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
    simp only [NestedSequent.renameName_node]
    exact NodeEqv.node (f w) hsg hfs (aux ih hcs) (hperm.map _)

theorem NodeEqv.mapLocal [DecidableEq Name] (w : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf : ∀ {sg₁ sg₂ fs₁ fs₂}, sg₁.Perm sg₂ → fs₁.Perm fs₂ →
      (f sg₁ fs₁).1.Perm (f sg₂ fs₂).1 ∧ (f sg₁ fs₁).2.Perm (f sg₂ fs₂).2) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel}, NodeEqv G₁ G₂ →
      NodeEqv (G₁.mapLocal w f) (G₂.mapLocal w f)
  | .node u sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, .node _ hsg hfs hcs hperm => by
    have ih : ∀ H₁ ∈ cs₁, ∀ H₂, NodeEqv H₁ H₂ →
        NodeEqv (H₁.mapLocal w f) (H₂.mapLocal w f) :=
      fun H₁ _ _ h ↦ mapLocal w f hf h
    by_cases huw : u = w
    · subst huw
      rw [NestedSequent.mapLocal_node_self, NestedSequent.mapLocal_node_self]
      have h' := hf hsg hfs
      exact NodeEqv.node u h'.1 h'.2 hcs hperm
    · rw [NestedSequent.mapLocal_node_ne huw, NestedSequent.mapLocal_node_ne huw]
      have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
          (∀ H₁ ∈ l₁, ∀ H₂, NodeEqv H₁ H₂ →
            NodeEqv (H₁.mapLocal w f) (H₂.mapLocal w f)) →
          List.Forall₂ NodeEqv l₁ l₂ →
          List.Forall₂ NodeEqv (l₁.map (NestedSequent.mapLocal w f))
            (l₂.map (NestedSequent.mapLocal w f)) := by
        intro l₁ l₂ ih' hfl
        induction hfl with
        | nil => exact .nil
        | @cons a b r₁ r₂ hab _ ih_f =>
          exact .cons (ih' a List.mem_cons_self b hab)
            (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
      exact NodeEqv.node u hsg hfs (aux ih hcs) (hperm.map _)

theorem NodeEqv.addForm [DecidableEq Name] (w : Name) (φ : Formula Var Con Rel 0)
    {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    NodeEqv (G₁.addForm w φ) (G₂.addForm w φ) := by
  rw [NestedSequent.addForm_def, NestedSequent.addForm_def]
  exact NodeEqv.mapLocal w _ (fun hsg hfs ↦ ⟨hsg, hfs.cons φ⟩) h

theorem NodeEqv.addTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    NodeEqv (G₁.addTerm w t) (G₂.addTerm w t) := by
  rw [NestedSequent.addTerm_def, NestedSequent.addTerm_def]
  exact NodeEqv.mapLocal w _ (fun hsg hfs ↦ ⟨hsg.cons t, hfs⟩) h

theorem NodeEqv.addChild [DecidableEq Name] (w : Name) :
    ∀ {G₁ G₂ H₁ H₂ : NestedSequent Name Var Con Rel},
      NodeEqv G₁ G₂ → NodeEqv H₁ H₂ → NodeEqv (G₁.addChild w H₁) (G₂.addChild w H₂)
  | .node u sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, H₁, H₂, .node _ hsg hfs hcs hperm, hH => by
    have ih : ∀ K₁ ∈ cs₁, ∀ K₂, NodeEqv K₁ K₂ →
        NodeEqv (K₁.addChild w H₁) (K₂.addChild w H₂) :=
      fun K₁ _ _ h ↦ addChild w h hH
    by_cases huw : u = w
    · subst huw
      rw [NestedSequent.addChild_node_self, NestedSequent.addChild_node_self]
      exact NodeEqv.node u hsg hfs (hcs.cons hH) (hperm.cons _)
    · rw [NestedSequent.addChild_node_ne huw, NestedSequent.addChild_node_ne huw]
      have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
          (∀ K₁ ∈ l₁, ∀ K₂, NodeEqv K₁ K₂ →
            NodeEqv (K₁.addChild w H₁) (K₂.addChild w H₂)) →
          List.Forall₂ NodeEqv l₁ l₂ →
          List.Forall₂ NodeEqv (l₁.map (fun K ↦ K.addChild w H₁))
            (l₂.map (fun K ↦ K.addChild w H₂)) := by
        intro l₁ l₂ ih' hfl
        induction hfl with
        | nil => exact .nil
        | @cons a b r₁ r₂ hab _ ih_f =>
          exact .cons (ih' a List.mem_cons_self b hab)
            (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
      exact NodeEqv.node u hsg hfs (aux ih hcs) (hperm.map _)

end

end NodeEquivalence

end Papers.arxiv_2604_18403
