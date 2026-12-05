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

public import Papers.arxiv_2604_18403.Calculus

/-!
# Local Edit Commutation, Erasure, and Multiset Splitting Helpers

Local commutation identities for `addForm`, `addTerm`, and `addChild`, multiset element erasure
`eraseForm` / `eraseTerm`, and `NodeEqv` cancellation and splitting lemmas (`addForm_cancel`,
`addTerm_cancel`, `addChild_cancel`, `split_addForm`) used by structural admissibility,
invertibility, and cut-elimination in `NQ°.K(C)` (`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.Formula.neg_ne_self`: no formula equals its NNF negation.
- `Papers.arxiv_2604_18403.NestedSequent.addForm_comm`, `addTerm_comm`, `addForm_addTerm_comm`,
  `addChild_addForm_comm`, `addChild_addTerm_comm`, `addChild_comm`: local edit commutations.
- `Papers.arxiv_2604_18403.NestedSequent.eraseForm`, `eraseTerm`: single-occurrence local
  deletion at a named component.
- `Papers.arxiv_2604_18403.NodeEqv.addForm_cancel`, `addTerm_cancel`, `addChild_cancel`,
  `NodeEqv.split_addForm`: cancellation and splitting under `NodeEqv`.

## Source correspondence

- `body-proof-prop2.tex:58-295`, `body-proof-prop2.tex:417-721`: multiset context splitting and
  local formula/term erasure supporting Sections 4.1–4.2.

## Formalization Notes

None in multiset commutation and splitting helpers.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section NegAndLocalCommutation

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem addForm_node_self [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).addForm w φ = .node w sg (φ :: fs) cs := by
  rw [NestedSequent.addForm_def, NestedSequent.mapLocal_node_self]

private theorem addForm_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (φ : Formula Var Con Rel 0) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).addForm w φ =
      .node u sg fs (cs.map (NestedSequent.addForm w φ)) := by
  rw [NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hne]
  congr 1
  exact List.map_congr_left fun H _ ↦ (H.addForm_def w φ).symm

private theorem addTerm_node_self [DecidableEq Name] (w : Name) (t : Term Var Con)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).addTerm w t = .node w (t :: sg) fs cs := by
  rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_self]

private theorem addTerm_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (t : Term Var Con) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).addTerm w t =
      .node u sg fs (cs.map (NestedSequent.addTerm w t)) := by
  rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_ne hne]
  congr 1
  exact List.map_congr_left fun H _ ↦ (H.addTerm_def w t).symm

public section

/-- No NNF formula is syntactically equal to its own negation `φ.neg`. -/
theorem Formula.neg_ne_self :
    {n : ℕ} → (φ : Formula Var Con Rel n) → φ.neg ≠ φ
  | _, .pred _ _ => by simp
  | _, .npred _ _ => by simp
  | _, .eq _ _ => by simp
  | _, .neq _ _ => by simp
  | _, .or _ _ => by simp
  | _, .and _ _ => by simp
  | _, .ex _ => by simp
  | _, .all _ => by simp
  | _, .dia _ => by simp
  | _, .box _ => by simp

/-- Adding two formulas at nodes `w₁` and `w₂` commutes up to `NodeEqv`. -/
theorem NestedSequent.addForm_comm [DecidableEq Name] (w₁ w₂ : Name)
    (φ₁ φ₂ : Formula Var Con Rel 0) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv ((G.addForm w₁ φ₁).addForm w₂ φ₂) ((G.addForm w₂ φ₂).addForm w₁ φ₁)
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs,
        NodeEqv ((H.addForm w₁ φ₁).addForm w₂ φ₂) ((H.addForm w₂ φ₂).addForm w₁ φ₁) :=
      fun H _ ↦ addForm_comm w₁ w₂ φ₁ φ₂ H
    by_cases h₁ : u = w₁ <;> by_cases h₂ : u = w₂
    · subst h₁ h₂
      simp only [addForm_node_self]
      exact NodeEqv.node u List.Perm.rfl (List.Perm.swap φ₁ φ₂ fs)
        (List.forall₂_same.mpr fun H _ ↦ NodeEqv.refl H) List.Perm.rfl
    · subst h₁
      simp only [addForm_node_self, addForm_node_ne h₂]
      exact NodeEqv.refl _
    · subst h₂
      simp only [addForm_node_self, addForm_node_ne h₁]
      exact NodeEqv.refl _
    · simp only [addForm_node_ne h₁, addForm_node_ne h₂, List.map_map]
      refine NodeEqv.node u List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun H hH ↦ ih H hH

/-- Adding two terms at nodes `w₁` and `w₂` commutes up to `NodeEqv`. -/
theorem NestedSequent.addTerm_comm [DecidableEq Name] (w₁ w₂ : Name)
    (t₁ t₂ : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv ((G.addTerm w₁ t₁).addTerm w₂ t₂) ((G.addTerm w₂ t₂).addTerm w₁ t₁)
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs,
        NodeEqv ((H.addTerm w₁ t₁).addTerm w₂ t₂) ((H.addTerm w₂ t₂).addTerm w₁ t₁) :=
      fun H _ ↦ addTerm_comm w₁ w₂ t₁ t₂ H
    by_cases h₁ : u = w₁ <;> by_cases h₂ : u = w₂
    · subst h₁ h₂
      simp only [addTerm_node_self]
      exact NodeEqv.node u (List.Perm.swap t₁ t₂ sg) List.Perm.rfl
        (List.forall₂_same.mpr fun H _ ↦ NodeEqv.refl H) List.Perm.rfl
    · subst h₁
      simp only [addTerm_node_self, addTerm_node_ne h₂]
      exact NodeEqv.refl _
    · subst h₂
      simp only [addTerm_node_self, addTerm_node_ne h₁]
      exact NodeEqv.refl _
    · simp only [addTerm_node_ne h₁, addTerm_node_ne h₂, List.map_map]
      refine NodeEqv.node u List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun H hH ↦ ih H hH

/-- Adding a formula and adding a term commute definitionally at any pair of nodes. -/
theorem NestedSequent.addForm_addTerm_comm [DecidableEq Name] (w₁ w₂ : Name)
    (φ : Formula Var Con Rel 0) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.addForm w₁ φ).addTerm w₂ t = (G.addTerm w₂ t).addForm w₁ φ
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.addForm w₁ φ).addTerm w₂ t = (H.addTerm w₂ t).addForm w₁ φ :=
      fun H _ ↦ addForm_addTerm_comm w₁ w₂ φ t H
    by_cases h₁ : u = w₁ <;> by_cases h₂ : u = w₂
    · subst h₁ h₂; simp [addForm_node_self, addTerm_node_self]
    · subst h₁; simp [addForm_node_self, addTerm_node_ne h₂]
    · subst h₂; simp [addForm_node_ne h₁, addTerm_node_self]
    · simp only [addForm_node_ne h₁, addTerm_node_ne h₂, List.map_map]
      congr 1
      exact List.map_congr_left fun H hH ↦ ih H hH

/-- Adding a child `H` at `w₁` and adding a formula at `w₂ ∉ H.names` commute. -/
theorem NestedSequent.addChild_addForm_comm [DecidableEq Name] {w₁ w₂ : Name}
    {H : NestedSequent Name Var Con Rel} (hw₂ : w₂ ∉ H.names) (φ : Formula Var Con Rel 0) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.addChild w₁ H).addForm w₂ φ = (G.addForm w₂ φ).addChild w₁ H
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.addChild w₁ H).addForm w₂ φ = (K.addForm w₂ φ).addChild w₁ H :=
      fun K _ ↦ addChild_addForm_comm hw₂ φ K
    have hH : H.addForm w₂ φ = H := by
      rw [addForm_def]; exact mapLocal_eq_self_of_notMem _ hw₂
    by_cases h₁ : u = w₁ <;> by_cases h₂ : u = w₂
    · subst h₁ h₂
      simp [addChild_node_self, addForm_node_self]
    · subst h₁
      simp [addChild_node_self, addForm_node_ne h₂, hH]
    · subst h₂
      simp [addForm_node_self, addChild_node_ne h₁]
    · simp only [addChild_node_ne h₁, addForm_node_ne h₂, List.map_map]
      congr 1
      exact List.map_congr_left fun K hK ↦ ih K hK

/-- Adding a child `H` at `w₁` and adding a term at `w₂ ∉ H.names` commute. -/
theorem NestedSequent.addChild_addTerm_comm [DecidableEq Name] {w₁ w₂ : Name}
    {H : NestedSequent Name Var Con Rel} (hw₂ : w₂ ∉ H.names) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.addChild w₁ H).addTerm w₂ t = (G.addTerm w₂ t).addChild w₁ H
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.addChild w₁ H).addTerm w₂ t = (K.addTerm w₂ t).addChild w₁ H :=
      fun K _ ↦ addChild_addTerm_comm hw₂ t K
    have hH : H.addTerm w₂ t = H := by
      rw [addTerm_def]; exact mapLocal_eq_self_of_notMem _ hw₂
    by_cases h₁ : u = w₁ <;> by_cases h₂ : u = w₂
    · subst h₁ h₂
      simp [addChild_node_self, addTerm_node_self]
    · subst h₁
      simp [addChild_node_self, addTerm_node_ne h₂, hH]
    · subst h₂
      simp [addTerm_node_self, addChild_node_ne h₁]
    · simp only [addChild_node_ne h₁, addTerm_node_ne h₂, List.map_map]
      congr 1
      exact List.map_congr_left fun K hK ↦ ih K hK

/-- Adding two children `H₁` at `w₁` and `H₂` at `w₂` commutes up to `NodeEqv` when
`w₁ ∉ H₂.names` and `w₂ ∉ H₁.names`. -/
theorem NestedSequent.addChild_comm [DecidableEq Name] {w₁ w₂ : Name}
    {H₁ H₂ : NestedSequent Name Var Con Rel} (h₁₂ : w₁ ∉ H₂.names) (h₂₁ : w₂ ∉ H₁.names) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv ((G.addChild w₁ H₁).addChild w₂ H₂) ((G.addChild w₂ H₂).addChild w₁ H₁)
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs,
        NodeEqv ((K.addChild w₁ H₁).addChild w₂ H₂) ((K.addChild w₂ H₂).addChild w₁ H₁) :=
      fun K _ ↦ addChild_comm h₁₂ h₂₁ K
    have hH₁ : H₁.addChild w₂ H₂ = H₁ := by
      rw [addChild_def]; exact mapNode_eq_self_of_notMem _ h₂₁
    have hH₂ : H₂.addChild w₁ H₁ = H₂ := by
      rw [addChild_def]; exact mapNode_eq_self_of_notMem _ h₁₂
    by_cases hw₁ : u = w₁ <;> by_cases hw₂ : u = w₂
    · subst hw₁ hw₂
      simp only [addChild_node_self]
      exact NodeEqv.node u List.Perm.rfl List.Perm.rfl
        (List.forall₂_same.mpr fun K _ ↦ NodeEqv.refl K) (List.Perm.swap H₁ H₂ cs)
    · subst hw₁
      simp only [addChild_node_self, addChild_node_ne hw₂, List.map_cons, hH₁]
      exact NodeEqv.refl _
    · subst hw₂
      simp only [addChild_node_self, addChild_node_ne hw₁, List.map_cons, hH₂]
      exact NodeEqv.refl _
    · simp only [addChild_node_ne hw₁, addChild_node_ne hw₂, List.map_map]
      refine NodeEqv.node u List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun K hK ↦ ih K hK

/-- When `w ∈ G.names`, `(G.addForm w φ).freeVars = G.freeVars ∪ φ.freeVars`. -/
theorem NestedSequent.freeVars_addForm_eq [DecidableEq Name] {w : Name}
    (φ : Formula Var Con Rel 0) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names →
      (G.addForm w φ).freeVars = G.freeVars ∪ φ.freeVars
  | .node u sg fs cs, hw => by
    have ih : ∀ H ∈ cs, w ∈ H.names → (H.addForm w φ).freeVars = H.freeVars ∪ φ.freeVars :=
      fun H _ ↦ freeVars_addForm_eq φ
    by_cases huw : u = w
    · subst huw
      rw [addForm_node_self, freeVars_node, freeVars_node]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro ((hsg | ⟨ψ, rfl | hfs, hx⟩) | hcs)
        · exact Or.inl (Or.inl (Or.inl hsg))
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inr ⟨ψ, hfs, hx⟩))
        · exact Or.inl (Or.inr hcs)
      · rintro (((hsg | ⟨ψ, hfs, hx⟩) | hcs) | hx)
        · exact Or.inl (Or.inl hsg)
        · exact Or.inl (Or.inr ⟨ψ, Or.inr hfs, hx⟩)
        · exact Or.inr hcs
        · exact Or.inl (Or.inr ⟨φ, Or.inl rfl, hx⟩)
    · rw [names_node, List.mem_cons] at hw
      obtain ⟨H₀, hH₀, hwH₀⟩ := List.mem_flatMap.mp (hw.resolve_left (Ne.symm huw))
      rw [addForm_node_ne huw, freeVars_node, freeVars_node]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map]
      constructor
      · rintro ((hsg | hfs) | ⟨_, ⟨K, hK, rfl⟩, hxK⟩)
        · exact Or.inl (Or.inl (Or.inl hsg))
        · exact Or.inl (Or.inl (Or.inr hfs))
        · by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK] at hxK
            rcases hxK with hx | hx
            · exact Or.inl (Or.inr ⟨K, hK, hx⟩)
            · exact Or.inr hx
          · rw [addForm_def, mapLocal_eq_self_of_notMem _ hwK] at hxK
            exact Or.inl (Or.inr ⟨K, hK, hxK⟩)
      · rintro (((hsg | hfs) | ⟨K, hK, hxK⟩) | hxφ)
        · exact Or.inl (Or.inl hsg)
        · exact Or.inl (Or.inr hfs)
        · refine Or.inr ⟨K.addForm w φ, ⟨K, hK, rfl⟩, ?_⟩
          by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK]; exact Or.inl hxK
          · rwa [addForm_def, mapLocal_eq_self_of_notMem _ hwK]
        · refine Or.inr ⟨H₀.addForm w φ, ⟨H₀, hH₀, rfl⟩, ?_⟩
          rw [ih H₀ hH₀ hwH₀]
          exact Or.inr hxφ

/-- When `w ∈ G.names`, `(G.addTerm w t).freeVars = G.freeVars ∪ t.freeVars`. -/
theorem NestedSequent.freeVars_addTerm_eq [DecidableEq Name] {w : Name} (t : Term Var Con) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names →
      (G.addTerm w t).freeVars = G.freeVars ∪ t.freeVars
  | .node u sg fs cs, hw => by
    have ih : ∀ H ∈ cs, w ∈ H.names → (H.addTerm w t).freeVars = H.freeVars ∪ t.freeVars :=
      fun H _ ↦ freeVars_addTerm_eq t
    by_cases huw : u = w
    · subst huw
      rw [addTerm_node_self, freeVars_node, freeVars_node]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro ((⟨r, rfl | hsg, hx⟩ | hfs) | hcs)
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inl ⟨r, hsg, hx⟩))
        · exact Or.inl (Or.inl (Or.inr hfs))
        · exact Or.inl (Or.inr hcs)
      · rintro (((⟨r, hsg, hx⟩ | hfs) | hcs) | hx)
        · exact Or.inl (Or.inl ⟨r, Or.inr hsg, hx⟩)
        · exact Or.inl (Or.inr hfs)
        · exact Or.inr hcs
        · exact Or.inl (Or.inl ⟨t, Or.inl rfl, hx⟩)
    · rw [names_node, List.mem_cons] at hw
      obtain ⟨H₀, hH₀, hwH₀⟩ := List.mem_flatMap.mp (hw.resolve_left (Ne.symm huw))
      rw [addTerm_node_ne huw, freeVars_node, freeVars_node]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map]
      constructor
      · rintro ((hsg | hfs) | ⟨_, ⟨K, hK, rfl⟩, hxK⟩)
        · exact Or.inl (Or.inl (Or.inl hsg))
        · exact Or.inl (Or.inl (Or.inr hfs))
        · by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK] at hxK
            rcases hxK with hx | hx
            · exact Or.inl (Or.inr ⟨K, hK, hx⟩)
            · exact Or.inr hx
          · rw [addTerm_def, mapLocal_eq_self_of_notMem _ hwK] at hxK
            exact Or.inl (Or.inr ⟨K, hK, hxK⟩)
      · rintro (((hsg | hfs) | ⟨K, hK, hxK⟩) | hxt)
        · exact Or.inl (Or.inl hsg)
        · exact Or.inl (Or.inr hfs)
        · refine Or.inr ⟨K.addTerm w t, ⟨K, hK, rfl⟩, ?_⟩
          by_cases hwK : w ∈ K.names
          · rw [ih K hK hwK]; exact Or.inl hxK
          · rwa [addTerm_def, mapLocal_eq_self_of_notMem _ hwK]
        · refine Or.inr ⟨H₀.addTerm w t, ⟨H₀, hH₀, rfl⟩, ?_⟩
          rw [ih H₀ hH₀ hwH₀]
          exact Or.inr hxt

end

end NegAndLocalCommutation

section ErasureAndNodeEqvSplit

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private def listErase {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: rest => if b = a then rest else b :: listErase a rest

private theorem mem_of_mem_listErase {α : Type*} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, b ∈ listErase a l → b ∈ l
  | [], h => by simp [listErase] at h
  | x :: xs, h => by
    simp only [listErase] at h
    split_ifs at h with hxa
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_of_mem_listErase hb)

private theorem perm_cons_listErase {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l.Perm (a :: listErase a l)
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [listErase]
    split_ifs with hxa
    · subst hxa; exact List.Perm.rfl
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · exact ((perm_cons_listErase hmem).cons x).trans (List.Perm.swap a x _)

private theorem perm_forall₂_nodeEqv_map_cancel {f : NestedSequent Name Var Con Rel →
    NestedSequent Name Var Con Rel} :
    ∀ {cs₁ cs₂ cs' : List (NestedSequent Name Var Con Rel)},
      (∀ K ∈ cs₁, ∀ K₂, NodeEqv (f K) (f K₂) → NodeEqv K K₂) →
      List.Forall₂ NodeEqv (cs₁.map f) cs' → cs'.Perm (cs₂.map f) →
      ∃ mid, List.Forall₂ NodeEqv cs₁ mid ∧ mid.Perm cs₂
  | [], cs₂, cs', _, hf, hp => by
    cases hf
    have hl : (cs₂.map f).length = 0 := hp.symm.length_eq
    simp only [List.length_map, List.length_eq_zero_iff] at hl
    subst hl
    exact ⟨[], .nil, .nil⟩
  | K :: rest, cs₂, cs', hK, hf, hp => by
    simp only [List.map_cons] at hf
    cases hf with
    | @cons _ M _ rest' hKf hrest =>
      obtain ⟨K₂, hK₂, hEq⟩ := List.mem_map.mp (hp.mem_iff.mp List.mem_cons_self)
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hK₂
      have hperm₂ : cs₂.Perm (K₂ :: (l₁ ++ l₂)) := by
        rw [hl]; exact List.perm_middle
      have hperm_map : (cs₂.map f).Perm (f K₂ :: (l₁ ++ l₂).map f) := by
        simpa [List.map_cons] using hperm₂.map f
      have hp' := hp.trans hperm_map
      rw [hEq] at hp'
      have hrest_perm : rest'.Perm ((l₁ ++ l₂).map f) := (List.perm_cons _).mp hp'
      obtain ⟨mid, hfor, hmid⟩ := perm_forall₂_nodeEqv_map_cancel
        (fun A hA ↦ hK A (List.mem_cons_of_mem K hA)) hrest hrest_perm
      have hKK₂ : NodeEqv K K₂ := hK K List.mem_cons_self K₂ (hEq ▸ hKf)
      exact ⟨K₂ :: mid, hfor.cons hKK₂, (hmid.cons K₂).trans hperm₂.symm⟩

private theorem forall₂_perm_swap_ops {α : Type*} {R : α → α → Prop} {l₂ l₃ : List α}
    (hp : l₂.Perm l₃) : ∀ {l₁ : List α}, List.Forall₂ R l₁ l₂ →
      ∃ l₁', l₁.Perm l₁' ∧ List.Forall₂ R l₁' l₃ := by
  induction hp with
  | nil => intro l₁ h₁₂; cases h₁₂; exact ⟨[], .nil, .nil⟩
  | @cons x a b _ ih =>
    intro l₁ h₁₂
    cases h₁₂ with
    | cons hxy hr =>
      obtain ⟨l₁', hp', hf⟩ := ih hr
      exact ⟨_ :: l₁', hp'.cons _, hf.cons hxy⟩
  | @swap x y l =>
    intro l₁ h₁₂
    cases h₁₂ with
    | cons hy hr =>
      cases hr with
      | cons hx hr' => exact ⟨_, List.Perm.swap _ _ _, (hr'.cons hy).cons hx⟩
  | @trans a b c _ _ ih₁ ih₂ =>
    intro l₁ h₁₂
    obtain ⟨l₁', hp₁, hf₁⟩ := ih₁ h₁₂
    obtain ⟨l₁'', hp₂, hf₂⟩ := ih₂ hf₁
    exact ⟨l₁'', hp₁.trans hp₂, hf₂⟩

private theorem perm_forall₂_swap_ops {α : Type*} {R : α → α → Prop} {l₁ l₁' : List α}
    (hp : l₁.Perm l₁') : ∀ {l₂ : List α}, List.Forall₂ R l₁' l₂ →
      ∃ l₂', List.Forall₂ R l₁ l₂' ∧ l₂'.Perm l₂ := by
  induction hp with
  | nil => intro l₂ hf; cases hf; exact ⟨[], .nil, .nil⟩
  | @cons x a b _ ih =>
    intro l₂ hf
    cases hf with
    | cons hxy hr =>
      obtain ⟨l₂', hf', hp'⟩ := ih hr
      exact ⟨_ :: l₂', hf'.cons hxy, hp'.cons _⟩
  | @swap x y l =>
    intro l₂ hf
    cases hf with
    | cons hy hr =>
      cases hr with
      | cons hx hr' => exact ⟨_, (hr'.cons hy).cons hx, List.Perm.swap _ _ _⟩
  | @trans a b c _ _ ih₁ ih₂ =>
    intro l₂ hf
    obtain ⟨l₂', hf₁, hp₁⟩ := ih₂ hf
    obtain ⟨l₂'', hf₂, hp₂⟩ := ih₁ hf₁
    exact ⟨l₂'', hf₂, hp₂.trans hp₁⟩

private theorem perm_forall₂_nodeEqv_cons_inv {cs₁ cs₂ : List (NestedSequent Name Var Con Rel)}
    {H : NestedSequent Name Var Con Rel}
    (h : ∃ cs', List.Forall₂ NodeEqv (H :: cs₁) cs' ∧ cs'.Perm (H :: cs₂)) :
    ∃ cs', List.Forall₂ NodeEqv cs₁ cs' ∧ cs'.Perm cs₂ := by
  obtain ⟨cs', hf, hp⟩ := h
  cases hf with
  | @cons _ K _ cs₁' hHK hrest =>
    classical
    by_cases hEq : K = H
    · subst hEq
      exact ⟨cs₁', hrest, (List.perm_cons _).mp hp⟩
    · have hHmem : H ∈ cs₁' := by
        have hm := hp.symm.mem_iff.mp List.mem_cons_self
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact absurd rfl hEq
        · exact hmem
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hHmem
      have hperm_cs₁' : cs₁'.Perm (H :: (l₁ ++ l₂)) := by
        rw [hl]; exact List.perm_middle
      have hp' : (H :: K :: (l₁ ++ l₂)).Perm (H :: cs₂) :=
        ((List.Perm.swap K H _).trans (hperm_cs₁'.symm.cons K)).trans hp
      have hKrest : (K :: (l₁ ++ l₂)).Perm cs₂ := (List.perm_cons _).mp hp'
      obtain ⟨cs_swap, hcs₁_perm, hf_swap⟩ := forall₂_perm_swap_ops hperm_cs₁' hrest
      cases hf_swap with
      | @cons A _ cs_rest _ hAH hrest_eq =>
        have hAK : NodeEqv A K := hAH.trans hHK
        have hf_AK : List.Forall₂ NodeEqv (A :: cs_rest) (K :: (l₁ ++ l₂)) := hrest_eq.cons hAK
        obtain ⟨cs'', hf_fin, hp_fin⟩ := perm_forall₂_swap_ops hcs₁_perm hf_AK
        exact ⟨cs'', hf_fin, hp_fin.trans hKrest⟩

private theorem unique_child_of_mem_names {w : Name}
    {cs : List (NestedSequent Name Var Con Rel)}
    (hnd : (cs.flatMap NestedSequent.names).Nodup) {K H₀ : NestedSequent Name Var Con Rel}
    (hK : K ∈ cs) (hH₀ : H₀ ∈ cs) (hwK : w ∈ K.names) (hwH₀ : w ∈ H₀.names) : K = H₀ := by
  induction cs with
  | nil => simp at hK
  | cons A rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hK with rfl | hKr
    · rcases List.mem_cons.mp hH₀ with rfl | hHr
      · rfl
      · exact absurd rfl (hnd.2.2 _ hwK _ (List.mem_flatMap.mpr ⟨H₀, hHr, hwH₀⟩))
    · rcases List.mem_cons.mp hH₀ with rfl | hHr
      · exact absurd rfl (hnd.2.2 _ hwH₀ _ (List.mem_flatMap.mpr ⟨K, hKr, hwK⟩))
      · exact ih hnd.2.1 hKr hHr

private theorem nodeEqv_mapLocal_pair [DecidableEq Name] {w : Name}
    (f g : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf : ∀ sg fs,
      (∀ t ∈ (f sg fs).1, t ∈ sg) ∧ (∀ φ ∈ (f sg fs).2, φ ∈ fs)) :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs},
      G.WellNamed → (w, sg, fs) ∈ G.vertices →
      sg.Perm (g (f sg fs).1 (f sg fs).2).1 →
      fs.Perm (g (f sg fs).1 (f sg fs).2).2 →
      NodeEqv G ((G.mapLocal w f).mapLocal w g)
  | .node u sg₀ fs₀ cs, sg, fs, hwn, hv, hsg, hfs => by
    have _ := hf
    have ih : ∀ H ∈ cs, ∀ {sg' fs'}, H.WellNamed → (w, sg', fs') ∈ H.vertices →
        sg'.Perm (g (f sg' fs').1 (f sg' fs').2).1 →
        fs'.Perm (g (f sg' fs').1 (f sg' fs').2).2 →
        NodeEqv H ((H.mapLocal w f).mapLocal w g) :=
      fun H _ ↦ nodeEqv_mapLocal_pair f g hf
    have hnd := hwn
    rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hnd
    rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    by_cases huw : u = w
    · subst huw
      rcases hv with ⟨_, rfl, rfl⟩ | ⟨H, hH, hvH⟩
      · rw [NestedSequent.mapLocal_node_self, NestedSequent.mapLocal_node_self]
        exact NodeEqv.node u hsg hfs (List.forall₂_same.mpr fun K _ ↦ NodeEqv.refl K) List.Perm.rfl
      · exact absurd (NestedSequent.fst_mem_names_of_mem_vertices hvH)
          (fun hm ↦ hnd.1 (List.mem_flatMap.mpr ⟨H, hH, hm⟩))
    · rcases hv with ⟨rfl, _⟩ | ⟨H₀, hH₀, hvH₀⟩
      · exact absurd rfl huw
      · rw [NestedSequent.mapLocal_node_ne huw, NestedSequent.mapLocal_node_ne huw, List.map_map]
        refine NodeEqv.node u List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
        rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun K hK ↦ ?_
        dsimp only [Function.comp_apply]
        by_cases hwK : w ∈ K.names
        · obtain ⟨⟨sg', fs', _⟩, hfind⟩ :=
            Option.isSome_iff_exists.mp ((K.findNode?_isSome_iff_mem_names w).mpr hwK)
          have hvK := K.findNode?_mem_vertices hfind
          have hw_uniq : K = H₀ := unique_child_of_mem_names hnd.2 hK hH₀ hwK
            (NestedSequent.fst_mem_names_of_mem_vertices hvH₀)
          subst hw_uniq
          obtain ⟨rfl, rfl⟩ := (hwn.children K hK).vertices_inj hvK hvH₀
          exact ih K hK (hwn.children K hK) hvK hsg hfs
        · rw [NestedSequent.mapLocal_eq_self_of_notMem _ hwK,
            NestedSequent.mapLocal_eq_self_of_notMem _ hwK]
          exact NodeEqv.refl K

public section

/-- Remove one occurrence of formula `φ` from node `w` in `G`. -/
noncomputable def NestedSequent.eraseForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun sg fs ↦ (sg, @listErase _ (Classical.decEq _) φ fs))

/-- Remove one occurrence of term `t` from node `w` in `G`. -/
noncomputable def NestedSequent.eraseTerm [DecidableEq Name] (w : Name) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapLocal w (fun sg fs ↦ (@listErase _ (Classical.decEq _) t sg, fs))

@[simp] theorem NestedSequent.names_eraseForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.eraseForm w φ).names = G.names := by
  unfold eraseForm; exact names_mapLocal w _ G

@[simp] theorem NestedSequent.names_eraseTerm [DecidableEq Name] (w : Name)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.eraseTerm w t).names = G.names := by
  unfold eraseTerm; exact names_mapLocal w _ G

@[simp] theorem NestedSequent.edges_eraseForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.eraseForm w φ).edges = G.edges := by
  unfold eraseForm; exact edges_mapLocal w _ G

@[simp] theorem NestedSequent.edges_eraseTerm [DecidableEq Name] (w : Name)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.eraseTerm w t).edges = G.edges := by
  unfold eraseTerm; exact edges_mapLocal w _ G

@[simp] theorem NestedSequent.wellNamed_eraseForm_iff [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.eraseForm w φ).WellNamed ↔ G.WellNamed := by
  unfold eraseForm; exact wellNamed_mapLocal_iff w _ G

@[simp] theorem NestedSequent.wellNamed_eraseTerm_iff [DecidableEq Name] (w : Name)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.eraseTerm w t).WellNamed ↔ G.WellNamed := by
  unfold eraseTerm; exact wellNamed_mapLocal_iff w _ G

theorem NestedSequent.freeVars_eraseForm_subset [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.eraseForm w φ).freeVars ⊆ G.freeVars := by
  let : DecidableEq (Formula Var Con Rel 0) := Classical.decEq _
  unfold eraseForm
  have hsub := freeVars_mapLocal_subset w
    (fun sg fs ↦ (sg, listErase φ fs)) ∅ (fun sg fs x hx ↦ by
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨t, ht, hxt⟩ | ⟨ψ, hψ, hxψ⟩
      · exact Or.inl (Or.inl ⟨t, ht, hxt⟩)
      · exact Or.inl (Or.inr ⟨ψ, mem_of_mem_listErase hψ, hxψ⟩)) G
  simpa using hsub

theorem NestedSequent.freeVars_eraseTerm_subset [DecidableEq Name] (w : Name)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.eraseTerm w t).freeVars ⊆ G.freeVars := by
  let : DecidableEq (Term Var Con) := Classical.decEq _
  unfold eraseTerm
  have hsub := freeVars_mapLocal_subset w
    (fun sg fs ↦ (listErase t sg, fs)) ∅ (fun sg fs x hx ↦ by
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨r, hr, hxr⟩ | ⟨ψ, hψ, hxψ⟩
      · exact Or.inl (Or.inl ⟨r, mem_of_mem_listErase hr, hxr⟩)
      · exact Or.inl (Or.inr ⟨ψ, hψ, hxψ⟩)) G
  simpa using hsub

/-- If `(w, sg, fs) ∈ G.vertices` and `φ ∈ fs` in a well-named sequent `G`, then `G` is
multiset-equivalent to `(G.eraseForm w φ).addForm w φ`. -/
theorem NestedSequent.nodeEqv_addForm_eraseForm [DecidableEq Name] {w : Name}
    {φ : Formula Var Con Rel 0} {G : NestedSequent Name Var Con Rel} {sg fs}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) (hφ : φ ∈ fs) :
    NodeEqv G ((G.eraseForm w φ).addForm w φ) := by
  let : DecidableEq (Formula Var Con Rel 0) := Classical.decEq _
  unfold eraseForm
  rw [addForm_def]
  exact nodeEqv_mapLocal_pair _ _ (fun _ _ ↦ ⟨fun _ h ↦ h, fun _ h ↦ mem_of_mem_listErase h⟩)
    hwn hv List.Perm.rfl (perm_cons_listErase hφ)

/-- If `(w, sg, fs) ∈ G.vertices` and `t ∈ sg` in a well-named sequent `G`, then `G` is
multiset-equivalent to `(G.eraseTerm w t).addTerm w t`. -/
theorem NestedSequent.nodeEqv_addTerm_eraseTerm [DecidableEq Name] {w : Name} {t : Term Var Con}
    {G : NestedSequent Name Var Con Rel} {sg fs} (hwn : G.WellNamed)
    (hv : (w, sg, fs) ∈ G.vertices) (ht : t ∈ sg) :
    NodeEqv G ((G.eraseTerm w t).addTerm w t) := by
  let : DecidableEq (Term Var Con) := Classical.decEq _
  unfold eraseTerm
  rw [addTerm_def]
  exact nodeEqv_mapLocal_pair _ _ (fun _ _ ↦ ⟨fun _ h ↦ mem_of_mem_listErase h, fun _ h ↦ h⟩)
    hwn hv (perm_cons_listErase ht) List.Perm.rfl

/-- Multiset cancellation for `addForm`: `G₁.addForm w φ ≡ G₂.addForm w φ` implies `G₁ ≡ G₂`. -/
theorem NodeEqv.addForm_cancel [DecidableEq Name] (w : Name) (φ : Formula Var Con Rel 0) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
      G₁.WellNamed → NodeEqv (G₁.addForm w φ) (G₂.addForm w φ) → NodeEqv G₁ G₂
  | .node u sg₁ fs₁ cs₁, .node u₂ sg₂ fs₂ cs₂, hwn, h => by
    have ih : ∀ K ∈ cs₁, K.WellNamed →
        ∀ K₂, NodeEqv (K.addForm w φ) (K₂.addForm w φ) → NodeEqv K K₂ :=
      fun K _ hK _ ↦ addForm_cancel w φ hK
    have hu : u = u₂ := by simpa using h.name
    subst hu
    by_cases huw : u = w
    · subst huw
      simp only [addForm_node_self] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        exact NodeEqv.node u hsg ((List.perm_cons _).mp hfs) hcs hperm
    · simp only [addForm_node_ne huw] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        obtain ⟨mid, hfor, hmid⟩ := perm_forall₂_nodeEqv_map_cancel
          (fun K hK K₂ hK₂ ↦ ih K hK (hwn.children K hK) K₂ hK₂) hcs hperm
        exact NodeEqv.node u hsg hfs hfor hmid

/-- Multiset cancellation for `addTerm`: `G₁.addTerm w t ≡ G₂.addTerm w t` implies `G₁ ≡ G₂`. -/
theorem NodeEqv.addTerm_cancel [DecidableEq Name] (w : Name) (t : Term Var Con) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
      G₁.WellNamed → NodeEqv (G₁.addTerm w t) (G₂.addTerm w t) → NodeEqv G₁ G₂
  | .node u sg₁ fs₁ cs₁, .node u₂ sg₂ fs₂ cs₂, hwn, h => by
    have ih : ∀ K ∈ cs₁, K.WellNamed →
        ∀ K₂, NodeEqv (K.addTerm w t) (K₂.addTerm w t) → NodeEqv K K₂ :=
      fun K _ hK _ ↦ addTerm_cancel w t hK
    have hu : u = u₂ := by simpa using h.name
    subst hu
    by_cases huw : u = w
    · subst huw
      simp only [addTerm_node_self] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        exact NodeEqv.node u ((List.perm_cons _).mp hsg) hfs hcs hperm
    · simp only [addTerm_node_ne huw] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        obtain ⟨mid, hfor, hmid⟩ := perm_forall₂_nodeEqv_map_cancel
          (fun K hK K₂ hK₂ ↦ ih K hK (hwn.children K hK) K₂ hK₂) hcs hperm
        exact NodeEqv.node u hsg hfs hfor hmid

/-- Multiset cancellation for `addChild`: `G₁.addChild w H ≡ G₂.addChild w H` implies
`G₁ ≡ G₂`. -/
theorem NodeEqv.addChild_cancel [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel},
      G₁.WellNamed → NodeEqv (G₁.addChild w H) (G₂.addChild w H) → NodeEqv G₁ G₂
  | .node u sg₁ fs₁ cs₁, .node u₂ sg₂ fs₂ cs₂, hwn, h => by
    have ih : ∀ K ∈ cs₁, K.WellNamed →
        ∀ K₂, NodeEqv (K.addChild w H) (K₂.addChild w H) → NodeEqv K K₂ :=
      fun K _ hK _ ↦ addChild_cancel w H hK
    have hu : u = u₂ := by simpa using h.name
    subst hu
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.addChild_node_self] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        obtain ⟨mid, hfor, hmid⟩ := perm_forall₂_nodeEqv_cons_inv ⟨_, hcs, hperm⟩
        exact NodeEqv.node u hsg hfs hfor hmid
    · simp only [NestedSequent.addChild_node_ne huw] at h
      cases h with
      | node _ hsg hfs hcs hperm =>
        obtain ⟨mid, hfor, hmid⟩ := perm_forall₂_nodeEqv_map_cancel
          (fun K hK K₂ hK₂ ↦ ih K hK (hwn.children K hK) K₂ hK₂) hcs hperm
        exact NodeEqv.node u hsg hfs hfor hmid

/-- Splitting `NodeEqv (G₁.addForm w₁ φ₁) (G₂.addForm w₂ φ₂)`: either the added formulas match
and `G₁ ≡ G₂`, or `G' := G₁.eraseForm w₂ φ₂` satisfies `G₁ ≡ G'.addForm w₂ φ₂` and
`G₂ ≡ G'.addForm w₁ φ₁`. -/
theorem NodeEqv.split_addForm [DecidableEq Name] {G₁ G₂ : NestedSequent Name Var Con Rel}
    {w₁ w₂ : Name} {φ₁ φ₂ : Formula Var Con Rel 0} (hwn : G₁.WellNamed)
    (hw₁ : w₁ ∈ G₁.names) (hw₂ : w₂ ∈ G₂.names)
    (h : NodeEqv (G₁.addForm w₁ φ₁) (G₂.addForm w₂ φ₂)) :
    (w₁ = w₂ ∧ φ₁ = φ₂ ∧ NodeEqv G₁ G₂) ∨
      ∃ G' : NestedSequent Name Var Con Rel,
        G'.WellNamed ∧ G'.names = G₁.names ∧ G'.edges = G₁.edges ∧
          G'.freeVars ⊆ G₁.freeVars ∧ NodeEqv G₁ (G'.addForm w₂ φ₂) ∧
          NodeEqv G₂ (G'.addForm w₁ φ₁) := by
  classical
  by_cases hsame : w₁ = w₂ ∧ φ₁ = φ₂
  · rcases hsame with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, NodeEqv.addForm_cancel w₁ φ₁ hwn h⟩
  · right
    obtain ⟨⟨sg₂, fs₂, cs₂⟩, hfind₂⟩ :=
      Option.isSome_iff_exists.mp ((G₂.findNode?_isSome_iff_mem_names w₂).mpr hw₂)
    have hv₂ : (w₂, sg₂, φ₂ :: fs₂) ∈ (G₂.addForm w₂ φ₂).vertices := by
      have hfind₂' := G₂.findNode?_mapLocal_self w₂ (fun sg fs ↦ (sg, φ₂ :: fs))
      rw [← NestedSequent.addForm_def, hfind₂] at hfind₂'
      exact NestedSequent.findNode?_mem_vertices hfind₂'
    obtain ⟨sg₁', fs₁', _, hfs_perm, hv₁'⟩ := h.symm.mem_vertices hv₂
    have hφ₂_in : φ₂ ∈ fs₁' := hfs_perm.mem_iff.mp List.mem_cons_self
    rw [NestedSequent.addForm_def] at hv₁'
    have hv₁_cases := (G₁.mem_vertices_mapLocal_iff (w := w₁)
      (fun sg fs ↦ (sg, φ₁ :: fs)) hwn).mp hv₁'
    have hmem_G₁ : ∃ sg₁ fs₁, (w₂, sg₁, fs₁) ∈ G₁.vertices ∧ φ₂ ∈ fs₁ := by
      rcases hv₁_cases with ⟨_, hvG₁⟩ | ⟨rfl, sg₁_, fs₁_, hvG₁, _, hfs_eq⟩
      · exact ⟨sg₁', fs₁', hvG₁, hφ₂_in⟩
      · rw [hfs_eq] at hφ₂_in
        rcases List.mem_cons.mp hφ₂_in with rfl | hmem
        · exact absurd ⟨rfl, rfl⟩ hsame
        · exact ⟨sg₁_, fs₁_, hvG₁, hmem⟩
    obtain ⟨sg₁, fs₁, hvG₁, hφ₂G₁⟩ := hmem_G₁
    let G' := G₁.eraseForm w₂ φ₂
    have hG'eqv : NodeEqv G₁ (G'.addForm w₂ φ₂) :=
      NestedSequent.nodeEqv_addForm_eraseForm hwn hvG₁ hφ₂G₁
    have hadd1 : NodeEqv (G₁.addForm w₁ φ₁) ((G'.addForm w₁ φ₁).addForm w₂ φ₂) :=
      (NodeEqv.addForm w₁ φ₁ hG'eqv).trans (NestedSequent.addForm_comm w₂ w₁ φ₂ φ₁ G')
    have hadd2 : NodeEqv ((G'.addForm w₁ φ₁).addForm w₂ φ₂) (G₂.addForm w₂ φ₂) :=
      hadd1.symm.trans h
    have hwn' : (G'.addForm w₁ φ₁).WellNamed := by
      rw [NestedSequent.wellNamed_addForm_iff, NestedSequent.wellNamed_eraseForm_iff]
      exact hwn
    have hcancel := NodeEqv.addForm_cancel w₂ φ₂ hwn' hadd2
    refine ⟨G', ?_, G₁.names_eraseForm w₂ φ₂, G₁.edges_eraseForm w₂ φ₂,
      G₁.freeVars_eraseForm_subset w₂ φ₂, hG'eqv, hcancel.symm⟩
    rw [NestedSequent.wellNamed_eraseForm_iff]
    exact hwn

end

end ErasureAndNodeEqvSplit

end Papers.arxiv_2604_18403
