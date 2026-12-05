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

public import Papers.arxiv_2604_18403.PathGrammars
public import Papers.arxiv_2604_18403.Semantics

/-!
# Nested Sequent Trees, Lookup, Substitution, and Name Renaming

Formalization of the tree structure of named nested sequents from Section 3.1
(`body-nested-systems2.tex:7-33`) of `arXiv:2604.18403v1`: `NestedSequent`, component multiset
`components`, tree representation `tr(G)` (`vertices`, `edges`), well-namedness `WellNamed`,
component lookup `findNode?`, free-variable substitution `subst`, and node-name renaming
`renameName`.

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent`: inductive tree of named flat sequents.
- `Papers.arxiv_2604_18403.NestedSequent.WellNamed`, `names`, `components`, `vertices`,
  `edges`, `freeVars`: structural invariants and tree representation `tr(G)`.
- `Papers.arxiv_2604_18403.NestedSequent.findNode?`: component lookup by node name.
- `Papers.arxiv_2604_18403.NestedSequent.subst`, `renameName`: free-variable substitution
  and node-name renaming.

## Source correspondence

- `body-nested-systems2.tex:7-33` (`definition:tns`): `NestedSequent`, `components`, `names`,
  `WellNamed`, `vertices`, `edges`.

## Formalization Notes

None in tree structure and basic node lookup.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section SequentTrees

@[expose] public section

/-- A named nested sequent node `t⃗, φ⃗, [H₁], ..., [H_n]` labeled by `name : Name`
(`body-nested-systems2.tex:7-13`). -/
inductive NestedSequent (Name : Type u₄) (Var : Type u₁) (Con : Type u₂)
    (Rel : ℕ → Type u₃) : Type (max u₁ u₂ u₃ u₄)
  /-- A nested sequent component with root name, signature `sig`, formula list `forms`, and
  nested sub-sequents `children`. -/
  | node (name : Name) (sig : List (Term Var Con))
      (forms : List (Formula Var Con Rel 0))
      (children : List (NestedSequent Name Var Con Rel)) :
      NestedSequent Name Var Con Rel

end

end SequentTrees

section BasicOps

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Root component name of a nested sequent. -/
def NestedSequent.name : NestedSequent Name Var Con Rel → Name
  | .node w _ _ _ => w

/-- Root signature `t⃗` of a nested sequent. -/
def NestedSequent.sig : NestedSequent Name Var Con Rel → List (Term Var Con)
  | .node _ sg _ _ => sg

/-- Root formula list `φ⃗` of a nested sequent. -/
def NestedSequent.forms : NestedSequent Name Var Con Rel → List (Formula Var Con Rel 0)
  | .node _ _ fs _ => fs

/-- Direct nested children `[H₁], ..., [H_n]` of a nested sequent. -/
def NestedSequent.children :
    NestedSequent Name Var Con Rel → List (NestedSequent Name Var Con Rel)
  | .node _ _ _ cs => cs

@[simp] theorem NestedSequent.name_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).name = w := by conv_lhs => unfold NestedSequent.name

@[simp] theorem NestedSequent.sig_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).sig = sg := by conv_lhs => unfold NestedSequent.sig

@[simp] theorem NestedSequent.forms_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).forms = fs := by conv_lhs => unfold NestedSequent.forms

@[simp] theorem NestedSequent.children_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).children = cs := by
  conv_lhs => unfold NestedSequent.children

/-- Recursive list of all component names in a nested sequent. -/
def NestedSequent.names : NestedSequent Name Var Con Rel → List Name
  | .node w _ _ cs => w :: cs.flatMap NestedSequent.names

@[simp] theorem NestedSequent.names_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).names = w :: cs.flatMap NestedSequent.names := by
  conv_lhs => unfold NestedSequent.names

/-- Every nested sequent has its own root name in `names`. -/
@[simp] theorem NestedSequent.name_mem_names (G : NestedSequent Name Var Con Rel) :
    G.name ∈ G.names := by
  cases G with
  | node w sg fs cs => simp

/-- Well-namedness: every component of `G` has a unique name (`body-nested-systems2.tex:22`). -/
def NestedSequent.WellNamed (G : NestedSequent Name Var Con Rel) : Prop :=
  G.names.Nodup

theorem NestedSequent.wellNamed_iff (G : NestedSequent Name Var Con Rel) :
    G.WellNamed ↔ G.names.Nodup := by
  conv_lhs => unfold NestedSequent.WellNamed

private theorem list_nodup_of_mem_flatMap {α β : Type*} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ a ∈ l, (f a).Nodup
  | [], _, _, ha => by simp at ha
  | x :: rest, hnd, a, ha => by
    rw [List.flatMap_cons] at hnd
    have hnd' := List.nodup_append.mp hnd
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact hnd'.1
    · exact list_nodup_of_mem_flatMap hnd'.2.1 a hrest

/-- Well-namedness of a parent node entails well-namedness of all children. -/
theorem NestedSequent.WellNamed.children {w : Name} {sg : List (Term Var Con)}
    {fs : List (Formula Var Con Rel 0)} {cs : List (NestedSequent Name Var Con Rel)}
    (h : (NestedSequent.node w sg fs cs).WellNamed) : ∀ H ∈ cs, H.WellNamed := by
  rw [wellNamed_iff, names_node, List.nodup_cons] at h
  intro H hH
  rw [wellNamed_iff]
  exact list_nodup_of_mem_flatMap h.2 H hH

/-- Multiset of flat components `c(G)` (`body-nested-systems2.tex:18-20`). -/
def NestedSequent.components :
    NestedSequent Name Var Con Rel →
      List (List (Term Var Con) × List (Formula Var Con Rel 0))
  | .node _ sg fs cs => (sg, fs) :: cs.flatMap NestedSequent.components

/-- Vertex relation `(w, sg, fs) ∈ V` of the tree `tr(G)` (`definition:tns`). -/
def NestedSequent.vertices :
    NestedSequent Name Var Con Rel →
      Set (Name × List (Term Var Con) × List (Formula Var Con Rel 0))
  | .node w sg fs cs =>
    insert (w, sg, fs) (⋃ H ∈ cs, H.vertices)

@[simp] theorem NestedSequent.mem_vertices_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel))
    {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)} :
    v ∈ (NestedSequent.node w sg fs cs).vertices ↔
      v = (w, sg, fs) ∨ ∃ H ∈ cs, v ∈ H.vertices := by
  conv_lhs => unfold NestedSequent.vertices
  simp

/-- Edge relation `(w, u) ∈ E` of the tree `tr(G)` (`definition:tns`). -/
def NestedSequent.edges : NestedSequent Name Var Con Rel → SetRel Name Name
  | .node w _ _ cs =>
    {p | ∃ H ∈ cs, p = (w, H.name)} ∪ ⋃ H ∈ cs, H.edges

@[simp] theorem NestedSequent.mem_edges_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel))
    {u v : Name} :
    (u, v) ∈ (NestedSequent.node w sg fs cs).edges ↔
      (u = w ∧ ∃ H ∈ cs, H.name = v) ∨ ∃ H ∈ cs, (u, v) ∈ H.edges := by
  conv_lhs => unfold NestedSequent.edges
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨H, hH, hEq⟩ | ⟨H, hH, huv⟩)
    · left; cases hEq; exact ⟨rfl, H, hH, rfl⟩
    · right; exact ⟨H, hH, huv⟩
  · rintro (⟨rfl, H, hH, rfl⟩ | ⟨H, hH, huv⟩)
    · exact Or.inl ⟨H, hH, rfl⟩
    · exact Or.inr ⟨H, hH, huv⟩

/-- Every vertex's name lies in `names`. -/
theorem NestedSequent.fst_mem_names_of_mem_vertices :
    ∀ {G : NestedSequent Name Var Con Rel}
      {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)},
      v ∈ G.vertices → v.1 ∈ G.names
  | .node w sg fs cs, v, hv => by
    simp only [mem_vertices_node] at hv
    rcases hv with rfl | ⟨H, hH, hv⟩
    · simp
    · simp only [names_node, List.mem_cons, List.mem_flatMap]
      right; exact ⟨H, hH, fst_mem_names_of_mem_vertices hv⟩

/-- Every edge endpoint lies in `names`. -/
theorem NestedSequent.mem_names_of_mem_edges :
    ∀ {G : NestedSequent Name Var Con Rel} {u v : Name},
      (u, v) ∈ G.edges → u ∈ G.names ∧ v ∈ G.names
  | .node w sg fs cs, u, v, huv => by
    simp only [mem_edges_node] at huv
    rcases huv with ⟨rfl, H, hH, rfl⟩ | ⟨H, hH, huv⟩
    · refine ⟨by simp, ?_⟩
      simp only [names_node, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨H, hH, H.name_mem_names⟩
    · obtain ⟨hu, hv⟩ := mem_names_of_mem_edges huv
      simp only [names_node, List.mem_cons, List.mem_flatMap]
      exact ⟨Or.inr ⟨H, hH, hu⟩, Or.inr ⟨H, hH, hv⟩⟩

/-- Free variables occurring anywhere in the signatures or formulas of `G`. -/
def NestedSequent.freeVars : NestedSequent Name Var Con Rel → Set Var
  | .node _ sg fs cs =>
    (⋃ t ∈ sg, t.freeVars) ∪ (⋃ φ ∈ fs, φ.freeVars) ∪ (⋃ H ∈ cs, H.freeVars)

@[simp] theorem NestedSequent.freeVars_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).freeVars =
      (⋃ t ∈ sg, t.freeVars) ∪ (⋃ φ ∈ fs, φ.freeVars) ∪ (⋃ H ∈ cs, H.freeVars) := by
  conv_lhs => unfold NestedSequent.freeVars

/-- Every nested sequent has finitely many free variables. -/
theorem NestedSequent.finite_freeVars :
    ∀ G : NestedSequent Name Var Con Rel, G.freeVars.Finite
  | .node _ sg fs cs => by
    have ih : ∀ H ∈ cs, H.freeVars.Finite := fun H _ ↦ finite_freeVars H
    rw [freeVars_node]
    refine ((sg.finite_toSet.biUnion fun t _ ↦ t.finite_freeVars).union
      (fs.finite_toSet.biUnion fun φ _ ↦ φ.finite_freeVars)).union ?_
    exact cs.finite_toSet.biUnion fun H hH ↦ ih H hH

private theorem flatMap_map_congr {α β : Type*} {l : List α} {f : α → α} {g : α → List β}
    (h : ∀ a ∈ l, g (f a) = g a) : (l.map f).flatMap g = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private theorem flatMap_map_eq_map_flatMap {α β γ : Type*} {l : List α} {f : α → α}
    {g₁ : α → List β} {g₂ : α → List γ} {k : β → γ}
    (h : ∀ a ∈ l, g₂ (f a) = (g₁ a).map k) :
    (l.map f).flatMap g₂ = (l.flatMap g₁).map k := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: rest, h => by
    rw [List.map_cons, h a List.mem_cons_self,
      list_map_eq_self fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

/-- Free-variable substitution `G(t/x)` replacing `x` by `t` in every signature and formula. -/
noncomputable def NestedSequent.subst (x : Var) (t : Term Var Con) :
    NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel
  | .node w sg fs cs =>
    .node w (sg.map (fun r ↦ r.subst x t)) (fs.map (Formula.subst x t))
      (cs.map (NestedSequent.subst x t))

@[simp] theorem NestedSequent.subst_node (x : Var) (t : Term Var Con) (w : Name)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).subst x t =
      .node w (sg.map (fun r ↦ r.subst x t)) (fs.map (Formula.subst x t))
        (cs.map (NestedSequent.subst x t)) := by
  conv_lhs => unfold NestedSequent.subst

@[simp] theorem NestedSequent.name_subst (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) : (G.subst x t).name = G.name := by
  cases G with
  | node w sg fs cs => simp

@[simp] theorem NestedSequent.names_subst (x : Var) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel, (G.subst x t).names = G.names
  | .node w sg fs cs => by
    have ih : ∀ H ∈ cs, (H.subst x t).names = H.names := fun H _ ↦ names_subst x t H
    rw [subst_node, names_node, names_node]
    exact congrArg (w :: ·) (flatMap_map_congr ih)

theorem NestedSequent.WellNamed.subst (x : Var) (t : Term Var Con)
    {G : NestedSequent Name Var Con Rel} (h : G.WellNamed) : (G.subst x t).WellNamed := by
  rw [wellNamed_iff, names_subst]
  exact h

@[simp] theorem NestedSequent.edges_subst (x : Var) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel, (G.subst x t).edges = G.edges
  | .node w sg fs cs => by
    have ih : ∀ H ∈ cs, (H.subst x t).edges = H.edges := fun H _ ↦ edges_subst x t H
    ext ⟨u, v⟩
    simp only [subst_node, mem_edges_node, List.mem_map]
    constructor
    · rintro (⟨rfl, _, ⟨H, hH, rfl⟩, hname⟩ | ⟨_, ⟨H, hH, rfl⟩, huv⟩)
      · exact Or.inl ⟨rfl, H, hH, by simpa using hname⟩
      · exact Or.inr ⟨H, hH, by rwa [ih H hH] at huv⟩
    · rintro (⟨rfl, H, hH, rfl⟩ | ⟨H, hH, huv⟩)
      · exact Or.inl ⟨rfl, H.subst x t, ⟨H, hH, rfl⟩, by simp⟩
      · exact Or.inr ⟨H.subst x t, ⟨H, hH, rfl⟩, by rwa [ih H hH]⟩

private theorem term_subst_eq_self_of_notMem {x : Var} (s r : Term Var Con) (hx : x ∉ r.freeVars) :
    r.subst x s = r :=
  Term.subst_eq_self_of_notMem s r hx

private theorem term_freeVars_subst_subset (x : Var) (t r : Term Var Con) :
    (r.subst x t).freeVars ⊆ (r.freeVars \ {x}) ∪ t.freeVars := by
  cases r with
  | fvar y =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  | con a => simp

theorem NestedSequent.freeVars_subst_subset (x : Var) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.subst x t).freeVars ⊆ (G.freeVars \ {x}) ∪ t.freeVars
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.subst x t).freeVars ⊆ (H.freeVars \ {x}) ∪ t.freeVars :=
      fun H _ ↦ freeVars_subst_subset x t H
    intro y hy
    simp only [subst_node, freeVars_node, Set.mem_union, Set.mem_iUnion, exists_prop,
      List.mem_map] at hy
    rw [freeVars_node]
    rcases hy with (⟨_, ⟨r, hr, rfl⟩, hy⟩ | ⟨_, ⟨φ, hφ, rfl⟩, hy⟩) | ⟨_, ⟨H, hH, rfl⟩, hy⟩
    · rcases term_freeVars_subst_subset x t r hy with ⟨hyr, hyx⟩ | hyt
      · exact Or.inl ⟨Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨r, hr, hyr⟩)), hyx⟩
      · exact Or.inr hyt
    · rcases Formula.freeVars_subst_subset x t φ hy with ⟨hyφ, hyx⟩ | hyt
      · exact Or.inl ⟨Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨φ, hφ, hyφ⟩)), hyx⟩
      · exact Or.inr hyt
    · rcases ih H hH hy with ⟨hyH, hyx⟩ | hyt
      · exact Or.inl ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, hyH⟩), hyx⟩
      · exact Or.inr hyt

theorem NestedSequent.subst_eq_self_of_notMem {x : Var} (t : Term Var Con) :
    ∀ {G : NestedSequent Name Var Con Rel}, x ∉ G.freeVars → G.subst x t = G
  | .node w sg fs cs, hx => by
    have ih : ∀ H ∈ cs, x ∉ H.freeVars → H.subst x t = H :=
      fun H _ ↦ subst_eq_self_of_notMem t
    rw [freeVars_node] at hx
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists, not_and] at hx
    rw [subst_node]
    congr 1
    · exact list_map_eq_self fun r hr ↦ term_subst_eq_self_of_notMem t r (hx.1.1 r hr)
    · exact list_map_eq_self fun φ hφ ↦ Formula.subst_eq_self_of_notMem t φ (hx.1.2 φ hφ)
    · exact list_map_eq_self fun H hH ↦ ih H hH (hx.2 H hH)

/-- Map component names across a nested sequent using `f : Name → Name`. -/
def NestedSequent.renameName (f : Name → Name) :
    NestedSequent Name Var Con Rel → NestedSequent Name Var Con Rel
  | .node w sg fs cs => .node (f w) sg fs (cs.map (NestedSequent.renameName f))

@[simp] theorem NestedSequent.renameName_node (f : Name → Name) (w : Name)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).renameName f =
      .node (f w) sg fs (cs.map (NestedSequent.renameName f)) := by
  conv_lhs => unfold NestedSequent.renameName

@[simp] theorem NestedSequent.name_renameName (f : Name → Name)
    (G : NestedSequent Name Var Con Rel) : (G.renameName f).name = f G.name := by
  cases G with
  | node w sg fs cs => simp

@[simp] theorem NestedSequent.names_renameName (f : Name → Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.renameName f).names = G.names.map f
  | .node w sg fs cs => by
    have ih : ∀ H ∈ cs, (H.renameName f).names = H.names.map f :=
      fun H _ ↦ names_renameName f H
    rw [renameName_node, names_node, names_node, List.map_cons]
    exact congrArg (f w :: ·) (flatMap_map_eq_map_flatMap ih)

@[simp] theorem NestedSequent.freeVars_renameName (f : Name → Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.renameName f).freeVars = G.freeVars
  | .node w sg fs cs => by
    have ih : ∀ H ∈ cs, (H.renameName f).freeVars = H.freeVars :=
      fun H _ ↦ freeVars_renameName f H
    rw [renameName_node, freeVars_node, freeVars_node]
    congr 1
    ext x
    simp only [Set.mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨_, ⟨H, hH, rfl⟩, hx⟩
      exact ⟨H, hH, by rwa [ih H hH] at hx⟩
    · rintro ⟨H, hH, hx⟩
      exact ⟨H.renameName f, ⟨H, hH, rfl⟩, by rwa [ih H hH]⟩

theorem NestedSequent.WellNamed.renameName {f : Name → Name}
    {G : NestedSequent Name Var Con Rel} (hG : G.WellNamed)
    (hinj : Set.InjOn f {w | w ∈ G.names}) : (G.renameName f).WellNamed := by
  rw [wellNamed_iff, names_renameName]
  exact hG.map_on hinj

@[simp] theorem NestedSequent.edges_renameName (f : Name → Name) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.renameName f).edges = Prod.map f f '' G.edges
  | .node w sg fs cs => by
    have ih : ∀ H ∈ cs, (H.renameName f).edges = Prod.map f f '' H.edges :=
      fun H _ ↦ edges_renameName f H
    ext ⟨a, b⟩
    simp only [renameName_node, mem_edges_node, Set.mem_image, Prod.exists, Prod.map_apply,
      Prod.mk.injEq, List.mem_map]
    constructor
    · rintro (⟨rfl, _, ⟨H, hH, rfl⟩, rfl⟩ | ⟨_, ⟨H, hH, rfl⟩, hab⟩)
      · exact ⟨w, H.name, Or.inl ⟨rfl, H, hH, rfl⟩, rfl, (H.name_renameName f).symm⟩
      · rw [ih H hH] at hab
        obtain ⟨⟨u, v⟩, huv, hEq⟩ := hab
        simp only [Prod.map_apply, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact ⟨u, v, Or.inr ⟨H, hH, huv⟩, rfl, rfl⟩
    · rintro ⟨u, v, ⟨rfl, H, hH, rfl⟩ | ⟨H, hH, huv⟩, rfl, rfl⟩
      · exact Or.inl ⟨rfl, H.renameName f, ⟨H, hH, rfl⟩, H.name_renameName f⟩
      · refine Or.inr ⟨H.renameName f, ⟨H, hH, rfl⟩, ?_⟩
        rw [ih H hH]
        exact ⟨(u, v), huv, rfl⟩

mutual
/-- Look up a component `(sig, forms, children)` by its name `w`. -/
def NestedSequent.findNode? [DecidableEq Name] (w : Name) :
    NestedSequent Name Var Con Rel →
      Option (List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel))
  | .node u sg fs cs =>
    if u = w then some (sg, fs, cs) else findNodeList? w cs

/-- Helper searching a list of child nested sequents for node name `w`. -/
def NestedSequent.findNodeList? [DecidableEq Name] (w : Name) :
    List (NestedSequent Name Var Con Rel) →
      Option (List (Term Var Con) × List (Formula Var Con Rel 0) ×
        List (NestedSequent Name Var Con Rel))
  | [] => none
  | H :: rest =>
    match H.findNode? w with
    | some p => some p
    | none => findNodeList? w rest
end

@[simp] theorem NestedSequent.findNode?_node_self [DecidableEq Name] (w : Name)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).findNode? w = some (sg, fs, cs) := by
  simp [NestedSequent.findNode?]

theorem NestedSequent.findNode?_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).findNode? w = NestedSequent.findNodeList? w cs := by
  simp [NestedSequent.findNode?, hne]

@[simp] theorem NestedSequent.findNodeList?_nil [DecidableEq Name] (w : Name) :
    (NestedSequent.findNodeList? w ([] : List (NestedSequent Name Var Con Rel))) = none := by
  rw [NestedSequent.findNodeList?]

theorem NestedSequent.findNodeList?_cons [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) (rest : List (NestedSequent Name Var Con Rel)) :
    NestedSequent.findNodeList? w (H :: rest) =
      match H.findNode? w with
      | some p => some p
      | none => NestedSequent.findNodeList? w rest :=
  NestedSequent.findNodeList?.eq_2 w H rest

private theorem findNodeList?_eq_some_mem [DecidableEq Name] {w : Name}
    {cs : List (NestedSequent Name Var Con Rel)} {p}
    (h : NestedSequent.findNodeList? w cs = some p) :
    ∃ H ∈ cs, H.findNode? w = some p := by
  induction cs with
  | nil => simp at h
  | cons H rest ih =>
    rw [NestedSequent.findNodeList?_cons] at h
    cases hH : H.findNode? w with
    | some q =>
      rw [hH, Option.some.injEq] at h
      subst h
      exact ⟨H, List.mem_cons_self, hH⟩
    | none =>
      rw [hH] at h
      obtain ⟨K, hK, hKp⟩ := ih h
      exact ⟨K, List.mem_cons_of_mem H hK, hKp⟩

private theorem findNodeList?_isSome_iff [DecidableEq Name] {w : Name}
    {cs : List (NestedSequent Name Var Con Rel)} :
    (NestedSequent.findNodeList? w cs).isSome ↔ ∃ H ∈ cs, (H.findNode? w).isSome := by
  induction cs with
  | nil => simp
  | cons H rest ih =>
    rw [NestedSequent.findNodeList?_cons]
    cases hH : H.findNode? w with
    | none => simp [hH, ih]
    | some p => simp [hH]

theorem NestedSequent.findNode?_isSome_iff_mem_names [DecidableEq Name] (w : Name) :
    ∀ G : NestedSequent Name Var Con Rel, (G.findNode? w).isSome ↔ w ∈ G.names
  | .node u sg fs cs => by
    have ihH : ∀ H ∈ cs, (H.findNode? w).isSome ↔ w ∈ H.names :=
      fun H _ ↦ findNode?_isSome_iff_mem_names w H
    by_cases h : u = w
    · subst h; simp
    · rw [findNode?_node_ne h, names_node, List.mem_cons, or_iff_right (Ne.symm h),
        List.mem_flatMap, findNodeList?_isSome_iff]
      exact exists_congr fun H ↦ and_congr_right fun hH ↦ ihH H hH

theorem NestedSequent.findNode?_eq_none_iff_notMem [DecidableEq Name] (w : Name)
    (G : NestedSequent Name Var Con Rel) : G.findNode? w = none ↔ w ∉ G.names := by
  rw [← G.findNode?_isSome_iff_mem_names w, Option.not_isSome_iff_eq_none]

theorem NestedSequent.findNode?_mem_vertices [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? w = some (sg, fs, cs) → (w, sg, fs) ∈ G.vertices
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hfind => by
    by_cases h : u = w
    · subst h
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      simp
    · rw [findNode?_node_ne h] at hfind
      obtain ⟨H, hH, hHw⟩ := findNodeList?_eq_some_mem hfind
      simp only [mem_vertices_node]
      exact Or.inr ⟨H, hH, findNode?_mem_vertices hHw⟩

theorem NestedSequent.findNode?_children_mem_edges [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? w = some (sg, fs, cs) → ∀ H ∈ cs, (w, H.name) ∈ G.edges
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hfind => by
    by_cases h : u = w
    · subst h
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      intro H hH
      rw [mem_edges_node]
      exact Or.inl ⟨rfl, H, hH, rfl⟩
    · rw [findNode?_node_ne h] at hfind
      obtain ⟨H, hH, hHw⟩ := findNodeList?_eq_some_mem hfind
      intro K hK
      rw [mem_edges_node]
      exact Or.inr ⟨H, hH, findNode?_children_mem_edges hHw K hK⟩

private theorem flatMap_names_eq_of_mem_nodup :
    ∀ {cs : List (NestedSequent Name Var Con Rel)},
      (cs.flatMap NestedSequent.names).Nodup →
      ∀ {H₁ H₂ : NestedSequent Name Var Con Rel} {w},
        H₁ ∈ cs → H₂ ∈ cs → w ∈ H₁.names → w ∈ H₂.names → H₁ = H₂
  | [], _, _, _, _, h₁, _, _, _ => by simp at h₁
  | K :: rest, hflat, H₁, H₂, w, h₁, h₂, hw₁, hw₂ => by
    rw [List.flatMap_cons] at hflat
    have hflat' := List.nodup_append.mp hflat
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exfalso
        exact hflat'.2.2 _ hw₁ _ (List.mem_flatMap.mpr ⟨H₂, h₂', hw₂⟩) rfl
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exfalso
        exact hflat'.2.2 _ hw₂ _ (List.mem_flatMap.mpr ⟨H₁, h₁', hw₁⟩) rfl
      · exact flatMap_names_eq_of_mem_nodup hflat'.2.1 h₁' h₂' hw₁ hw₂

theorem NestedSequent.WellNamed.vertices_inj :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {w sg₁ fs₁ sg₂ fs₂}, (w, sg₁, fs₁) ∈ G.vertices → (w, sg₂, fs₂) ∈ G.vertices →
        sg₁ = sg₂ ∧ fs₁ = fs₂
  | .node u sg₀ fs₀ cs₀, hwn, w, sg₁, fs₁, sg₂, fs₂, h₁, h₂ => by
    have hnodup := hwn
    rw [wellNamed_iff, names_node, List.nodup_cons] at hnodup
    simp only [mem_vertices_node, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨H₁, hH₁, hv₁⟩
    · rcases h₂ with ⟨_, rfl, rfl⟩ | ⟨H₂, hH₂, hv₂⟩
      · exact ⟨rfl, rfl⟩
      · exfalso
        exact hnodup.1 (List.mem_flatMap.mpr ⟨H₂, hH₂, fst_mem_names_of_mem_vertices hv₂⟩)
    · rcases h₂ with ⟨rfl, rfl, rfl⟩ | ⟨H₂, hH₂, hv₂⟩
      · exfalso
        exact hnodup.1 (List.mem_flatMap.mpr ⟨H₁, hH₁, fst_mem_names_of_mem_vertices hv₁⟩)
      · have hw₁ : w ∈ H₁.names := fst_mem_names_of_mem_vertices hv₁
        have hw₂ : w ∈ H₂.names := fst_mem_names_of_mem_vertices hv₂
        have hEq : H₁ = H₂ := flatMap_names_eq_of_mem_nodup hnodup.2 hH₁ hH₂ hw₁ hw₂
        subst hEq
        exact WellNamed.vertices_inj (hwn.children H₁ hH₁) hv₁ hv₂

theorem NestedSequent.WellNamed.findNode?_of_mem_vertices [DecidableEq Name] :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {w sg fs}, (w, sg, fs) ∈ G.vertices → ∃ cs, G.findNode? w = some (sg, fs, cs)
  | .node u sg₀ fs₀ cs₀, hwn, w, sg, fs, hv => by
    have hw_mem : w ∈ (NestedSequent.node u sg₀ fs₀ cs₀).names :=
      fst_mem_names_of_mem_vertices hv
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((findNode?_isSome_iff_mem_names w _).mpr hw_mem)
    obtain ⟨rfl, rfl⟩ := hwn.vertices_inj (findNode?_mem_vertices hp) hv
    exact ⟨p.2.2, hp⟩

theorem NestedSequent.findNode?_freeVars_subset [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? w = some (sg, fs, cs) →
        (∀ t ∈ sg, t.freeVars ⊆ G.freeVars) ∧ (∀ φ ∈ fs, φ.freeVars ⊆ G.freeVars)
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hfind => by
    by_cases h : u = w
    · subst h
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [freeVars_node]
      exact ⟨fun t ht x hx ↦ Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩)),
        fun φ hφ x hx ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨φ, hφ, hx⟩))⟩
    · rw [findNode?_node_ne h] at hfind
      obtain ⟨H, hH, hHw⟩ := findNodeList?_eq_some_mem hfind
      obtain ⟨ht, hφ⟩ := findNode?_freeVars_subset hHw
      rw [freeVars_node]
      exact ⟨fun t hts x hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, ht t hts hx⟩),
        fun φ hφs x hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, hφ φ hφs hx⟩)⟩

theorem NestedSequent.findNode?_subst [DecidableEq Name] (x : Var) (t : Term Var Con) (w : Name) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.subst x t).findNode? w = (G.findNode? w).map fun p ↦
        (p.1.map (fun r ↦ r.subst x t), p.2.1.map (Formula.subst x t),
          p.2.2.map (NestedSequent.subst x t))
  | .node u sg fs cs => by
    have ih : ∀ H ∈ cs, (H.subst x t).findNode? w = (H.findNode? w).map fun p ↦
        (p.1.map (fun r ↦ r.subst x t), p.2.1.map (Formula.subst x t),
          p.2.2.map (NestedSequent.subst x t)) :=
      fun H _ ↦ findNode?_subst x t w H
    by_cases h : u = w
    · subst h; simp
    · rw [subst_node, findNode?_node_ne h, findNode?_node_ne h]
      induction cs with
      | nil => simp
      | cons H rest ih_cs =>
        rw [List.map_cons, findNodeList?_cons, findNodeList?_cons, ih H List.mem_cons_self]
        cases H.findNode? w with
        | none => exact ih_cs fun K hK ↦ ih K (List.mem_cons_of_mem H hK)
        | some p => simp

theorem NestedSequent.findNode?_renameName [DecidableEq Name] (f : Name → Name) :
    ∀ {G : NestedSequent Name Var Con Rel} {u : Name},
      Set.InjOn f {w | w ∈ G.names} → u ∈ G.names →
      (G.renameName f).findNode? (f u) = (G.findNode? u).map fun p ↦
        (p.1, p.2.1, p.2.2.map (NestedSequent.renameName f))
  | .node w sg fs cs, u, hinj, hu => by
    have ih : ∀ H ∈ cs, ∀ {v : Name}, Set.InjOn f {z | z ∈ H.names} → v ∈ H.names →
        (H.renameName f).findNode? (f v) = (H.findNode? v).map fun p ↦
          (p.1, p.2.1, p.2.2.map (NestedSequent.renameName f)) :=
      fun H _ ↦ findNode?_renameName f
    by_cases hwu : w = u
    · subst hwu; simp
    · have hfwu : f w ≠ f u := fun heq ↦
        hwu (hinj (by simp) hu heq)
      rw [renameName_node, findNode?_node_ne hfwu, findNode?_node_ne hwu]
      rw [names_node, List.mem_cons] at hu
      have hu' : u ∈ cs.flatMap NestedSequent.names := hu.resolve_left (Ne.symm hwu)
      clear hwu hu
      induction cs with
      | nil => simp at hu'
      | cons H rest ih_cs =>
        rw [List.map_cons, findNodeList?_cons, findNodeList?_cons]
        have hinjH : Set.InjOn f {z | z ∈ H.names} := hinj.mono fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz
          simp [hz]
        have hinjRest : Set.InjOn f {z | z ∈ (NestedSequent.node w sg fs rest).names} :=
          hinj.mono fun z hz ↦ by
            simp only [Set.mem_ofPred_eq, names_node, List.mem_cons] at hz ⊢
            rcases hz with rfl | hz'
            · exact Or.inl rfl
            · rw [List.mem_flatMap] at hz' ⊢
              obtain ⟨K, hK, hzK⟩ := hz'
              exact Or.inr ⟨K, List.mem_cons_of_mem H hK, hzK⟩
        by_cases huH : u ∈ H.names
        · rw [ih H List.mem_cons_self hinjH huH]
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
            ((findNode?_isSome_iff_mem_names u H).mpr huH)
          simp [hp]
        · have hnot : f u ∉ (H.renameName f).names := by
            rw [names_renameName, List.mem_map]
            rintro ⟨z, hz, hfz⟩
            have hzG : z ∈ (NestedSequent.node w sg fs (H :: rest)).names := by
              simp [hz]
            have hfuG : u ∈ (NestedSequent.node w sg fs (H :: rest)).names := by
              simp only [names_node, List.mem_cons, List.mem_flatMap] at hu' ⊢
              exact Or.inr hu'
            exact huH (hinj hzG hfuG hfz ▸ hz)
          rw [H.findNode?_eq_none_iff_notMem u |>.mpr huH,
            (H.renameName f).findNode?_eq_none_iff_notMem (f u) |>.mpr hnot]
          rw [List.flatMap_cons, List.mem_append] at hu'
          exact ih_cs hinjRest (fun K hK ↦ ih K (List.mem_cons_of_mem H hK)) (hu'.resolve_left huH)

end

end BasicOps

end Papers.arxiv_2604_18403
