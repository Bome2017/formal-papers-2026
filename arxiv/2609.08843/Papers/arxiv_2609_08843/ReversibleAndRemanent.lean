module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2609_08843.BasicProperties
/-! # Reversible Decomposition and Remanent Language of Graph-Based Automata
This module formalizes Section 5 ("Structure from the language") of `arXiv:2609.08843v1`:
- **Section 5.1**: Definition 29 (`IsReversibleNFA`), Proposition 30 (`prop:reversible-proper`),
  the bipartite double cover `G.doubleCover`, Theorem 31 (`thm:reversible-decomposition`), and
  the Figure 8 Fano-plane incidence decomposition (`fig:Fano_star`).
- **Section 5.2**: Definition 32 (`IsOrientationOf`, `remanentLanguage`), Proposition 33
  (`prop:rem-duality`), Corollary 34, Proposition 35 (`prop:big-height-rem`), and Theorem 36. -/
@[expose] public section
namespace Papers.arxiv_2609_08843
open Finset
variable {V V₁ V₂ W C C₁ C₂ : Type*}
/-! ### Section 5.1: Decomposition into Reversible Automata -/
/-- An NFA `M` is *reversible* (Definition 29) if every letter `a` induces a partial injective
map on states. -/
def IsReversibleNFA {α Q : Type*} (M : NFA α Q) : Prop :=
  (∀ q q₁ q₂ a, q₁ ∈ M.step q a → q₂ ∈ M.step q a → q₁ = q₂) ∧
    (∀ q₁ q₂ q a, q ∈ M.step q₁ a → q ∈ M.step q₂ a → q₁ = q₂)
theorem isReversibleNFA_def {α Q : Type*} (M : NFA α Q) :
    IsReversibleNFA M ↔ (∀ q q₁ q₂ a, q₁ ∈ M.step q a → q₂ ∈ M.step q a → q₁ = q₂) ∧
      (∀ q₁ q₂ q a, q ∈ M.step q₁ a → q ∈ M.step q₂ a → q₁ = q₂) := Iff.rfl
@[simp] theorem isReversibleNFA_iff {α Q : Type*} (M : NFA α Q) :
    IsReversibleNFA M ↔ (∀ q q₁ q₂ a, q₁ ∈ M.step q a → q₂ ∈ M.step q a → q₁ = q₂) ∧
      (∀ q₁ q₂ q a, q ∈ M.step q₁ a → q ∈ M.step q₂ a → q₁ = q₂) := Iff.rfl
namespace DecoratedGraph
/-- A decorated graph `G` is *properly edge-colored* if at every vertex `u` and for every color
`c`, there is at most one `c`-neighbor `v` with `G.adj u v c`. -/
def IsProperlyEdgeColored (G : DecoratedGraph V C) : Prop :=
  ∀ u v₁ v₂ c, G.adj u v₁ c → G.adj u v₂ c → v₁ = v₂
theorem isProperlyEdgeColored_def (G : DecoratedGraph V C) :
    G.IsProperlyEdgeColored ↔ ∀ u v₁ v₂ c, G.adj u v₁ c → G.adj u v₂ c → v₁ = v₂ := Iff.rfl
@[simp] theorem isProperlyEdgeColored_iff (G : DecoratedGraph V C) :
    G.IsProperlyEdgeColored ↔ ∀ u v₁ v₂ c, G.adj u v₁ c → G.adj u v₂ c → v₁ = v₂ := Iff.rfl
/-- **Proposition 30 (`prop:reversible-proper`)**: For a symmetric edge-colored graph `G`,
`G.toNFA` is reversible if and only if `G` is properly edge-colored. -/
theorem isReversibleNFA_toNFA_iff_isProperlyEdgeColored {G : DecoratedGraph V C}
    (hSym : G.IsSymmetric) : IsReversibleNFA G.toNFA ↔ G.IsProperlyEdgeColored := by
  refine ⟨fun hRev u v₁ v₂ c h₁ h₂ ↦ hRev.1 u v₁ v₂ (.fwd c) h₁ h₂, fun hProp ↦ ⟨?_, ?_⟩⟩
  · intro q q₁ q₂ a h₁ h₂; cases a <;>
      [exact hProp q q₁ q₂ _ h₁ h₂; exact hProp q q₁ q₂ _ (hSym.symm h₁) (hSym.symm h₂)]
  · intro q₁ q₂ q a h₁ h₂; cases a <;>
      [exact hProp q q₁ q₂ _ (hSym.symm h₁) (hSym.symm h₂); exact hProp q q₁ q₂ _ h₁ h₂]
/-- The bipartite double cover `G × K₂` of a decorated graph `G` (Section 5.1, Theorem 31). -/
def doubleCover (G : DecoratedGraph V C) : DecoratedGraph (V × Bool) C where
  adj x y c := G.adj x.1 y.1 c ∧ x.2 ≠ y.2
theorem doubleCover_def (G : DecoratedGraph V C) (x y : V × Bool) (c : C) :
    G.doubleCover.adj x y c ↔ G.adj x.1 y.1 c ∧ x.2 ≠ y.2 := Iff.rfl
@[simp] theorem doubleCover_adj (G : DecoratedGraph V C) (x y : V × Bool) (c : C) :
    G.doubleCover.adj x y c ↔ G.adj x.1 y.1 c ∧ x.2 ≠ y.2 := Iff.rfl
theorem IsSymmetric.doubleCover {G : DecoratedGraph V C} (hSym : G.IsSymmetric) :
    G.doubleCover.IsSymmetric :=
  fun _ _ _ ↦ ⟨fun ⟨h, hne⟩ ↦ ⟨hSym.symm h, hne.symm⟩, fun ⟨h, hne⟩ ↦ ⟨hSym.symm h, hne.symm⟩⟩
/-- Canonical covering projection homomorphism `G.doubleCover →dg G`. -/
def doubleCoverHom (G : DecoratedGraph V C) : G.doubleCover →dg G := ⟨Prod.fst, fun h ↦ h.1⟩
@[simp] theorem doubleCoverHom_apply (G : DecoratedGraph V C) (x : V × Bool) :
    G.doubleCoverHom x = x.1 := rfl
private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | exact (h rfl).elim | rfl
private theorem bool_ne_not (a : Bool) : a ≠ !a := by cases a <;> decide
/-- The double cover projection `G.doubleCoverHom : G.doubleCover →dg G` is a covering map. -/
theorem doubleCoverHom_isCoveringMap (G : DecoratedGraph V C) :
    G.doubleCoverHom.IsCoveringMap := by
  refine ⟨fun u ↦ ⟨(u, false), rfl⟩, fun x c ↦ ⟨?_, ?_⟩, fun x c ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨w₁, b₁⟩, _, hne₁⟩ ⟨⟨w₂, b₂⟩, _, hne₂⟩ h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h)
      ((bool_eq_not_of_ne hne₁).trans (bool_eq_not_of_ne hne₂).symm))
  · rintro ⟨w', hw'⟩; exact ⟨⟨(w', !x.2), hw', bool_ne_not x.2⟩, rfl⟩
  · rintro ⟨⟨w₁, b₁⟩, _, hne₁⟩ ⟨⟨w₂, b₂⟩, _, hne₂⟩ h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h)
      ((bool_eq_not_of_ne hne₁.symm).trans (bool_eq_not_of_ne hne₂.symm).symm))
  · rintro ⟨w', hw'⟩; exact ⟨⟨(w', !x.2), hw', (bool_ne_not x.2).symm⟩, rfl⟩
theorem isCover_doubleCover (G : DecoratedGraph V C) : G.doubleCover.IsCover G :=
  ⟨G.doubleCoverHom, G.doubleCoverHom_isCoveringMap⟩
@[simp] theorem language_doubleCover (G : DecoratedGraph V C) :
    G.doubleCover.language = G.language := G.doubleCoverHom_isCoveringMap.language_eq
end DecoratedGraph
/-- Letter-to-letter morphism on directed step arrows induced by a color map `f : C₁ → C₂`. -/
def DirArrow.map (f : C₁ → C₂) : DirArrow C₁ → DirArrow C₂
  | .fwd c => .fwd (f c) | .bwd c => .bwd (f c)
theorem DirArrow.map_def (f : C₁ → C₂) (a : DirArrow C₁) :
    DirArrow.map f a = match a with | .fwd c => .fwd (f c) | .bwd c => .bwd (f c) := rfl
@[simp] theorem DirArrow.map_fwd (f : C₁ → C₂) (c : C₁) :
    DirArrow.map f (.fwd c) = .fwd (f c) := rfl
@[simp] theorem DirArrow.map_bwd (f : C₁ → C₂) (c : C₁) :
    DirArrow.map f (.bwd c) = .bwd (f c) := rfl
@[simp] theorem DirArrow.map_inv (f : C₁ → C₂) (a : DirArrow C₁) :
    (DirArrow.map f a).inv = DirArrow.map f a.inv := by cases a <;> rfl
namespace DecoratedGraph
instance instDecidableRelabelAdj [Fintype C₁] [DecidableEq C₂] (f : C₁ → C₂)
    (G : DecoratedGraph V C₁) [∀ u v c₁, Decidable (G.adj u v c₁)]
    (u v : V) (c₂ : C₂) : Decidable ((G.relabel f).adj u v c₂) :=
  decidable_of_iff' _ (relabel_def f G u v c₂)
instance instDecidableMemToNFAStep (G : DecoratedGraph V C)
    [∀ u v c, Decidable (G.adj u v c)] (u : V) (a : DirArrow C) :
    DecidablePred (· ∈ G.toNFA.step u a) := fun _ ↦ by
  cases a <;> simp only [mem_toNFA_step_fwd, mem_toNFA_step_bwd] <;> infer_instance
theorem mem_evalFrom_relabel_iff (G : DecoratedGraph V C₁) (f : C₁ → C₂) (u v : V)
    (w₂ : List (DirArrow C₂)) :
    v ∈ (G.relabel f).toNFA.evalFrom {u} w₂ ↔
      ∃ w₁ : List (DirArrow C₁), w₁.map (DirArrow.map f) = w₂ ∧ v ∈ G.toNFA.evalFrom {u} w₁ := by
  induction w₂ generalizing u with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨[], rfl, h⟩, fun ⟨w₁, hw₁, hv⟩ ↦ by
      cases List.map_eq_nil_iff.mp hw₁; simpa using hv⟩
  | cons a₂ w₂ ih =>
    rw [(G.relabel f).mem_evalFrom_singleton_cons]; constructor
    · rintro ⟨x, hx, hv⟩; obtain ⟨w₁, rfl, hxv⟩ := (ih x).mp hv; cases a₂ with
      | fwd c₂ =>
        obtain ⟨c₁, rfl, hux⟩ := hx
        exact ⟨.fwd c₁ :: w₁, rfl, (G.mem_evalFrom_singleton_cons u v _ w₁).mpr ⟨x, hux, hxv⟩⟩
      | bwd c₂ =>
        obtain ⟨c₁, rfl, hxu⟩ := hx
        exact ⟨.bwd c₁ :: w₁, rfl, (G.mem_evalFrom_singleton_cons u v _ w₁).mpr ⟨x, hxu, hxv⟩⟩
    · rintro ⟨w₁, hw₁, hv⟩; cases w₁ with
      | nil => cases hw₁
      | cons a₁ w₁ =>
        simp only [List.map_cons, List.cons.injEq] at hw₁; rcases hw₁ with ⟨rfl, rfl⟩
        obtain ⟨x, hux, hxv⟩ := (G.mem_evalFrom_singleton_cons u v a₁ w₁).mp hv
        refine ⟨x, ?_, (ih x).mpr ⟨w₁, rfl, hxv⟩⟩; cases a₁ <;> exact ⟨_, rfl, hux⟩
/-- Relabeling the edge colors of `G` by `f` maps `G.language` by `List.map (DirArrow.map f)`. -/
theorem language_relabel (G : DecoratedGraph V C₁) (f : C₁ → C₂) :
    (G.relabel f).language = List.map (DirArrow.map f) '' G.language := by
  ext w₂; constructor
  · intro hw₂; obtain ⟨u, v, hv⟩ := (G.relabel f).mem_language_iff.mp hw₂
    obtain ⟨w₁, rfl, hw₁⟩ := (G.mem_evalFrom_relabel_iff f u v w₂).mp hv
    exact ⟨w₁, G.mem_language_iff.mpr ⟨u, v, hw₁⟩, rfl⟩
  · rintro ⟨w₁, hw₁, rfl⟩; obtain ⟨u, v, hv⟩ := G.mem_language_iff.mp hw₁
    exact (G.relabel f).mem_language_iff.mpr
      ⟨u, v, (G.mem_evalFrom_relabel_iff f u v _).mpr ⟨w₁, rfl, hv⟩⟩
/-- The out-degree of vertex `u` in color `c` in a finite decorated graph `G`. -/
def colorDegree [Fintype V] (G : DecoratedGraph V C) [∀ u v c, Decidable (G.adj u v c)]
    (c : C) (u : V) : ℕ := (Finset.univ.filter (fun v ↦ G.adj u v c)).card
theorem colorDegree_def [Fintype V] (G : DecoratedGraph V C) [∀ u v c, Decidable (G.adj u v c)]
    (c : C) (u : V) : G.colorDegree c u = (Finset.univ.filter (fun v ↦ G.adj u v c)).card := rfl
/-- The maximum degree `Δ_c` of color `c` across all vertices of a finite decorated graph `G`. -/
def maxColorDegree [Fintype V] (G : DecoratedGraph V C) [∀ u v c, Decidable (G.adj u v c)]
    (c : C) : ℕ := Finset.univ.sup (G.colorDegree c)
theorem maxColorDegree_def [Fintype V] (G : DecoratedGraph V C) [∀ u v c, Decidable (G.adj u v c)]
    (c : C) : G.maxColorDegree c = Finset.univ.sup (G.colorDegree c) := rfl
theorem colorDegree_le_maxColorDegree [Fintype V] (G : DecoratedGraph V C)
    [∀ u v c, Decidable (G.adj u v c)] (c : C) (u : V) :
    G.colorDegree c u ≤ G.maxColorDegree c := Finset.le_sup (Finset.mem_univ u)
private abbrev ColorArc (G : DecoratedGraph V C) (c : C) : Type _ :=
  {e : V × V // G.adj e.1 e.2 c}
private theorem card_fiber_fst_colorArc [Fintype V] (G : DecoratedGraph V C)
    [∀ u v c, Decidable (G.adj u v c)] (c : C) (u : V) :
    (Digraph.fiber (Finset.univ : Finset (ColorArc G c)) (fun e ↦ e.1.1) u).card =
      G.colorDegree c u := by
  rw [colorDegree_def]; refine Finset.card_bij (fun e _ ↦ e.1.2)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Digraph.mem_fiber_iff.mp he).2 ▸ e.2⟩)
    (fun e₁ he₁ e₂ he₂ hq ↦ Subtype.ext (Prod.ext
      ((Digraph.mem_fiber_iff.mp he₁).2.trans (Digraph.mem_fiber_iff.mp he₂).2.symm) hq))
    (fun v hv ↦ ⟨⟨(u, v), (Finset.mem_filter.mp hv).2⟩,
      Digraph.mem_fiber_iff.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
private theorem card_fiber_snd_colorArc [Fintype V] {G : DecoratedGraph V C}
    [∀ u v c, Decidable (G.adj u v c)] (hSym : G.IsSymmetric) (c : C) (v : V) :
    (Digraph.fiber (Finset.univ : Finset (ColorArc G c)) (fun e ↦ e.1.2) v).card =
      G.colorDegree c v := by
  rw [colorDegree_def]; refine Finset.card_bij (fun e _ ↦ e.1.1)
    (fun e he ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hSym.symm ((Digraph.mem_fiber_iff.mp he).2 ▸ e.2)⟩)
    (fun e₁ he₁ e₂ he₂ hp ↦ Subtype.ext (Prod.ext hp
      ((Digraph.mem_fiber_iff.mp he₁).2.trans (Digraph.mem_fiber_iff.mp he₂).2.symm)))
    (fun u hu ↦ ⟨⟨(u, v), hSym.symm (Finset.mem_filter.mp hu).2⟩,
      Digraph.mem_fiber_iff.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
/-- **Theorem 31 (`thm:reversible-decomposition`)**: Every finite symmetric edge-colored graph
`G` decomposes via its bipartite double cover into a symmetric, properly edge-colored (reversible)
decorated graph `G'` on `V × Bool` with color alphabet `Σ c : C, Fin (G.maxColorDegree c)`. -/
theorem exists_reversible_decomposition [Fintype V] {G : DecoratedGraph V C}
    [∀ u v c, Decidable (G.adj u v c)] (hSym : G.IsSymmetric) :
    ∃ G' : DecoratedGraph (V × Bool) (Σ c : C, Fin (G.maxColorDegree c)),
      G'.IsSymmetric ∧ G'.IsProperlyEdgeColored ∧ IsReversibleNFA G'.toNFA ∧
        G'.relabel Sigma.fst = G.doubleCover ∧
        G.language = List.map (DirArrow.map Sigma.fst) '' G'.language := by
  have hcol : ∀ c : C, ∃ col : ColorArc G c → Fin (G.maxColorDegree c),
      ∀ e₁ e₂ : ColorArc G c, e₁ ≠ e₂ →
        (e₁.1.1 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) → col e₁ ≠ col e₂ := fun c ↦ by
    obtain ⟨col, _, hprop⟩ := SimpleGraph.exists_bipartite_edge_list_coloring_univ
      (E := ColorArc G c) (fun e ↦ e.1.1) (fun e ↦ e.1.2)
      (fun _ ↦ (Finset.univ : Finset (Fin (G.maxColorDegree c)))) (fun e ↦ by
        rw [card_fiber_fst_colorArc G c e.1.1, card_fiber_snd_colorArc hSym c e.1.2,
          Finset.card_univ, Fintype.card_fin]
        exact max_le (G.colorDegree_le_maxColorDegree c e.1.1)
          (G.colorDegree_le_maxColorDegree c e.1.2))
    exact ⟨col, hprop⟩
  choose col hcol_prop using hcol
  let G' : DecoratedGraph (V × Bool) (Σ c : C, Fin (G.maxColorDegree c)) :=
    { adj := fun x y ck ↦ match x.2, y.2 with
        | false, true => ∃ h : G.adj x.1 y.1 ck.1, col ck.1 ⟨(x.1, y.1), h⟩ = ck.2
        | true, false => ∃ h : G.adj y.1 x.1 ck.1, col ck.1 ⟨(y.1, x.1), h⟩ = ck.2
        | false, false => False | true, true => False }
  have hG'Sym : G'.IsSymmetric := fun x y ck ↦ by
    rcases x with ⟨u, _ | _⟩ <;> rcases y with ⟨v, _ | _⟩ <;> exact Iff.rfl
  have hG'Prop : G'.IsProperlyEdgeColored := by
    rintro ⟨u, b⟩ ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨c, k⟩ h₁ h₂; cases b <;> cases b₁ <;> cases b₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · obtain ⟨hadj₁, hcol₁⟩ := h₁; obtain ⟨hadj₂, hcol₂⟩ := h₂; congr 1; by_contra hne
      exact hcol_prop c ⟨(u, v₁), hadj₁⟩ ⟨(u, v₂), hadj₂⟩
        (fun h ↦ hne (congrArg (fun e : ColorArc G c ↦ e.1.2) h)) (Or.inl rfl)
        (hcol₁.trans hcol₂.symm)
    · obtain ⟨hadj₁, hcol₁⟩ := h₁; obtain ⟨hadj₂, hcol₂⟩ := h₂; congr 1; by_contra hne
      exact hcol_prop c ⟨(v₁, u), hadj₁⟩ ⟨(v₂, u), hadj₂⟩
        (fun h ↦ hne (congrArg (fun e : ColorArc G c ↦ e.1.1) h)) (Or.inr rfl)
        (hcol₁.trans hcol₂.symm)
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
  have hRel : G'.relabel Sigma.fst = G.doubleCover := by
    ext ⟨u, b₁⟩ ⟨v, b₂⟩ c; simp only [relabel_adj, doubleCover_adj]; cases b₁ <;> cases b₂
    · simp [G']
    · simp only [G', ne_eq, Bool.false_eq_true, not_false_eq_true, and_true]
      exact ⟨fun ⟨ck, hck, h, _⟩ ↦ hck ▸ h, fun h ↦ ⟨⟨c, col c ⟨(u, v), h⟩⟩, rfl, h, rfl⟩⟩
    · simp only [G', ne_eq, Bool.true_eq_false, not_false_eq_true, and_true]
      exact ⟨fun ⟨ck, hck, h, _⟩ ↦ hSym.symm (hck ▸ h),
        fun h ↦ ⟨⟨c, col c ⟨(v, u), hSym.symm h⟩⟩, rfl, hSym.symm h, rfl⟩⟩
    · simp [G']
  refine ⟨G', hG'Sym, hG'Prop,
    (isReversibleNFA_toNFA_iff_isProperlyEdgeColored hG'Sym).mpr hG'Prop, hRel, ?_⟩
  rw [← G.language_doubleCover, ← hRel, G'.language_relabel Sigma.fst]
/-- Alphabet size bound of Theorem 31: `Fintype.card (Σ c, Fin (G.maxColorDegree c)) = ∑ c, Δ_c`. -/
theorem card_reversibleAlphabet [Fintype V] [Fintype C] (G : DecoratedGraph V C)
    [∀ u v c, Decidable (G.adj u v c)] :
    Fintype.card (Σ c : C, Fin (G.maxColorDegree c)) = ∑ c : C, G.maxColorDegree c := by
  simp [Fintype.card_sigma]
end DecoratedGraph
/-! ### Figure 8: Fano-Plane Incidence Decomposition of the Rainbow 7-Star -/
/-- The 8-vertex, 8-color rainbow 7-star `G` of Figure 8 (`fig:Fano_star`). -/
def fanoStarGraph : DecoratedGraph (Fin 8) (Fin 8) where
  adj u v c := (c = 0 ∧ ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0))) ∨ (c ≠ 0 ∧ u = c ∧ v = c)
instance instDecidableFanoStarAdj (u v c : Fin 8) : Decidable (fanoStarGraph.adj u v c) := by
  unfold fanoStarGraph; dsimp; infer_instance
theorem fanoStarGraph_isSymmetric : fanoStarGraph.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_def]; decide
theorem fanoStarGraph_maxColorDegree_zero : fanoStarGraph.maxColorDegree 0 = 7 := by decide
theorem fanoStarGraph_sum_maxColorDegree :
    (∑ c : Fin 8, fanoStarGraph.maxColorDegree c) = 14 := by decide
/-- The 14-vertex, 10-color Fano-plane point-line incidence graph `H` of Figure 8 (`fig:Fano_star`),
with 3 matchings of colors `0, 1, 2` (`l - p ∈ {0, 1, 3}` in `Fin 7`) and point self-loops of
colors `3 + p`. -/
def fanoIncidenceGraph : DecoratedGraph (Fin 7 ⊕ Fin 7) (Fin 10) where
  adj x y c := match x, y with
    | .inl p, .inr l => (c.1 = 0 ∧ l = p) ∨ (c.1 = 1 ∧ l = p + 1) ∨ (c.1 = 2 ∧ l = p + 3)
    | .inr l, .inl p => (c.1 = 0 ∧ l = p) ∨ (c.1 = 1 ∧ l = p + 1) ∨ (c.1 = 2 ∧ l = p + 3)
    | .inl p₁, .inl p₂ => p₁ = p₂ ∧ c.1 = p₁.1 + 3 | .inr _, .inr _ => False
instance instDecidableFanoIncidenceAdj (x y : Fin 7 ⊕ Fin 7) (c : Fin 10) :
    Decidable (fanoIncidenceGraph.adj x y c) := by
  unfold fanoIncidenceGraph; cases x <;> cases y <;> dsimp <;> infer_instance
theorem fanoIncidenceGraph_isSymmetric : fanoIncidenceGraph.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_def]; decide
theorem fanoIncidenceGraph_isProperlyEdgeColored :
    fanoIncidenceGraph.IsProperlyEdgeColored := by
  unfold DecoratedGraph.IsProperlyEdgeColored; decide
theorem fanoIncidenceGraph_isReversibleNFA :
    IsReversibleNFA fanoIncidenceGraph.toNFA :=
  (fanoIncidenceGraph.isReversibleNFA_toNFA_iff_isProperlyEdgeColored
    fanoIncidenceGraph_isSymmetric).mpr fanoIncidenceGraph_isProperlyEdgeColored
/-- Letter-to-letter color projection `Fin 10 → Fin 8` mapping `0, 1, 2 ↦ 0` and `3 + i ↦ 1 + i`. -/
def fanoProj (c : Fin 10) : Fin 8 := if h : c.1 < 3 then 0 else ⟨c.1 - 2, by omega⟩
/-- Homomorphism from `fanoIncidenceGraph.relabel fanoProj` onto `fanoStarGraph`. -/
def fanoIncidenceToStarHom :
    (fanoIncidenceGraph.relabel fanoProj) →dg fanoStarGraph where
  toFun | .inl p => ⟨p.1 + 1, by omega⟩ | .inr _ => 0
  map_adj' {x y c} h := by
    rcases x with p₁ | l₁ <;> rcases y with p₂ | l₂ <;> revert c h <;>
      first | (revert p₁ p₂; decide) | (revert p₁ l₂; decide) |
        (revert l₁ p₂; decide) | (revert l₁ l₂; decide)
private theorem fano_point_loop_adj (p : Fin 7) :
    (fanoIncidenceGraph.relabel fanoProj).adj (.inl p) (.inl p) ⟨p.1 + 1, by omega⟩ := by
  revert p; decide
private theorem fano_exists_common_line (p₁ p₂ : Fin 7) :
    ∃ l : Fin 7, (fanoIncidenceGraph.relabel fanoProj).adj (.inl p₁) (.inr l) 0 ∧
      (fanoIncidenceGraph.relabel fanoProj).adj (.inr l) (.inl p₂) 0 := by revert p₁ p₂; decide
private theorem fanoRelabel_isSymmetric :
    (fanoIncidenceGraph.relabel fanoProj).IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_def]; decide
private theorem fanoRelabel_step_zero_inl (p l : Fin 7) (a : DirArrow (Fin 8)) (ha : a.color = 0)
    (hadj : (fanoIncidenceGraph.relabel fanoProj).adj (.inl p) (.inr l) 0) :
    Sum.inr l ∈ (fanoIncidenceGraph.relabel fanoProj).toNFA.step (.inl p) a := by
  cases a with
  | fwd c => change c = 0 at ha; subst ha; exact hadj
  | bwd c => change c = 0 at ha; subst ha; exact fanoRelabel_isSymmetric.symm hadj
private theorem fanoRelabel_step_zero_inr (l p : Fin 7) (a : DirArrow (Fin 8)) (ha : a.color = 0)
    (hadj : (fanoIncidenceGraph.relabel fanoProj).adj (.inr l) (.inl p) 0) :
    Sum.inl p ∈ (fanoIncidenceGraph.relabel fanoProj).toNFA.step (.inr l) a := by
  cases a with
  | fwd c => change c = 0 at ha; subst ha; exact hadj
  | bwd c => change c = 0 at ha; subst ha; exact fanoRelabel_isSymmetric.symm hadj
private theorem fanoStar_step_from_nonzero (u v : Fin 8) (a : DirArrow (Fin 8))
    (hu : u ≠ 0) (h : v ∈ fanoStarGraph.toNFA.step u a) :
    (v = 0 ∧ a.color = 0) ∨ (v = u ∧ a.color = u) := by
  rcases a with c | c <;> revert u v c hu h <;> decide
private theorem fanoStar_step_from_zero (v : Fin 8) (a : DirArrow (Fin 8))
    (h : v ∈ fanoStarGraph.toNFA.step 0 a) : v ≠ 0 ∧ a.color = 0 := by
  rcases a with c | c <;> revert v c h <;> decide
private theorem lift_fanoStar_walk_from_nonzero :
    ∀ (n : ℕ) (w : List (DirArrow (Fin 8))), w.length = n →
      ∀ {u v : Fin 8} (_ : u ≠ 0), v ∈ fanoStarGraph.toNFA.evalFrom {u} w →
        ∃ y : Fin 7 ⊕ Fin 7,
          y ∈ (fanoIncidenceGraph.relabel fanoProj).toNFA.evalFrom
            {Sum.inl ⟨u.1 - 1, by omega⟩} w := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen u v hu hv; cases w with
    | nil => exact ⟨.inl ⟨u.1 - 1, by omega⟩, by simp⟩
    | cons a w' =>
      obtain ⟨v₁, hstep₁, hrest₁⟩ := (fanoStarGraph.mem_evalFrom_singleton_cons u v a w').mp hv
      rcases fanoStar_step_from_nonzero u v₁ a hu hstep₁ with ⟨hv₁0, ha0⟩ | ⟨hv₁u, hau⟩
      · subst v₁; let pu : Fin 7 := ⟨u.1 - 1, by omega⟩; cases w' with
        | nil =>
          obtain ⟨l, hl, _⟩ := fano_exists_common_line pu pu
          exact ⟨.inr l, ((fanoIncidenceGraph.relabel fanoProj).mem_evalFrom_singleton_cons
            (.inl pu) (.inr l) a []).mpr
            ⟨.inr l, fanoRelabel_step_zero_inl pu l a ha0 hl, by simp⟩⟩
        | cons b w'' =>
          obtain ⟨v₂, hstep₂, hrest₂⟩ :=
            (fanoStarGraph.mem_evalFrom_singleton_cons 0 v b w'').mp hrest₁
          obtain ⟨hv₂, hb0⟩ := fanoStar_step_from_zero v₂ b hstep₂
          let pv₂ : Fin 7 := ⟨v₂.1 - 1, by omega⟩
          obtain ⟨l, hl₁, hl₂⟩ := fano_exists_common_line pu pv₂
          obtain ⟨y, hy⟩ := ih w''.length (by simp [← hlen]) w'' rfl hv₂ hrest₂
          have h2 := ((fanoIncidenceGraph.relabel fanoProj).mem_evalFrom_singleton_cons
            (.inr l) y b w'').mpr ⟨.inl pv₂, fanoRelabel_step_zero_inr l pv₂ b hb0 hl₂, hy⟩
          exact ⟨y, ((fanoIncidenceGraph.relabel fanoProj).mem_evalFrom_singleton_cons
            (.inl pu) y a (b :: w'')).mpr
            ⟨.inr l, fanoRelabel_step_zero_inl pu l a ha0 hl₁, h2⟩⟩
      · subst v₁; let pu : Fin 7 := ⟨u.1 - 1, by omega⟩
        obtain ⟨y, hy⟩ := ih w'.length (by simp [← hlen]) w' rfl hu hrest₁
        have hloop : Sum.inl pu ∈
            (fanoIncidenceGraph.relabel fanoProj).toNFA.step (.inl pu) a := by
          have hu_eq : (⟨pu.1 + 1, by omega⟩ : Fin 8) = u :=
            Fin.ext (by dsimp [pu]; have := Fin.pos_iff_ne_zero.mpr hu; omega)
          have hadj := fano_point_loop_adj pu; rw [hu_eq] at hadj
          cases a <;> (change _ = u at hau; subst hau; exact hadj)
        exact ⟨y, ((fanoIncidenceGraph.relabel fanoProj).mem_evalFrom_singleton_cons
          (.inl pu) y a w').mpr ⟨.inl pu, hloop, hy⟩⟩
/-- **Figure 8 (`fig:Fano_star`, lines 792–800)**: The 10-color reversible Fano-plane incidence
graph `fanoIncidenceGraph` decomposes the language of the 8-color rainbow 7-star `fanoStarGraph`. -/
theorem fanoIncidenceGraph_relabel_language_eq :
    (fanoIncidenceGraph.relabel fanoProj).language = fanoStarGraph.language := by
  refine le_antisymm fanoIncidenceToStarHom.language_subset (fun w hw ↦ ?_)
  obtain ⟨u, v, huv⟩ := fanoStarGraph.mem_language_iff.mp hw
  by_cases hu : u ≠ 0
  · obtain ⟨y, hy⟩ := lift_fanoStar_walk_from_nonzero w.length w rfl hu huv
    exact (fanoIncidenceGraph.relabel fanoProj).mem_language_iff.mpr ⟨_, y, hy⟩
  · push Not at hu; subst hu; cases w with
    | nil =>
      exact (fanoIncidenceGraph.relabel fanoProj).mem_language_iff.mpr ⟨.inl 0, .inl 0, by simp⟩
    | cons a w' =>
      obtain ⟨v₁, hstep₁, hrest₁⟩ :=
        (fanoStarGraph.mem_evalFrom_singleton_cons 0 v a w').mp huv
      obtain ⟨hv₁, ha0⟩ := fanoStar_step_from_zero v₁ a hstep₁
      let pv₁ : Fin 7 := ⟨v₁.1 - 1, by omega⟩
      obtain ⟨l, _, hl₂⟩ := fano_exists_common_line pv₁ pv₁
      obtain ⟨y, hy⟩ := lift_fanoStar_walk_from_nonzero w'.length w' rfl hv₁ hrest₁
      exact (fanoIncidenceGraph.relabel fanoProj).mem_language_iff.mpr
        ⟨.inr l, y, ((fanoIncidenceGraph.relabel fanoProj).mem_evalFrom_singleton_cons
          (.inr l) y a w').mpr
          ⟨.inl pv₁, fanoRelabel_step_zero_inr l pv₁ a ha0 hl₂, hy⟩⟩
/-! ### Section 5.2: Remanent Language and Graph Duality -/
namespace DecoratedGraph
/-- An uncolored decorated graph `D : DecoratedGraph V Unit` is an *orientation* of a simple graph
`G : SimpleGraph V` (Definition 32) if every arc of `D` is an edge of `G` and every edge of `G` is
oriented in `D` in exactly one direction. -/
def IsOrientationOf (D : DecoratedGraph V Unit) (G : SimpleGraph V) : Prop :=
  (∀ u v, D.adj u v () → G.Adj u v) ∧ (∀ u v, G.Adj u v → (D.adj u v () ↔ ¬D.adj v u ()))
theorem isOrientationOf_def (D : DecoratedGraph V Unit) (G : SimpleGraph V) :
    D.IsOrientationOf G ↔ (∀ u v, D.adj u v () → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (D.adj u v () ↔ ¬D.adj v u ())) := Iff.rfl
@[simp] theorem isOrientationOf_iff (D : DecoratedGraph V Unit) (G : SimpleGraph V) :
    D.IsOrientationOf G ↔ (∀ u v, D.adj u v () → G.Adj u v) ∧
      (∀ u v, G.Adj u v → (D.adj u v () ↔ ¬D.adj v u ())) := Iff.rfl
theorem IsOrientationOf.adj_toSimpleGraph {D : DecoratedGraph V Unit} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {u v : V} (h : D.adj u v ()) : G.Adj u v := hD.1 u v h
theorem IsOrientationOf.irrefl {D : DecoratedGraph V Unit} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (u : V) : ¬D.adj u u () :=
  fun h ↦ G.loopless.irrefl u (hD.adj_toSimpleGraph h)
theorem IsOrientationOf.adj_or_adj {D : DecoratedGraph V Unit} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {u v : V} (h : G.Adj u v) : D.adj u v () ∨ D.adj v u () := by
  by_cases huv : D.adj u v () <;>
    [exact Or.inl huv; exact Or.inr ((hD.2 u v h).not_left.mp huv)]
theorem IsOrientationOf.toSimpleGraph_eq {D : DecoratedGraph V Unit} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) : D.toSimpleGraph = G := by
  ext u v; simp only [toSimpleGraph_adj, Unique.exists_iff]; constructor
  · rintro ⟨_, h | h⟩ <;> [exact hD.adj_toSimpleGraph h; exact (hD.adj_toSimpleGraph h).symm]
  · intro h; exact ⟨G.ne_of_adj h, hD.adj_or_adj h⟩
end DecoratedGraph
/-- Every simple graph `G : SimpleGraph V` admits at least one orientation. -/
theorem exists_isOrientationOf (G : SimpleGraph V) :
    ∃ D : DecoratedGraph V Unit, D.IsOrientationOf G := by
  refine ⟨{ adj := fun u v _ ↦ G.Adj u v ∧ Quot.out (s(u, v) : Sym2 V) = (u, v) },
    fun _ _ h ↦ h.1, fun u v hadj ↦ ?_⟩
  have hout : Quot.out (s(u, v) : Sym2 V) = (u, v) ∨ Quot.out (s(u, v) : Sym2 V) = (v, u) := by
    have heq : s((Quot.out (s(u, v) : Sym2 V)).1, (Quot.out (s(u, v) : Sym2 V)).2) = s(u, v) :=
      Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact Or.inl (Prod.ext h1 h2); exact Or.inr (Prod.ext h1 h2)]
  have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
  have hne : (u, v) ≠ (v, u) := fun h ↦ G.ne_of_adj hadj (Prod.mk.inj h).1
  dsimp; rw [hswap]
  refine ⟨fun ⟨_, h⟩ ⟨_, h'⟩ ↦ hne (h.symm.trans h'), fun hnot ↦ ⟨hadj, ?_⟩⟩
  rcases hout with h | h <;> [exact h; exact False.elim (hnot ⟨hadj.symm, h⟩)]
/-- The *remanent language* `rem(G) = ⋂_{D} L(D)` of a simple graph `G` (Definition 32). -/
def remanentLanguage (G : SimpleGraph V) : Language (DirArrow Unit) :=
  ⋂ (D : DecoratedGraph V Unit) (_ : D.IsOrientationOf G), D.language
theorem remanentLanguage_def (G : SimpleGraph V) :
    remanentLanguage G = ⋂ (D : DecoratedGraph V Unit) (_ : D.IsOrientationOf G), D.language := rfl
@[simp] theorem mem_remanentLanguage_iff (G : SimpleGraph V) (w : List (DirArrow Unit)) :
    w ∈ remanentLanguage G ↔ ∀ D : DecoratedGraph V Unit, D.IsOrientationOf G → w ∈ D.language :=
  ⟨fun h D hD ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h D) hD,
    fun h ↦ Set.mem_iInter.mpr fun D ↦ Set.mem_iInter.mpr (h D)⟩
/-- Bridge between `G →g H.toSimpleGraph` and `D →dg H` from orientations `D` of `G`. -/
theorem exists_isOrientationOf_nonempty_hom_iff (G : SimpleGraph V) (H : DecoratedGraph W Unit)
    (hLoopless : ∀ x : W, ¬H.adj x x ()) :
    (∃ D : DecoratedGraph V Unit, D.IsOrientationOf G ∧ Nonempty (D →dg H)) ↔
      Nonempty (G →g H.toSimpleGraph) := by
  constructor
  · rintro ⟨D, hD, ⟨f⟩⟩; refine ⟨⟨f, fun {u v} hadj ↦ ?_⟩⟩
    rcases hD.adj_or_adj hadj with huv | hvu
    · have h := f.map_adj huv; exact ⟨fun heq ↦ hLoopless (f u) (heq ▸ h), (), Or.inl h⟩
    · have h := f.map_adj hvu; exact ⟨fun heq ↦ hLoopless (f u) (heq ▸ h), (), Or.inr h⟩
  · rintro ⟨f⟩; obtain ⟨D₀, hD₀⟩ := exists_isOrientationOf G
    let D : DecoratedGraph V Unit :=
      { adj := fun u v _ ↦
          G.Adj u v ∧ H.adj (f u) (f v) () ∧ (H.adj (f v) (f u) () → D₀.adj u v ()) }
    refine ⟨D, ⟨fun _ _ h ↦ h.1, fun u v hadj ↦ ?_⟩, ⟨⟨f, fun h ↦ h.2.1⟩⟩⟩
    obtain ⟨_, _, h₁ | h₂⟩ := f.map_rel hadj
    · by_cases h₂' : H.adj (f v) (f u) ()
      · have h0 := hD₀.2 u v hadj; simp [D, hadj, hadj.symm, h₁, h₂', h0]
      · simp [D, hadj, hadj.symm, h₁, h₂']
    · by_cases h₁' : H.adj (f u) (f v) ()
      · have h0 := hD₀.2 u v hadj; simp [D, hadj, hadj.symm, h₁', h₂, h0]
      · simp [D, hadj, hadj.symm, h₁', h₂]
/-- **Proposition 33 (`prop:rem-duality`)**: For any homomorphism duality pair `(w, H)`,
`w ∈ remanentLanguage G ↔ IsEmpty (G →g H.toSimpleGraph)`. -/
theorem mem_remanentLanguage_iff_isEmpty_hom_of_duality (G : SimpleGraph V)
    (w : List (DirArrow Unit)) (H : DecoratedGraph W Unit)
    (hDual : ∀ D : DecoratedGraph V Unit, w ∉ D.language ↔ Nonempty (D →dg H)) :
    w ∈ remanentLanguage G ↔ IsEmpty (G →g H.toSimpleGraph) := by
  cases isEmpty_or_nonempty V with
  | inl hEmpty =>
    have hnot_mem : w ∉ remanentLanguage G := by
      intro hw
      let D₀ : DecoratedGraph V Unit := ⟨fun u _ _ ↦ isEmptyElim u⟩
      have hD₀ : D₀.IsOrientationOf G := ⟨fun u _ _ ↦ isEmptyElim u, fun u _ _ ↦ isEmptyElim u⟩
      obtain ⟨u, _, _⟩ := D₀.mem_language_iff.mp ((mem_remanentLanguage_iff G w).mp hw D₀ hD₀)
      exact isEmptyElim u
    have hne : Nonempty (G →g H.toSimpleGraph) :=
      ⟨⟨isEmptyElim, fun {u _} _ ↦ isEmptyElim u⟩⟩
    exact iff_of_false hnot_mem (not_isEmpty_iff.mpr hne)
  | inr hNonempty =>
    obtain ⟨v₀⟩ := hNonempty
    have hLoopless : ∀ x : W, ¬H.adj x x () := by
      intro x hxx
      let D_top : DecoratedGraph V Unit := ⟨fun _ _ _ ↦ True⟩
      have hw_top : w ∈ D_top.language := by
        rw [D_top.mem_language_iff]
        have hwalk : ∀ l : List (DirArrow Unit), v₀ ∈ D_top.toNFA.evalFrom {v₀} l := fun l ↦ by
          induction l with
          | nil => simp
          | cons a rest ih =>
            rw [D_top.mem_evalFrom_singleton_cons]
            exact ⟨v₀, by cases a <;> trivial, ih⟩
        exact ⟨v₀, v₀, hwalk w⟩
      have hhom : Nonempty (D_top →dg H) := ⟨⟨fun _ ↦ x, fun {_ _ c} _ ↦ by cases c; exact hxx⟩⟩
      exact ((hDual D_top).mpr hhom) hw_top
    rw [mem_remanentLanguage_iff, ← not_nonempty_iff,
      ← exists_isOrientationOf_nonempty_hom_iff G H hLoopless]
    push Not; refine forall_congr' fun D ↦ imp_congr_right fun _ ↦ ?_
    rw [← not_nonempty_iff, ← hDual D, not_not]
/-! ### Corollary 34: Directed Path Duality and Chromatic Number -/
/-- The directed path word `P⃗_k = (→)^{k-1}` on `k` vertices (`k - 1` forward steps). -/
def dirPathWord (k : ℕ) : List (DirArrow Unit) := List.replicate (k - 1) (.fwd ())
theorem dirPathWord_def (k : ℕ) : dirPathWord k = List.replicate (k - 1) (.fwd ()) := rfl
@[simp] theorem length_dirPathWord (k : ℕ) : (dirPathWord k).length = k - 1 :=
  List.length_replicate
/-- The transitive tournament on `n` vertices `Fin n`, with arcs `i → j` whenever `i < j`. -/
def transitiveTournament (n : ℕ) : DecoratedGraph (Fin n) Unit where adj i j _ := i < j
theorem transitiveTournament_def (n : ℕ) (i j : Fin n) :
    (transitiveTournament n).adj i j () ↔ i < j := Iff.rfl
@[simp] theorem transitiveTournament_adj (n : ℕ) (i j : Fin n) :
    (transitiveTournament n).adj i j () ↔ i < j := Iff.rfl
theorem transitiveTournament_irrefl (n : ℕ) (i : Fin n) :
    ¬(transitiveTournament n).adj i i () := lt_irrefl i
@[simp] theorem transitiveTournament_toSimpleGraph (n : ℕ) :
    (transitiveTournament n).toSimpleGraph = ⊤ := by
  ext i j
  simp only [DecoratedGraph.toSimpleGraph_adj, Unique.exists_iff, SimpleGraph.top_adj,
    and_iff_left_iff_imp]
  exact lt_or_gt_of_ne
private theorem evalFrom_replicate_fwd_transitiveTournament {n m : ℕ} {i j : Fin n}
    (h : j ∈ (transitiveTournament n).toNFA.evalFrom {i} (List.replicate m (.fwd ()))) :
    i.1 + m ≤ j.1 := by
  induction m generalizing i with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at h; omega
  | succ m ih =>
    obtain ⟨x, hix, hxj⟩ :=
      ((transitiveTournament n).mem_evalFrom_singleton_cons i j (.fwd ()) _).mp h
    have hlt : i.1 < x.1 := hix; have hle := ih hxj; omega
/-- **Gallai–Hasse–Roy–Vitaver Homomorphism Duality**: `List.replicate m (.fwd ()) ∉ D.language`
if and only if `Nonempty (D →dg transitiveTournament m)`. -/
theorem replicate_fwd_not_mem_language_iff_nonempty_hom_transitiveTournament
    (D : DecoratedGraph V Unit) (m : ℕ) :
    List.replicate m (.fwd ()) ∉ D.language ↔ Nonempty (D →dg transitiveTournament m) := by
  constructor
  · intro hnot; classical
    cases isEmpty_or_nonempty V with
    | inl _ => exact ⟨⟨isEmptyElim, fun {u _ _} ↦ isEmptyElim u⟩⟩
    | inr hV =>
      have hm_pos : 0 < m := by
        by_contra hm0; have hm : m = 0 := by omega
        subst hm; exact hnot (D.nil_mem_language_iff.mpr hV)
      let B (u : V) : Finset ℕ := (Finset.range m).filter fun n ↦
        ∃ v₀ : V, v₀ ∈ D.toNFA.evalFrom {u} (List.replicate n (.fwd ()))
      have hB_zero (u : V) : 0 ∈ B u :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, u, by simp⟩
      let lvl (u : V) : ℕ := (B u).max' ⟨0, hB_zero u⟩
      have hlvl_mem (u : V) : lvl u ∈ B u := Finset.max'_mem (B u) ⟨0, hB_zero u⟩
      have hlvl_lt (u : V) : lvl u < m := Finset.mem_range.mp (Finset.mem_filter.mp (hlvl_mem u)).1
      refine ⟨⟨fun u ↦ ⟨m - 1 - lvl u, by omega⟩, fun {u v _} hadj ↦ ?_⟩⟩
      obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp (hlvl_mem v)).2
      have hstep : v₀ ∈ D.toNFA.evalFrom {u} (List.replicate (lvl v + 1) (.fwd ())) := by
        rw [List.replicate_succ, D.mem_evalFrom_singleton_cons]; exact ⟨v, hadj, hv₀⟩
      have hlt_m : lvl v + 1 < m := by
        by_contra hge; have heq : lvl v + 1 = m := by have := hlvl_lt v; omega
        rw [heq] at hstep; exact hnot (D.mem_language_iff.mpr ⟨u, v₀, hstep⟩)
      have hmem_u : lvl v + 1 ∈ B u :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_m, v₀, hstep⟩
      have hle : lvl v + 1 ≤ lvl u := Finset.le_max' (B u) (lvl v + 1) hmem_u
      change m - 1 - lvl u < m - 1 - lvl v; have := hlvl_lt u; omega
  · rintro ⟨f⟩ hw
    obtain ⟨i, j, hij⟩ := (transitiveTournament m).mem_language_iff.mp (f.language_subset hw)
    have hle := evalFrom_replicate_fwd_transitiveTournament hij; omega
theorem dirPathWord_not_mem_language_iff_nonempty_hom_transitiveTournament
    (D : DecoratedGraph V Unit) {k : ℕ} :
    dirPathWord k ∉ D.language ↔ Nonempty (D →dg transitiveTournament (k - 1)) :=
  replicate_fwd_not_mem_language_iff_nonempty_hom_transitiveTournament D (k - 1)
/-- **Corollary 34 (Colorability form)**: `dirPathWord k ∈ remanentLanguage G ↔ ¬G.Colorable (k-1)`.
-/
theorem dirPathWord_mem_remanentLanguage_iff_not_colorable (G : SimpleGraph V) (k : ℕ) :
    dirPathWord k ∈ remanentLanguage G ↔ ¬G.Colorable (k - 1) := by
  rw [mem_remanentLanguage_iff_isEmpty_hom_of_duality G (dirPathWord k)
    (transitiveTournament (k - 1))
    (fun D ↦ dirPathWord_not_mem_language_iff_nonempty_hom_transitiveTournament D),
    transitiveTournament_toSimpleGraph, SimpleGraph.Colorable, not_nonempty_iff]
/-- **Corollary 34 (Chromatic number form, line 829)**: For `k ≥ 1`,
`dirPathWord k ∈ remanentLanguage G ↔ (k : ℕ∞) ≤ G.chromaticNumber`. -/
theorem dirPathWord_mem_remanentLanguage_iff_le_chromaticNumber (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : dirPathWord k ∈ remanentLanguage G ↔ (k : ℕ∞) ≤ G.chromaticNumber := by
  rw [dirPathWord_mem_remanentLanguage_iff_not_colorable,
    ← SimpleGraph.chromaticNumber_le_iff_colorable, not_le]
  cases h : G.chromaticNumber with
  | top => simp only [le_top, iff_true]; exact ENat.natCast_lt_top (k - 1)
  | coe n => norm_cast; omega
/-! ### Proposition 35 and Theorem 36: Word Height, Odd Cycle Products, and Bipartiteness -/
/-- Signed height (net forward minus backward steps) of a word over `DirArrow Unit`. -/
def wordSignedHeight (w : List (DirArrow Unit)) : ℤ :=
  (w.map fun | .fwd _ => (1 : ℤ) | .bwd _ => -1).sum
/-- The *height* `h(w)` of an oriented path word `w` (Section 5.2, line 836). -/
def wordHeight (w : List (DirArrow Unit)) : ℕ := (wordSignedHeight w).natAbs
@[simp] theorem wordSignedHeight_nil : wordSignedHeight [] = 0 := rfl
@[simp] theorem wordSignedHeight_cons_fwd (w : List (DirArrow Unit)) :
    wordSignedHeight (.fwd () :: w) = 1 + wordSignedHeight w := by simp [wordSignedHeight]
@[simp] theorem wordSignedHeight_cons_bwd (w : List (DirArrow Unit)) :
    wordSignedHeight (.bwd () :: w) = -1 + wordSignedHeight w := by simp [wordSignedHeight]
@[simp] theorem wordSignedHeight_append (w₁ w₂ : List (DirArrow Unit)) :
    wordSignedHeight (w₁ ++ w₂) = wordSignedHeight w₁ + wordSignedHeight w₂ := by
  simp [wordSignedHeight]
@[simp] theorem wordHeight_nil : wordHeight [] = 0 := rfl
theorem wordHeight_le_length (w : List (DirArrow Unit)) : wordHeight w ≤ w.length := by
  unfold wordHeight; induction w with
  | nil => simp
  | cons a w ih =>
    cases a <;>
      [rw [wordSignedHeight_cons_fwd, List.length_cons];
        rw [wordSignedHeight_cons_bwd, List.length_cons]] <;>
      (have := Int.natAbs_add_le 1 (wordSignedHeight w);
        have := Int.natAbs_add_le (-1) (wordSignedHeight w); omega)
private theorem wordSignedHeight_eq_sub_of_potential {D : DecoratedGraph V Unit} (pot : V → ℤ)
    (hpot : ∀ u v, D.adj u v () → pot v = pot u + 1) {u v : V} {w : List (DirArrow Unit)}
    (hw : v ∈ D.toNFA.evalFrom {u} w) : wordSignedHeight w = pot v - pot u := by
  induction w generalizing u with
  | nil => simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hw; subst hw; simp
  | cons a w ih =>
    obtain ⟨x, hux, hxv⟩ := (D.mem_evalFrom_singleton_cons u v a w).mp hw
    have hrest := ih hxv; cases a with
    | fwd _ => have h1 := hpot u x hux; rw [wordSignedHeight_cons_fwd, hrest, h1]; omega
    | bwd _ => have h1 := hpot x u hux; rw [wordSignedHeight_cons_bwd, hrest, h1]; omega
private def pathVertexHeight (P : List (DirArrow Unit)) (i : Fin (P.length + 1)) : ℤ :=
  wordSignedHeight (P.take i.1)
private theorem pathVertexHeight_adj (P : List (DirArrow Unit)) {i j : Fin (P.length + 1)}
    (hadj : (pathGraph P).adj i j ()) : pathVertexHeight P j = pathVertexHeight P i + 1 := by
  rcases hadj with ⟨k, hi, hj, hk⟩ | ⟨k, hj, hi, hk⟩ <;>
    (dsimp [pathVertexHeight];
      rw [hi, hj, List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some,
        wordSignedHeight_append, show P[k.1] = P[k] from rfl, hk];
      simp [wordSignedHeight])
private theorem natAbs_pathVertexHeight_sub_le (P : List (DirArrow Unit))
    (i j : Fin (P.length + 1)) :
    (pathVertexHeight P j - pathVertexHeight P i).natAbs ≤ P.length := by
  have hle : ∀ a b : Fin (P.length + 1), a.1 ≤ b.1 →
      (pathVertexHeight P b - pathVertexHeight P a).natAbs ≤ P.length := fun a b hab ↦ by
    have htake : P.take b.1 = P.take a.1 ++ (P.drop a.1).take (b.1 - a.1) := by
      rw [← List.take_add, Nat.add_sub_of_le hab]
    have hsub : pathVertexHeight P b - pathVertexHeight P a =
        wordSignedHeight ((P.drop a.1).take (b.1 - a.1)) := by
      dsimp [pathVertexHeight]; rw [htake, wordSignedHeight_append]; omega
    rw [hsub]; have h1 := wordHeight_le_length ((P.drop a.1).take (b.1 - a.1))
    unfold wordHeight at h1; exact h1.trans (by simp)
  rcases le_total i.1 j.1 with hij | hji <;>
    [exact hle i j hij; (rw [← Int.natAbs_neg, neg_sub]; exact hle j i hji)]
/-- Every word `w` in `(pathGraph P).language` has height at most `P.length`. -/
theorem wordHeight_le_length_of_mem_pathGraph_language {P w : List (DirArrow Unit)}
    (hw : w ∈ (pathGraph P).language) : wordHeight w ≤ P.length := by
  obtain ⟨i, j, hij⟩ := (pathGraph P).mem_language_iff.mp hw; unfold wordHeight
  rw [wordSignedHeight_eq_sub_of_potential (pathVertexHeight P) (fun _ _ ↦ pathVertexHeight_adj P)
    hij]
  exact natAbs_pathVertexHeight_sub_le P i j
namespace DecoratedGraph
/-- An uncolored decorated graph `D` contains an *oriented odd closed walk* if there exist `u : V`
and `w` of odd length with `u ∈ D.toNFA.evalFrom {u} w`. -/
def HasOddClosedWalk (D : DecoratedGraph V Unit) : Prop :=
  ∃ (u : V) (w : List (DirArrow Unit)), Odd w.length ∧ u ∈ D.toNFA.evalFrom {u} w
theorem hasOddClosedWalk_def (D : DecoratedGraph V Unit) :
    D.HasOddClosedWalk ↔
      ∃ (u : V) (w : List (DirArrow Unit)), Odd w.length ∧ u ∈ D.toNFA.evalFrom {u} w := Iff.rfl
private theorem wordSignedHeight_add_length_mod_two (w : List (DirArrow Unit)) :
    (wordSignedHeight w + (w.length : ℤ)) % 2 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;>
      [rw [wordSignedHeight_cons_fwd, List.length_cons];
        rw [wordSignedHeight_cons_bwd, List.length_cons]] <;> (push_cast; omega)
private theorem evalFrom_replicate_flatten {D : DecoratedGraph V Unit} {u : V}
    {w : List (DirArrow Unit)} (hw : u ∈ D.toNFA.evalFrom {u} w) (n : ℕ) :
    u ∈ D.toNFA.evalFrom {u} (List.replicate n w).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, D.mem_evalFrom_singleton_append]; exact ⟨u, hw, ih⟩
private theorem wordSignedHeight_replicate_flatten (w : List (DirArrow Unit)) (n : ℕ) :
    wordSignedHeight (List.replicate n w).flatten = (n : ℤ) * wordSignedHeight w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, wordSignedHeight_append, ih]
    push_cast; rw [add_mul, one_mul, add_comm]
/-- Winding around an odd closed walk in `D` produces words in `D.language` of height `> N`. -/
theorem HasOddClosedWalk.exists_gt_wordHeight {D : DecoratedGraph V Unit}
    (hD : D.HasOddClosedWalk) (N : ℕ) :
    ∃ (u : V) (w : List (DirArrow Unit)), u ∈ D.toNFA.evalFrom {u} w ∧ N < wordHeight w := by
  obtain ⟨u, w₀, ⟨k, hk⟩, hw₀⟩ := hD
  have hne : wordSignedHeight w₀ ≠ 0 := by
    have hmod := wordSignedHeight_add_length_mod_two w₀; omega
  have hpos : 1 ≤ wordHeight w₀ := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
  refine ⟨u, (List.replicate (N + 1) w₀).flatten, evalFrom_replicate_flatten hw₀ (N + 1), ?_⟩
  unfold wordHeight; rw [wordSignedHeight_replicate_flatten, Int.natAbs_mul, Int.natAbs_natCast]
  exact lt_of_lt_of_le (by omega : N < (N + 1) * 1) (Nat.mul_le_mul_left (N + 1) hpos)
private theorem step_toSimpleGraph_adj {D : DecoratedGraph V Unit}
    (hLoop : ∀ x : V, ¬D.adj x x ()) {u v : V} {a : DirArrow Unit}
    (h : v ∈ D.toNFA.step u a) : D.toSimpleGraph.Adj u v := by
  cases a <;>
    [exact ⟨fun heq ↦ hLoop u (heq ▸ h), (), Or.inl h⟩;
      exact ⟨fun heq ↦ hLoop u (heq ▸ h), (), Or.inr h⟩]
private theorem fin2_val_eq_sub_of_ne {a b : Fin 2} (h : a ≠ b) : b.1 = 1 - a.1 := by
  revert a b h; decide
private theorem fin2_coloring_evalFrom_parity {D : DecoratedGraph V Unit}
    (hLoop : ∀ x : V, ¬D.adj x x ()) (c : D.toSimpleGraph.Coloring (Fin 2))
    {u v : V} {w : List (DirArrow Unit)} (hw : v ∈ D.toNFA.evalFrom {u} w) :
    (c v).1 % 2 = ((c u).1 + w.length) % 2 := by
  induction w generalizing u with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil, add_zero] at hw ⊢; rw [hw]
  | cons a w ih =>
    obtain ⟨x, hux, hxv⟩ := (D.mem_evalFrom_singleton_cons u v a w).mp hw
    have hstep : (c x).1 = 1 - (c u).1 :=
      fin2_val_eq_sub_of_ne (c.valid (step_toSimpleGraph_adj hLoop hux))
    rw [ih hxv, hstep, List.length_cons]; have := (c u).2; omega
/-- A loopless uncolored decorated graph `D` has an oriented odd closed walk iff
`¬D.toSimpleGraph.Colorable 2`. -/
theorem hasOddClosedWalk_iff_not_colorable_two {D : DecoratedGraph V Unit}
    (hLoop : ∀ x : V, ¬D.adj x x ()) :
    D.HasOddClosedWalk ↔ ¬D.toSimpleGraph.Colorable 2 := by
  constructor
  · rintro ⟨u, w, ⟨k, hk⟩, hu⟩ ⟨c⟩
    have hpar := fin2_coloring_evalFrom_parity hLoop c hu; omega
  · intro hnotCol; by_contra hnoOdd; apply hnotCol; classical
    let Reach (u v : V) : Prop := ∃ w : List (DirArrow Unit), v ∈ D.toNFA.evalFrom {u} w
    let EvenReach (u v : V) : Prop :=
      ∃ w : List (DirArrow Unit), Even w.length ∧ v ∈ D.toNFA.evalFrom {u} w
    have hReach_symm {u v : V} : Reach u v → Reach v u := fun ⟨w, hw⟩ ↦
      ⟨wordInv w, (D.mem_evalFrom_singleton_wordInv_iff u v w).mpr hw⟩
    have hReach_trans {u v x : V} : Reach u v → Reach v x → Reach u x :=
      fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
        ⟨w₁ ++ w₂, (D.mem_evalFrom_singleton_append u x w₁ w₂).mpr ⟨v, hw₁, hw₂⟩⟩
    have hEqvGen : ∀ x y : V, Relation.EqvGen Reach x y → Reach x y := fun x y h ↦ by
      induction h with
      | rel _ _ h => exact h | refl _ => exact ⟨[], by simp⟩
      | symm _ _ _ ih => exact hReach_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact hReach_trans ih₁ ih₂
    let base (u : V) : V := Quot.out (Quot.mk Reach u)
    have hbase_eq {u v : V} (h : Reach u v) : base u = base v := congrArg Quot.out (Quot.sound h)
    have hbase_reach (u : V) : Reach (base u) u :=
      hEqvGen (base u) u (Quot.eq.mp (Quot.out_eq (Quot.mk Reach u)))
    have hstep_color {u v : V} (a : DirArrow Unit) (ha : v ∈ D.toNFA.step u a) :
        (if EvenReach (base u) u then (0 : Fin 2) else 1) ≠
          (if EvenReach (base v) v then (0 : Fin 2) else 1) := by
      have h1 : v ∈ D.toNFA.evalFrom {u} [a] := by
        rw [D.mem_evalFrom_singleton_cons]; exact ⟨v, ha, by simp⟩
      rw [(hbase_eq ⟨[a], h1⟩).symm]; obtain ⟨w₀, hw₀⟩ := hbase_reach u
      by_cases heu : EvenReach (base u) u <;> by_cases hev : EvenReach (base u) v
      · obtain ⟨w₁, he₁, hw₁⟩ := heu; obtain ⟨w₂, he₂, hw₂⟩ := hev
        have hclosed : v ∈ D.toNFA.evalFrom {v} (wordInv w₂ ++ (w₁ ++ [a])) := by
          rw [D.mem_evalFrom_singleton_append]
          refine ⟨base u, (D.mem_evalFrom_singleton_wordInv_iff (base u) v w₂).mpr hw₂, ?_⟩
          rw [D.mem_evalFrom_singleton_append]; exact ⟨u, hw₁, h1⟩
        have hodd : Odd (wordInv w₂ ++ (w₁ ++ [a])).length := by
          simp only [List.length_append, length_wordInv, List.length_singleton]
          exact (he₂.add he₁).add_odd odd_one
        exact False.elim (hnoOdd ⟨v, _, hodd, hclosed⟩)
      · simp [heu, hev]
      · simp [heu, hev]
      · rcases Nat.even_or_odd w₀.length with he₀ | ho₀
        · exact False.elim (heu ⟨w₀, he₀, hw₀⟩)
        · have hev' : Even (w₀ ++ [a]).length := by
            rw [List.length_append, List.length_singleton]; exact ho₀.add_odd odd_one
          exact False.elim (hev ⟨w₀ ++ [a], hev',
            (D.mem_evalFrom_singleton_append (base u) v w₀ [a]).mpr ⟨u, hw₀, h1⟩⟩)
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if EvenReach (base u) u then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj; rcases hadj with ⟨_, _, huv | hvu⟩ <;>
      [exact hstep_color (.fwd ()) huv; exact hstep_color (.bwd ()) hvu]
private theorem exists_walk_seq_of_evalFrom (D : DecoratedGraph V Unit) :
    ∀ (w : List (DirArrow Unit)) {u v : V}, v ∈ D.toNFA.evalFrom {u} w →
      ∃ g : ℕ → V, g 0 = u ∧ g w.length = v ∧
        ∀ (t : ℕ) (ht : t < w.length),
          if w[t] = .fwd () then D.adj (g t) (g (t + 1)) () else D.adj (g (t + 1)) (g t) ()
  | [], u, v, h => by
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h
    exact ⟨fun _ ↦ u, rfl, h.symm, fun _ ht ↦ by simp at ht⟩
  | a :: w, u, v, h => by
    obtain ⟨x, hux, hxv⟩ := (D.mem_evalFrom_singleton_cons u v a w).mp h
    obtain ⟨g', rfl, hlast, hg'⟩ := exists_walk_seq_of_evalFrom D w hxv
    refine ⟨fun | 0 => u | t + 1 => g' t, rfl, hlast, fun t ht ↦ ?_⟩
    cases t with
    | zero => cases a <;> exact hux
    | succ t => exact hg' t (by simp only [List.length_cons] at ht; omega)
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private theorem sum_add_shift_zmod2 {n : ℕ} [NeZero n] (f : ZMod n → ZMod 2) :
    (∑ i : ZMod n, (f i + f (i + 1))) = 0 := by
  rw [Finset.sum_add_distrib,
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) (fun i ↦ f (i + 1)) f (fun _ ↦ rfl),
    zmod2_add_self]
private theorem torus_cell_identity (b₁ b₂ : Bool) (x00 x01 x10 x11 : ZMod 2) :
    (if b₁ == b₂ then x00 else x01) + (if b₁ == b₂ then x11 else x10) =
      (x00 + x11) + (if b₁ then 1 else 0) * ((x00 + x01) + (x10 + x11)) +
        (if b₂ then 1 else 0) * ((x00 + x10) + (x01 + x11)) := by
  revert b₁ b₂ x00 x01 x10 x11; decide
private theorem sum_torus_diag_zmod2 {m n : ℕ} [NeZero m] [NeZero n]
    (d₁ : ZMod m → Bool) (d₂ : ZMod n → Bool) (g : ZMod m × ZMod n → ZMod 2) :
    (∑ i : ZMod m, ∑ j : ZMod n,
      (g (i, if d₁ i == d₂ j then j else j + 1) +
        g (i + 1, if d₁ i == d₂ j then j + 1 else j))) = 0 := by
  let a (i : ZMod m) : ZMod 2 := if d₁ i then 1 else 0
  let b (j : ZMod n) : ZMod 2 := if d₂ j then 1 else 0
  have hterm (i : ZMod m) (j : ZMod n) :
      g (i, if d₁ i == d₂ j then j else j + 1) +
        g (i + 1, if d₁ i == d₂ j then j + 1 else j) =
      (g (i, j) + g (i + 1, j + 1)) +
        a i * ((g (i, j) + g (i, j + 1)) + (g (i + 1, j) + g (i + 1, j + 1))) +
        b j * ((g (i, j) + g (i + 1, j)) + (g (i, j + 1) + g (i + 1, j + 1))) := by
    have h := torus_cell_identity (d₁ i) (d₂ j)
      (g (i, j)) (g (i, j + 1)) (g (i + 1, j)) (g (i + 1, j + 1))
    cases hEq : (d₁ i == d₂ j) <;> simpa [a, b, hEq] using h
  have h1 : (∑ i : ZMod m, ∑ j : ZMod n, (g (i, j) + g (i + 1, j + 1))) = 0 := by
    simp_rw [Finset.sum_add_distrib]
    have hshift : (∑ i : ZMod m, ∑ j : ZMod n, g (i + 1, j + 1)) =
        ∑ i : ZMod m, ∑ j : ZMod n, g (i, j) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun _ ↦
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ ↦ rfl
    rw [hshift, zmod2_add_self]
  have h2 : (∑ i : ZMod m, ∑ j : ZMod n,
      a i * ((g (i, j) + g (i, j + 1)) + (g (i + 1, j) + g (i + 1, j + 1)))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        sum_add_shift_zmod2 (fun j ↦ g (i, j)),
        sum_add_shift_zmod2 (fun j ↦ g (i + 1, j)), add_zero, mul_zero]
  have h3 : (∑ i : ZMod m, ∑ j : ZMod n,
      b j * ((g (i, j) + g (i + 1, j)) + (g (i, j + 1) + g (i + 1, j + 1)))) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_add_shift_zmod2 (fun i ↦ g (i, j)),
      sum_add_shift_zmod2 (fun i ↦ g (i, j + 1)), add_zero, mul_zero]
  have hsplit :
      (∑ i : ZMod m, ∑ j : ZMod n,
        (g (i, if d₁ i == d₂ j then j else j + 1) +
          g (i + 1, if d₁ i == d₂ j then j + 1 else j))) =
      (∑ i : ZMod m, ∑ j : ZMod n, (g (i, j) + g (i + 1, j + 1))) +
        (∑ i : ZMod m, ∑ j : ZMod n,
          a i * ((g (i, j) + g (i, j + 1)) + (g (i + 1, j) + g (i + 1, j + 1)))) +
        (∑ i : ZMod m, ∑ j : ZMod n,
          b j * ((g (i, j) + g (i + 1, j)) + (g (i, j + 1) + g (i + 1, j + 1)))) := by
    simp_rw [hterm]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3, add_zero, add_zero]
private theorem fin2_zmod2_add_eq_one_of_ne {a b : Fin 2} (h : a ≠ b) :
    (a.1 : ZMod 2) + (b.1 : ZMod 2) = 1 := by revert a b h; decide
private theorem odd_natCast_zmod2 {m : ℕ} (h : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h; induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Nat.cast_add, ih]; rfl
/-- **Product of Oriented Odd Cycles (Section 5.2, lines 843–846, after Poljak–Rödl)**: If `D₁` and
`D₂` are loopless uncolored decorated graphs that each contain an oriented odd closed walk, then
their tensor product `D₁ ×dg D₂` also contains an oriented odd closed walk. -/
theorem HasOddClosedWalk.tensorProd {D₁ : DecoratedGraph V₁ Unit} {D₂ : DecoratedGraph V₂ Unit}
    (hLoop₁ : ∀ x : V₁, ¬D₁.adj x x ()) (hLoop₂ : ∀ y : V₂, ¬D₂.adj y y ())
    (h₁ : D₁.HasOddClosedWalk) (h₂ : D₂.HasOddClosedWalk) :
    (D₁ ×dg D₂).HasOddClosedWalk := by
  have hLoop₁₂ : ∀ z : V₁ × V₂, ¬(D₁ ×dg D₂).adj z z () := fun z h ↦ hLoop₁ z.1 h.1
  rw [hasOddClosedWalk_iff_not_colorable_two hLoop₁₂]; rintro ⟨col⟩
  obtain ⟨u₁, w₁, hodd₁, hw₁⟩ := h₁; obtain ⟨u₂, w₂, hodd₂, hw₂⟩ := h₂
  let m := w₁.length; let n := w₂.length
  have hm_pos : 0 < m := Odd.pos hodd₁; have hn_pos : 0 < n := Odd.pos hodd₂
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩; have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  obtain ⟨g₁, hg₁0, hg₁m, hg₁step⟩ := exists_walk_seq_of_evalFrom D₁ w₁ hw₁
  obtain ⟨g₂, hg₂0, hg₂n, hg₂step⟩ := exists_walk_seq_of_evalFrom D₂ w₂ hw₂
  let f₁ (i : ZMod m) : V₁ := g₁ i.val; let f₂ (j : ZMod n) : V₂ := g₂ j.val
  let d₁ (i : ZMod m) : Bool := w₁[i.val]'(ZMod.val_lt i) == .fwd ()
  let d₂ (j : ZMod n) : Bool := w₂[j.val]'(ZMod.val_lt j) == .fwd ()
  have hf₁_succ (i : ZMod m) : f₁ (i + 1) = g₁ (i.val + 1) := by
    dsimp [f₁]; rw [ZMod.val_add, ZMod.val_one'' (by
      intro hm1; have hu := hg₁step 0 hm_pos; have heq : g₁ 1 = g₁ 0 := by rw [← hm1, hg₁m, hg₁0]
      split_ifs at hu with h <;> rw [heq] at hu <;> exact hLoop₁ (g₁ 0) hu)]
    by_cases hlt : i.val + 1 < m <;> [rw [Nat.mod_eq_of_lt hlt];
      (rw [(by have := ZMod.val_lt i; omega : i.val + 1 = m), Nat.mod_self, hg₁0, hg₁m])]
  have hf₂_succ (j : ZMod n) : f₂ (j + 1) = g₂ (j.val + 1) := by
    dsimp [f₂]; rw [ZMod.val_add, ZMod.val_one'' (by
      intro hn1; have hu := hg₂step 0 hn_pos; have heq : g₂ 1 = g₂ 0 := by rw [← hn1, hg₂n, hg₂0]
      split_ifs at hu with h <;> rw [heq] at hu <;> exact hLoop₂ (g₂ 0) hu)]
    by_cases hlt : j.val + 1 < n <;> [rw [Nat.mod_eq_of_lt hlt];
      (rw [(by have := ZMod.val_lt j; omega : j.val + 1 = n), Nat.mod_self, hg₂0, hg₂n])]
  have hadj₁ (i : ZMod m) :
      if d₁ i then D₁.adj (f₁ i) (f₁ (i + 1)) () else D₁.adj (f₁ (i + 1)) (f₁ i) () := by
    rw [hf₁_succ]; simpa [d₁, f₁] using hg₁step i.val (ZMod.val_lt i)
  have hadj₂ (j : ZMod n) :
      if d₂ j then D₂.adj (f₂ j) (f₂ (j + 1)) () else D₂.adj (f₂ (j + 1)) (f₂ j) () := by
    rw [hf₂_succ]; simpa [d₂, f₂] using hg₂step j.val (ZMod.val_lt j)
  let F (p : ZMod m × ZMod n) : V₁ × V₂ := (f₁ p.1, f₂ p.2)
  let g (p : ZMod m × ZMod n) : ZMod 2 := (col (F p)).1
  have hedge (i : ZMod m) (j : ZMod n) :
      g (i, if d₁ i == d₂ j then j else j + 1) +
        g (i + 1, if d₁ i == d₂ j then j + 1 else j) = 1 := by
    let p₁ : ZMod m × ZMod n := (i, if d₁ i == d₂ j then j else j + 1)
    let p₂ : ZMod m × ZMod n := (i + 1, if d₁ i == d₂ j then j + 1 else j)
    have hadj_prod : (D₁ ×dg D₂).adj (F p₁) (F p₂) () ∨ (D₁ ×dg D₂).adj (F p₂) (F p₁) () := by
      have h1 := hadj₁ i; have h2 := hadj₂ j; dsimp [p₁, p₂, F]
      cases hd₁ : d₁ i <;> cases hd₂ : d₂ j <;> simp only [hd₁, hd₂] at h1 h2 ⊢ <;>
        first | exact Or.inr ⟨h1, h2⟩ | exact Or.inl ⟨h1, h2⟩
    have hSimpleAdj : (D₁ ×dg D₂).toSimpleGraph.Adj (F p₁) (F p₂) :=
      ⟨fun heq ↦ hadj_prod.elim (fun h ↦ hLoop₁₂ (F p₁) (heq ▸ h))
        (fun h ↦ hLoop₁₂ (F p₁) (heq ▸ h)), (), hadj_prod⟩
    exact fin2_zmod2_add_eq_one_of_ne (col.valid hSimpleAdj)
  have hsum0 := sum_torus_diag_zmod2 d₁ d₂ g
  simp_rw [hedge, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum0
  have hmn_odd : ((m : ZMod 2) * (n : ZMod 2)) = 1 := by
    rw [odd_natCast_zmod2 hodd₁, odd_natCast_zmod2 hodd₂, mul_one]
  exact one_ne_zero (hmn_odd.symm.trans hsum0)
end DecoratedGraph
private def finProdGraph :
    ∀ {k : ℕ}, (Fin (k + 1) → DecoratedGraph V Unit) → Σ W : Type _, DecoratedGraph W Unit
  | 0, D => ⟨V, D 0⟩
  | k + 1, D =>
    let P := finProdGraph (k := k) (fun i ↦ D i.castSucc)
    ⟨P.1 × V, P.2 ×dg D (Fin.last (k + 1))⟩
private theorem finProdGraph_loopless_and_hasOddClosedWalk :
    ∀ {k : ℕ} (D : Fin (k + 1) → DecoratedGraph V Unit),
      (∀ i x, ¬(D i).adj x x ()) → (∀ i, (D i).HasOddClosedWalk) →
      (∀ w ∈ (finProdGraph D).2.language, ∀ i, w ∈ (D i).language) ∧
        (∀ z, ¬(finProdGraph D).2.adj z z ()) ∧ (finProdGraph D).2.HasOddClosedWalk
  | 0, D, hLoop, hOdd =>
    ⟨fun _ hw i ↦ by rw [Fin.eq_zero i]; exact hw, hLoop 0, hOdd 0⟩
  | k + 1, D, hLoop, hOdd => by
    obtain ⟨hlang, hLoopP, hOddP⟩ :=
      finProdGraph_loopless_and_hasOddClosedWalk (k := k) (fun i ↦ D i.castSucc)
        (fun i ↦ hLoop i.castSucc) (fun i ↦ hOdd i.castSucc)
    refine ⟨fun w hw i ↦ ?_, fun z hz ↦ hLoopP z.1 hz.1,
      hOddP.tensorProd hLoopP (hLoop (Fin.last (k + 1))) (hOdd (Fin.last (k + 1)))⟩
    rw [finProdGraph, DecoratedGraph.mem_language_tensorProd] at hw
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> [exact hlang w hw.1 j; exact hw.2]
private theorem exists_gt_wordHeight_mem_remanentLanguage_fintype [Finite V]
    {G : SimpleGraph V} (hnotBip : ¬G.IsBipartite) (N : ℕ) :
    ∃ w ∈ remanentLanguage G, N < wordHeight w := by
  classical
  cases nonempty_fintype V
  let OrientPred (b : V → V → Bool) : Prop :=
    (DecoratedGraph.mk fun u v _ ↦ b u v = true).IsOrientationOf G
  let S : Finset (V → V → Bool) := Finset.univ.filter OrientPred
  obtain ⟨D₀, hD₀⟩ := exists_isOrientationOf G
  let b₀ : V → V → Bool := fun u v ↦ decide (D₀.adj u v ())
  have hb₀ : b₀ ∈ S := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have heq : (DecoratedGraph.mk fun u v _ ↦ b₀ u v = true) = D₀ := by ext u v ⟨⟩; simp [b₀]
    dsimp [OrientPred]; rw [heq]; exact hD₀
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
  let k := S.card - 1; have hk : S.card = k + 1 := (Nat.sub_add_cancel hS_pos).symm
  let e : Fin (k + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  let Dfam (i : Fin (k + 1)) : DecoratedGraph V Unit := ⟨fun u v _ ↦ (e i).1 u v = true⟩
  have hDfam_orient (i : Fin (k + 1)) : (Dfam i).IsOrientationOf G :=
    (Finset.mem_filter.mp (e i).2).2
  have hDfam_loop (i : Fin (k + 1)) (x : V) : ¬(Dfam i).adj x x () := (hDfam_orient i).irrefl x
  have hDfam_odd (i : Fin (k + 1)) : (Dfam i).HasOddClosedWalk := by
    rw [DecoratedGraph.hasOddClosedWalk_iff_not_colorable_two (hDfam_loop i),
      (hDfam_orient i).toSimpleGraph_eq]
    exact hnotBip
  obtain ⟨hlang, _, hOddP⟩ := finProdGraph_loopless_and_hasOddClosedWalk Dfam hDfam_loop hDfam_odd
  obtain ⟨z, w, hwP, hN⟩ := hOddP.exists_gt_wordHeight N
  refine ⟨w, (mem_remanentLanguage_iff G w).mpr fun D hD ↦ ?_, hN⟩
  let bD : V → V → Bool := fun u v ↦ decide (D.adj u v ())
  have heqD : (DecoratedGraph.mk fun u v _ ↦ bD u v = true) = D := by ext u v ⟨⟩; simp [bD]
  have hbD : bD ∈ S := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [OrientPred]; rw [heqD]; exact hD
  let i : Fin (k + 1) := e.symm ⟨bD, hbD⟩
  have hDi : Dfam i = D := by dsimp [Dfam, i]; rw [Equiv.apply_symm_apply]; exact heqD
  rw [← hDi]; exact hlang w ((finProdGraph Dfam).2.mem_language_iff.mpr ⟨z, z, hwP⟩) i
/-- For any non-bipartite simple graph `G : SimpleGraph V` and `N : ℕ`, there exists an oriented
path word `w ∈ remanentLanguage G` with height `N < wordHeight w`. -/
theorem exists_gt_wordHeight_mem_remanentLanguage_of_not_isBipartite {G : SimpleGraph V}
    (hnotBip : ¬G.IsBipartite) (N : ℕ) :
    ∃ w ∈ remanentLanguage G, N < wordHeight w := by
  classical
  obtain ⟨D₀, hD₀⟩ := exists_isOrientationOf G
  have hOdd₀ : D₀.HasOddClosedWalk := by
    rw [DecoratedGraph.hasOddClosedWalk_iff_not_colorable_two hD₀.irrefl, hD₀.toSimpleGraph_eq]
    exact hnotBip
  obtain ⟨u₀, w₀, hodd₀, hw₀⟩ := hOdd₀
  have hwalk_in_S : ∀ {u v : V} {w : List (DirArrow Unit)},
      v ∈ D₀.toNFA.evalFrom {u} w →
        ∃ (T : Finset V) (huT : u ∈ T) (hvT : v ∈ T),
          (⟨v, hvT⟩ : {x : V // x ∈ T}) ∈
            (D₀.induce (T : Set V)).toNFA.evalFrom {⟨u, huT⟩} w := by
    intro u v w; induction w generalizing u with
    | nil =>
      intro h; simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; subst v
      exact ⟨{u}, Finset.mem_singleton_self u, Finset.mem_singleton_self u, by simp⟩
    | cons a w ih =>
      intro h; obtain ⟨x, hux, hxv⟩ := (D₀.mem_evalFrom_singleton_cons u v a w).mp h
      obtain ⟨T', hxT', hvT', hwalk'⟩ := ih hxv; let T := insert u T'
      have huT : u ∈ T := Finset.mem_insert_self u T'
      have hxT : x ∈ T := Finset.mem_insert_of_mem hxT'
      have hvT : v ∈ T := Finset.mem_insert_of_mem hvT'
      let inc : D₀.induce (T' : Set V) →dg D₀.induce (T : Set V) :=
        ⟨fun y ↦ ⟨y.1, Finset.mem_insert_of_mem y.2⟩, fun h ↦ h⟩
      refine ⟨T, huT, hvT,
        ((D₀.induce (T : Set V)).mem_evalFrom_singleton_cons ⟨u, huT⟩ ⟨v, hvT⟩ a w).mpr
          ⟨⟨x, hxT⟩, by cases a <;> exact hux, inc.evalFrom_subset hwalk'⟩⟩
  obtain ⟨T, hu₀T, _, hwalkT⟩ := hwalk_in_S hw₀
  let GT : SimpleGraph {x : V // x ∈ T} := G.induce (T : Set V)
  have hD₀T_orient : (D₀.induce (T : Set V)).IsOrientationOf GT :=
    ⟨fun u v h ↦ hD₀.1 u.1 v.1 h, fun u v h ↦ hD₀.2 u.1 v.1 h⟩
  have hnotBipT : ¬GT.IsBipartite := by
    rw [← hD₀T_orient.toSimpleGraph_eq,
      ← DecoratedGraph.hasOddClosedWalk_iff_not_colorable_two hD₀T_orient.irrefl]
    exact ⟨⟨u₀, hu₀T⟩, w₀, hodd₀, hwalkT⟩
  obtain ⟨w, hwT, hN⟩ := exists_gt_wordHeight_mem_remanentLanguage_fintype hnotBipT N
  refine ⟨w, (mem_remanentLanguage_iff G w).mpr fun D hD ↦ ?_, hN⟩
  have hDT : (D.induce (T : Set V)).IsOrientationOf GT :=
    ⟨fun u v h ↦ hD.1 u.1 v.1 h, fun u v h ↦ hD.2 u.1 v.1 h⟩
  exact (D.induceHom (T : Set V)).language_subset ((mem_remanentLanguage_iff GT w).mp hwT _ hDT)
/-- Odd cycle graphs `SimpleGraph.cycleGraph (2 * k + 1)` (`k ≥ 1`) are not bipartite. -/
theorem not_isBipartite_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    ¬(SimpleGraph.cycleGraph (2 * k + 1)).IsBipartite := by
  rintro ⟨c⟩
  have hadj (t : ℕ) (ht : t < 2 * k) :
      (SimpleGraph.cycleGraph (2 * k + 1)).Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']; refine Or.inr ?_
    change ((⟨t + 1, by omega⟩ : Fin (2 * k + 1)) - ⟨t, by omega⟩).val = 1
    rw [Fin.sub_def]; dsimp
    rw [(by omega : 2 * k + 1 - t + (t + 1) = (2 * k + 1) + 1),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hlast : (SimpleGraph.cycleGraph (2 * k + 1)).Adj ⟨2 * k, by omega⟩ ⟨0, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']; refine Or.inr ?_
    change ((⟨0, by omega⟩ : Fin (2 * k + 1)) - ⟨2 * k, by omega⟩).val = 1
    rw [Fin.sub_def]; dsimp
    rw [Nat.add_zero, (by omega : 2 * k + 1 - 2 * k = 1), Nat.mod_eq_of_lt (by omega)]
  have hpar : ∀ t : ℕ, (ht : t ≤ 2 * k) →
      (c ⟨t, by omega⟩).1 % 2 = ((c ⟨0, by omega⟩).1 + t) % 2 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; have hstep := DecoratedGraph.fin2_val_eq_sub_of_ne (c.valid (hadj t (by omega)))
      rw [hstep]; have hprev := ih (by omega); have := (c ⟨t, by omega⟩).2; omega
  have h2k := hpar (2 * k) (le_refl _)
  have hstep_last := DecoratedGraph.fin2_val_eq_sub_of_ne (c.valid hlast)
  have := (c ⟨2 * k, by omega⟩).2; omega
/-- **Proposition 35 (`prop:big-height-rem`, lines 838–849)**: For every `k ≥ 1` and `N : ℕ`,
there exists an oriented path word `w ∈ remanentLanguage (SimpleGraph.cycleGraph (2 * k + 1))`
of height strictly greater than `N`. -/
theorem exists_gt_wordHeight_mem_remanentLanguage_oddCycle {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ w ∈ remanentLanguage (SimpleGraph.cycleGraph (2 * k + 1)), N < wordHeight w :=
  exists_gt_wordHeight_mem_remanentLanguage_of_not_isBipartite
    (not_isBipartite_cycleGraph_odd hk) N
/-- The remanent language of `G` is *trivial* (Section 5.2, line 851) if it is contained in the
language of some oriented path `pathGraph P`. -/
def IsTrivialRemanent (G : SimpleGraph V) : Prop :=
  ∃ P : List (DirArrow Unit), remanentLanguage G ≤ (pathGraph P).language
theorem isTrivialRemanent_def (G : SimpleGraph V) :
    IsTrivialRemanent G ↔
      ∃ P : List (DirArrow Unit), remanentLanguage G ≤ (pathGraph P).language := Iff.rfl
/-- The oriented single-edge graph `K⃗₂` on `Bool` with a single arc `false → true`. -/
def orientedK2 : DecoratedGraph Bool Unit where adj u v _ := u = false ∧ v = true
theorem orientedK2_def (u v : Bool) :
    orientedK2.adj u v () ↔ u = false ∧ v = true := Iff.rfl
@[simp] theorem orientedK2_adj (u v : Bool) :
    orientedK2.adj u v () ↔ u = false ∧ v = true := Iff.rfl
instance instDecidableOrientedK2Adj (u v : Bool) (c : Unit) :
    Decidable (orientedK2.adj u v c) := by unfold orientedK2; dsimp; infer_instance
instance instDecidablePathGraphAdj [DecidableEq C] (w : List (DirArrow C))
    (i j : Fin (w.length + 1)) (c : C) : Decidable ((pathGraph w).adj i j c) :=
  decidable_of_iff' _ (pathGraph_def w i j c)
/-- Isomorphism between `orientedK2` and `pathGraph [.fwd ()]`. -/
def orientedK2IsoPathGraph : orientedK2 ≃dg pathGraph [.fwd ()] where
  toEquiv :=
    { toFun := fun b ↦ if b then 1 else 0, invFun := fun i ↦ i == 1
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun i ↦ by revert i; decide }
  map_adj_iff' {u v c} := by revert u v c; decide
theorem orientedK2_language_eq_pathGraph :
    orientedK2.language = (pathGraph [.fwd ()]).language := orientedK2IsoPathGraph.language_eq
theorem remanentLanguage_le_orientedK2_of_isBipartite {G : SimpleGraph V} (hBip : G.IsBipartite) :
    remanentLanguage G ≤ orientedK2.language := by
  have hc : G.Coloring Bool := hBip.toColoring (by decide)
  let D : DecoratedGraph V Unit :=
    { adj := fun u v _ ↦ G.Adj u v ∧ hc u = false ∧ hc v = true }
  have hDOrient : D.IsOrientationOf G := by
    refine ⟨fun _ _ h ↦ h.1, fun u v hadj ↦ ?_⟩
    have hne : hc u ≠ hc v := hc.valid hadj; simp only [D, hadj, hadj.symm, true_and]
    cases hcu : hc u <;> cases hcv : hc v <;>
      first | exact (hne (hcu.trans hcv.symm)).elim | decide
  let f : D →dg orientedK2 := ⟨hc, fun h ↦ h.2⟩
  intro w hw; exact f.language_subset ((mem_remanentLanguage_iff G w).mp hw D hDOrient)
theorem orientedK2_le_remanentLanguage_of_adj {G : SimpleGraph V}
    (hEdge : ∃ u v : V, G.Adj u v) : orientedK2.language ≤ remanentLanguage G := by
  obtain ⟨u₀, v₀, hadj₀⟩ := hEdge; intro w hw
  refine (mem_remanentLanguage_iff G w).mpr fun D hD ↦ ?_
  rcases hD.adj_or_adj hadj₀ with huv | hvu
  · let g : orientedK2 →dg D :=
      ⟨fun b ↦ if b then v₀ else u₀, fun {x y _} h ↦ by rcases h with ⟨rfl, rfl⟩; exact huv⟩
    exact g.language_subset hw
  · let g : orientedK2 →dg D :=
      ⟨fun b ↦ if b then u₀ else v₀, fun {x y _} h ↦ by rcases h with ⟨rfl, rfl⟩; exact hvu⟩
    exact g.language_subset hw
/-- **Theorem 36 (Part 1, lines 853–862)**: `remanentLanguage G` is trivial (`IsTrivialRemanent G`)
if and only if `G` is bipartite (`G.IsBipartite`, i.e., `G.Colorable 2`). -/
theorem isTrivialRemanent_iff_isBipartite (G : SimpleGraph V) :
    IsTrivialRemanent G ↔ G.IsBipartite := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hBip ↦ ?_⟩
  · by_contra hnotBip
    obtain ⟨w, hw, hgt⟩ := exists_gt_wordHeight_mem_remanentLanguage_of_not_isBipartite hnotBip
      P.length
    exact Nat.lt_irrefl P.length (hgt.trans_le (wordHeight_le_length_of_mem_pathGraph_language
      (hP hw)))
  · exact ⟨[.fwd ()],
      (remanentLanguage_le_orientedK2_of_isBipartite hBip).trans
        (le_of_eq orientedK2_language_eq_pathGraph)⟩
theorem isTrivialRemanent_iff_bipartite (G : SimpleGraph V) :
    IsTrivialRemanent G ↔ G.Colorable 2 := isTrivialRemanent_iff_isBipartite G
/-- **Theorem 36 (Part 2, lines 853–862)**: For any simple graph `G` with at least one edge,
`remanentLanguage G = orientedK2.language` if and only if `G` is bipartite. -/
theorem remanentLanguage_eq_orientedK2_iff_isBipartite {G : SimpleGraph V}
    (hEdge : ∃ u v : V, G.Adj u v) :
    remanentLanguage G = orientedK2.language ↔ G.IsBipartite := by
  refine ⟨fun heq ↦ (isTrivialRemanent_iff_isBipartite G).mp
    ⟨[.fwd ()], by rw [heq, orientedK2_language_eq_pathGraph]⟩,
    fun hBip ↦ le_antisymm (remanentLanguage_le_orientedK2_of_isBipartite hBip)
      (orientedK2_le_remanentLanguage_of_adj hEdge)⟩
theorem remanentLanguage_eq_orientedK2_iff_bipartite {G : SimpleGraph V}
    (hEdge : ∃ u v : V, G.Adj u v) :
    remanentLanguage G = orientedK2.language ↔ G.Colorable 2 :=
  remanentLanguage_eq_orientedK2_iff_isBipartite hEdge
end Papers.arxiv_2609_08843
