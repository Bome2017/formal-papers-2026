module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2611_23018.GadgetX
public import Papers.arxiv_2611_23018.PetersenMatching

/-!
# The Petersen Graph Construction and Main Theorem

This module formalizes Section 2.3 (`subsec:Petersen` and `thm:main`) of the paper: gluing five
admissible gadgets `xGraph (C e)` (`e : Fin 5`) along the ten oriented attachment edges $\vec C$ of
`SimpleGraph.petersenGraph` minus its canonical perfect matching $M$ to produce an infinite family
of bipartite hypotraceable graphs `SimpleGraph.petersenUnionGraph C`.

## Main declarations

* `Papers.arxiv_2611_23018.petersenTermC`, `Papers.arxiv_2611_23018.petersenTermD`: the $c$- and
  $d$-terminals in fiber `u.1 : Fin 5` indexed by `u : Fin 5 × Bool`.
* `Papers.arxiv_2611_23018.petersenAttachAdj`, `Papers.arxiv_2611_23018.petersenUnionGraph`: the
  attachment adjacency relation and the combined graph $G$ on
  `Σ e : Fin 5, XVertex (C e).Vertex`.
* `Papers.arxiv_2611_23018.petersenUnionPartA`, `Papers.arxiv_2611_23018.petersenUnionPartB`,
  `Papers.arxiv_2611_23018.isBipartiteWith_petersenUnionGraph`,
  `Papers.arxiv_2611_23018.isBipartite_petersenUnionGraph`:
  the canonical bipartition and bipartiteness of `petersenUnionGraph C`.
* `Papers.arxiv_2611_23018.degree_petersenUnionGraph`,
  `Papers.arxiv_2611_23018.card_edgeFinset_petersenUnionGraph`,
  `Papers.arxiv_2611_23018.card_petersenUnion_vertex`: exact vertex degrees, edge counts, and
  vertex counts.
* `Papers.arxiv_2611_23018.not_isTraceable_petersenUnionGraph`,
  `Papers.arxiv_2611_23018.induce_ne_isTraceable_petersenUnionGraph`,
  `Papers.arxiv_2611_23018.isHypotraceable_petersenUnionGraph`: Theorem 6 (`thm:main`) proving that
  `petersenUnionGraph C` is bipartite and hypotraceable for any five admissible center graphs.

## Source correspondence

Anchored to `main.tex` (`arXiv:2611.23018v1`, Section 2.3):

* Construction of $G$ and attachment edges (`subsec:Petersen`):
  `petersenTermC`, `petersenTermD`, `petersenAttachAdj`, `petersenUnionGraph`.
* Bipartiteness and Theorem 6 (`thm:main`):
  `isBipartiteWith_petersenUnionGraph`, `isBipartite_petersenUnionGraph`,
  `not_isTraceable_petersenUnionGraph`, `induce_ne_isTraceable_petersenUnionGraph`,
  `isHypotraceable_petersenUnionGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

universe u

section GraphDefinition

/-- The $c$-terminal in `petersenUnionGraph C` corresponding to `u : Fin 5 × Bool`:
`xTermCL` when `u.2 = false`, and `xTermCR` when `u.2 = true`. -/
def petersenTermC (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    Σ e : Fin 5, XVertex (C e).Vertex :=
  ⟨u.1, if u.2 then xTermCR else xTermCL⟩

/-- The $d$-terminal in `petersenUnionGraph C` corresponding to `u : Fin 5 × Bool`:
`xTermDL` when `u.2 = false`, and `xTermDR` when `u.2 = true`. -/
def petersenTermD (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    Σ e : Fin 5, XVertex (C e).Vertex :=
  ⟨u.1, if u.2 then xTermDR else xTermDL⟩

/-- Definitional equation for `petersenTermC`. -/
theorem petersenTermC_def (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    petersenTermC C u = ⟨u.1, if u.2 then xTermCR else xTermCL⟩ :=
  rfl

/-- Definitional equation for `petersenTermD`. -/
theorem petersenTermD_def (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    petersenTermD C u = ⟨u.1, if u.2 then xTermDR else xTermDL⟩ :=
  rfl

/-- Evaluation of `petersenTermC` at `(e, false)`. -/
@[simp]
theorem petersenTermC_false (C : Fin 5 → CenterGraph.{u}) (e : Fin 5) :
    petersenTermC C (e, false) = ⟨e, xTermCL⟩ :=
  rfl

/-- Evaluation of `petersenTermC` at `(e, true)`. -/
@[simp]
theorem petersenTermC_true (C : Fin 5 → CenterGraph.{u}) (e : Fin 5) :
    petersenTermC C (e, true) = ⟨e, xTermCR⟩ :=
  rfl

/-- Evaluation of `petersenTermD` at `(e, false)`. -/
@[simp]
theorem petersenTermD_false (C : Fin 5 → CenterGraph.{u}) (e : Fin 5) :
    petersenTermD C (e, false) = ⟨e, xTermDL⟩ :=
  rfl

/-- Evaluation of `petersenTermD` at `(e, true)`. -/
@[simp]
theorem petersenTermD_true (C : Fin 5 → CenterGraph.{u}) (e : Fin 5) :
    petersenTermD C (e, true) = ⟨e, xTermDR⟩ :=
  rfl

/-- `petersenTermC C` is injective. -/
theorem petersenTermC_injective (C : Fin 5 → CenterGraph.{u}) :
    Function.Injective (petersenTermC C) := by
  rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
  have he : e₁ = e₂ := congrArg Sigma.fst h
  subst he
  cases b₁ <;> cases b₂
  · rfl
  · simp only [petersenTermC_false, petersenTermC_true, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    exact False.elim (xTermCL_ne_xTermCR (C e₁) h)
  · simp only [petersenTermC_true, petersenTermC_false, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    exact False.elim (xTermCL_ne_xTermCR (C e₁) h.symm)
  · rfl

/-- `petersenTermD C` is injective. -/
theorem petersenTermD_injective (C : Fin 5 → CenterGraph.{u}) :
    Function.Injective (petersenTermD C) := by
  rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
  have he : e₁ = e₂ := congrArg Sigma.fst h
  subst he
  cases b₁ <;> cases b₂
  · rfl
  · simp only [petersenTermD_false, petersenTermD_true, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    exact False.elim (xTermDL_ne_xTermDR (C e₁) h)
  · simp only [petersenTermD_true, petersenTermD_false, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    exact False.elim (xTermDL_ne_xTermDR (C e₁) h.symm)
  · rfl

/-- Injectivity simplification for `petersenTermC`. -/
@[simp]
theorem petersenTermC_inj (C : Fin 5 → CenterGraph.{u}) {u v : Fin 5 × Bool} :
    petersenTermC C u = petersenTermC C v ↔ u = v :=
  (petersenTermC_injective C).eq_iff

/-- Injectivity simplification for `petersenTermD`. -/
@[simp]
theorem petersenTermD_inj (C : Fin 5 → CenterGraph.{u}) {u v : Fin 5 × Bool} :
    petersenTermD C u = petersenTermD C v ↔ u = v :=
  (petersenTermD_injective C).eq_iff

/-- `petersenTermC C u` is never equal to `petersenTermD C v`. -/
@[simp]
theorem petersenTermC_ne_petersenTermD (C : Fin 5 → CenterGraph.{u}) (u v : Fin 5 × Bool) :
    petersenTermC C u ≠ petersenTermD C v := by
  intro h
  rcases u with ⟨e₁, b₁⟩
  rcases v with ⟨e₂, b₂⟩
  have he : e₁ = e₂ := congrArg Sigma.fst h
  subst he
  cases b₁ <;> cases b₂ <;>
    simp only [petersenTermC_false, petersenTermC_true, petersenTermD_false, petersenTermD_true,
      Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  · exact xTermCL_ne_xTermDL (C e₁) h
  · exact xTermCL_ne_xTermDR (C e₁) h
  · exact xTermDL_ne_xTermCR (C e₁) h.symm
  · exact xTermCR_ne_xTermDR (C e₁) h

/-- `petersenTermD C u` is never equal to `petersenTermC C v`. -/
@[simp]
theorem petersenTermD_ne_petersenTermC (C : Fin 5 → CenterGraph.{u}) (u v : Fin 5 × Bool) :
    petersenTermD C u ≠ petersenTermC C v :=
  (petersenTermC_ne_petersenTermD C v u).symm

/-- Every edge of $\vec C$ crosses distinct fibers of `Fin 5`. -/
theorem petersenOut_fst_ne (u : Fin 5 × Bool) : (petersenOut u).1 ≠ u.1 := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Every incoming edge of $\vec C$ crosses distinct fibers of `Fin 5`. -/
theorem petersenIn_fst_ne (u : Fin 5 × Bool) : (petersenIn u).1 ≠ u.1 := by
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

/-- Attachment adjacency between the five copies of `xGraph`: an unordered pair `{x, y}` is an
attachment edge iff it joins `petersenTermC C u` to `petersenTermD C (petersenOut u)` for some
`u : Fin 5 × Bool`. -/
def petersenAttachAdj (C : Fin 5 → CenterGraph.{u})
    (x y : Σ e : Fin 5, XVertex (C e).Vertex) : Prop :=
  ∃ u : Fin 5 × Bool,
    (x = petersenTermC C u ∧ y = petersenTermD C (petersenOut u)) ∨
    (y = petersenTermC C u ∧ x = petersenTermD C (petersenOut u))

/-- Definitional equation for `petersenAttachAdj`. -/
theorem petersenAttachAdj_def (C : Fin 5 → CenterGraph.{u})
    (x y : Σ e : Fin 5, XVertex (C e).Vertex) :
    petersenAttachAdj C x y ↔
      ∃ u : Fin 5 × Bool,
        (x = petersenTermC C u ∧ y = petersenTermD C (petersenOut u)) ∨
        (y = petersenTermC C u ∧ x = petersenTermD C (petersenOut u)) :=
  Iff.rfl

/-- `DecidableRel` instance for `petersenAttachAdj C`. -/
instance instDecidableRelPetersenAttachAdj (C : Fin 5 → CenterGraph.{u})
    [∀ e, DecidableEq (C e).Vertex] : DecidableRel (petersenAttachAdj C) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- `petersenAttachAdj C` is symmetric. -/
theorem petersenAttachAdj_symm {C : Fin 5 → CenterGraph.{u}}
    {x y : Σ e : Fin 5, XVertex (C e).Vertex} (h : petersenAttachAdj C x y) :
    petersenAttachAdj C y x := by
  rcases h with ⟨u, h1 | h2⟩
  · exact ⟨u, Or.inr h1⟩
  · exact ⟨u, Or.inl h2⟩

/-- Every attachment edge joins vertices in distinct fibers of `Fin 5`. -/
theorem petersenAttachAdj_fst_ne {C : Fin 5 → CenterGraph.{u}}
    {x y : Σ e : Fin 5, XVertex (C e).Vertex} (h : petersenAttachAdj C x y) : x.1 ≠ y.1 := by
  rcases h with ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (petersenOut_fst_ne u).symm
  · exact petersenOut_fst_ne u

/-- `petersenAttachAdj C` is irreflexive. -/
theorem petersenAttachAdj_irrefl (C : Fin 5 → CenterGraph.{u})
    (x : Σ e : Fin 5, XVertex (C e).Vertex) : ¬ petersenAttachAdj C x x :=
  fun h ↦ petersenAttachAdj_fst_ne h rfl

/-- Characterization of attachment neighbors of `petersenTermC C u`. -/
theorem petersenAttachAdj_petersenTermC {C : Fin 5 → CenterGraph.{u}} {u : Fin 5 × Bool}
    {y : Σ e : Fin 5, XVertex (C e).Vertex} :
    petersenAttachAdj C (petersenTermC C u) y ↔ y = petersenTermD C (petersenOut u) := by
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩ | ⟨_, hw2⟩⟩
    · rw [petersenTermC_inj] at hw1
      rw [hw2, hw1]
    · exact False.elim (petersenTermC_ne_petersenTermD C u (petersenOut w) hw2)
  · rintro rfl
    exact ⟨u, Or.inl ⟨rfl, rfl⟩⟩

/-- Characterization of attachment neighbors of `petersenTermD C u`. -/
theorem petersenAttachAdj_petersenTermD {C : Fin 5 → CenterGraph.{u}} {u : Fin 5 × Bool}
    {y : Σ e : Fin 5, XVertex (C e).Vertex} :
    petersenAttachAdj C (petersenTermD C u) y ↔ y = petersenTermC C (petersenIn u) := by
  constructor
  · rintro ⟨w, ⟨hw1, _⟩ | ⟨hw1, hw2⟩⟩
    · exact False.elim (petersenTermD_ne_petersenTermC C u w hw1)
    · rw [petersenTermD_inj] at hw2
      have hwu : w = petersenIn u := by rw [hw2, petersenOut_in]
      rw [hw1, hwu]
  · rintro rfl
    refine ⟨petersenIn u, Or.inr ⟨rfl, ?_⟩⟩
    rw [petersenIn_out]

/-- Each vertex has at most one attachment neighbor. -/
theorem petersenAttachAdj_unique {C : Fin 5 → CenterGraph.{u}}
    {x y₁ y₂ : Σ e : Fin 5, XVertex (C e).Vertex}
    (h₁ : petersenAttachAdj C x y₁) (h₂ : petersenAttachAdj C x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨u₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (petersenAttachAdj_petersenTermC.mp h₂).symm
  · have h := (petersenAttachAdj_petersenTermD.mp h₂).symm
    rwa [petersenOut_in] at h

/-- Any vertex incident to an attachment edge is one of the four terminals
`xTermCL`, `xTermDL`, `xTermCR`, or `xTermDR` in its fiber. -/
theorem petersenAttachAdj_isTerm {C : Fin 5 → CenterGraph.{u}} {e : Fin 5}
    {v : XVertex (C e).Vertex} {y : Σ e' : Fin 5, XVertex (C e').Vertex}
    (h : petersenAttachAdj C ⟨e, v⟩ y) :
    v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR := by
  rcases h with ⟨⟨e', b⟩, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · have he : e = e' := congrArg Sigma.fst h1
    subst he
    cases b <;>
      simp only [petersenTermC_false, petersenTermC_true, Sigma.mk.inj_iff, heq_eq_eq,
        true_and] at h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h1))
  · have he : e = (petersenOut (e', b)).1 := congrArg Sigma.fst h2
    cases b <;> simp only [petersenOut_false, petersenOut_true] at he h2 <;> subst he
    · simp only [petersenTermD_false, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h2
      exact Or.inr (Or.inl h2)
    · simp only [petersenTermD_true, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h2
      exact Or.inr (Or.inr (Or.inr h2))

/-- The Petersen-based union graph `G` built from five gadget copies `xGraph (C e)` (`e : Fin 5`)
joined by the ten attachment edges `petersenAttachAdj C`. -/
def petersenUnionGraph (C : Fin 5 → CenterGraph.{u}) :
    SimpleGraph (Σ e : Fin 5, XVertex (C e).Vertex) where
  Adj x y := (∃ h : x.1 = y.1, (xGraph (C x.1)).Adj x.2 (h ▸ y.2)) ∨ petersenAttachAdj C x y
  symm.symm x y h := by
    rcases h with ⟨h, hadj⟩ | hatt
    · left
      rcases x with ⟨e, x⟩
      rcases y with ⟨e', y⟩
      dsimp only at h hadj
      subst h
      exact ⟨rfl, hadj.symm⟩
    · exact Or.inr (petersenAttachAdj_symm hatt)
  loopless.irrefl x h := by
    rcases h with ⟨_, hadj⟩ | hatt
    · exact (xGraph (C x.1)).loopless.irrefl x.2 hadj
    · exact petersenAttachAdj_irrefl C x hatt

/-- Definitional characterization of adjacency in `petersenUnionGraph C`. -/
theorem petersenUnionGraph_adj_def (C : Fin 5 → CenterGraph.{u})
    (x y : Σ e : Fin 5, XVertex (C e).Vertex) :
    (petersenUnionGraph C).Adj x y ↔
      (∃ h : x.1 = y.1, (xGraph (C x.1)).Adj x.2 (h ▸ y.2)) ∨ petersenAttachAdj C x y :=
  Iff.rfl

/-- `DecidableRel` instance for `(petersenUnionGraph C).Adj`. -/
instance instDecidableRelPetersenUnionGraphAdj (C : Fin 5 → CenterGraph.{u})
    [∀ e, DecidableEq (C e).Vertex] [∀ e, DecidableRel (xGraph (C e)).Adj] :
    DecidableRel (petersenUnionGraph C).Adj := fun x y ↦
  let hSame : Decidable (∃ h : x.1 = y.1, (xGraph (C x.1)).Adj x.2 (h ▸ y.2)) :=
    if h : x.1 = y.1 then
      if ha : (xGraph (C x.1)).Adj x.2 (h ▸ y.2) then Decidable.isTrue ⟨h, ha⟩
      else Decidable.isFalse fun ⟨_, ha'⟩ ↦ ha ha'
    else Decidable.isFalse fun ⟨h', _⟩ ↦ h h'
  @decidable_of_iff' _ _ (petersenUnionGraph_adj_def C x y)
    (@instDecidableOr _ _ hSame (instDecidableRelPetersenAttachAdj C x y))

/-- Adjacency within a single fiber `e` of `petersenUnionGraph C` coincides with adjacency in
`xGraph (C e)`. -/
@[simp]
theorem petersenUnionGraph_adj_same (C : Fin 5 → CenterGraph.{u}) (e : Fin 5)
    (x y : XVertex (C e).Vertex) :
    (petersenUnionGraph C).Adj ⟨e, x⟩ ⟨e, y⟩ ↔ (xGraph (C e)).Adj x y := by
  rw [petersenUnionGraph_adj_def]
  constructor
  · rintro (⟨_, hadj⟩ | hatt)
    · exact hadj
    · exact False.elim (petersenAttachAdj_fst_ne hatt rfl)
  · intro hadj
    exact Or.inl ⟨rfl, hadj⟩

/-- Adjacency between distinct fibers `e₁ ≠ e₂` of `petersenUnionGraph C` coincides with
`petersenAttachAdj C`. -/
theorem petersenUnionGraph_adj_ne (C : Fin 5 → CenterGraph.{u}) {e₁ e₂ : Fin 5} (hne : e₁ ≠ e₂)
    (x : XVertex (C e₁).Vertex) (y : XVertex (C e₂).Vertex) :
    (petersenUnionGraph C).Adj ⟨e₁, x⟩ ⟨e₂, y⟩ ↔ petersenAttachAdj C ⟨e₁, x⟩ ⟨e₂, y⟩ := by
  rw [petersenUnionGraph_adj_def]
  constructor
  · rintro (⟨h, _⟩ | hatt)
    · exact False.elim (hne h)
    · exact hatt
  · intro hatt
    exact Or.inr hatt

/-- Every directed edge `u ↦ petersenOut u` yields an attachment edge in `petersenUnionGraph C`
from `petersenTermC C u` to `petersenTermD C (petersenOut u)`. -/
theorem petersenUnionGraph_adj_petersenOut (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    (petersenUnionGraph C).Adj (petersenTermC C u) (petersenTermD C (petersenOut u)) :=
  (petersenUnionGraph_adj_def C _ _).mpr (Or.inr ⟨u, Or.inl ⟨rfl, rfl⟩⟩)

/-- Every incoming edge `petersenIn u ↦ u` yields an attachment edge in `petersenUnionGraph C`
from `petersenTermD C u` to `petersenTermC C (petersenIn u)`. -/
theorem petersenUnionGraph_adj_petersenIn (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    (petersenUnionGraph C).Adj (petersenTermD C u) (petersenTermC C (petersenIn u)) :=
  ((petersenUnionGraph C).adj_comm _ _).mp
    (by simpa [petersenIn_out] using petersenUnionGraph_adj_petersenOut C (petersenIn u))

end GraphDefinition

section BipartitionDegreesAndSize

/-- The first partite set of `petersenUnionGraph C`, given by the union of `xPartA (C e)`. -/
def petersenUnionPartA (C : Fin 5 → CenterGraph.{u}) :
    Set (Σ e : Fin 5, XVertex (C e).Vertex) :=
  {x | x.2 ∈ xPartA (C x.1)}

/-- The second partite set of `petersenUnionGraph C`, given by the union of `xPartB (C e)`. -/
def petersenUnionPartB (C : Fin 5 → CenterGraph.{u}) :
    Set (Σ e : Fin 5, XVertex (C e).Vertex) :=
  {x | x.2 ∈ xPartB (C x.1)}

/-- Membership characterization for `petersenUnionPartA`. -/
@[simp]
theorem mem_petersenUnionPartA (C : Fin 5 → CenterGraph.{u})
    (x : Σ e : Fin 5, XVertex (C e).Vertex) :
    x ∈ petersenUnionPartA C ↔ x.2 ∈ xPartA (C x.1) :=
  Iff.rfl

/-- Membership characterization for `petersenUnionPartB`. -/
@[simp]
theorem mem_petersenUnionPartB (C : Fin 5 → CenterGraph.{u})
    (x : Σ e : Fin 5, XVertex (C e).Vertex) :
    x ∈ petersenUnionPartB C ↔ x.2 ∈ xPartB (C x.1) :=
  Iff.rfl

/-- Every $c$-terminal `petersenTermC C u` lies in `petersenUnionPartA C`. -/
theorem petersenTermC_mem_petersenUnionPartA (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    petersenTermC C u ∈ petersenUnionPartA C := by
  rcases u with ⟨e, b⟩
  cases b
  · exact xTermCL_mem_xPartA (C e)
  · exact xTermCR_mem_xPartA (C e)

/-- Every $d$-terminal `petersenTermD C u` lies in `petersenUnionPartB C`. -/
theorem petersenTermD_mem_petersenUnionPartB (C : Fin 5 → CenterGraph.{u}) (u : Fin 5 × Bool) :
    petersenTermD C u ∈ petersenUnionPartB C := by
  rcases u with ⟨e, b⟩
  cases b
  · exact xTermDL_mem_xPartB (C e)
  · exact xTermDR_mem_xPartB (C e)

/-- `(petersenUnionPartA C, petersenUnionPartB C)` is a bipartition of `petersenUnionGraph C`
whenever all five center graphs are admissible. -/
theorem isBipartiteWith_petersenUnionGraph {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) :
    (petersenUnionGraph C).IsBipartiteWith (petersenUnionPartA C) (petersenUnionPartB C) := by
  refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun x y hadj ↦ ?_⟩
  · exact Set.disjoint_left.mp (disjoint_xPartA_xPartB (hC x.1)) hxA hxB
  · rw [petersenUnionGraph_adj_def] at hadj
    rcases hadj with ⟨h, hadj⟩ | hatt
    · rcases x with ⟨e, x⟩
      rcases y with ⟨e', y⟩
      dsimp only at h hadj
      subst h
      exact (isBipartiteWith_xGraph (hC e)).mem_of_adj hadj
    · rcases hatt with ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨petersenTermC_mem_petersenUnionPartA C u,
          petersenTermD_mem_petersenUnionPartB C (petersenOut u)⟩
      · exact Or.inr ⟨petersenTermD_mem_petersenUnionPartB C (petersenOut u),
          petersenTermC_mem_petersenUnionPartA C u⟩

/-- `petersenUnionGraph C` is bipartite whenever all five center graphs are admissible. -/
theorem isBipartite_petersenUnionGraph {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) : (petersenUnionGraph C).IsBipartite :=
  (isBipartiteWith_petersenUnionGraph hC).isBipartite

/-- `petersenUnionPartA C` and `petersenUnionPartB C` cover all vertices when `C` is admissible. -/
theorem petersenUnionPartA_union_petersenUnionPartB {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) :
    petersenUnionPartA C ∪ petersenUnionPartB C = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_petersenUnionPartA, mem_petersenUnionPartB, Set.mem_univ,
    iff_true]
  have hcov : x.2 ∈ xPartA (C x.1) ∪ xPartB (C x.1) := by
    rw [xPartA_union_xPartB (hC x.1)]
    trivial
  exact hcov

private def attachPartner {C : Fin 5 → CenterGraph.{u}} [∀ e, DecidableEq (C e).Vertex]
    (x : Σ e : Fin 5, XVertex (C e).Vertex) : Σ e : Fin 5, XVertex (C e).Vertex :=
  if x.2 = xTermCL then petersenTermD C (petersenOut (x.1, false))
  else if x.2 = xTermCR then petersenTermD C (petersenOut (x.1, true))
  else if x.2 = xTermDL then petersenTermC C (petersenIn (x.1, false))
  else if x.2 = xTermDR then petersenTermC C (petersenIn (x.1, true))
  else x

private lemma attachPartner_adj {C : Fin 5 → CenterGraph.{u}} [∀ e, DecidableEq (C e).Vertex]
    {x : Σ e : Fin 5, XVertex (C e).Vertex}
    (hx : x.2 = xTermCL ∨ x.2 = xTermDL ∨ x.2 = xTermCR ∨ x.2 = xTermDR) :
    petersenAttachAdj C x (attachPartner x) := by
  rcases x with ⟨e, v⟩
  dsimp only [attachPartner] at *
  rcases hx with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]
    exact petersenAttachAdj_petersenTermC (C := C) (u := (e, false)) |>.mpr rfl
  · simp only [(xTermCL_ne_xTermDL (C e)).symm, xTermDL_ne_xTermCR, ↓reduceIte]
    exact petersenAttachAdj_petersenTermD (C := C) (u := (e, false)) |>.mpr rfl
  · simp only [(xTermCL_ne_xTermCR (C e)).symm, ↓reduceIte]
    exact petersenAttachAdj_petersenTermC (C := C) (u := (e, true)) |>.mpr rfl
  · simp only [(xTermCL_ne_xTermDR (C e)).symm, (xTermCR_ne_xTermDR (C e)).symm,
      (xTermDL_ne_xTermDR (C e)).symm, ↓reduceIte]
    exact petersenAttachAdj_petersenTermD (C := C) (u := (e, true)) |>.mpr rfl

/-- Exact degree formula for every vertex `x` of `petersenUnionGraph C`: the degree in `xGraph`
plus `1` if `x.2` is one of the four terminals `{xTermCL, xTermDL, xTermCR, xTermDR}`. -/
theorem degree_petersenUnionGraph (C : Fin 5 → CenterGraph.{u})
    [∀ e, Fintype (C e).Vertex] [∀ e, DecidableEq (C e).Vertex]
    [∀ e, DecidableRel (xGraph (C e)).Adj]
    (x : Σ e : Fin 5, XVertex (C e).Vertex) :
    (petersenUnionGraph C).degree x =
      (xGraph (C x.1)).degree x.2 +
        (if x.2 = xTermCL ∨ x.2 = xTermDL ∨ x.2 = xTermCR ∨ x.2 = xTermDR then 1 else 0) := by
  classical
  rcases x with ⟨e, v⟩
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let P : Prop := v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR
  let equiv : ((petersenUnionGraph C).neighborSet ⟨e, v⟩) ≃
      ((xGraph (C e)).neighborSet v) ⊕ { _u : Unit // P } :=
    { toFun := fun ⟨y, hy⟩ ↦
        let hy' := (mem_neighborSet _ _ _).mp hy
        match y, hy' with
        | ⟨e', w⟩, hy' =>
          if he : e' = e then
            .inl ⟨he ▸ w, (mem_neighborSet _ _ _).mpr (by
              cases he
              exact (petersenUnionGraph_adj_same C e v w).mp hy')⟩
          else
            .inr ⟨(), petersenAttachAdj_isTerm
              ((petersenUnionGraph_adj_ne C (Ne.symm he) v w).mp hy')⟩
      invFun
        | .inl ⟨w, hw⟩ => ⟨⟨e, w⟩, (mem_neighborSet _ _ _).mpr
            ((petersenUnionGraph_adj_same C e v w).mpr ((mem_neighborSet _ _ _).mp hw))⟩
        | .inr ⟨(), hv⟩ => ⟨attachPartner (C := C) ⟨e, v⟩, (mem_neighborSet _ _ _).mpr
            ((petersenUnionGraph_adj_def C _ _).mpr (Or.inr (attachPartner_adj (C := C) hv)))⟩
      left_inv := fun ⟨⟨e', w⟩, hy⟩ ↦ by
        by_cases he : e' = e
        · subst he
          simp
        · simp only [he, ↓reduceDIte]
          have hy' := (petersenUnionGraph_adj_ne C (Ne.symm he) v w).mp
            ((mem_neighborSet _ _ _).mp hy)
          have hpart := attachPartner_adj (C := C) (x := ⟨e, v⟩) (petersenAttachAdj_isTerm hy')
          exact Subtype.ext (petersenAttachAdj_unique hpart hy')
      right_inv := fun z ↦ by
        rcases z with ⟨w, hw⟩ | ⟨⟨⟩, hv⟩
        · simp
        · have hatt : petersenAttachAdj C ⟨e, v⟩ (attachPartner (C := C) ⟨e, v⟩) :=
            attachPartner_adj (C := C) hv
          have hne : (attachPartner (C := C) ⟨e, v⟩).1 ≠ e :=
            (petersenAttachAdj_fst_ne hatt).symm
          simp [hne] }
  rw [Fintype.card_congr equiv, Fintype.card_sum]
  by_cases hP : P <;> simp [P, hP]

/-- Exact edge count of `petersenUnionGraph C`: the sum of the edge counts of the five gadgets
`xGraph (C e)` plus the `10` attachment edges. -/
theorem card_edgeFinset_petersenUnionGraph (C : Fin 5 → CenterGraph.{u})
    [∀ e, Fintype (C e).Vertex] [∀ e, DecidableEq (C e).Vertex]
    [∀ e, DecidableRel (xGraph (C e)).Adj] :
    #(petersenUnionGraph C).edgeFinset = (∑ e : Fin 5, #(xGraph (C e)).edgeFinset) + 10 := by
  have hdeg := sum_degrees_eq_twice_card_edges (petersenUnionGraph C)
  have hsum : ∑ x : Σ e : Fin 5, XVertex (C e).Vertex, (petersenUnionGraph C).degree x =
      ∑ e : Fin 5, ∑ v : XVertex (C e).Vertex,
        ((xGraph (C e)).degree v +
          (if v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR then 1 else 0)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    exact degree_petersenUnionGraph C ⟨e, v⟩
  have hind (e : Fin 5) :
      (∑ v : XVertex (C e).Vertex,
        (if v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR then 1 else 0)) = 4 := by
    classical
    have hsplit : ∀ v : XVertex (C e).Vertex,
        (if v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR then (1 : ℕ) else 0) =
          (if v = xTermCL then 1 else 0) + (if v = xTermDL then 1 else 0) +
          (if v = xTermCR then 1 else 0) + (if v = xTermDR then 1 else 0) := by
      intro v
      by_cases h1 : v = xTermCL <;> by_cases h2 : v = xTermDL <;>
        by_cases h3 : v = xTermCR <;> by_cases h4 : v = xTermDR
      all_goals
        first
        | exact False.elim (xTermCL_ne_xTermDL (C e) (h1.symm.trans h2))
        | exact False.elim (xTermCL_ne_xTermCR (C e) (h1.symm.trans h3))
        | exact False.elim (xTermCL_ne_xTermDR (C e) (h1.symm.trans h4))
        | exact False.elim (xTermDL_ne_xTermCR (C e) (h2.symm.trans h3))
        | exact False.elim (xTermDL_ne_xTermDR (C e) (h2.symm.trans h4))
        | exact False.elim (xTermCR_ne_xTermDR (C e) (h3.symm.trans h4))
        | simp [h1, h2, h3, h4, (xTermCL_ne_xTermDL (C e)).symm,
            (xTermCL_ne_xTermCR (C e)).symm, (xTermCL_ne_xTermDR (C e)).symm,
            (xTermDL_ne_xTermCR (C e)).symm, (xTermDL_ne_xTermDR (C e)).symm,
            (xTermCR_ne_xTermDR (C e)).symm]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htot : ∑ x : Σ e : Fin 5, XVertex (C e).Vertex, (petersenUnionGraph C).degree x =
      2 * (∑ e : Fin 5, #(xGraph (C e)).edgeFinset) + 20 := by
    rw [hsum]
    simp only [Finset.sum_add_distrib, hind, sum_degrees_eq_twice_card_edges,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Finset.mul_sum]
  rw [htot] at hdeg
  omega

/-- Exact vertex count of `petersenUnionGraph C` for finite center graphs. -/
theorem card_petersenUnion_vertex (C : Fin 5 → CenterGraph.{u}) [∀ e, Fintype (C e).Vertex] :
    Fintype.card (Σ e : Fin 5, XVertex (C e).Vertex) =
      200 + ∑ e : Fin 5, Fintype.card (C e).Vertex := by
  rw [Fintype.card_sigma]
  simp only [card_xVertex, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]

end BipartitionDegreesAndSize

section NonTraceability

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {a b x y : V}
    {w : G.Walk a b} (h : s(x, y) ∈ w.edges) : x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons u v z hadj q ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hq
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ q.start_mem_support⟩
      · exact ⟨List.mem_cons_of_mem _ q.start_mem_support, Walk.start_mem_support _⟩
    · have ih' := ih hq
      exact ⟨List.mem_cons_of_mem _ ih'.1, List.mem_cons_of_mem _ ih'.2⟩

private lemma walk_lift_fiber {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {a b : Σ e' : Fin 5, XVertex (C e').Vertex} (q : (petersenUnionGraph C).Walk a b) :
    q.IsPath → (∀ z ∈ q.support, z.1 = e) →
    ∀ {t₁ t₂ : XVertex (C e).Vertex}, a = ⟨e, t₁⟩ → b = ⟨e, t₂⟩ →
    ∃ p : (xGraph (C e)).Walk t₁ t₂, p.IsPath ∧
      ∀ v : XVertex (C e).Vertex, v ∈ p.support ↔ ⟨e, v⟩ ∈ q.support := by
  induction q with
  | nil =>
    intro _ _ t₁ t₂ ha hb
    subst ha
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hb
    subst hb
    refine ⟨.nil, .nil, fun v ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  | @cons a z b hadj r ih =>
    intro hq hmem t₁ t₂ ha hb
    subst ha
    have hz : z.1 = e := hmem z (List.mem_cons_of_mem _ r.start_mem_support)
    rcases z with ⟨e', z'⟩
    dsimp only at hz
    cases hz
    have hadj' : (xGraph (C e)).Adj t₁ z' := (petersenUnionGraph_adj_same C e t₁ z').mp hadj
    have hr_mem : ∀ w ∈ r.support, w.1 = e := fun w hw ↦ hmem w (List.mem_cons_of_mem _ hw)
    obtain ⟨p', hp', hiff⟩ := ih hq.of_cons hr_mem rfl hb
    have ht1_not : t₁ ∉ p'.support := fun ht ↦
      (List.nodup_cons.mp hq.support_nodup).1 ((hiff t₁).mp ht)
    refine ⟨.cons hadj' p', Walk.IsPath.cons hp' ht1_not, fun v ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    constructor
    · rintro (rfl | hv)
      · exact Or.inl rfl
      · exact Or.inr ((hiff v).mp hv)
    · rintro (hv | hv)
      · exact Or.inl hv
      · exact Or.inr ((hiff v).mpr hv)

private lemma walk_split_enter {C : Fin 5 → CenterGraph.{u}} (e : Fin 5) :
    ∀ {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y),
      x.1 ≠ e → (∃ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ w.support) →
      ∃ (u : Σ e' : Fin 5, XVertex (C e').Vertex) (t : XVertex (C e).Vertex)
        (p_out : (petersenUnionGraph C).Walk x u)
        (h_in : (petersenUnionGraph C).Adj u ⟨e, t⟩)
        (w' : (petersenUnionGraph C).Walk ⟨e, t⟩ y),
        w = p_out.append (.cons h_in w') ∧ ∀ z ∈ p_out.support, z.1 ≠ e
  | x, _, .nil, hx, ⟨v, hv⟩ => by
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact False.elim (hx (congrArg Sigma.fst hv).symm)
  | x, y, .cons (v := z) hadj r, hx, ⟨v, hv⟩ => by
    by_cases hze : z.1 = e
    · rcases z with ⟨e', t⟩
      dsimp only at hze
      cases hze
      refine ⟨x, t, .nil, hadj, r, rfl, fun w hw ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact hw ▸ hx
    · have hvr : ⟨e, v⟩ ∈ r.support := by
        rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with heq | hvr
        · exact False.elim (hx (congrArg Sigma.fst heq).symm)
        · exact hvr
      obtain ⟨u, t, p_out, h_in, w', hweq, hnout⟩ := walk_split_enter e r hze ⟨v, hvr⟩
      refine ⟨u, t, .cons hadj p_out, h_in, w', ?_, fun w hw ↦ ?_⟩
      · rw [hweq, Walk.cons_append]
      · rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hx
        · exact hnout w hw

private lemma walk_split_exit {C : Fin 5 → CenterGraph.{u}} (e : Fin 5) :
    ∀ {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y),
      x.1 = e → y.1 ≠ e →
      ∃ (t : XVertex (C e).Vertex) (v : Σ e' : Fin 5, XVertex (C e').Vertex)
        (q : (petersenUnionGraph C).Walk x ⟨e, t⟩)
        (h_out : (petersenUnionGraph C).Adj ⟨e, t⟩ v)
        (p_rem : (petersenUnionGraph C).Walk v y),
        w = q.append (.cons h_out p_rem) ∧ (∀ z ∈ q.support, z.1 = e) ∧ v.1 ≠ e
  | x, _, .nil, hx, hy => False.elim (hy hx)
  | x, y, .cons (v := z) hadj r, hx, hy => by
    by_cases hze : z.1 = e
    · obtain ⟨t, v, q, h_out, p_rem, hreq, hqin, hvne⟩ := walk_split_exit e r hze hy
      refine ⟨t, v, .cons hadj q, h_out, p_rem, ?_, fun w hw ↦ ?_, hvne⟩
      · rw [hreq, Walk.cons_append]
      · rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hx
        · exact hqin w hw
    · rcases x with ⟨e', t⟩
      dsimp only at hx
      subst hx
      refine ⟨t, z, .nil, hadj, r, rfl, fun w hw ↦ ?_, hze⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      rw [hw]

private structure FiberSplit {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y) where
  u : Σ e' : Fin 5, XVertex (C e').Vertex
  v : Σ e' : Fin 5, XVertex (C e').Vertex
  t₁ : XVertex (C e).Vertex
  t₂ : XVertex (C e).Vertex
  p_out : (petersenUnionGraph C).Walk x u
  q_mid : (petersenUnionGraph C).Walk ⟨e, t₁⟩ ⟨e, t₂⟩
  p_rem : (petersenUnionGraph C).Walk v y
  h_in : (petersenUnionGraph C).Adj u ⟨e, t₁⟩
  h_out : (petersenUnionGraph C).Adj ⟨e, t₂⟩ v
  q_x : (xGraph (C e)).Walk t₁ t₂
  hu_ne : u.1 ≠ e
  hv_ne : v.1 ≠ e
  hw_eq : w = p_out.append (.cons h_in (q_mid.append (.cons h_out p_rem)))
  hp_out_path : p_out.IsPath
  hq_mid_path : q_mid.IsPath
  hp_rem_path : p_rem.IsPath
  hq_x_path : q_x.IsPath
  hdisj_out_mid : p_out.support.Disjoint q_mid.support
  hdisj_out_rem : p_out.support.Disjoint p_rem.support
  hdisj_mid_rem : q_mid.support.Disjoint p_rem.support
  hp_out_out : ∀ z ∈ p_out.support, z.1 ≠ e
  hq_mid_in : ∀ z ∈ q_mid.support, z.1 = e
  hq_iff : ∀ a : XVertex (C e).Vertex, a ∈ q_x.support ↔ ⟨e, a⟩ ∈ q_mid.support
  ht1_term : t₁ = xTermCL ∨ t₁ = xTermDL ∨ t₁ = xTermCR ∨ t₁ = xTermDR
  ht2_term : t₂ = xTermCL ∨ t₂ = xTermDL ∨ t₂ = xTermCR ∨ t₂ = xTermDR
  ht_ne : t₁ ≠ t₂

private lemma walk_split_fiber {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y)
    (hw : w.IsPath) (hx : x.1 ≠ e) (hy : y.1 ≠ e)
    (hex : ∃ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ w.support) :
    Nonempty (FiberSplit e w) := by
  obtain ⟨u, t₁, p_out, h_in, w', hw_eq1, hp_out_out⟩ := walk_split_enter e w hx hex
  have hw_app1 : (p_out.append (.cons h_in w')).IsPath := hw_eq1 ▸ hw
  rw [Walk.isPath_append_cons] at hw_app1
  rcases hw_app1 with ⟨hp_out_path, hw'_path, hdisj_out_w'⟩
  obtain ⟨t₂, v, q_mid, h_out, p_rem, hw'_eq, hq_mid_in, hv_ne⟩ :=
    walk_split_exit e w' rfl hy
  have hw'_app : (q_mid.append (.cons h_out p_rem)).IsPath := hw'_eq ▸ hw'_path
  rw [Walk.isPath_append_cons] at hw'_app
  rcases hw'_app with ⟨hq_mid_path, hp_rem_path, hdisj_mid_rem⟩
  have hu_ne : u.1 ≠ e := hp_out_out u (p_out.end_mem_support)
  have hdisj_out_mid : p_out.support.Disjoint q_mid.support := by
    refine List.disjoint_left.mpr fun z h1 h2 ↦ List.disjoint_left.mp hdisj_out_w' h1 ?_
    rw [hw'_eq, Walk.support_append_cons]
    exact List.mem_append_left _ h2
  have hdisj_out_rem : p_out.support.Disjoint p_rem.support := by
    refine List.disjoint_left.mpr fun z h1 h2 ↦ List.disjoint_left.mp hdisj_out_w' h1 ?_
    rw [hw'_eq, Walk.support_append_cons]
    exact List.mem_append_right _ h2
  obtain ⟨q_x, hq_x_path, hq_iff⟩ := walk_lift_fiber e q_mid hq_mid_path hq_mid_in rfl rfl
  have hatt_in : petersenAttachAdj C ⟨e, t₁⟩ u := by
    rcases u with ⟨eu, vu⟩
    exact (petersenUnionGraph_adj_ne C (Ne.symm hu_ne) t₁ vu).mp h_in.symm
  have hatt_out : petersenAttachAdj C ⟨e, t₂⟩ v := by
    rcases v with ⟨ev, vv⟩
    exact (petersenUnionGraph_adj_ne C (Ne.symm hv_ne) t₂ vv).mp h_out
  have ht1_term := petersenAttachAdj_isTerm hatt_in
  have ht2_term := petersenAttachAdj_isTerm hatt_out
  have ht_ne : t₁ ≠ t₂ := by
    intro heq
    subst heq
    have huv : u = v := petersenAttachAdj_unique hatt_in hatt_out
    exact List.disjoint_left.mp hdisj_out_rem p_out.end_mem_support (huv ▸ p_rem.start_mem_support)
  exact ⟨{
    u := u
    v := v
    t₁ := t₁
    t₂ := t₂
    p_out := p_out
    q_mid := q_mid
    p_rem := p_rem
    h_in := h_in
    h_out := h_out
    q_x := q_x
    hu_ne := hu_ne
    hv_ne := hv_ne
    hw_eq := hw_eq1.trans (congrArg (p_out.append ∘ .cons h_in) hw'_eq)
    hp_out_path := hp_out_path
    hq_mid_path := hq_mid_path
    hp_rem_path := hp_rem_path
    hq_x_path := hq_x_path
    hdisj_out_mid := hdisj_out_mid
    hdisj_out_rem := hdisj_out_rem
    hdisj_mid_rem := hdisj_mid_rem
    hp_out_out := hp_out_out
    hq_mid_in := hq_mid_in
    hq_iff := hq_iff
    ht1_term := ht1_term
    ht2_term := ht2_term
    ht_ne := ht_ne }⟩

private lemma not_mem_edges_of_fst_ne {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y)
    (hout : ∀ z ∈ w.support, z.1 ≠ e) {a b : Σ e' : Fin 5, XVertex (C e').Vertex}
    (ha : a.1 = e) : s(a, b) ∉ w.edges := by
  intro hmem
  exact hout a (mem_support_of_mem_edges hmem).1 ha

private lemma not_mem_edges_of_fst_eq {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk x y)
    (hin : ∀ z ∈ w.support, z.1 = e) {a b : Σ e' : Fin 5, XVertex (C e').Vertex}
    (hb : b.1 ≠ e) : s(a, b) ∉ w.edges := by
  intro hmem
  exact hb (hin b (mem_support_of_mem_edges hmem).2)

private lemma mem_fiberSplit_edges_iff {C : Fin 5 → CenterGraph.{u}} {e : Fin 5}
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} {w : (petersenUnionGraph C).Walk x y}
    (fs : FiberSplit e w) {t : XVertex (C e).Vertex}
    {z : Σ e' : Fin 5, XVertex (C e').Vertex} (hz : z.1 ≠ e) :
    s(⟨e, t⟩, z) ∈ w.edges ↔
      s(⟨e, t⟩, z) = s(fs.u, ⟨e, fs.t₁⟩) ∨ s(⟨e, t⟩, z) = s(⟨e, fs.t₂⟩, fs.v) ∨
        s(⟨e, t⟩, z) ∈ fs.p_rem.edges := by
  have hed : w.edges = (fs.p_out.append (.cons fs.h_in
      (fs.q_mid.append (.cons fs.h_out fs.p_rem)))).edges :=
    congrArg Walk.edges fs.hw_eq
  rw [hed]
  simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
  have h1 : s(⟨e, t⟩, z) ∉ fs.p_out.edges := not_mem_edges_of_fst_ne e fs.p_out fs.hp_out_out rfl
  have h2 : s(⟨e, t⟩, z) ∉ fs.q_mid.edges := not_mem_edges_of_fst_eq e fs.q_mid fs.hq_mid_in hz
  tauto

private lemma mem_fiberSplit_support_iff {C : Fin 5 → CenterGraph.{u}} {e : Fin 5}
    {x y : Σ e' : Fin 5, XVertex (C e').Vertex} {w : (petersenUnionGraph C).Walk x y}
    (fs : FiberSplit e w) (a : XVertex (C e).Vertex) :
    ⟨e, a⟩ ∈ w.support ↔ a ∈ fs.q_x.support ∨ ⟨e, a⟩ ∈ fs.p_rem.support := by
  have hsup : w.support = (fs.p_out.append (.cons fs.h_in
      (fs.q_mid.append (.cons fs.h_out fs.p_rem)))).support :=
    congrArg Walk.support fs.hw_eq
  rw [hsup, Walk.support_append_cons, Walk.support_append_cons]
  simp only [List.mem_append]
  have h1 : ⟨e, a⟩ ∉ fs.p_out.support := fun h ↦ fs.hp_out_out ⟨e, a⟩ h rfl
  rw [fs.hq_iff a]
  tauto

private lemma five_distinct_terminals_absurd {C : CenterGraph.{u}}
    {t₁ t₂ t₃ t₄ t₅ : XVertex C.Vertex}
    (h1 : t₁ = xTermCL ∨ t₁ = xTermDL ∨ t₁ = xTermCR ∨ t₁ = xTermDR)
    (h2 : t₂ = xTermCL ∨ t₂ = xTermDL ∨ t₂ = xTermCR ∨ t₂ = xTermDR)
    (h3 : t₃ = xTermCL ∨ t₃ = xTermDL ∨ t₃ = xTermCR ∨ t₃ = xTermDR)
    (h4 : t₄ = xTermCL ∨ t₄ = xTermDL ∨ t₄ = xTermCR ∨ t₄ = xTermDR)
    (h5 : t₅ = xTermCL ∨ t₅ = xTermDL ∨ t₅ = xTermCR ∨ t₅ = xTermDR)
    (hne12 : t₁ ≠ t₂) (hne13 : t₁ ≠ t₃) (hne14 : t₁ ≠ t₄) (hne15 : t₁ ≠ t₅)
    (hne23 : t₂ ≠ t₃) (hne24 : t₂ ≠ t₄) (hne25 : t₂ ≠ t₅)
    (hne34 : t₃ ≠ t₄) (hne35 : t₃ ≠ t₅) (hne45 : t₄ ≠ t₅) : False := by
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl | rfl <;>
  rcases h4 with rfl | rfl | rfl | rfl <;>
  rcases h5 with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact hne12 rfl | exact hne13 rfl | exact hne14 rfl | exact hne15 rfl
    | exact hne23 rfl | exact hne24 rfl | exact hne25 rfl
    | exact hne34 rfl | exact hne35 rfl | exact hne45 rfl

private lemma four_distinct_terminals_set {C : CenterGraph.{u}} {t₁ t₂ t₃ t₄ : XVertex C.Vertex}
    (h1 : t₁ = xTermCL ∨ t₁ = xTermDL ∨ t₁ = xTermCR ∨ t₁ = xTermDR)
    (h2 : t₂ = xTermCL ∨ t₂ = xTermDL ∨ t₂ = xTermCR ∨ t₂ = xTermDR)
    (h3 : t₃ = xTermCL ∨ t₃ = xTermDL ∨ t₃ = xTermCR ∨ t₃ = xTermDR)
    (h4 : t₄ = xTermCL ∨ t₄ = xTermDL ∨ t₄ = xTermCR ∨ t₄ = xTermDR)
    (hne12 : t₁ ≠ t₂) (hne13 : t₁ ≠ t₃) (hne14 : t₁ ≠ t₄)
    (hne23 : t₂ ≠ t₃) (hne24 : t₂ ≠ t₄) (hne34 : t₃ ≠ t₄) :
    ({t₁, t₂, t₃, t₄} : Set (XVertex C.Vertex)) = {xTermCL, xTermDL, xTermCR, xTermDR} := by
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl | rfl <;>
  rcases h4 with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (hne12 rfl) | exact False.elim (hne13 rfl)
    | exact False.elim (hne14 rfl) | exact False.elim (hne23 rfl)
    | exact False.elim (hne24 rfl) | exact False.elim (hne34 rfl)
    | (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    | (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff])

private lemma petersenAttachAdj_of_adj_fst_ne {C : Fin 5 → CenterGraph.{u}} {e : Fin 5}
    {t : XVertex (C e).Vertex} {u : Σ e' : Fin 5, XVertex (C e').Vertex}
    (hadj : (petersenUnionGraph C).Adj ⟨e, t⟩ u) (hne : u.1 ≠ e) :
    petersenAttachAdj C ⟨e, t⟩ u := by
  rcases u with ⟨eu, vu⟩
  exact (petersenUnionGraph_adj_ne C (Ne.symm hne) t vu).mp hadj

private lemma fiber_edge_dichotomy {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    (hCe : (C e).IsAdmissible)
    {a b : Σ e' : Fin 5, XVertex (C e').Vertex} (w : (petersenUnionGraph C).Walk a b)
    (hw : w.IsPath) (ha : a.1 ≠ e) (hb : b.1 ≠ e)
    (hcov : ∀ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ w.support) :
    (s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) ∈ w.edges ∧
     s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) ∈ w.edges ∧
     s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) ∉ w.edges ∧
     s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) ∉ w.edges) ∨
    (s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) ∈ w.edges ∧
     s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) ∈ w.edges ∧
     s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) ∉ w.edges ∧
     s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) ∉ w.edges) := by
  obtain ⟨fs1⟩ := walk_split_fiber e w hw ha hb ⟨xTermCL, hcov xTermCL⟩
  by_cases hrem1 : ∃ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ fs1.p_rem.support
  · obtain ⟨fs2⟩ := walk_split_fiber e fs1.p_rem fs1.hp_rem_path fs1.hv_ne hb hrem1
    have hsupp2 : fs1.p_rem.support = (fs2.p_out.append (.cons fs2.h_in
        (fs2.q_mid.append (.cons fs2.h_out fs2.p_rem)))).support :=
      congrArg Walk.support fs2.hw_eq
    have hdisj12 : fs1.q_x.support.Disjoint fs2.q_x.support := by
      refine List.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have h1 : ⟨e, t⟩ ∈ fs1.q_mid.support := (fs1.hq_iff t).mp ht1
      have h2 : ⟨e, t⟩ ∈ fs1.p_rem.support := by
        rw [hsupp2, Walk.support_append_cons, Walk.support_append_cons]
        exact List.mem_append_right _ (List.mem_append_left _ ((fs2.hq_iff t).mp ht2))
      exact List.disjoint_left.mp fs1.hdisj_mid_rem h1 h2
    have hne13 : fs1.t₁ ≠ fs2.t₁ := fun h ↦
      List.disjoint_left.mp hdisj12 fs1.q_x.start_mem_support
        ((congrArg (· ∈ fs2.q_x.support) h).mpr fs2.q_x.start_mem_support)
    have hne14 : fs1.t₁ ≠ fs2.t₂ := fun h ↦
      List.disjoint_left.mp hdisj12 fs1.q_x.start_mem_support
        ((congrArg (· ∈ fs2.q_x.support) h).mpr fs2.q_x.end_mem_support)
    have hne23 : fs1.t₂ ≠ fs2.t₁ := fun h ↦
      List.disjoint_left.mp hdisj12 fs1.q_x.end_mem_support
        ((congrArg (· ∈ fs2.q_x.support) h).mpr fs2.q_x.start_mem_support)
    have hne24 : fs1.t₂ ≠ fs2.t₂ := fun h ↦
      List.disjoint_left.mp hdisj12 fs1.q_x.end_mem_support
        ((congrArg (· ∈ fs2.q_x.support) h).mpr fs2.q_x.end_mem_support)
    have hrem2_no : ¬ ∃ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ fs2.p_rem.support := by
      intro hrem2
      obtain ⟨fs3⟩ := walk_split_fiber e fs2.p_rem fs2.hp_rem_path fs2.hv_ne hb hrem2
      have hsupp3 : fs2.p_rem.support = (fs3.p_out.append (.cons fs3.h_in
          (fs3.q_mid.append (.cons fs3.h_out fs3.p_rem)))).support :=
        congrArg Walk.support fs3.hw_eq
      have hnot_in_1 : ⟨e, fs3.t₁⟩ ∉ fs1.q_mid.support := by
        intro h1
        have h2 : ⟨e, fs3.t₁⟩ ∈ fs1.p_rem.support := by
          rw [hsupp2, Walk.support_append_cons, Walk.support_append_cons]
          refine List.mem_append_right _ (List.mem_append_right _ ?_)
          rw [hsupp3, Walk.support_append_cons, Walk.support_append_cons]
          exact List.mem_append_right _ (List.mem_append_left _ fs3.q_mid.start_mem_support)
        exact List.disjoint_left.mp fs1.hdisj_mid_rem h1 h2
      have hnot_in_2 : ⟨e, fs3.t₁⟩ ∉ fs2.q_mid.support := by
        intro h1
        have h2 : ⟨e, fs3.t₁⟩ ∈ fs2.p_rem.support := by
          rw [hsupp3, Walk.support_append_cons, Walk.support_append_cons]
          exact List.mem_append_right _ (List.mem_append_left _ fs3.q_mid.start_mem_support)
        exact List.disjoint_left.mp fs2.hdisj_mid_rem h1 h2
      have hne15 : fs1.t₁ ≠ fs3.t₁ :=
        fun h ↦ hnot_in_1 ((congrArg (fun t ↦ ⟨e, t⟩ ∈ fs1.q_mid.support) h).mp
          fs1.q_mid.start_mem_support)
      have hne25 : fs1.t₂ ≠ fs3.t₁ :=
        fun h ↦ hnot_in_1 ((congrArg (fun t ↦ ⟨e, t⟩ ∈ fs1.q_mid.support) h).mp
          fs1.q_mid.end_mem_support)
      have hne35 : fs2.t₁ ≠ fs3.t₁ :=
        fun h ↦ hnot_in_2 ((congrArg (fun t ↦ ⟨e, t⟩ ∈ fs2.q_mid.support) h).mp
          fs2.q_mid.start_mem_support)
      have hne45 : fs2.t₂ ≠ fs3.t₁ :=
        fun h ↦ hnot_in_2 ((congrArg (fun t ↦ ⟨e, t⟩ ∈ fs2.q_mid.support) h).mp
          fs2.q_mid.end_mem_support)
      exact five_distinct_terminals_absurd
        fs1.ht1_term fs1.ht2_term fs2.ht1_term fs2.ht2_term fs3.ht1_term
        fs1.ht_ne hne13 hne14 hne15 hne23 hne24 hne25 fs2.ht_ne hne35 hne45
    have hcov_two : ∀ v : XVertex (C e).Vertex,
        v ∈ fs1.q_x.support ∨ v ∈ fs2.q_x.support := by
      intro v
      rcases (mem_fiberSplit_support_iff fs1 v).mp (hcov v) with hv1 | hvrem
      · exact Or.inl hv1
      · rcases (mem_fiberSplit_support_iff fs2 v).mp hvrem with hv2 | hvrem2
        · exact Or.inr hv2
        · exact False.elim (hrem2_no ⟨v, hvrem2⟩)
    have hset := four_distinct_terminals_set fs1.ht1_term fs1.ht2_term fs2.ht1_term fs2.ht2_term
      fs1.ht_ne hne13 hne14 hne23 hne24 fs2.ht_ne
    exact False.elim (xGraph_not_hasDisjointTwoPathCover_terminals (C e) hset
      ⟨fs1.q_x, fs2.q_x, fs1.hq_x_path, fs2.hq_x_path, hdisj12, hcov_two⟩)
  · have hcov_q : ∀ v : XVertex (C e).Vertex, v ∈ fs1.q_x.support := by
      intro v
      rcases (mem_fiberSplit_support_iff fs1 v).mp (hcov v) with hv | hv
      · exact hv
      · exact False.elim (hrem1 ⟨v, hv⟩)
    have hham : HasHamPathBetween (xGraph (C e)) fs1.t₁ fs1.t₂ :=
      ⟨fs1.q_x, fs1.hq_x_path, hcov_q⟩
    have hcases := (xGraph_hasHamPathBetween_terminals_iff hCe
      fs1.ht1_term fs1.ht2_term fs1.ht_ne).mp hham
    have hrem_no_edge : ∀ (t : XVertex (C e).Vertex) (z : Σ e' : Fin 5, XVertex (C e').Vertex),
        s(⟨e, t⟩, z) ∉ fs1.p_rem.edges := by
      intro t z hmem
      exact hrem1 ⟨t, (mem_support_of_mem_edges hmem).1⟩
    have hedge_iff : ∀ {t : XVertex (C e).Vertex} {z : Σ e' : Fin 5, XVertex (C e').Vertex},
        z.1 ≠ e →
        (s(⟨e, t⟩, z) ∈ w.edges ↔
          s(⟨e, t⟩, z) = s(fs1.u, ⟨e, fs1.t₁⟩) ∨ s(⟨e, t⟩, z) = s(⟨e, fs1.t₂⟩, fs1.v)) := by
      intro t z hz
      rw [mem_fiberSplit_edges_iff fs1 hz]
      exact ⟨fun h ↦ h.imp_right fun h' ↦ h'.resolve_right (hrem_no_edge t z),
        fun h ↦ h.imp_right Or.inl⟩
    have hcL_iff :
        s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) ∈ w.edges ↔
        s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) =
          s(fs1.u, ⟨e, fs1.t₁⟩) ∨
        s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) =
          s(⟨e, fs1.t₂⟩, fs1.v) :=
      hedge_iff (petersenOut_fst_ne (e, false))
    have hcR_iff : s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) ∈ w.edges ↔
        s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) =
          s(fs1.u, ⟨e, fs1.t₁⟩) ∨
        s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) =
          s(⟨e, fs1.t₂⟩, fs1.v) :=
      hedge_iff (petersenOut_fst_ne (e, true))
    have hdL_iff :
        s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) ∈ w.edges ↔
        s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) =
          s(fs1.u, ⟨e, fs1.t₁⟩) ∨
        s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) =
          s(⟨e, fs1.t₂⟩, fs1.v) :=
      hedge_iff (petersenIn_fst_ne (e, false))
    have hdR_iff : s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) ∈ w.edges ↔
        s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) =
          s(fs1.u, ⟨e, fs1.t₁⟩) ∨
        s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) =
          s(⟨e, fs1.t₂⟩, fs1.v) :=
      hedge_iff (petersenIn_fst_ne (e, true))
    have hin_adj : petersenAttachAdj C ⟨e, fs1.t₁⟩ fs1.u :=
      petersenAttachAdj_of_adj_fst_ne fs1.h_in.symm fs1.hu_ne
    have hout_adj : petersenAttachAdj C ⟨e, fs1.t₂⟩ fs1.v :=
      petersenAttachAdj_of_adj_fst_ne fs1.h_out fs1.hv_ne
    rcases hcases with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · rw [ht1] at hin_adj
      rw [ht2] at hout_adj
      have hu_eq : fs1.u = petersenTermD C (petersenOut (e, false)) :=
        petersenAttachAdj_petersenTermC.mp hin_adj
      have hv_eq : fs1.v = petersenTermC C (petersenIn (e, true)) :=
        petersenAttachAdj_petersenTermD.mp hout_adj
      left
      refine ⟨hcL_iff.mpr (Or.inl ?_), hdR_iff.mpr (Or.inr ?_), ?_, ?_⟩
      · rw [petersenTermC_false, ht1, hu_eq, Sym2.eq_swap]
      · rw [petersenTermD_true, ht2, hv_eq]
      · intro h
        rcases hcR_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermC_true, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermCR (C e) (eq_of_heq h1.2).symm
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermC_true, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCR_ne_xTermDR (C e) (eq_of_heq h1.2)
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
      · intro h
        rcases hdL_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermD_false, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermDL (C e) (eq_of_heq h1.2).symm
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermD_false, ht2, Sigma.mk.inj_iff] at h1
            exact xTermDL_ne_xTermDR (C e) (eq_of_heq h1.2)
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
    · rw [ht1] at hin_adj
      rw [ht2] at hout_adj
      have hu_eq : fs1.u = petersenTermC C (petersenIn (e, true)) :=
        petersenAttachAdj_petersenTermD.mp hin_adj
      have hv_eq : fs1.v = petersenTermD C (petersenOut (e, false)) :=
        petersenAttachAdj_petersenTermC.mp hout_adj
      left
      refine ⟨hcL_iff.mpr (Or.inr ?_), hdR_iff.mpr (Or.inl ?_), ?_, ?_⟩
      · rw [petersenTermC_false, ht2, hv_eq]
      · rw [petersenTermD_true, ht1, hu_eq, Sym2.eq_swap]
      · intro h
        rcases hcR_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermC_true, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCR_ne_xTermDR (C e) (eq_of_heq h1.2)
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermC_true, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermCR (C e) (eq_of_heq h1.2).symm
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
      · intro h
        rcases hdL_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermD_false, ht1, Sigma.mk.inj_iff] at h1
            exact xTermDL_ne_xTermDR (C e) (eq_of_heq h1.2)
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermD_false, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermDL (C e) (eq_of_heq h1.2).symm
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
    · rw [ht1] at hin_adj
      rw [ht2] at hout_adj
      have hu_eq : fs1.u = petersenTermD C (petersenOut (e, true)) :=
        petersenAttachAdj_petersenTermC.mp hin_adj
      have hv_eq : fs1.v = petersenTermC C (petersenIn (e, false)) :=
        petersenAttachAdj_petersenTermD.mp hout_adj
      right
      refine ⟨hcR_iff.mpr (Or.inl ?_), hdL_iff.mpr (Or.inr ?_), ?_, ?_⟩
      · rw [petersenTermC_true, ht1, hu_eq, Sym2.eq_swap]
      · rw [petersenTermD_false, ht2, hv_eq]
      · intro h
        rcases hcL_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermC_false, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermCR (C e) (eq_of_heq h1.2)
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermC_false, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermDL (C e) (eq_of_heq h1.2)
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
      · intro h
        rcases hdR_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermD_true, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCR_ne_xTermDR (C e) (eq_of_heq h1.2).symm
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermD_true, ht2, Sigma.mk.inj_iff] at h1
            exact xTermDL_ne_xTermDR (C e) (eq_of_heq h1.2).symm
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
    · rw [ht1] at hin_adj
      rw [ht2] at hout_adj
      have hu_eq : fs1.u = petersenTermC C (petersenIn (e, false)) :=
        petersenAttachAdj_petersenTermD.mp hin_adj
      have hv_eq : fs1.v = petersenTermD C (petersenOut (e, true)) :=
        petersenAttachAdj_petersenTermC.mp hout_adj
      right
      refine ⟨hcR_iff.mpr (Or.inr ?_), hdL_iff.mpr (Or.inl ?_), ?_, ?_⟩
      · rw [petersenTermC_true, ht2, hv_eq]
      · rw [petersenTermD_false, ht1, hu_eq, Sym2.eq_swap]
      · intro h
        rcases hcL_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermC_false, ht1, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermDL (C e) (eq_of_heq h1.2)
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermC_false, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCL_ne_xTermCR (C e) (eq_of_heq h1.2)
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm
      · intro h
        rcases hdR_iff.mp h with heq | heq <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact fs1.hu_ne (congrArg Sigma.fst h1).symm
          · rw [petersenTermD_true, ht1, Sigma.mk.inj_iff] at h1
            exact xTermDL_ne_xTermDR (C e) (eq_of_heq h1.2).symm
        · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [petersenTermD_true, ht2, Sigma.mk.inj_iff] at h1
            exact xTermCR_ne_xTermDR (C e) (eq_of_heq h1.2).symm
          · exact fs1.hv_ne (congrArg Sigma.fst h1).symm

/-- Theorem 6 (`thm:main`, non-traceability): `petersenUnionGraph C` has no Hamiltonian path
whenever all five center graphs are admissible. -/
theorem not_isTraceable_petersenUnionGraph {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) : ¬ IsTraceable (petersenUnionGraph C) := by
  classical
  rintro ⟨a, b, p, hp, hcov⟩
  let M₀ : Finset (Fin 5) := Finset.univ.filter (fun e ↦ a.1 ≠ e ∧ b.1 ≠ e)
  have hM₀_card : 3 ≤ M₀.card := by
    have hcomp : M₀ᶜ ⊆ {a.1, b.1} := by
      intro e he
      simp only [M₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_not] at he
      by_cases hae : a.1 = e
      · exact Finset.mem_insert.mpr (Or.inl hae.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (he hae).symm))
    have hle : M₀ᶜ.card ≤ 2 := (Finset.card_le_card hcomp).trans Finset.card_le_two
    have hadd : M₀.card + M₀ᶜ.card = 5 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hdich (e : Fin 5) (he : e ∈ M₀) :
      (s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) ∈ p.edges ∧
       s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) ∈ p.edges ∧
       s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) ∉ p.edges ∧
       s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) ∉ p.edges) ∨
      (s(petersenTermC C (e, true), petersenTermD C (petersenOut (e, true))) ∈ p.edges ∧
       s(petersenTermD C (e, false), petersenTermC C (petersenIn (e, false))) ∈ p.edges ∧
       s(petersenTermC C (e, false), petersenTermD C (petersenOut (e, false))) ∉ p.edges ∧
       s(petersenTermD C (e, true), petersenTermC C (petersenIn (e, true))) ∉ p.edges) := by
    simp only [M₀, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact fiber_edge_dichotomy e (hC e) p hp he.1 he.2 (fun v ↦ hcov ⟨e, v⟩)
  have hxor (w : Fin 5 × Bool) (hw : w.1 ∈ M₀) :
      s(petersenTermC C w, petersenTermD C (petersenOut w)) ∈ p.edges ↔
        s(petersenTermD C w, petersenTermC C (petersenIn w)) ∉ p.edges := by
    rcases w with ⟨e, bw⟩
    rcases hdich e hw with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> cases bw
    · exact ⟨fun _ ↦ h4, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ False.elim (h3 h), fun h ↦ False.elim (h h2)⟩
    · exact ⟨fun h ↦ False.elim (h3 h), fun h ↦ False.elim (h h2)⟩
    · exact ⟨fun _ ↦ h4, fun _ ↦ h1⟩
  let col : {x : Fin 5 × Bool | x.1 ∈ M₀} → Fin 2 :=
    fun x ↦ if s(petersenTermC C x.1, petersenTermD C (petersenOut x.1)) ∈ p.edges then 0 else 1
  have hvalid : ∀ {u v : {x : Fin 5 × Bool | x.1 ∈ M₀}},
      (petersenGraph.induce {x : Fin 5 × Bool | x.1 ∈ M₀}).Adj u v → col u ≠ col v := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    rw [comap_adj, Function.Embedding.coe_subtype] at hadj
    rw [petersenGraph_adj_iff] at hadj
    dsimp only [col]
    rcases hadj with rfl | rfl | rfl
    · rcases u with ⟨e, bu⟩
      rcases hdich e hu with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;> cases bu
      · simp only [Bool.not_false, h1, h3, ↓reduceIte, ne_eq, Fin.zero_ne_one, not_false_eq_true]
      · simp only [Bool.not_true, h1, h3, ↓reduceIte, ne_eq, Fin.zero_ne_one.symm,
          not_false_eq_true]
      · simp only [Bool.not_false, h1, h3, ↓reduceIte, ne_eq, Fin.zero_ne_one.symm,
          not_false_eq_true]
      · simp only [Bool.not_true, h1, h3, ↓reduceIte, ne_eq, Fin.zero_ne_one, not_false_eq_true]
    · have hswap :
          s(petersenTermD C (petersenOut u), petersenTermC C (petersenIn (petersenOut u))) =
          s(petersenTermC C u, petersenTermD C (petersenOut u)) := by
        rw [petersenOut_in, Sym2.eq_swap]
      by_cases hc : s(petersenTermC C u, petersenTermD C (petersenOut u)) ∈ p.edges
      · have hnot : s(petersenTermC C (petersenOut u),
            petersenTermD C (petersenOut (petersenOut u))) ∉ p.edges := by
          rw [hxor (petersenOut u) hv, hswap]
          exact not_not.mpr hc
        simp only [hc, hnot, ↓reduceIte, ne_eq, Fin.zero_ne_one, not_false_eq_true]
      · have hyes : s(petersenTermC C (petersenOut u),
            petersenTermD C (petersenOut (petersenOut u))) ∈ p.edges := by
          rw [hxor (petersenOut u) hv, hswap]
          exact hc
        simp only [hc, hyes, ↓reduceIte, ne_eq, Fin.zero_ne_one.symm, not_false_eq_true]
    · by_cases hc : s(petersenTermC C u, petersenTermD C (petersenOut u)) ∈ p.edges
      · have hin : s(petersenTermD C u, petersenTermC C (petersenIn u)) ∉ p.edges :=
          (hxor u hu).mp hc
        simp only [petersenIn_out, Sym2.eq_swap] at hin ⊢
        simp only [hc, hin, ↓reduceIte, ne_eq, Fin.zero_ne_one, not_false_eq_true]
      · have hin : s(petersenTermD C u, petersenTermC C (petersenIn u)) ∈ p.edges := by
          by_contra hnot
          exact hc ((hxor u hu).mpr hnot)
        simp only [petersenIn_out, Sym2.eq_swap] at hin ⊢
        simp only [hc, hin, ↓reduceIte, ne_eq, Fin.zero_ne_one.symm, not_false_eq_true]
  exact petersen_three_matching_not_isBipartite hM₀_card ⟨Coloring.mk col hvalid⟩

end NonTraceability

section DeletionTraceability

private lemma fiberWalkOfX {C : Fin 5 → CenterGraph.{u}} (e : Fin 5)
    {a b : XVertex (C e).Vertex} (p : (xGraph (C e)).Walk a b) (hp : p.IsPath) :
    ∃ q : (petersenUnionGraph C).Walk ⟨e, a⟩ ⟨e, b⟩,
      q.IsPath ∧ (∀ z ∈ q.support, z.1 = e) ∧
        ∀ v : XVertex (C e).Vertex, ⟨e, v⟩ ∈ q.support ↔ v ∈ p.support := by
  let f : xGraph (C e) →g petersenUnionGraph C :=
    { toFun := fun v ↦ ⟨e, v⟩
      map_rel' := fun h ↦ (petersenUnionGraph_adj_same C e _ _).mpr h }
  have hf_inj : Function.Injective f := fun _ _ h ↦ by cases h; rfl
  refine ⟨p.map f, hp.map hf_inj, fun z hz ↦ ?_, fun v ↦ ?_⟩
  · rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, _, rfl⟩
    rfl
  · rw [Walk.support_map, List.mem_map]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ hf_inj heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

private lemma fiberInduceWalkOfX {C : Fin 5 → CenterGraph.{u}} (k : Fin 5)
    {z₂ a b : XVertex (C k).Vertex}
    (ha : a ≠ z₂) (hb : b ≠ z₂)
    (h : HasHamPathBetween ((xGraph (C k)).induce {v | v ≠ z₂}) ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ q : (petersenUnionGraph C).Walk ⟨k, a⟩ ⟨k, b⟩,
      q.IsPath ∧ ⟨k, z₂⟩ ∉ q.support ∧ (∀ z ∈ q.support, z.1 = k) ∧
        ∀ v : XVertex (C k).Vertex, v ≠ z₂ → ⟨k, v⟩ ∈ q.support := by
  obtain ⟨p, hp, hsupp⟩ := h.exists_path_induce
  obtain ⟨q, hq, hqin, hqiff⟩ := fiberWalkOfX k p hp
  refine ⟨q, hq, ?_, hqin, fun v hv ↦ (hqiff v).mpr ((hsupp v).mpr hv)⟩
  intro hmem
  exact absurd ((hsupp z₂).mp ((hqiff z₂).mp hmem)) (fun hn ↦ hn rfl)

private lemma disjoint_fiber_lists {C : Fin 5 → CenterGraph.{u}} {e₁ e₂ : Fin 5} (hne : e₁ ≠ e₂)
    {l₁ l₂ : List (Σ e : Fin 5, XVertex (C e).Vertex)}
    (h₁ : ∀ z ∈ l₁, z.1 = e₁) (h₂ : ∀ z ∈ l₂, z.1 = e₂) :
    l₁.Disjoint l₂ :=
  List.disjoint_left.mpr fun z hz1 hz2 ↦ hne ((h₁ z hz1).symm.trans (h₂ z hz2))

private lemma traceable_induce_of_five_fibers {C : Fin 5 → CenterGraph.{u}}
    {k e₁ e₂ e₃ e₅ : Fin 5} {z₂ : XVertex (C k).Vertex}
    (he : ∀ e : Fin 5, e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = k ∨ e = e₅)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ k) (h15 : e₁ ≠ e₅)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ k) (h25 : e₂ ≠ e₅)
    (h34 : e₃ ≠ k) (h35 : e₃ ≠ e₅) (h45 : k ≠ e₅)
    {s₁ t₁ : XVertex (C e₁).Vertex} (hp₁ : HasHamPathBetween (xGraph (C e₁)) s₁ t₁)
    {s₂ t₂ : XVertex (C e₂).Vertex} (hp₂ : HasHamPathBetween (xGraph (C e₂)) s₂ t₂)
    {s₃ t₃ : XVertex (C e₃).Vertex} (hp₃ : HasHamPathBetween (xGraph (C e₃)) s₃ t₃)
    {s₄ t₄ : XVertex (C k).Vertex} (hs₄ : s₄ ≠ z₂) (ht₄ : t₄ ≠ z₂)
    (hp₄ : HasHamPathBetween ((xGraph (C k)).induce {v | v ≠ z₂}) ⟨s₄, hs₄⟩ ⟨t₄, ht₄⟩)
    {s₅ t₅ : XVertex (C e₅).Vertex} (hp₅ : HasHamPathBetween (xGraph (C e₅)) s₅ t₅)
    (hadj₁ : (petersenUnionGraph C).Adj ⟨e₁, t₁⟩ ⟨e₂, s₂⟩)
    (hadj₂ : (petersenUnionGraph C).Adj ⟨e₂, t₂⟩ ⟨e₃, s₃⟩)
    (hadj₃ : (petersenUnionGraph C).Adj ⟨e₃, t₃⟩ ⟨k, s₄⟩)
    (hadj₄ : (petersenUnionGraph C).Adj ⟨k, t₄⟩ ⟨e₅, s₅⟩) :
    IsTraceable ((petersenUnionGraph C).induce {v | v ≠ ⟨k, z₂⟩}) := by
  obtain ⟨p₁, hp1, hcov1⟩ := hp₁
  obtain ⟨p₂, hp2, hcov2⟩ := hp₂
  obtain ⟨p₃, hp3, hcov3⟩ := hp₃
  obtain ⟨p₅, hp5, hcov5⟩ := hp₅
  obtain ⟨q₁, hq1, hq1in, hq1iff⟩ := fiberWalkOfX e₁ p₁ hp1
  obtain ⟨q₂, hq2, hq2in, hq2iff⟩ := fiberWalkOfX e₂ p₂ hp2
  obtain ⟨q₃, hq3, hq3in, hq3iff⟩ := fiberWalkOfX e₃ p₃ hp3
  obtain ⟨q₄, hq4, hq4no, hq4in, hq4cov⟩ := fiberInduceWalkOfX k hs₄ ht₄ hp₄
  obtain ⟨q₅, hq5, hq5in, hq5iff⟩ := fiberWalkOfX e₅ p₅ hp5
  let q45 := q₄.append (.cons hadj₄ q₅)
  have hq45_path : q45.IsPath :=
    (Walk.isPath_append_cons q₄ q₅ hadj₄).mpr
      ⟨hq4, hq5, disjoint_fiber_lists h45 hq4in hq5in⟩
  have hq45_in : ∀ z ∈ q45.support, z.1 = k ∨ z.1 = e₅ := by
    intro z hz
    rw [Walk.support_append_cons, List.mem_append] at hz
    rcases hz with hz | hz
    · exact Or.inl (hq4in z hz)
    · exact Or.inr (hq5in z hz)
  let q345 := q₃.append (.cons hadj₃ q45)
  have hq345_path : q345.IsPath := by
    refine (Walk.isPath_append_cons q₃ q45 hadj₃).mpr ⟨hq3, hq45_path, ?_⟩
    refine List.disjoint_left.mpr fun z hz3 hz45 ↦ ?_
    have hz3e := hq3in z hz3
    rcases hq45_in z hz45 with hz4e | hz5e
    · exact h34 (hz3e.symm.trans hz4e)
    · exact h35 (hz3e.symm.trans hz5e)
  have hq345_in : ∀ z ∈ q345.support, z.1 = e₃ ∨ z.1 = k ∨ z.1 = e₅ := by
    intro z hz
    rw [Walk.support_append_cons, List.mem_append] at hz
    rcases hz with hz | hz
    · exact Or.inl (hq3in z hz)
    · exact Or.inr (hq45_in z hz)
  let q2345 := q₂.append (.cons hadj₂ q345)
  have hq2345_path : q2345.IsPath := by
    refine (Walk.isPath_append_cons q₂ q345 hadj₂).mpr ⟨hq2, hq345_path, ?_⟩
    refine List.disjoint_left.mpr fun z hz2 hz345 ↦ ?_
    have hz2e := hq2in z hz2
    rcases hq345_in z hz345 with hz3e | hz4e | hz5e
    · exact h23 (hz2e.symm.trans hz3e)
    · exact h24 (hz2e.symm.trans hz4e)
    · exact h25 (hz2e.symm.trans hz5e)
  have hq2345_in : ∀ z ∈ q2345.support, z.1 = e₂ ∨ z.1 = e₃ ∨ z.1 = k ∨ z.1 = e₅ := by
    intro z hz
    rw [Walk.support_append_cons, List.mem_append] at hz
    rcases hz with hz | hz
    · exact Or.inl (hq2in z hz)
    · exact Or.inr (hq345_in z hz)
  let q := q₁.append (.cons hadj₁ q2345)
  have hq_path : q.IsPath := by
    refine (Walk.isPath_append_cons q₁ q2345 hadj₁).mpr ⟨hq1, hq2345_path, ?_⟩
    refine List.disjoint_left.mpr fun z hz1 hz2345 ↦ ?_
    have hz1e := hq1in z hz1
    rcases hq2345_in z hz2345 with hz2e | hz3e | hz4e | hz5e
    · exact h12 (hz1e.symm.trans hz2e)
    · exact h13 (hz1e.symm.trans hz3e)
    · exact h14 (hz1e.symm.trans hz4e)
    · exact h15 (hz1e.symm.trans hz5e)
  have hq_supp : ∀ x, x ∈ q.support ↔
      x ∈ q₁.support ∨ x ∈ q₂.support ∨ x ∈ q₃.support ∨ x ∈ q₄.support ∨ x ∈ q₅.support := by
    intro x
    simp only [q, q2345, q345, q45, Walk.support_append_cons, List.mem_append]
  have hq_no : ⟨k, z₂⟩ ∉ q.support := by
    intro hmem
    rcases (hq_supp ⟨k, z₂⟩).mp hmem with h1 | h2 | h3 | h4 | h5
    · exact h14 (hq1in _ h1).symm
    · exact h24 (hq2in _ h2).symm
    · exact h34 (hq3in _ h3).symm
    · exact hq4no h4
    · exact h45 (hq5in _ h5)
  have hq_cov : ∀ v : Σ e : Fin 5, XVertex (C e).Vertex, v ≠ ⟨k, z₂⟩ → v ∈ q.support := by
    rintro ⟨e, v⟩ hne
    rcases he e with rfl | rfl | rfl | rfl | rfl
    · exact (hq_supp _).mpr (Or.inl ((hq1iff v).mpr (hcov1 v)))
    · exact (hq_supp _).mpr (Or.inr (Or.inl ((hq2iff v).mpr (hcov2 v))))
    · exact (hq_supp _).mpr (Or.inr (Or.inr (Or.inl ((hq3iff v).mpr (hcov3 v)))))
    · have hv : v ≠ z₂ := fun hv ↦ hne (by rw [hv])
      exact (hq_supp _).mpr (Or.inr (Or.inr (Or.inr (Or.inl (hq4cov v hv)))))
    · exact (hq_supp _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ((hq5iff v).mpr (hcov5 v))))))
  exact IsTraceable.induce_ne_of_walk hq_path hq_no hq_cov

/-- Theorem 6 (`thm:main`, single-vertex deletion traceability): for any vertex `z` of
`petersenUnionGraph C`, deleting `z` yields a traceable graph whenever all five center graphs are
admissible. -/
theorem induce_ne_isTraceable_petersenUnionGraph {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) (z : Σ e : Fin 5, XVertex (C e).Vertex) :
    IsTraceable ((petersenUnionGraph C).induce {v | v ≠ z}) := by
  rcases z with ⟨k, z₂⟩
  have hk_all (e : Fin 5) :
      e = k + 3 ∨ e = k + 1 ∨ e = k + 2 ∨ e = k ∨ e = k + 4 := by
    fin_cases k <;> fin_cases e <;> decide
  have hk_all' (e : Fin 5) :
      e = k + 2 ∨ e = k + 4 ∨ e = k + 3 ∨ e = k ∨ e = k + 1 := by
    rcases hk_all e with h | h | h | h | h <;> simp [h]
  have hne12 : k + 3 ≠ k + 1 := by fin_cases k <;> decide
  have hne13 : k + 3 ≠ k + 2 := by fin_cases k <;> decide
  have hne14 : k + 3 ≠ k := by fin_cases k <;> decide
  have hne15 : k + 3 ≠ k + 4 := by fin_cases k <;> decide
  have hne23 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hne24 : k + 1 ≠ k := by fin_cases k <;> decide
  have hne25 : k + 1 ≠ k + 4 := by fin_cases k <;> decide
  have hne34 : k + 2 ≠ k := by fin_cases k <;> decide
  have hne35 : k + 2 ≠ k + 4 := by fin_cases k <;> decide
  have hne45 : k ≠ k + 4 := by fin_cases k <;> decide
  by_cases hzA : z₂ ∈ xPartA (C k)
  · have hdL : xTermDL ≠ z₂ := fun h ↦ xTermDL_notMem_xPartA (C k) (h ▸ hzA)
    have hdR : xTermDR ≠ z₂ := fun h ↦ xTermDR_notMem_xPartA (C k) (h ▸ hzA)
    have hadj₁ : (petersenUnionGraph C).Adj ⟨k + 3, xTermCR⟩ ⟨k + 1, xTermDR⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k + 3, true)
      have hout : petersenOut (k + 3, true) = (k + 1, true) := by
        simp only [petersenOut_true, add_assoc]
        fin_cases k <;> decide
      rwa [petersenTermC_true, hout, petersenTermD_true] at h
    have hadj₂ : (petersenUnionGraph C).Adj ⟨k + 1, xTermCL⟩ ⟨k + 2, xTermDL⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k + 1, false)
      have hout : petersenOut (k + 1, false) = (k + 2, false) := by
        simp only [petersenOut_false, add_assoc]
        fin_cases k <;> decide
      rwa [petersenTermC_false, hout, petersenTermD_false] at h
    have hadj₃ : (petersenUnionGraph C).Adj ⟨k + 2, xTermCR⟩ ⟨k, xTermDR⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k + 2, true)
      have hout : petersenOut (k + 2, true) = (k, true) := by
        simp only [petersenOut_true, add_assoc]
        fin_cases k <;> decide
      rwa [petersenTermC_true, hout, petersenTermD_true] at h
    have hadj₄ : (petersenUnionGraph C).Adj ⟨k, xTermDL⟩ ⟨k + 4, xTermCL⟩ := by
      have h := petersenUnionGraph_adj_petersenIn C (k, false)
      have hin : petersenIn (k, false) = (k + 4, false) := rfl
      rwa [petersenTermD_false, hin, petersenTermC_false] at h
    exact traceable_induce_of_five_fibers hk_all
      hne12 hne13 hne14 hne15 hne23 hne24 hne25 hne34 hne35 hne45
      (xGraph_hasHamPathBetween_cR_dL (hC (k + 3))).symm
      (xGraph_hasHamPathBetween_cL_dR (hC (k + 1))).symm
      (xGraph_hasHamPathBetween_cR_dL (hC (k + 2))).symm
      hdR hdL (xGraph_induce_ne_hasHamPathBetween_dL_dR (hC k) hzA).symm
      (xGraph_hasHamPathBetween_cL_dR (hC (k + 4)))
      hadj₁ hadj₂ hadj₃ hadj₄
  · have hzB : z₂ ∈ xPartB (C k) := by
      have hu : z₂ ∈ xPartA (C k) ∪ xPartB (C k) := by
        rw [xPartA_union_xPartB (hC k)]
        trivial
      exact hu.resolve_left hzA
    have hcL : xTermCL ≠ z₂ := fun h ↦ xTermCL_notMem_xPartB (C k) (h ▸ hzB)
    have hcR : xTermCR ≠ z₂ := fun h ↦ xTermCR_notMem_xPartB (C k) (h ▸ hzB)
    have hadj₁ : (petersenUnionGraph C).Adj ⟨k + 2, xTermDR⟩ ⟨k + 4, xTermCR⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k + 4, true)
      have hout : petersenOut (k + 4, true) = (k + 2, true) := by
        simp only [petersenOut_true, add_assoc]
        fin_cases k <;> decide
      rw [petersenTermC_true, hout, petersenTermD_true] at h
      exact h.symm
    have hadj₂ : (petersenUnionGraph C).Adj ⟨k + 4, xTermDL⟩ ⟨k + 3, xTermCL⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k + 3, false)
      have hout : petersenOut (k + 3, false) = (k + 4, false) := by
        simp only [petersenOut_false, add_assoc]
        fin_cases k <;> decide
      rw [petersenTermC_false, hout, petersenTermD_false] at h
      exact h.symm
    have hadj₃ : (petersenUnionGraph C).Adj ⟨k + 3, xTermDR⟩ ⟨k, xTermCR⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k, true)
      have hout : petersenOut (k, true) = (k + 3, true) := rfl
      rw [petersenTermC_true, hout, petersenTermD_true] at h
      exact h.symm
    have hadj₄ : (petersenUnionGraph C).Adj ⟨k, xTermCL⟩ ⟨k + 1, xTermDL⟩ := by
      have h := petersenUnionGraph_adj_petersenOut C (k, false)
      have hout : petersenOut (k, false) = (k + 1, false) := rfl
      rwa [petersenTermC_false, hout, petersenTermD_false] at h
    exact traceable_induce_of_five_fibers hk_all'
      hne35 hne13.symm hne34 hne23.symm hne15.symm hne45.symm hne25.symm hne14 hne12 hne24.symm
      (xGraph_hasHamPathBetween_cL_dR (hC (k + 2)))
      (xGraph_hasHamPathBetween_cR_dL (hC (k + 4)))
      (xGraph_hasHamPathBetween_cL_dR (hC (k + 3)))
      hcR hcL (xGraph_induce_ne_hasHamPathBetween_cL_cR (hC k) hzB).symm
      (xGraph_hasHamPathBetween_cR_dL (hC (k + 1))).symm
      hadj₁ hadj₂ hadj₃ hadj₄

private lemma finite_xVertex {V : Type u} (h : Finite V) : Finite (XVertex V) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Finite.of_fintype (XVertex V)

/-- Theorem 6 (`thm:main`): for any five admissible center graphs `C : Fin 5 → CenterGraph`, the
graph `petersenUnionGraph C` is hypotraceable (and bipartite by
`isBipartite_petersenUnionGraph`). -/
theorem isHypotraceable_petersenUnionGraph {C : Fin 5 → CenterGraph.{u}}
    (hC : ∀ e, (C e).IsAdmissible) : IsHypotraceable (petersenUnionGraph C) := by
  refine ⟨?_, not_isTraceable_petersenUnionGraph hC, induce_ne_isTraceable_petersenUnionGraph hC⟩
  have hfin_x : ∀ e : Fin 5, Finite (XVertex (C e).Vertex) := fun e ↦ finite_xVertex (hC e).finite
  have hfin : Finite (Σ e : Fin 5, XVertex (C e).Vertex) :=
    @Finite.instSigma _ _ inferInstance hfin_x
  have hinj :
      Function.Injective (fun e : Fin 5 ↦ (⟨e, xTermCL⟩ : Σ e : Fin 5, XVertex (C e).Vertex)) :=
    fun _ _ h ↦ congrArg Sigma.fst h
  have hle : Nat.card (Fin 5) ≤ Nat.card (Σ e : Fin 5, XVertex (C e).Vertex) :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at hle
  omega

end DeletionTraceability

end Papers.arxiv_2611_23018
