module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2611_23018.GadgetXBasic

/-!
# Lemma 4 for the Combined Gadget X(S)

This module proves all three parts of Lemma 4 (`lem:X`) for the combined gadget $X(S)$ defined in
`Papers.arxiv_2611_23018.GadgetXBasic`: characterization of Hamiltonian paths between the four
terminals $\{c_L, d_L, c_R, d_R\}$, nonexistence of a vertex-disjoint two-path cover with those
four endpoints, and existence of Hamiltonian paths in single-vertex deletions $X(S) - z$.

## Main declarations

* `Papers.arxiv_2611_23018.xGraph_hasHamPathBetween_cL_dR`,
  `Papers.arxiv_2611_23018.xGraph_hasHamPathBetween_cR_dL`,
  `Papers.arxiv_2611_23018.xGraph_not_hasHamPathBetween_cL_dL`,
  `Papers.arxiv_2611_23018.xGraph_not_hasHamPathBetween_cR_dR`,
  `Papers.arxiv_2611_23018.xGraph_not_hasHamPathBetween_cL_cR`,
  `Papers.arxiv_2611_23018.xGraph_not_hasHamPathBetween_dL_dR`,
  `Papers.arxiv_2611_23018.xGraph_hasHamPathBetween_terminals_iff`: Lemma 4(i) characterization of
  Hamiltonian paths between terminals of $X(S)$.
* `Papers.arxiv_2611_23018.xGraph_not_hasDisjointTwoPathCover_terminals`: Lemma 4(ii) impossibility
  of a vertex-disjoint two-path cover with all four terminals as endpoints.
* `Papers.arxiv_2611_23018.xGraph_induce_ne_hasHamPathBetween_dL_dR`,
  `Papers.arxiv_2611_23018.xGraph_induce_ne_hasHamPathBetween_cL_cR`: Lemma 4(iii) single-vertex
  deletion Hamiltonian paths in $X(S) - z$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2611.23018v1`, Section 2.2):

* Lemma 4 (`lem:X`) part (i): `xGraph_hasHamPathBetween_cL_dR`,
  `xGraph_hasHamPathBetween_cR_dL`, `xGraph_not_hasHamPathBetween_cL_dL`,
  `xGraph_not_hasHamPathBetween_cR_dR`, `xGraph_hasHamPathBetween_terminals_iff`.
* Lemma 4 (`lem:X`) part (ii): `xGraph_not_hasDisjointTwoPathCover_terminals`.
* Lemma 4 (`lem:X`) part (iii): `xGraph_induce_ne_hasHamPathBetween_dL_dR`,
  `xGraph_induce_ne_hasHamPathBetween_cL_cR`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

universe u

section LemmaXWalkHelpers

private def leftHom (C : CenterGraph.{u}) : graphD →g xGraph C where
  toFun := .left
  map_rel' h := (xGraph_adj_left_left C _ _).mpr h

private def rightHom (C : CenterGraph.{u}) : graphD →g xGraph C where
  toFun := .right
  map_rel' h := (xGraph_adj_right_right C _ _).mpr h

private def centerHom {V : Type u} (S : SimpleGraph V) (U W : Set V) (xL xR yL yR : V) :
    S →g xGraph (.nonempty S U W xL xR yL yR) where
  toFun := .center
  map_rel' h := (xGraph_nonempty_adj_center_center S U W xL xR yL yR _ _).mpr h

private def leftInduceHom (C : CenterGraph.{u}) (z : BlockDVertex) :
    graphD.induce {v | v ≠ z} →g xGraph C where
  toFun v := .left v.1
  map_rel' h := (xGraph_adj_left_left C _ _).mpr h

private def rightInduceHom (C : CenterGraph.{u}) (z : BlockDVertex) :
    graphD.induce {v | v ≠ z} →g xGraph C where
  toFun v := .right v.1
  map_rel' h := (xGraph_adj_right_right C _ _).mpr h

private def centerInduceHom {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR z : V) :
    S.induce {v | v ≠ z} →g xGraph (.nonempty S U W xL xR yL yR) where
  toFun v := .center v.1
  map_rel' h := (xGraph_nonempty_adj_center_center S U W xL xR yL yR _ _).mpr h

private lemma leftHom_inj (C : CenterGraph.{u}) : Function.Injective (leftHom C) :=
  fun _ _ h ↦ by injection h

private lemma rightHom_inj (C : CenterGraph.{u}) : Function.Injective (rightHom C) :=
  fun _ _ h ↦ by injection h

private lemma centerHom_inj {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) : Function.Injective (centerHom S U W xL xR yL yR) :=
  fun _ _ h ↦ by injection h

private lemma leftInduceHom_inj (C : CenterGraph.{u}) (z : BlockDVertex) :
    Function.Injective (leftInduceHom C z) :=
  fun _ _ h ↦ Subtype.ext (by injection h)

private lemma rightInduceHom_inj (C : CenterGraph.{u}) (z : BlockDVertex) :
    Function.Injective (rightInduceHom C z) :=
  fun _ _ h ↦ Subtype.ext (by injection h)

private lemma centerInduceHom_inj {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR z : V) :
    Function.Injective (centerInduceHom S U W xL xR yL yR z) :=
  fun _ _ h ↦ Subtype.ext (by injection h)

private lemma path_append_two_disjoint {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {p : G.Walk a b} {q : G.Walk c d} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support) (hadj : G.Adj b c) :
    (p.append (.cons hadj q)).IsPath ∧
      ∀ x : V, x ∈ (p.append (.cons hadj q)).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  refine ⟨(Walk.isPath_append_cons p q hadj).mpr ⟨hp, hq, hdisj⟩, fun x ↦ ?_⟩
  simp [Walk.support_append_cons]

private lemma path_append_three_disjoint {V : Type*} {G : SimpleGraph V} {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    {p₁ : G.Walk a₁ b₁} {p₂ : G.Walk a₂ b₂} {p₃ : G.Walk a₃ b₃}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12 : p₁.support.Disjoint p₂.support) (h13 : p₁.support.Disjoint p₃.support)
    (h23 : p₂.support.Disjoint p₃.support) (h₁ : G.Adj b₁ a₂) (h₂ : G.Adj b₂ a₃) :
    (p₁.append (.cons h₁ (p₂.append (.cons h₂ p₃)))).IsPath ∧
      ∀ x : V, x ∈ (p₁.append (.cons h₁ (p₂.append (.cons h₂ p₃)))).support ↔
        x ∈ p₁.support ∨ x ∈ p₂.support ∨ x ∈ p₃.support := by
  have h23' := path_append_two_disjoint hp₂ hp₃ h23 h₂
  have hdisj : p₁.support.Disjoint (p₂.append (.cons h₂ p₃)).support := by
    rw [List.disjoint_left]
    intro x hx hx23
    rcases (h23'.2 x).mp hx23 with hx2 | hx3
    · exact List.disjoint_left.mp h12 hx hx2
    · exact List.disjoint_left.mp h13 hx hx3
  have h123 := path_append_two_disjoint hp₁ h23'.1 hdisj h₁
  refine ⟨h123.1, fun x ↦ ?_⟩
  rw [h123.2, h23'.2]

private lemma disjoint_of_range_disjoint {V : Type*} {l₁ l₂ : List (XVertex V)}
    {P₁ P₂ : XVertex V → Prop}
    (h₁ : ∀ x ∈ l₁, P₁ x) (h₂ : ∀ x ∈ l₂, P₂ x) (hdisj : ∀ x, P₁ x → P₂ x → False) :
    l₁.Disjoint l₂ :=
  List.disjoint_left.mpr fun x hx1 hx2 ↦ hdisj x (h₁ x hx1) (h₂ x hx2)

private lemma disjoint_of_left_center {V : Type*} {l₁ l₂ : List (XVertex V)}
    (h₁ : ∀ x ∈ l₁, ∃ v, x = .left v) (h₂ : ∀ x ∈ l₂, ∃ v, x = .center v) :
    l₁.Disjoint l₂ :=
  disjoint_of_range_disjoint h₁ h₂ fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.symm.trans h2

private lemma disjoint_of_left_right {V : Type*} {l₁ l₂ : List (XVertex V)}
    (h₁ : ∀ x ∈ l₁, ∃ v, x = .left v) (h₂ : ∀ x ∈ l₂, ∃ v, x = .right v) :
    l₁.Disjoint l₂ :=
  disjoint_of_range_disjoint h₁ h₂ fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.symm.trans h2

private lemma disjoint_of_center_right {V : Type*} {l₁ l₂ : List (XVertex V)}
    (h₁ : ∀ x ∈ l₁, ∃ v, x = .center v) (h₂ : ∀ x ∈ l₂, ∃ v, x = .right v) :
    l₁.Disjoint l₂ :=
  disjoint_of_range_disjoint h₁ h₂ fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.symm.trans h2

private lemma exists_left_path_of_graphD (C : CenterGraph.{u}) {s t : BlockDVertex}
    (h : HasHamPathBetween graphD s t) :
    ∃ p : (xGraph C).Walk (.left s) (.left t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, x = .left v) ∧ ∀ v : BlockDVertex, .left v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (leftHom_inj C)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v ↦ (hmem (.left v)).mpr ⟨v, rfl⟩⟩
  obtain ⟨v, hv⟩ := (hmem x).mp hx
  exact ⟨v, hv.symm⟩

private lemma exists_right_path_of_graphD (C : CenterGraph.{u}) {s t : BlockDVertex}
    (h : HasHamPathBetween graphD s t) :
    ∃ p : (xGraph C).Walk (.right s) (.right t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, x = .right v) ∧
        ∀ v : BlockDVertex, .right v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (rightHom_inj C)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v ↦ (hmem (.right v)).mpr ⟨v, rfl⟩⟩
  obtain ⟨v, hv⟩ := (hmem x).mp hx
  exact ⟨v, hv.symm⟩

private lemma exists_center_path_of_S {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR s t : V) (h : HasHamPathBetween S s t) :
    ∃ p : (xGraph (.nonempty S U W xL xR yL yR)).Walk (.center s) (.center t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, x = .center v) ∧ ∀ v : V, .center v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (centerHom_inj S U W xL xR yL yR)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v ↦ (hmem (.center v)).mpr ⟨v, rfl⟩⟩
  obtain ⟨v, hv⟩ := (hmem x).mp hx
  exact ⟨v, hv.symm⟩

private lemma exists_left_induce_path_of_graphD (C : CenterGraph.{u}) {z s t : BlockDVertex}
    (hs : s ≠ z) (ht : t ≠ z)
    (h : HasHamPathBetween (graphD.induce {v | v ≠ z}) ⟨s, hs⟩ ⟨t, ht⟩) :
    ∃ p : (xGraph C).Walk (.left s) (.left t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, v ≠ z ∧ x = .left v) ∧
        ∀ v : BlockDVertex, v ≠ z → .left v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (leftInduceHom_inj C z)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v hv ↦ (hmem (.left v)).mpr ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨⟨v, hv⟩, hvx⟩ := (hmem x).mp hx
  exact ⟨v, hv, hvx.symm⟩

private lemma exists_right_induce_path_of_graphD (C : CenterGraph.{u}) {z s t : BlockDVertex}
    (hs : s ≠ z) (ht : t ≠ z)
    (h : HasHamPathBetween (graphD.induce {v | v ≠ z}) ⟨s, hs⟩ ⟨t, ht⟩) :
    ∃ p : (xGraph C).Walk (.right s) (.right t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, v ≠ z ∧ x = .right v) ∧
        ∀ v : BlockDVertex, v ≠ z → .right v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (rightInduceHom_inj C z)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v hv ↦ (hmem (.right v)).mpr ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨⟨v, hv⟩, hvx⟩ := (hmem x).mp hx
  exact ⟨v, hv, hvx.symm⟩

private lemma exists_center_induce_path_of_S {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR z s t : V) (hs : s ≠ z) (ht : t ≠ z)
    (h : HasHamPathBetween (S.induce {v | v ≠ z}) ⟨s, hs⟩ ⟨t, ht⟩) :
    ∃ p : (xGraph (.nonempty S U W xL xR yL yR)).Walk (.center s) (.center t),
      p.IsPath ∧ (∀ x ∈ p.support, ∃ v, v ≠ z ∧ x = .center v) ∧
        ∀ v : V, v ≠ z → .center v ∈ p.support := by
  obtain ⟨p, hp, hmem⟩ := h.exists_path_map (centerInduceHom_inj S U W xL xR yL yR z)
  refine ⟨p, hp, fun x hx ↦ ?_, fun v hv ↦ (hmem (.center v)).mpr ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨⟨v, hv⟩, hvx⟩ := (hmem x).mp hx
  exact ⟨v, hv, hvx.symm⟩

end LemmaXWalkHelpers

section LemmaXPositive

private lemma adj_left_b_center_xL {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left .b) (.center xL) :=
  (xGraph_nonempty_adj_left_center S U W xL xR yL yR .b xL).mpr (Or.inr ⟨rfl, rfl⟩)

private lemma adj_left_a_center_yL {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left .a) (.center yL) :=
  (xGraph_nonempty_adj_left_center S U W xL xR yL yR .a yL).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma adj_center_yR_right_a {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.center yR) (.right .a) :=
  (xGraph_nonempty_adj_center_right S U W xL xR yL yR yR .a).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma adj_center_xR_right_b {V : Type u} (S : SimpleGraph V) (U W : Set V)
    (xL xR yL yR : V) :
    (xGraph (.nonempty S U W xL xR yL yR)).Adj (.center xR) (.right .b) :=
  (xGraph_nonempty_adj_center_right S U W xL xR yL yR xR .b).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Lemma 4(i): `xGraph C` has a Hamiltonian `c_L d_R`-path whenever `C` is admissible. -/
theorem xGraph_hasHamPathBetween_cL_dR {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    HasHamPathBetween (xGraph C) xTermCL xTermDR := by
  rw [xTermCL_def, xTermDR_def]
  obtain ⟨pL, hpL, hLsub, hLcov⟩ := exists_left_path_of_graphD C graphD_hasHamPathBetween_cb
  obtain ⟨pR, hpR, hRsub, hRcov⟩ := exists_right_path_of_graphD C graphD_hasHamPathBetween_ad
  cases C with
  | empty =>
    have hdisj : pL.support.Disjoint pR.support := disjoint_of_left_right hLsub hRsub
    have hadj : (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.left .b) (.right .a) :=
      (xGraph_empty_adj_left_right.{u} .b .a).mpr (Or.inr ⟨rfl, rfl⟩)
    have hres := path_append_two_disjoint hpL hpR hdisj hadj
    refine ⟨_, hres.1, fun v ↦ ?_⟩
    rw [hres.2]
    cases v with
    | left u => exact Or.inl (hLcov u)
    | center u => exact PEmpty.elim u
    | right u => exact Or.inr (hRcov u)
  | nonempty S U W xL xR yL yR =>
    have hxLyR : HasHamPathBetween S xL yR := hC.2.2.2.2.2.2.2.2.1
    obtain ⟨pC, hpC, hCsub, hCcov⟩ := exists_center_path_of_S S U W xL xR yL yR xL yR hxLyR
    have hres := path_append_three_disjoint hpL hpC hpR
      (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
      (disjoint_of_center_right hCsub hRsub)
      (adj_left_b_center_xL S U W xL xR yL yR) (adj_center_yR_right_a S U W xL xR yL yR)
    refine ⟨_, hres.1, fun v ↦ ?_⟩
    rw [hres.2]
    cases v with
    | left u => exact Or.inl (hLcov u)
    | center u => exact Or.inr (Or.inl (hCcov u))
    | right u => exact Or.inr (Or.inr (hRcov u))

/-- Lemma 4(i): `xGraph C` has a Hamiltonian `c_R d_L`-path whenever `C` is admissible. -/
theorem xGraph_hasHamPathBetween_cR_dL {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    HasHamPathBetween (xGraph C) xTermCR xTermDL := by
  rw [xTermCR_def, xTermDL_def]
  obtain ⟨pL, hpL, hLsub, hLcov⟩ :=
    exists_left_path_of_graphD C graphD_hasHamPathBetween_ad
  obtain ⟨pR, hpR, hRsub, hRcov⟩ :=
    exists_right_path_of_graphD C graphD_hasHamPathBetween_cb
  cases C with
  | empty =>
    have hdisj : pR.support.Disjoint pL.support := (disjoint_of_left_right hLsub hRsub).symm
    have hadj : (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.right .b) (.left .a) :=
      (xGraph_empty_adj_right_left.{u} .b .a).mpr (Or.inl ⟨rfl, rfl⟩)
    have hres := path_append_two_disjoint hpR hpL hdisj hadj
    refine ⟨_, hres.1, fun v ↦ ?_⟩
    rw [hres.2]
    cases v with
    | left u => exact Or.inr (hLcov u)
    | center u => exact PEmpty.elim u
    | right u => exact Or.inl (hRcov u)
  | nonempty S U W xL xR yL yR =>
    have hyLxR : HasHamPathBetween S yL xR := hC.2.2.2.2.2.2.2.2.2.1
    obtain ⟨pC, hpC, hCsub, hCcov⟩ :=
      exists_center_path_of_S S U W xL xR yL yR xR yL hyLxR.symm
    have hres := path_append_three_disjoint hpR hpC hpL
      (disjoint_of_center_right hCsub hRsub).symm (disjoint_of_left_right hLsub hRsub).symm
      (disjoint_of_left_center hLsub hCsub).symm
      (adj_center_xR_right_b S U W xL xR yL yR).symm
      (adj_left_a_center_yL S U W xL xR yL yR).symm
    refine ⟨_, hres.1, fun v ↦ ?_⟩
    rw [hres.2]
    cases v with
    | left u => exact Or.inr (Or.inr (hLcov u))
    | center u => exact Or.inr (Or.inl (hCcov u))
    | right u => exact Or.inl (hRcov u)

end LemmaXPositive

section LemmaXCrossing

private lemma leftHom_adj_iff (C : CenterGraph.{u}) (u v : BlockDVertex) :
    (xGraph C).Adj (leftHom C u) (leftHom C v) ↔ graphD.Adj u v :=
  xGraph_adj_left_left C u v

private lemma rightHom_adj_iff (C : CenterGraph.{u}) (u v : BlockDVertex) :
    (xGraph C).Adj (rightHom C u) (rightHom C v) ↔ graphD.Adj u v :=
  xGraph_adj_right_right C u v

private lemma leftHom_exit (C : CenterGraph.{u}) (u : BlockDVertex) (y : XVertex C.Vertex)
    (hadj : (xGraph C).Adj (leftHom C u) y) (hy : ∀ v, y ≠ leftHom C v) :
    u = .a ∨ u = .b := by
  cases C with
  | empty =>
    cases y with
    | left v => exact False.elim (hy v rfl)
    | center v => exact PEmpty.elim v
    | right v =>
      change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.left u) (.right v) at hadj
      rw [xGraph_empty_adj_left_right] at hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  | nonempty S U W xL xR yL yR =>
    cases y with
    | left v => exact False.elim (hy v rfl)
    | center v =>
      change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left u) (.center v) at hadj
      rw [xGraph_nonempty_adj_left_center] at hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | right v =>
      exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR u v hadj)

private lemma rightHom_exit (C : CenterGraph.{u}) (u : BlockDVertex) (y : XVertex C.Vertex)
    (hadj : (xGraph C).Adj (rightHom C u) y) (hy : ∀ v, y ≠ rightHom C v) :
    u = .a ∨ u = .b := by
  cases C with
  | empty =>
    cases y with
    | right v => exact False.elim (hy v rfl)
    | center v => exact PEmpty.elim v
    | left v =>
      change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.right u) (.left v) at hadj
      rw [xGraph_empty_adj_right_left] at hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  | nonempty S U W xL xR yL yR =>
    cases y with
    | right v => exact False.elim (hy v rfl)
    | center v =>
      change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.right u) (.center v) at hadj
      rw [xGraph_nonempty_adj_right_center] at hadj
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | left v =>
      exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR u v hadj)

private lemma leftHom_uniq (C : CenterGraph.{u}) (u : BlockDVertex) (y₁ y₂ : XVertex C.Vertex)
    (h1 : (xGraph C).Adj (leftHom C u) y₁) (h2 : (xGraph C).Adj (leftHom C u) y₂)
    (hy1 : ∀ v, y₁ ≠ leftHom C v) (hy2 : ∀ v, y₂ ≠ leftHom C v) : y₁ = y₂ := by
  cases C with
  | empty =>
    cases y₁ with
    | left _ => exact False.elim (hy1 _ rfl)
    | center u₁ => exact PEmpty.elim u₁
    | right v₁ =>
      cases y₂ with
      | left _ => exact False.elim (hy2 _ rfl)
      | center u₂ => exact PEmpty.elim u₂
      | right v₂ =>
        change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.left u) (.right v₁) at h1
        change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.left u) (.right v₂) at h2
        rw [xGraph_empty_adj_left_right] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · rfl
        · cases h
        · cases h
        · rfl
  | nonempty S U W xL xR yL yR =>
    cases y₁ with
    | left _ => exact False.elim (hy1 _ rfl)
    | right v₁ =>
      exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR u v₁ h1)
    | center v₁ =>
      cases y₂ with
      | left _ => exact False.elim (hy2 _ rfl)
      | right v₂ =>
        exact False.elim (xGraph_nonempty_not_adj_left_right S U W xL xR yL yR u v₂ h2)
      | center v₂ =>
        change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left u) (.center v₁) at h1
        change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.left u) (.center v₂) at h2
        rw [xGraph_nonempty_adj_left_center] at h1 h2
        rcases h1 with ⟨hx1, hy1'⟩ | ⟨hx1, hy1'⟩ <;> rcases h2 with ⟨hx2, hy2'⟩ | ⟨hx2, hy2'⟩
        · rw [hy1', hy2']
        · cases hx1.symm.trans hx2
        · cases hx1.symm.trans hx2
        · rw [hy1', hy2']

private lemma rightHom_uniq (C : CenterGraph.{u}) (u : BlockDVertex) (y₁ y₂ : XVertex C.Vertex)
    (h1 : (xGraph C).Adj (rightHom C u) y₁) (h2 : (xGraph C).Adj (rightHom C u) y₂)
    (hy1 : ∀ v, y₁ ≠ rightHom C v) (hy2 : ∀ v, y₂ ≠ rightHom C v) : y₁ = y₂ := by
  cases C with
  | empty =>
    cases y₁ with
    | right _ => exact False.elim (hy1 _ rfl)
    | center u₁ => exact PEmpty.elim u₁
    | left v₁ =>
      cases y₂ with
      | right _ => exact False.elim (hy2 _ rfl)
      | center u₂ => exact PEmpty.elim u₂
      | left v₂ =>
        change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.right u) (.left v₁) at h1
        change (xGraph (CenterGraph.empty : CenterGraph.{u})).Adj (.right u) (.left v₂) at h2
        rw [xGraph_empty_adj_right_left] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · rfl
        · cases h
        · cases h
        · rfl
  | nonempty S U W xL xR yL yR =>
    cases y₁ with
    | right _ => exact False.elim (hy1 _ rfl)
    | left v₁ =>
      exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR u v₁ h1)
    | center v₁ =>
      cases y₂ with
      | right _ => exact False.elim (hy2 _ rfl)
      | left v₂ =>
        exact False.elim (xGraph_nonempty_not_adj_right_left S U W xL xR yL yR u v₂ h2)
      | center v₂ =>
        change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.right u) (.center v₁) at h1
        change (xGraph (.nonempty S U W xL xR yL yR)).Adj (.right u) (.center v₂) at h2
        rw [xGraph_nonempty_adj_right_center] at h1 h2
        rcases h1 with ⟨hx1, hy1'⟩ | ⟨hx1, hy1'⟩ <;> rcases h2 with ⟨hx2, hy2'⟩ | ⟨hx2, hy2'⟩
        · rw [hy1', hy2']
        · cases hx1.symm.trans hx2
        · cases hx1.symm.trans hx2
        · rw [hy1', hy2']

private lemma path_self_eq_nil {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsPath) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ r => exact False.elim ((List.nodup_cons.mp hp.support_nodup).1 r.end_mem_support)

private lemma side_split_aux {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    (hf_uniq : ∀ u y₁ y₂, (xGraph C).Adj (f u) y₁ → (xGraph C).Adj (f u) y₂ →
      (∀ v, y₁ ≠ f v) → (∀ v, y₂ ≠ f v) → y₁ = y₂) :
    ∀ n : ℕ,
      (∀ {u₀ : BlockDVertex} {v : XVertex C.Vertex} (w : (xGraph C).Walk (f u₀) v),
        w.length ≤ n → w.IsPath → (∀ t, v ≠ f t) →
        ∃ (x : BlockDVertex) (p₁ : graphD.Walk u₀ x) (y : XVertex C.Vertex)
          (hadj : (xGraph C).Adj (f x) y) (p₂ : (xGraph C).Walk y v),
          w = (p₁.map f).append (.cons hadj p₂) ∧ (x = .a ∨ x = .b) ∧
            (∀ t, y ≠ f t) ∧ (∀ t, f t ∉ p₂.support)) ∧
      (∀ {u v : XVertex C.Vertex} (w : (xGraph C).Walk u v),
        w.length ≤ n → w.IsPath → (∀ t, u ≠ f t) → (∀ t, v ≠ f t) →
        (∃ t, f t ∈ w.support) → f .a ∈ w.support ∧ f .b ∈ w.support) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro u₀ v w hlen _ hv
      cases w with
      | nil => exact False.elim (hv u₀ rfl)
      | cons _ _ => simp at hlen
    · intro u v w hlen _ hu _ hex
      cases w with
      | nil =>
        rcases hex with ⟨t, ht⟩
        simp only [Walk.support_nil, List.mem_singleton] at ht
        exact False.elim (hu t ht.symm)
      | cons _ _ => simp at hlen
  | succ n ih =>
    have hA : ∀ {u₀ : BlockDVertex} {v : XVertex C.Vertex} (w : (xGraph C).Walk (f u₀) v),
        w.length ≤ n + 1 → w.IsPath → (∀ t, v ≠ f t) →
        ∃ (x : BlockDVertex) (p₁ : graphD.Walk u₀ x) (y : XVertex C.Vertex)
          (hadj : (xGraph C).Adj (f x) y) (p₂ : (xGraph C).Walk y v),
          w = (p₁.map f).append (.cons hadj p₂) ∧ (x = .a ∨ x = .b) ∧
            (∀ t, y ≠ f t) ∧ (∀ t, f t ∉ p₂.support) := by
      intro u₀ v w hlen hw hv
      cases w with
      | nil => exact False.elim (hv u₀ rfl)
      | @cons _ z _ hadj q =>
        have hqlen : q.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
        have hqpath : q.IsPath := hw.of_cons
        by_cases hz : ∃ u₁, z = f u₁
        · rcases hz with ⟨u₁, rfl⟩
          obtain ⟨x, p₁', y, hadj', p₂, hqeq, hx, hy_out, hno⟩ := ih.1 q hqlen hqpath hv
          have hadjD : graphD.Adj u₀ u₁ := hf_adj u₀ u₁ hadj
          refine ⟨x, .cons hadjD p₁', y, hadj', p₂, ?_, hx, hy_out, hno⟩
          rw [hqeq, Walk.map_cons, Walk.cons_append]
        · have hz' : ∀ t, z ≠ f t := fun t h ↦ hz ⟨t, h⟩
          have hx : u₀ = .a ∨ u₀ = .b := hf_exit u₀ z hadj hz'
          refine ⟨u₀, .nil, z, hadj, q, rfl, hx, hz', fun t ht ↦ ?_⟩
          have hfab := ih.2 q hqlen hqpath hz' hv ⟨t, ht⟩
          have hfu0 : f u₀ ∈ q.support := by
            rcases hx with rfl | rfl
            · exact hfab.1
            · exact hfab.2
          exact (List.nodup_cons.mp hw.support_nodup).1 hfu0
    refine ⟨hA, ?_⟩
    intro u v w hlen hw hu hv hex
    cases w with
    | nil =>
      rcases hex with ⟨t, ht⟩
      simp only [Walk.support_nil, List.mem_singleton] at ht
      exact False.elim (hu t ht.symm)
    | @cons _ z _ hadj0 q =>
      have hqlen : q.length ≤ n := by simp only [Walk.length_cons] at hlen; omega
      have hqpath : q.IsPath := hw.of_cons
      by_cases hz : ∃ u₀, z = f u₀
      · rcases hz with ⟨u₀, rfl⟩
        have hu₀ : u₀ = .a ∨ u₀ = .b := hf_exit u₀ u hadj0.symm hu
        obtain ⟨x, p₁, y, hadj, p₂, hqeq, hx, hy_notin, _⟩ :=
          hA q (Nat.le_trans hqlen (Nat.le_succ _)) hqpath hv
        by_cases hxu : x = u₀
        · subst hxu
          have hp₁_map : (p₁.map f).IsPath := by
            rw [hqeq, Walk.isPath_append] at hqpath
            exact hqpath.1
          have hnil : p₁ = .nil := path_self_eq_nil hp₁_map.of_map
          subst hnil
          have hyu : y = u := hf_uniq x y u hadj hadj0.symm hy_notin hu
          have hy_supp : y ∈ q.support := by
            rw [hqeq]
            simp
          exact False.elim ((List.nodup_cons.mp hw.support_nodup).1 (hyu ▸ hy_supp))
        · have hfu₀_mem : f u₀ ∈ (Walk.cons hadj0 q).support := by
            simp [q.start_mem_support]
          have hfx_mem : f x ∈ (Walk.cons hadj0 q).support := by
            refine List.mem_cons_of_mem _ ?_
            rw [hqeq, Walk.support_append]
            exact List.mem_append_left _ ((p₁.map f).end_mem_support)
          rcases hu₀ with rfl | rfl <;> rcases hx with rfl | rfl
          · exact False.elim (hxu rfl)
          · exact ⟨hfu₀_mem, hfx_mem⟩
          · exact ⟨hfx_mem, hfu₀_mem⟩
          · exact False.elim (hxu rfl)
      · have hz' : ∀ t, z ≠ f t := fun t h ↦ hz ⟨t, h⟩
        rcases hex with ⟨t, ht⟩
        simp only [Walk.support_cons, List.mem_cons] at ht
        rcases ht with htu | htq
        · exact False.elim (hu t htu.symm)
        · have hfab := ih.2 q hqlen hqpath hz' hv ⟨t, htq⟩
          exact ⟨List.mem_cons_of_mem _ hfab.1, List.mem_cons_of_mem _ hfab.2⟩

private lemma side_split_to_outside {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    (hf_uniq : ∀ u y₁ y₂, (xGraph C).Adj (f u) y₁ → (xGraph C).Adj (f u) y₂ →
      (∀ v, y₁ ≠ f v) → (∀ v, y₂ ≠ f v) → y₁ = y₂)
    {u₀ : BlockDVertex} {v : XVertex C.Vertex} (w : (xGraph C).Walk (f u₀) v)
    (hw : w.IsPath) (hv : ∀ t, v ≠ f t) :
    ∃ (x : BlockDVertex) (p₁ : graphD.Walk u₀ x) (y : XVertex C.Vertex)
      (hadj : (xGraph C).Adj (f x) y) (p₂ : (xGraph C).Walk y v),
      w = (p₁.map f).append (.cons hadj p₂) ∧ (x = .a ∨ x = .b) ∧
        (∀ t, y ≠ f t) ∧ (∀ t, f t ∉ p₂.support) :=
  (side_split_aux f hf_adj hf_exit hf_uniq w.length).1 w le_rfl hw hv

private lemma side_visit_both_ab {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    (hf_uniq : ∀ u y₁ y₂, (xGraph C).Adj (f u) y₁ → (xGraph C).Adj (f u) y₂ →
      (∀ v, y₁ ≠ f v) → (∀ v, y₂ ≠ f v) → y₁ = y₂)
    {u v : XVertex C.Vertex} (w : (xGraph C).Walk u v) (hw : w.IsPath)
    (hu : ∀ t, u ≠ f t) (hv : ∀ t, v ≠ f t) (hex : ∃ t, f t ∈ w.support) :
    f .a ∈ w.support ∧ f .b ∈ w.support :=
  (side_split_aux f hf_adj hf_exit hf_uniq w.length).2 w le_rfl hw hu hv hex

private lemma walk_lift_of_mem_range_aux {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v) :
    ∀ {a b : XVertex C.Vertex} (p : (xGraph C).Walk a b),
      p.IsPath → (∀ x ∈ p.support, ∃ t, x = f t) →
      ∀ {u v : BlockDVertex}, a = f u → b = f v →
      ∃ q : graphD.Walk u v, q.IsPath ∧ ∀ t : BlockDVertex, t ∈ q.support ↔ f t ∈ p.support
  | _, _, .nil, _, _, u, v, ha, hb => by
    cases ha
    have huv : u = v := hf_inj hb
    subst huv
    refine ⟨.nil, .nil, fun t ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton]
    exact ⟨fun h ↦ by rw [h], fun h ↦ hf_inj h⟩
  | _, _, .cons hadj r, hp, hmem, u, v, ha, hb => by
    cases ha
    obtain ⟨w, hw⟩ := hmem _ (List.mem_cons_of_mem _ r.start_mem_support)
    have hr_mem : ∀ x ∈ r.support, ∃ t, x = f t :=
      fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    obtain ⟨q', hq', hiff⟩ := walk_lift_of_mem_range_aux f hf_inj hf_adj r hp.of_cons hr_mem hw hb
    have hu_not : u ∉ q'.support := fun hu ↦
      (List.nodup_cons.mp hp.support_nodup).1 ((hiff u).mp hu)
    refine ⟨.cons (hf_adj u w (hw ▸ hadj)) q', Walk.IsPath.cons hq' hu_not, fun t ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons]
    constructor
    · rintro (rfl | ht)
      · exact Or.inl rfl
      · exact Or.inr ((hiff t).mp ht)
    · rintro (ht | ht)
      · exact Or.inl (hf_inj ht)
      · exact Or.inr ((hiff t).mpr ht)

private lemma path_mem_range_of_not_ab_aux {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b) :
    ∀ {a b : XVertex C.Vertex} (p : (xGraph C).Walk a b),
      (∃ u, a = f u) → f .a ∉ p.support → f .b ∉ p.support → ∀ x ∈ p.support, ∃ t, x = f t
  | _, _, .nil, ⟨u, ha⟩, _, _, x, hx => by
    cases ha
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨u, hx⟩
  | _, _, .cons (v := w) hadj q, ⟨u, ha⟩, ha_not, hb_not, x, hx => by
    cases ha
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨u, rfl⟩
    · by_cases hz : ∃ t, w = f t
      · have haq : f .a ∉ q.support := fun h ↦ ha_not (List.mem_cons_of_mem _ h)
        have hbq : f .b ∉ q.support := fun h ↦ hb_not (List.mem_cons_of_mem _ h)
        exact path_mem_range_of_not_ab_aux f hf_exit q hz haq hbq x hx
      · have hz' : ∀ t, w ≠ f t := fun t h ↦ hz ⟨t, h⟩
        rcases hf_exit u w hadj hz' with rfl | rfl
        · exact False.elim (ha_not (Walk.start_mem_support _))
        · exact False.elim (hb_not (Walk.start_mem_support _))

private lemma path_mem_range_of_not_ab {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    {u v : BlockDVertex} (p : (xGraph C).Walk (f u) (f v))
    (ha : f .a ∉ p.support) (hb : f .b ∉ p.support) :
    ∀ x ∈ p.support, ∃ t, x = f t :=
  path_mem_range_of_not_ab_aux f hf_exit p ⟨u, rfl⟩ ha hb

private lemma side_split_reentry_aux {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b) :
    ∀ {a b : XVertex C.Vertex} (p : (xGraph C).Walk a b) {u₀ : BlockDVertex},
      a = f u₀ → (∃ z ∈ p.support, ∀ t, z ≠ f t) →
      ∃ (x : BlockDVertex) (p₁ : graphD.Walk u₀ x) (y : XVertex C.Vertex)
        (_ : (xGraph C).Adj (f x) y) (p₂ : (xGraph C).Walk y b),
        (∀ t, y ≠ f t) ∧ (x = .a ∨ x = .b) ∧
          (p.IsPath → (p₁.map f).IsPath ∧ p₂.IsPath ∧
            (p₁.map f).support.Disjoint p₂.support ∧
            (p₁.map f).support ⊆ p.support ∧ p₂.support ⊆ p.support ∧
            ∀ v, v ∈ p.support → v ∈ (p₁.map f).support ∨ v ∈ p₂.support)
  | _, _, .nil, u₀, ha, ⟨z, hz, hne⟩ => by
    cases ha
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact False.elim (hne u₀ hz)
  | _, _, .cons (v := w) hadj q, u₀, ha, ⟨z, hz, hne⟩ => by
    cases ha
    by_cases hmid : ∃ u₁, w = f u₁
    · obtain ⟨u₁, hu₁⟩ := hmid
      have hz' : z ∈ q.support := by
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact False.elim (hne u₀ rfl)
        · exact hzq
      obtain ⟨x, p₁', y, hadj', p₂, hy, hx, hprops⟩ :=
        side_split_reentry_aux f hf_adj hf_exit q hu₁ ⟨z, hz', hne⟩
      refine ⟨x, .cons (hf_adj u₀ u₁ (hu₁ ▸ hadj)) p₁', y, hadj', p₂, hy, hx, fun hp ↦ ?_⟩
      obtain ⟨hp₁', hp₂, hdisj', hsub1', hsub2', hcov'⟩ := hprops hp.of_cons
      have hnodup := (List.nodup_cons.mp hp.support_nodup).1
      have hu₀_not1 : f u₀ ∉ (p₁'.map f).support := fun h ↦ hnodup (hsub1' h)
      have hu₀_not2 : f u₀ ∉ p₂.support := fun h ↦ hnodup (hsub2' h)
      refine ⟨?_, hp₂, ?_, ?_, ?_, ?_⟩
      · simpa only [Walk.map_cons, hu₁] using Walk.IsPath.cons hp₁' (hu₁ ▸ hu₀_not1)
      · rw [Walk.map_cons, Walk.support_cons, List.disjoint_cons_left]
        exact ⟨hu₀_not2, hdisj'⟩
      · intro v hv
        rw [Walk.map_cons, Walk.support_cons, List.mem_cons] at hv
        rw [Walk.support_cons, List.mem_cons]
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · exact Or.inr (hsub1' hv')
      · intro v hv
        exact List.mem_cons_of_mem _ (hsub2' hv)
      · intro v hv
        rw [Walk.support_cons, List.mem_cons] at hv
        rw [Walk.map_cons, Walk.support_cons, List.mem_cons]
        rcases hv with rfl | hv'
        · exact Or.inl (Or.inl rfl)
        · rcases hcov' v hv' with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
    · have hmid' : ∀ t, w ≠ f t := fun t h ↦ hmid ⟨t, h⟩
      refine ⟨u₀, .nil, w, hadj, q, hmid', hf_exit u₀ w hadj hmid', fun hp ↦ ?_⟩
      refine ⟨.nil, hp.of_cons, ?_, ?_, ?_, fun v hv ↦ ?_⟩
      · refine List.disjoint_left.mpr fun x hx hq ↦ ?_
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hx
        exact (List.nodup_cons.mp hp.support_nodup).1 (hx ▸ hq)
      · intro v hv
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hv
        rw [hv]
        exact Walk.start_mem_support _
      · intro v hv
        exact List.mem_cons_of_mem _ hv
      · rw [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact Or.inl (by simp)
        · exact Or.inr hv

private lemma two_path_cover_cd_ab_impossible {u₁ u₂ x₁ x₂ : BlockDVertex}
    (hu : ({u₁, u₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d})
    (hx : (x₁ = .a ∨ x₁ = .b) ∧ (x₂ = .a ∨ x₂ = .b) ∧ x₁ ≠ x₂)
    (hcov : HasDisjointTwoPathCover graphD u₁ x₁ u₂ x₂) : False := by
  have hc_mem : BlockDVertex.ofB .c ∈ ({u₁, u₂} : Finset BlockDVertex) := by rw [hu]; simp
  have hd_mem : BlockDVertex.ofB .d ∈ ({u₁, u₂} : Finset BlockDVertex) := by rw [hu]; simp
  have hu1_mem : u₁ ∈ ({.ofB .c, .ofB .d} : Finset BlockDVertex) := by rw [← hu]; simp
  have hu2_mem : u₂ ∈ ({.ofB .c, .ofB .d} : Finset BlockDVertex) := by rw [← hu]; simp
  have hset : ({u₁, x₁, u₂, x₂} : Finset BlockDVertex) = {.a, .b, .ofB .c, .ofB .d} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem hu1_mem hu2_mem ⊢
    rcases hx with ⟨hx1, hx2, hne⟩
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact False.elim (hne rfl)
    · rcases hc_mem with rfl | rfl <;> rcases hd_mem with h | h <;> simp_all <;> tauto
    · rcases hc_mem with rfl | rfl <;> rcases hd_mem with h | h <;> simp_all <;> tauto
    · exact False.elim (hne rfl)
  rcases graphD_disjointTwoPathCover_terminals hset hcov with ⟨h1, _⟩ | ⟨h1, _⟩
  · have h1ab : u₁ ∈ ({.a, .b} : Finset BlockDVertex) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1ab hu1_mem
    rcases h1ab with rfl | rfl <;> rcases hu1_mem with h | h <;> cases h
  · have h1cd : x₁ ∈ ({.ofB .c, .ofB .d} : Finset BlockDVertex) := by rw [← h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1cd
    rcases hx.1 with rfl | rfl <;> rcases h1cd with h | h <;> cases h

private lemma no_cd_path_covering_side {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    (hf_uniq : ∀ u y₁ y₂, (xGraph C).Adj (f u) y₁ → (xGraph C).Adj (f u) y₂ →
      (∀ v, y₁ ≠ f v) → (∀ v, y₂ ≠ f v) → y₁ = y₂)
    (p : (xGraph C).Walk (f (.ofB .c)) (f (.ofB .d))) (hp : p.IsPath)
    (hcov : ∀ t, f t ∈ p.support) : False := by
  by_cases hsub : ∀ x ∈ p.support, ∃ t, x = f t
  · obtain ⟨q, hq, hiff⟩ := walk_lift_of_mem_range_aux f hf_inj hf_adj p hp hsub rfl rfl
    exact graphD_not_hasHamPathBetween_cd ⟨q, hq, fun t ↦ (hiff t).mpr (hcov t)⟩
  · push Not at hsub
    obtain ⟨z, hz, hzne⟩ := hsub
    obtain ⟨x₁, p₁, y, _, p₂, hy, hx₁, hprops⟩ :=
      side_split_reentry_aux f hf_adj hf_exit p rfl ⟨z, hz, hzne⟩
    obtain ⟨hp₁_map, hp₂, hdisj₁₂, _, _, hcov₁₂⟩ := hprops hp
    obtain ⟨x₂, p₃, y', hadj₂, r, hp₂eq, hx₂, _, hno⟩ :=
      side_split_to_outside f hf_adj hf_exit hf_uniq p₂.reverse hp₂.reverse hy
    have hp₂rev_app : ((p₃.map f).append (.cons hadj₂ r)).IsPath := hp₂eq ▸ hp₂.reverse
    rw [Walk.isPath_append_cons] at hp₂rev_app
    rcases hp₂rev_app with ⟨hp₃_map, _, _⟩
    have hdisj₁₃ : p₁.support.Disjoint p₃.support := by
      rw [List.disjoint_left]
      intro t ht1 ht3
      have h1 : f t ∈ (p₁.map f).support := by rw [Walk.support_map]; exact List.mem_map_of_mem ht1
      have h3 : f t ∈ p₂.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hp₂eq, Walk.support_append_cons]
        exact List.mem_append_left _ (by rw [Walk.support_map]; exact List.mem_map_of_mem ht3)
      exact List.disjoint_left.mp hdisj₁₂ h1 h3
    have hx_ne : x₁ ≠ x₂ := fun h ↦
      List.disjoint_left.mp hdisj₁₃ p₁.end_mem_support (h ▸ p₃.end_mem_support)
    have hcovD : ∀ t : BlockDVertex, t ∈ p₁.support ∨ t ∈ p₃.support := by
      intro t
      rcases hcov₁₂ (f t) (hcov t) with ht1 | ht2
      · rw [Walk.support_map, List.mem_map] at ht1
        obtain ⟨s, hs, hst⟩ := ht1
        exact Or.inl (hf_inj hst ▸ hs)
      · rw [← List.mem_reverse, ← Walk.support_reverse, hp₂eq, Walk.support_append_cons] at ht2
        rcases List.mem_append.mp ht2 with ht3 | htr
        · rw [Walk.support_map, List.mem_map] at ht3
          obtain ⟨s, hs, hst⟩ := ht3
          exact Or.inr (hf_inj hst ▸ hs)
        · exact False.elim (hno t htr)
    exact two_path_cover_cd_ab_impossible rfl ⟨hx₁, hx₂, hx_ne⟩
      ⟨p₁, p₃, hp₁_map.of_map, hp₃_map.of_map, hdisj₁₃, hcovD⟩

private lemma hasDisjointTwoPathCover_from_sides {C : CenterGraph.{u}} (f : graphD →g xGraph C)
    (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, (xGraph C).Adj (f u) (f v) → graphD.Adj u v)
    (hf_exit : ∀ u y, (xGraph C).Adj (f u) y → (∀ v, y ≠ f v) → u = .a ∨ u = .b)
    (hf_uniq : ∀ u y₁ y₂, (xGraph C).Adj (f u) y₁ → (xGraph C).Adj (f u) y₂ →
      (∀ v, y₁ ≠ f v) → (∀ v, y₂ ≠ f v) → y₁ = y₂)
    {u₁ u₂ : BlockDVertex} {v₁ v₂ : XVertex C.Vertex}
    (hu : ({u₁, u₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d})
    (hv₁ : ∀ t, v₁ ≠ f t) (hv₂ : ∀ t, v₂ ≠ f t)
    (hcov : HasDisjointTwoPathCover (xGraph C) (f u₁) v₁ (f u₂) v₂) : False := by
  obtain ⟨p, q, hp, hq, hdisj, hcover⟩ := hcov
  obtain ⟨x₁, p₁, _, hadj₁, p₂, hpeq, hx₁, _, hno₁⟩ :=
    side_split_to_outside f hf_adj hf_exit hf_uniq p hp hv₁
  obtain ⟨x₂, q₁, _, hadj₂, q₂, hqeq, hx₂, _, hno₂⟩ :=
    side_split_to_outside f hf_adj hf_exit hf_uniq q hq hv₂
  have hp_app : ((p₁.map f).append (.cons hadj₁ p₂)).IsPath := hpeq ▸ hp
  have hq_app : ((q₁.map f).append (.cons hadj₂ q₂)).IsPath := hqeq ▸ hq
  rw [Walk.isPath_append_cons] at hp_app hq_app
  have hdisj_map : (p₁.map f).support.Disjoint (q₁.map f).support := by
    rw [List.disjoint_left]
    intro x hx1 hx2
    have hxp : x ∈ p.support := by
      rw [hpeq, Walk.support_append_cons]; exact List.mem_append_left _ hx1
    have hxq : x ∈ q.support := by
      rw [hqeq, Walk.support_append_cons]; exact List.mem_append_left _ hx2
    exact List.disjoint_left.mp hdisj hxp hxq
  have hdisjD : p₁.support.Disjoint q₁.support := by
    rw [List.disjoint_left]
    intro t ht1 ht2
    exact List.disjoint_left.mp hdisj_map
      (by rw [Walk.support_map]; exact List.mem_map_of_mem ht1)
      (by rw [Walk.support_map]; exact List.mem_map_of_mem ht2)
  have hx_ne : x₁ ≠ x₂ := fun h ↦
    List.disjoint_left.mp hdisjD p₁.end_mem_support (h ▸ q₁.end_mem_support)
  have hcovD : ∀ t : BlockDVertex, t ∈ p₁.support ∨ t ∈ q₁.support := by
    intro t
    rcases hcover (f t) with hft | hft
    · rw [hpeq, Walk.support_append_cons] at hft
      rcases List.mem_append.mp hft with ht1 | ht2
      · rw [Walk.support_map, List.mem_map] at ht1
        obtain ⟨s, hs, hst⟩ := ht1
        exact Or.inl (hf_inj hst ▸ hs)
      · exact False.elim (hno₁ t ht2)
    · rw [hqeq, Walk.support_append_cons] at hft
      rcases List.mem_append.mp hft with ht1 | ht2
      · rw [Walk.support_map, List.mem_map] at ht1
        obtain ⟨s, hs, hst⟩ := ht1
        exact Or.inr (hf_inj hst ▸ hs)
      · exact False.elim (hno₂ t ht2)
  exact two_path_cover_cd_ab_impossible hu ⟨hx₁, hx₂, hx_ne⟩
    ⟨p₁, q₁, hp_app.1.of_map, hq_app.1.of_map, hdisjD, hcovD⟩

end LemmaXCrossing

section LemmaXNegativeAndIff

/-- Lemma 4(i): `xGraph C` has no Hamiltonian `c_L d_L`-path. -/
theorem xGraph_not_hasHamPathBetween_cL_dL (C : CenterGraph.{u}) :
    ¬ HasHamPathBetween (xGraph C) xTermCL xTermDL := by
  rintro ⟨p, hp, hcov⟩
  exact no_cd_path_covering_side (leftHom C) (leftHom_inj C)
    (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
    p hp (fun t ↦ hcov (leftHom C t))

/-- Lemma 4(i): `xGraph C` has no Hamiltonian `c_R d_R`-path. -/
theorem xGraph_not_hasHamPathBetween_cR_dR (C : CenterGraph.{u}) :
    ¬ HasHamPathBetween (xGraph C) xTermCR xTermDR := by
  rintro ⟨p, hp, hcov⟩
  exact no_cd_path_covering_side (rightHom C) (rightHom_inj C)
    (fun u v ↦ (rightHom_adj_iff C u v).mp) (rightHom_exit C) (rightHom_uniq C)
    p hp (fun t ↦ hcov (rightHom C t))

/-- Lemma 4(i): `xGraph C` has no Hamiltonian `c_L c_R`-path whenever `C` is admissible. -/
theorem xGraph_not_hasHamPathBetween_cL_cR {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    ¬ HasHamPathBetween (xGraph C) xTermCL xTermCR :=
  IsBipartiteWith.not_hasHamPathBetween_of_mem_left (isBipartiteWith_xGraph hC)
    (xPartA_union_xPartB hC) (xPartA_ncard_eq_xPartB_ncard hC)
    (xTermCL_mem_xPartA C) (xTermCR_mem_xPartA C)

/-- Lemma 4(i): `xGraph C` has no Hamiltonian `d_L d_R`-path whenever `C` is admissible. -/
theorem xGraph_not_hasHamPathBetween_dL_dR {C : CenterGraph.{u}} (hC : C.IsAdmissible) :
    ¬ HasHamPathBetween (xGraph C) xTermDL xTermDR :=
  IsBipartiteWith.not_hasHamPathBetween_of_mem_right (isBipartiteWith_xGraph hC)
    (xPartA_union_xPartB hC) (xPartA_ncard_eq_xPartB_ncard hC)
    (xTermDL_mem_xPartB C) (xTermDR_mem_xPartB C)

/-- Lemma 4(i): Complete characterization of Hamiltonian paths between the four distinct
terminals `{c_L, d_L, c_R, d_R}` of `xGraph C` for admissible `C`. -/
theorem xGraph_hasHamPathBetween_terminals_iff {C : CenterGraph.{u}} (hC : C.IsAdmissible)
    {u v : XVertex C.Vertex}
    (hu : u = xTermCL ∨ u = xTermDL ∨ u = xTermCR ∨ u = xTermDR)
    (hv : v = xTermCL ∨ v = xTermDL ∨ v = xTermCR ∨ v = xTermDR) (hne : u ≠ v) :
    HasHamPathBetween (xGraph C) u v ↔
      (u = xTermCL ∧ v = xTermDR) ∨ (u = xTermDR ∧ v = xTermCL) ∨
      (u = xTermCR ∧ v = xTermDL) ∨ (u = xTermDL ∧ v = xTermCR) := by
  constructor
  · intro h
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact False.elim (xGraph_not_hasHamPathBetween_cL_dL C h)
    · exact False.elim (xGraph_not_hasHamPathBetween_cL_cR hC h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (xGraph_not_hasHamPathBetween_cL_dL C h.symm)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact False.elim (xGraph_not_hasHamPathBetween_dL_dR hC h)
    · exact False.elim (xGraph_not_hasHamPathBetween_cL_cR hC h.symm)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hne
    · exact False.elim (xGraph_not_hasHamPathBetween_cR_dR C h)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact False.elim (xGraph_not_hasHamPathBetween_dL_dR hC h.symm)
    · exact False.elim (xGraph_not_hasHamPathBetween_cR_dR C h.symm)
    · exact absurd rfl hne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact xGraph_hasHamPathBetween_cL_dR hC
    · exact (xGraph_hasHamPathBetween_cL_dR hC).symm
    · exact xGraph_hasHamPathBetween_cR_dL hC
    · exact (xGraph_hasHamPathBetween_cR_dL hC).symm

end LemmaXNegativeAndIff

section LemmaXTwoPathCover

private lemma terminals_pair_ne_of_set_eq (C : CenterGraph.{u})
    {u₁ u₂ v₁ v₂ : XVertex C.Vertex}
    (hset : ({u₁, u₂, v₁, v₂} : Set (XVertex C.Vertex)) =
      {xTermCL, xTermDL, xTermCR, xTermDR})
    (hdisj : u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂) (hne12 : u₁ ≠ u₂) :
    v₁ ≠ v₂ := by
  intro hv
  subst hv
  have hsub : ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)) ⊆
      {u₁, u₂, v₁} := by
    intro x hx
    rw [← hset] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hfin : ({u₁, u₂, v₁} : Set (XVertex C.Vertex)).Finite := by simp
  have hnc := Set.ncard_le_ncard hsub hfin
  have h4 : ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)).ncard = 4 := by
    have h1 : (xTermCL : XVertex C.Vertex) ∉ ({xTermDL, xTermCR, xTermDR} : Set _) := by
      simp [xTermCL_def, xTermDL_def, xTermCR_def, xTermDR_def]
    have h2 : (xTermDL : XVertex C.Vertex) ∉ ({xTermCR, xTermDR} : Set _) := by
      simp [xTermDL_def, xTermCR_def, xTermDR_def]
    have h3 : (xTermCR : XVertex C.Vertex) ∉ ({xTermDR} : Set _) := by
      simp [xTermCR_def, xTermDR_def]
    rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
  have h3 : ({u₁, u₂, v₁} : Set (XVertex C.Vertex)).ncard ≤ 3 := by
    calc ({u₁, u₂, v₁} : Set (XVertex C.Vertex)).ncard
        ≤ ({u₂, v₁} : Set (XVertex C.Vertex)).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({v₁} : Set (XVertex C.Vertex)).ncard + 1 + 1 := by
        gcongr; exact Set.ncard_insert_le _ _
      _ = 3 := by simp
  omega

private lemma not_hasDisjointTwoPathCover_cL_start (C : CenterGraph.{u})
    {u₂ v₁ v₂ : XVertex C.Vertex}
    (hset : ({xTermCL, u₂, v₁, v₂} : Set (XVertex C.Vertex)) =
      {xTermCL, xTermDL, xTermCR, xTermDR})
    (hcov : HasDisjointTwoPathCover (xGraph C) xTermCL u₂ v₁ v₂) : False := by
  obtain ⟨p, q, hp, hq, hdisj, hcover⟩ := hcov
  have hne_u2 : xTermCL ≠ u₂ := by
    intro h
    rw [← h] at hset
    have hsub : ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)) ⊆
        {xTermCL, v₁, v₂} := by
      intro x hx
      rw [← hset] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have h4 : ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)).ncard = 4 := by
      have h1 : (xTermCL : XVertex C.Vertex) ∉ ({xTermDL, xTermCR, xTermDR} : Set _) := by
        simp [xTermCL_def, xTermDL_def, xTermCR_def, xTermDR_def]
      have h2 : (xTermDL : XVertex C.Vertex) ∉ ({xTermCR, xTermDR} : Set _) := by
        simp [xTermDL_def, xTermCR_def, xTermDR_def]
      have h3 : (xTermCR : XVertex C.Vertex) ∉ ({xTermDR} : Set _) := by
        simp [xTermCR_def, xTermDR_def]
      rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
        Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
    have h3 : ({xTermCL, v₁, v₂} : Set (XVertex C.Vertex)).ncard ≤ 3 := by
      calc ({xTermCL, v₁, v₂} : Set (XVertex C.Vertex)).ncard
          ≤ ({v₁, v₂} : Set _).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({v₂} : Set _).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
        _ = 3 := by simp
    have hle := Set.ncard_le_ncard hsub (by simp)
    omega
  have hdisj_ends : xTermCL ≠ v₁ ∧ xTermCL ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact List.disjoint_left.mp hdisj p.start_mem_support (h ▸ q.start_mem_support)
    · intro h; exact List.disjoint_left.mp hdisj p.start_mem_support (h ▸ q.end_mem_support)
    · intro h; exact List.disjoint_left.mp hdisj p.end_mem_support (h ▸ q.start_mem_support)
    · intro h; exact List.disjoint_left.mp hdisj p.end_mem_support (h ▸ q.end_mem_support)
  have hne_v : v₁ ≠ v₂ := terminals_pair_ne_of_set_eq C hset hdisj_ends hne_u2
  have hu2_mem : u₂ ∈ ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)) := by
    rw [← hset]; simp
  have hv1_mem : v₁ ∈ ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)) := by
    rw [← hset]; simp
  have hv2_mem : v₂ ∈ ({xTermCL, xTermDL, xTermCR, xTermDR} : Set (XVertex C.Vertex)) := by
    rw [← hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2_mem hv1_mem hv2_mem
  rcases hu2_mem with h | rfl | rfl | rfl
  · exact hne_u2 h.symm
  · have hv_pair : (v₁ = xTermCR ∧ v₂ = xTermDR) ∨ (v₁ = xTermDR ∧ v₂ = xTermCR) := by
      rcases hv1_mem with h1 | h1 | rfl | rfl <;> rcases hv2_mem with h2 | h2 | rfl | rfl
      all_goals
        first
        | exact False.elim (hdisj_ends.1 h1.symm)
        | exact False.elim (hdisj_ends.2.1 h2.symm)
        | exact False.elim (hdisj_ends.2.2.1 h1.symm)
        | exact False.elim (hdisj_ends.2.2.2 h2.symm)
        | exact False.elim (hne_v rfl)
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨rfl, rfl⟩
    have hq_cd : ∃ q' : (xGraph C).Walk xTermCR xTermDR,
        q'.IsPath ∧ p.support.Disjoint q'.support ∧ ∀ x, x ∈ p.support ∨ x ∈ q'.support := by
      rcases hv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨q, hq, hdisj, hcover⟩
      · exact ⟨q.reverse, hq.reverse, by simpa [Walk.support_reverse] using hdisj,
          by simpa [Walk.support_reverse] using hcover⟩
    obtain ⟨q', hq', hdisj', hcov'⟩ := hq_cd
    by_cases hq_left : ∃ t, leftHom C t ∈ q'.support
    · have hab := side_visit_both_ab (leftHom C) (fun u v ↦ (leftHom_adj_iff C u v).mp)
        (leftHom_exit C) (leftHom_uniq C) q' hq'
        (fun t h ↦ by cases h) (fun t h ↦ by cases h) hq_left
      have ha_not : leftHom C .a ∉ p.support :=
        List.disjoint_right.mp hdisj' hab.1
      have hb_not : leftHom C .b ∉ p.support :=
        List.disjoint_right.mp hdisj' hab.2
      have hp_left := path_mem_range_of_not_ab (leftHom C)
        (leftHom_exit C) p ha_not hb_not
      refine no_cd_path_covering_side (rightHom C) (rightHom_inj C)
        (fun u v ↦ (rightHom_adj_iff C u v).mp) (rightHom_exit C) (rightHom_uniq C)
        q' hq' (fun t ↦ ?_)
      rcases hcov' (rightHom C t) with ht | ht
      · obtain ⟨s, hs⟩ := hp_left _ ht
        cases hs
      · exact ht
    · push Not at hq_left
      refine no_cd_path_covering_side (leftHom C) (leftHom_inj C)
        (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
        p hp (fun t ↦ ?_)
      rcases hcov' (leftHom C t) with ht | ht
      · exact ht
      · exact False.elim (hq_left t ht)
  · have hdl_v : xTermDL = v₁ ∨ xTermDL = v₂ := by
      have hmem : xTermDL ∈ ({xTermCL, xTermCR, v₁, v₂} : Set (XVertex C.Vertex)) := by
        rw [hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h
      · cases h
      · cases h
      · exact Or.inl h
      · exact Or.inr h
    rcases hdl_v with rfl | rfl
    · have hv2_right : ∀ t, v₂ ≠ leftHom C t := by
        rcases hv2_mem with h | h | rfl | rfl
        · exact False.elim (hdisj_ends.2.1 h.symm)
        · exact False.elim (hne_v h.symm)
        · intro t ht; cases ht
        · intro t ht; cases ht
      exact hasDisjointTwoPathCover_from_sides (leftHom C) (leftHom_inj C)
        (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
        rfl (fun t ht ↦ by cases ht) hv2_right ⟨p, q, hp, hq, hdisj, hcover⟩
    · have hv1_right : ∀ t, v₁ ≠ leftHom C t := by
        rcases hv1_mem with h | h | rfl | rfl
        · exact False.elim (hdisj_ends.1 h.symm)
        · exact False.elim (hne_v h)
        · intro t ht; cases ht
        · intro t ht; cases ht
      have hdisj_rev : p.support.Disjoint q.reverse.support :=
        List.disjoint_left.mpr fun x h1 h2 ↦ List.disjoint_left.mp hdisj h1
          (by rw [Walk.support_reverse, List.mem_reverse] at h2; exact h2)
      have hcov_rev : ∀ x, x ∈ p.support ∨ x ∈ q.reverse.support := fun x ↦ by
        rw [Walk.support_reverse, List.mem_reverse]; exact hcover x
      exact hasDisjointTwoPathCover_from_sides (leftHom C) (leftHom_inj C)
        (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
        rfl (fun t ht ↦ by cases ht) hv1_right
        ⟨p, q.reverse, hp, hq.reverse, hdisj_rev, hcov_rev⟩
  · have hdl_v : xTermDL = v₁ ∨ xTermDL = v₂ := by
      have hmem : xTermDL ∈ ({xTermCL, xTermDR, v₁, v₂} : Set (XVertex C.Vertex)) := by
        rw [hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h
      · cases h
      · cases h
      · exact Or.inl h
      · exact Or.inr h
    rcases hdl_v with rfl | rfl
    · have hv2_right : ∀ t, v₂ ≠ leftHom C t := by
        rcases hv2_mem with h | h | rfl | rfl
        · exact False.elim (hdisj_ends.2.1 h.symm)
        · exact False.elim (hne_v h.symm)
        · intro t ht; cases ht
        · intro t ht; cases ht
      exact hasDisjointTwoPathCover_from_sides (leftHom C) (leftHom_inj C)
        (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
        rfl (fun t ht ↦ by cases ht) hv2_right ⟨p, q, hp, hq, hdisj, hcover⟩
    · have hv1_right : ∀ t, v₁ ≠ leftHom C t := by
        rcases hv1_mem with h | h | rfl | rfl
        · exact False.elim (hdisj_ends.1 h.symm)
        · exact False.elim (hne_v h)
        · intro t ht; cases ht
        · intro t ht; cases ht
      have hdisj_rev : p.support.Disjoint q.reverse.support :=
        List.disjoint_left.mpr fun x h1 h2 ↦ List.disjoint_left.mp hdisj h1
          (by rw [Walk.support_reverse, List.mem_reverse] at h2; exact h2)
      have hcov_rev : ∀ x, x ∈ p.support ∨ x ∈ q.reverse.support := fun x ↦ by
        rw [Walk.support_reverse, List.mem_reverse]; exact hcover x
      exact hasDisjointTwoPathCover_from_sides (leftHom C) (leftHom_inj C)
        (fun u v ↦ (leftHom_adj_iff C u v).mp) (leftHom_exit C) (leftHom_uniq C)
        rfl (fun t ht ↦ by cases ht) hv1_right
        ⟨p, q.reverse, hp, hq.reverse, hdisj_rev, hcov_rev⟩

/-- Lemma 4(ii): `xGraph C` has no vertex-disjoint two-path cover whose four endpoints are the
terminals `{c_L, d_L, c_R, d_R}`. -/
theorem xGraph_not_hasDisjointTwoPathCover_terminals (C : CenterGraph.{u})
    {u₁ u₂ v₁ v₂ : XVertex C.Vertex}
    (hset : ({u₁, u₂, v₁, v₂} : Set (XVertex C.Vertex)) = {xTermCL, xTermDL, xTermCR, xTermDR}) :
    ¬ HasDisjointTwoPathCover (xGraph C) u₁ u₂ v₁ v₂ := by
  intro hcov
  have hcl : xTermCL ∈ ({u₁, u₂, v₁, v₂} : Set (XVertex C.Vertex)) := by rw [hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · exact not_hasDisjointTwoPathCover_cL_start C hset hcov
  · have hset' : ({xTermCL, u₁, v₁, v₂} : Set (XVertex C.Vertex)) =
        {xTermCL, xTermDL, xTermCR, xTermDR} := by
      rw [← hset]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact not_hasDisjointTwoPathCover_cL_start C hset' hcov.symm_left
  · have hset' : ({xTermCL, v₂, u₁, u₂} : Set (XVertex C.Vertex)) =
        {xTermCL, xTermDL, xTermCR, xTermDR} := by
      rw [← hset]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact not_hasDisjointTwoPathCover_cL_start C hset' hcov.swap
  · have hset' : ({xTermCL, v₁, u₁, u₂} : Set (XVertex C.Vertex)) =
        {xTermCL, xTermDL, xTermCR, xTermDR} := by
      rw [← hset]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact not_hasDisjointTwoPathCover_cL_start C hset' hcov.swap.symm_left

end LemmaXTwoPathCover

section LemmaXDeletion

private lemma induce_two_paths_of_disjoint {C : CenterGraph.{u}} {z sL tL sR tR : XVertex C.Vertex}
    (hsL : sL ≠ z) (htR : tR ≠ z)
    {pL : (xGraph C).Walk sL tL} {pR : (xGraph C).Walk sR tR}
    (hpL : pL.IsPath) (hpR : pR.IsPath) (hdisj : pL.support.Disjoint pR.support)
    (hadj : (xGraph C).Adj tL sR)
    (hzL : z ∉ pL.support) (hzR : z ∉ pR.support)
    (hcov : ∀ x : XVertex C.Vertex, x ≠ z → x ∈ pL.support ∨ x ∈ pR.support) :
    HasHamPathBetween ((xGraph C).induce {v : XVertex C.Vertex | v ≠ z}) ⟨sL, hsL⟩ ⟨tR, htR⟩ := by
  have hres := path_append_two_disjoint hpL hpR hdisj hadj
  simpa only [] using HasHamPathBetween.induce_of_walk hres.1
    (fun x hx hxz ↦ by
      rw [hres.2] at hx
      rcases hx with h | h
      · exact absurd (hxz ▸ h) hzL
      · exact absurd (hxz ▸ h) hzR)
    (fun x hx ↦ by rw [hres.2]; exact hcov x hx)

private lemma induce_three_paths_of_disjoint {C : CenterGraph.{u}}
    {z sL tL sC tC sR tR : XVertex C.Vertex}
    (hsL : sL ≠ z) (htR : tR ≠ z)
    {pL : (xGraph C).Walk sL tL} {pC : (xGraph C).Walk sC tC} {pR : (xGraph C).Walk sR tR}
    (hpL : pL.IsPath) (hpC : pC.IsPath) (hpR : pR.IsPath)
    (hdisjLC : pL.support.Disjoint pC.support) (hdisjLR : pL.support.Disjoint pR.support)
    (hdisjCR : pC.support.Disjoint pR.support)
    (hadj1 : (xGraph C).Adj tL sC) (hadj2 : (xGraph C).Adj tC sR)
    (hzL : z ∉ pL.support) (hzC : z ∉ pC.support) (hzR : z ∉ pR.support)
    (hcov : ∀ x : XVertex C.Vertex, x ≠ z → x ∈ pL.support ∨ x ∈ pC.support ∨ x ∈ pR.support) :
    HasHamPathBetween ((xGraph C).induce {v : XVertex C.Vertex | v ≠ z}) ⟨sL, hsL⟩ ⟨tR, htR⟩ := by
  have hres := path_append_three_disjoint hpL hpC hpR hdisjLC hdisjLR hdisjCR hadj1 hadj2
  simpa only [] using HasHamPathBetween.induce_of_walk hres.1
    (fun x hx hxz ↦ by
      rw [hres.2] at hx
      rcases hx with h | h | h
      · exact absurd (hxz ▸ h) hzL
      · exact absurd (hxz ▸ h) hzC
      · exact absurd (hxz ▸ h) hzR)
    (fun x hx ↦ by rw [hres.2]; exact hcov x hx)

/-- Lemma 4(iii): For every vertex `z ∈ xPartA C`, the deleted graph `xGraph C - z` contains a
Hamiltonian `d_L d_R`-path whenever `C` is admissible. -/
theorem xGraph_induce_ne_hasHamPathBetween_dL_dR {C : CenterGraph.{u}} (hC : C.IsAdmissible)
    {z : XVertex C.Vertex} (hz : z ∈ xPartA C) :
    HasHamPathBetween ((xGraph C).induce {v : XVertex C.Vertex | v ≠ z})
      ⟨xTermDL, fun h ↦ xTermDL_notMem_xPartA C (h ▸ hz)⟩
      ⟨xTermDR, fun h ↦ xTermDR_notMem_xPartA C (h ▸ hz)⟩ := by
  simp only [xTermDL_def, xTermDR_def]
  cases z with
  | left u =>
    have hu : u ∈ blockDPartA := (mem_xPartA_left C u).mp hz
    have hbd := graphD_induce_ne_hasHamPathBetween_bd hu
    obtain ⟨pL, hpL, hLsub0, hLcov⟩ :=
      exists_left_induce_path_of_graphD C (fun h ↦ absurd (h ▸ hu) (by decide))
        (fun h ↦ absurd (h ▸ hu) (by decide)) hbd.symm
    have hLsub : ∀ x ∈ pL.support, ∃ v, x = .left v :=
      fun x hx ↦ let ⟨v, _, hv⟩ := hLsub0 x hx; ⟨v, hv⟩
    have hzL : XVertex.left u ∉ pL.support := fun h ↦ by
      obtain ⟨v, hv, heq⟩ := hLsub0 _ h; exact hv (Eq.symm (by injection heq))
    obtain ⟨pR, hpR, hRsub, hRcov⟩ := exists_right_path_of_graphD C graphD_hasHamPathBetween_ad
    have hzR : XVertex.left u ∉ pR.support := fun h ↦ by
      obtain ⟨_, hw⟩ := hRsub _ h; cases hw
    cases C with
    | empty =>
      refine induce_two_paths_of_disjoint _ _ hpL hpR (disjoint_of_left_right hLsub hRsub)
        ((xGraph_empty_adj_left_right.{u} .b .a).mpr (Or.inr ⟨rfl, rfl⟩)) hzL hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v (fun h ↦ hx (congrArg XVertex.left h)))
      | center v => exact PEmpty.elim v
      | right v => exact Or.inr (hRcov v)
    | nonempty S U W xL xR yL yR =>
      obtain ⟨pC, hpC, hCsub, hCcov⟩ :=
        exists_center_path_of_S S U W xL xR yL yR xL yR hC.2.2.2.2.2.2.2.2.1
      have hzC : XVertex.left u ∉ pC.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hCsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_b_center_xL S U W xL xR yL yR) (adj_center_yR_right_a S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v (fun h ↦ hx (congrArg XVertex.left h)))
      | center v => exact Or.inr (Or.inl (hCcov v))
      | right v => exact Or.inr (Or.inr (hRcov v))
  | right u =>
    have hu : u ∈ blockDPartA := (mem_xPartA_right C u).mp hz
    have hbd := graphD_induce_ne_hasHamPathBetween_bd hu
    obtain ⟨pL, hpL, hLsub, hLcov⟩ := exists_left_path_of_graphD C graphD_hasHamPathBetween_ad.symm
    obtain ⟨pR, hpR, hRsub0, hRcov⟩ :=
      exists_right_induce_path_of_graphD C (fun h ↦ absurd (h ▸ hu) (by decide))
        (fun h ↦ absurd (h ▸ hu) (by decide)) hbd
    have hRsub : ∀ x ∈ pR.support, ∃ v, x = .right v :=
      fun x hx ↦ let ⟨v, _, hv⟩ := hRsub0 x hx; ⟨v, hv⟩
    have hzR : XVertex.right u ∉ pR.support := fun h ↦ by
      obtain ⟨v, hv, heq⟩ := hRsub0 _ h; exact hv (Eq.symm (by injection heq))
    have hzL : XVertex.right u ∉ pL.support := fun h ↦ by
      obtain ⟨_, hw⟩ := hLsub _ h; cases hw
    cases C with
    | empty =>
      refine induce_two_paths_of_disjoint _ _ hpL hpR (disjoint_of_left_right hLsub hRsub)
        ((xGraph_empty_adj_left_right.{u} .a .b).mpr (Or.inl ⟨rfl, rfl⟩)) hzL hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact PEmpty.elim v
      | right v => exact Or.inr (hRcov v (fun h ↦ hx (congrArg XVertex.right h)))
    | nonempty S U W xL xR yL yR =>
      obtain ⟨pC, hpC, hCsub, hCcov⟩ :=
        exists_center_path_of_S S U W xL xR yL yR yL xR hC.2.2.2.2.2.2.2.2.2.1
      have hzC : XVertex.right u ∉ pC.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hCsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_a_center_yL S U W xL xR yL yR) (adj_center_xR_right_b S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact Or.inr (Or.inl (hCcov v))
      | right v => exact Or.inr (Or.inr (hRcov v (fun h ↦ hx (congrArg XVertex.right h))))
  | center u =>
    cases C with
    | empty => exact PEmpty.elim u
    | nonempty S U W xL xR yL yR =>
      have hu : u ∈ U := (mem_xPartA_center_nonempty S U W xL xR yL yR u).mp hz
      have hyL : yL ≠ u := fun h ↦ Set.disjoint_left.mp hC.1.disjoint hu (h ▸ hC.2.2.2.2.2.1)
      have hyR : yR ≠ u := fun h ↦ Set.disjoint_left.mp hC.1.disjoint hu (h ▸ hC.2.2.2.2.2.2.1)
      have hyLyR := hC.2.2.2.2.2.2.2.2.2.2.1 u hu hyL hyR
      obtain ⟨pL, hpL, hLsub, hLcov⟩ :=
        exists_left_path_of_graphD _ graphD_hasHamPathBetween_ad.symm
      obtain ⟨pC, hpC, hCsub0, hCcov⟩ :=
        exists_center_induce_path_of_S S U W xL xR yL yR u yL yR hyL hyR hyLyR
      have hCsub : ∀ x ∈ pC.support, ∃ v, x = .center v :=
        fun x hx ↦ let ⟨v, _, hv⟩ := hCsub0 x hx; ⟨v, hv⟩
      have hzC : XVertex.center u ∉ pC.support := fun h ↦ by
        obtain ⟨v, hv, heq⟩ := hCsub0 _ h; exact hv (Eq.symm (by injection heq))
      obtain ⟨pR, hpR, hRsub, hRcov⟩ := exists_right_path_of_graphD _ graphD_hasHamPathBetween_ad
      have hzL : XVertex.center u ∉ pL.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hLsub _ h; cases hw
      have hzR : XVertex.center u ∉ pR.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hRsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_a_center_yL S U W xL xR yL yR) (adj_center_yR_right_a S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact Or.inr (Or.inl (hCcov v (fun h ↦ hx (congrArg XVertex.center h))))
      | right v => exact Or.inr (Or.inr (hRcov v))

/-- Lemma 4(iii): For every vertex `z ∈ xPartB C`, the deleted graph `xGraph C - z` contains a
Hamiltonian `c_L c_R`-path whenever `C` is admissible. -/
theorem xGraph_induce_ne_hasHamPathBetween_cL_cR {C : CenterGraph.{u}} (hC : C.IsAdmissible)
    {z : XVertex C.Vertex} (hz : z ∈ xPartB C) :
    HasHamPathBetween ((xGraph C).induce {v : XVertex C.Vertex | v ≠ z})
      ⟨xTermCL, fun h ↦ xTermCL_notMem_xPartB C (h ▸ hz)⟩
      ⟨xTermCR, fun h ↦ xTermCR_notMem_xPartB C (h ▸ hz)⟩ := by
  simp only [xTermCL_def, xTermCR_def]
  cases z with
  | left u =>
    have hu : u ∈ blockDPartB := (mem_xPartB_left C u).mp hz
    have hac := graphD_induce_ne_hasHamPathBetween_ac hu
    obtain ⟨pL, hpL, hLsub0, hLcov⟩ :=
      exists_left_induce_path_of_graphD C (fun h ↦ absurd (h ▸ hu) (by decide))
        (fun h ↦ absurd (h ▸ hu) (by decide)) hac.symm
    have hLsub : ∀ x ∈ pL.support, ∃ v, x = .left v :=
      fun x hx ↦ let ⟨v, _, hv⟩ := hLsub0 x hx; ⟨v, hv⟩
    have hzL : XVertex.left u ∉ pL.support := fun h ↦ by
      obtain ⟨v, hv, heq⟩ := hLsub0 _ h; exact hv (Eq.symm (by injection heq))
    obtain ⟨pR, hpR, hRsub, hRcov⟩ := exists_right_path_of_graphD C graphD_hasHamPathBetween_cb.symm
    have hzR : XVertex.left u ∉ pR.support := fun h ↦ by
      obtain ⟨_, hw⟩ := hRsub _ h; cases hw
    cases C with
    | empty =>
      refine induce_two_paths_of_disjoint _ _ hpL hpR (disjoint_of_left_right hLsub hRsub)
        ((xGraph_empty_adj_left_right.{u} .a .b).mpr (Or.inl ⟨rfl, rfl⟩)) hzL hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v (fun h ↦ hx (congrArg XVertex.left h)))
      | center v => exact PEmpty.elim v
      | right v => exact Or.inr (hRcov v)
    | nonempty S U W xL xR yL yR =>
      obtain ⟨pC, hpC, hCsub, hCcov⟩ :=
        exists_center_path_of_S S U W xL xR yL yR yL xR hC.2.2.2.2.2.2.2.2.2.1
      have hzC : XVertex.left u ∉ pC.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hCsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_a_center_yL S U W xL xR yL yR) (adj_center_xR_right_b S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v (fun h ↦ hx (congrArg XVertex.left h)))
      | center v => exact Or.inr (Or.inl (hCcov v))
      | right v => exact Or.inr (Or.inr (hRcov v))
  | right u =>
    have hu : u ∈ blockDPartB := (mem_xPartB_right C u).mp hz
    have hac := graphD_induce_ne_hasHamPathBetween_ac hu
    obtain ⟨pL, hpL, hLsub, hLcov⟩ := exists_left_path_of_graphD C graphD_hasHamPathBetween_cb
    obtain ⟨pR, hpR, hRsub0, hRcov⟩ :=
      exists_right_induce_path_of_graphD C (fun h ↦ absurd (h ▸ hu) (by decide))
        (fun h ↦ absurd (h ▸ hu) (by decide)) hac
    have hRsub : ∀ x ∈ pR.support, ∃ v, x = .right v :=
      fun x hx ↦ let ⟨v, _, hv⟩ := hRsub0 x hx; ⟨v, hv⟩
    have hzR : XVertex.right u ∉ pR.support := fun h ↦ by
      obtain ⟨v, hv, heq⟩ := hRsub0 _ h; exact hv (Eq.symm (by injection heq))
    have hzL : XVertex.right u ∉ pL.support := fun h ↦ by
      obtain ⟨_, hw⟩ := hLsub _ h; cases hw
    cases C with
    | empty =>
      refine induce_two_paths_of_disjoint _ _ hpL hpR (disjoint_of_left_right hLsub hRsub)
        ((xGraph_empty_adj_left_right.{u} .b .a).mpr (Or.inr ⟨rfl, rfl⟩)) hzL hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact PEmpty.elim v
      | right v => exact Or.inr (hRcov v (fun h ↦ hx (congrArg XVertex.right h)))
    | nonempty S U W xL xR yL yR =>
      obtain ⟨pC, hpC, hCsub, hCcov⟩ :=
        exists_center_path_of_S S U W xL xR yL yR xL yR hC.2.2.2.2.2.2.2.2.1
      have hzC : XVertex.right u ∉ pC.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hCsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_b_center_xL S U W xL xR yL yR) (adj_center_yR_right_a S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact Or.inr (Or.inl (hCcov v))
      | right v => exact Or.inr (Or.inr (hRcov v (fun h ↦ hx (congrArg XVertex.right h))))
  | center u =>
    cases C with
    | empty => exact PEmpty.elim u
    | nonempty S U W xL xR yL yR =>
      have hu : u ∈ W := (mem_xPartB_center_nonempty S U W xL xR yL yR u).mp hz
      have hxL : xL ≠ u := fun h ↦ Set.disjoint_right.mp hC.1.disjoint hu (h ▸ hC.2.2.2.1)
      have hxR : xR ≠ u := fun h ↦ Set.disjoint_right.mp hC.1.disjoint hu (h ▸ hC.2.2.2.2.1)
      have hxLxR := hC.2.2.2.2.2.2.2.2.2.2.2 u hu hxL hxR
      obtain ⟨pL, hpL, hLsub, hLcov⟩ := exists_left_path_of_graphD _ graphD_hasHamPathBetween_cb
      obtain ⟨pC, hpC, hCsub0, hCcov⟩ :=
        exists_center_induce_path_of_S S U W xL xR yL yR u xL xR hxL hxR hxLxR
      have hCsub : ∀ x ∈ pC.support, ∃ v, x = .center v :=
        fun x hx ↦ let ⟨v, _, hv⟩ := hCsub0 x hx; ⟨v, hv⟩
      have hzC : XVertex.center u ∉ pC.support := fun h ↦ by
        obtain ⟨v, hv, heq⟩ := hCsub0 _ h; exact hv (Eq.symm (by injection heq))
      obtain ⟨pR, hpR, hRsub, hRcov⟩ :=
        exists_right_path_of_graphD _ graphD_hasHamPathBetween_cb.symm
      have hzL : XVertex.center u ∉ pL.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hLsub _ h; cases hw
      have hzR : XVertex.center u ∉ pR.support := fun h ↦ by
        obtain ⟨_, hw⟩ := hRsub _ h; cases hw
      refine induce_three_paths_of_disjoint _ _ hpL hpC hpR
        (disjoint_of_left_center hLsub hCsub) (disjoint_of_left_right hLsub hRsub)
        (disjoint_of_center_right hCsub hRsub)
        (adj_left_b_center_xL S U W xL xR yL yR) (adj_center_xR_right_b S U W xL xR yL yR)
        hzL hzC hzR fun x hx ↦ ?_
      cases x with
      | left v => exact Or.inl (hLcov v)
      | center v => exact Or.inr (Or.inl (hCcov v (fun h ↦ hx (congrArg XVertex.center h))))
      | right v => exact Or.inr (Or.inr (hRcov v))

end LemmaXDeletion

end Papers.arxiv_2611_23018

