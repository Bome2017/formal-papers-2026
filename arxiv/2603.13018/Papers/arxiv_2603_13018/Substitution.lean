module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13018.GenInitAndCPS

import Mathlib.Logic.Equiv.Basic

/-!
# Failure of Compound Instantiation and Valid Substitution Fragments

Formalization of Section 2 (`lem:rename`) and Section 4 (`rem:nosubst`, "Failure of compound
instantiation"): the explicit counterexample showing that closed neutral compound instantiation
fails under atomic-quantifier operational semantics (`OpDerives` and `SearchDerives`) even when
`P ⊢_O ∀ X, X ⊃ q` holds, together with atomic substitution (`lem:rename`) and closed neutral
substitution for quantifier-free programs and goals.

## Main declarations

- `Papers.«arxiv-2603.13018».LPFormula.substAtom_openBVar`: substitution commutes with `openBVar`
  for closed replacements.
- `Papers.«arxiv-2603.13018».not_opDerives_substAtom_compound`,
  `Papers.«arxiv-2603.13018».not_searchDerives_substAtom_compound`,
  `Papers.«arxiv-2603.13018».not_opDerives_substAtom_compound_nat`:
  Remark `rem:nosubst` counterexample (`P = {∀ Y, Y ⊃ q}`, `G = p ⊃ q`, `F = a ⊃ a`) showing
  `P ⊢_O p ⊃ q` and `P ⊢_O ∀ X, X ⊃ q` while `P ⊬_O (a ⊃ a) ⊃ q`.
- `Papers.«arxiv-2603.13018».opDerives_substAtom_atomic`,
  `Papers.«arxiv-2603.13018».searchDerives_substAtom_atomic`:
  atomic substitution (`lem:rename`) for arbitrary programs and goals.
- `Papers.«arxiv-2603.13018».opDerives_substAtom_of_quantifierFree`,
  `Papers.«arxiv-2603.13018».searchDerives_substAtom_of_quantifierFree`,
  `Papers.«arxiv-2603.13018».opDerives_substAtom_of_quantifierFree_finite`:
  closed neutral substitution for quantifier-free programs and goals.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2
  `lem:rename` and Section 4 `rem:nosubst`).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section Substitution

variable {At : Type u}

/-- Substituting a closed formula `F` for atom `x` commutes with `openBVar k u`. -/
theorem LPFormula.substAtom_openBVar {x : At} {F u : LPFormula At} (hF : F.IsClosed) (k : ℕ)
    (φ : LPFormula At) :
    (φ.openBVar k u).substAtom x F = (φ.substAtom x F).openBVar k (u.substAtom x F) := by
  induction φ generalizing k with
  | atom b =>
    by_cases hbx : b = x
    · subst hbx
      simp [LPFormula.openBVar_of_isClosedAt (LPFormula.isClosedAt_mono (Nat.zero_le k) hF)]
    · simp [hbx]
  | bvar n => by_cases hnk : n = k <;> simp [hnk]
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

/-- Counterexample for Remark `rem:nosubst` ("Failure of compound instantiation"): for
`P = {∀ Y, Y ⊃ q}`, `G = p ⊃ q`, and `F = a ⊃ a` with `p ≠ q` and `q ≠ a` (strictly
generalizing the distinct-atoms assumption on `p, q, a`), every standing hypothesis holds and
both `P ⊢_O p ⊃ q` and `P ⊢_O ∀ X, X ⊃ q` succeed, yet `P ⊬_O (a ⊃ a) ⊃ q`. -/
theorem not_opDerives_substAtom_compound [Infinite At] (p q a : At)
    (hpq : p ≠ q) (hqa : q ≠ a) :
    let P : Set (LPFormula At) := {.all (.imp (.bvar 0) (.atom q))}
    let G : LPFormula At := .imp (.atom p) (.atom q)
    let F : LPFormula At := .imp (.atom a) (.atom a)
    P.Finite ∧ (∀ D ∈ P, D.IsClosed ∧ D.IsDefinite) ∧
      G.IsClosed ∧ G.IsGoal ∧ (p ∉ LPFormula.atomsSet P) ∧
      F.IsNeutral ∧ F.IsClosed ∧
      OpDerives P G ∧ OpDerives P (.all (.imp (.bvar 0) (.atom q))) ∧
      ¬ OpDerives P (G.substAtom p F) := by
  intro P G F
  have hImp : ∀ x : At, OpDerives P (.imp (.atom x) (.atom q)) := fun x ↦
    .imp (.focus (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (.all (b := x) (by simpa using Focus.imp .atom (.focus (Set.mem_insert _ _) .atom))))
  refine ⟨Set.finite_singleton _, ?_, by simp [G], by simp [G], ?_, by simp [F], by simp [F],
    hImp p, ?_, ?_⟩
  · intro D hD
    rw [Set.mem_singleton_iff] at hD
    subst hD
    simp [LPFormula.isClosed_all]
  · rintro ⟨D, hD, ha⟩
    rw [Set.mem_singleton_iff] at hD
    subst hD
    simp only [LPFormula.atoms_all, LPFormula.atoms_imp, LPFormula.atoms_bvar,
      LPFormula.atoms_atom, Set.empty_union, Set.mem_singleton_iff] at ha
    exact hpq ha
  · obtain ⟨c, hcP, hcb⟩ := LPFormula.exists_fresh_atom (Set.finite_singleton _)
      (.imp (.bvar 0) (.atom q))
    exact .all hcP hcb (by simpa using hImp c)
  · intro h
    have hSub : OpDerives (insert F P) (.atom q) := by
      simpa [G, F, hpq.symm] using OpDerives.imp_iff.mp h
    have hRec :
        ∀ Q H, OpDerives Q H →
          (∀ D ∈ Q,
            D = .all (.imp (.bvar 0) (.atom q)) ∨ D = F ∨
              ∃ b : At, D = .imp (.atom b) (.atom q)) →
          (∀ x : At, H ≠ .atom x) := by
      intro Q H hder
      exact @OpDerives.rec At
        (fun Q H _ ↦
          (∀ D ∈ Q,
            D = .all (.imp (.bvar 0) (.atom q)) ∨ D = F ∨
              ∃ b : At, D = .imp (.atom b) (.atom q)) →
          ∀ x : At, H ≠ .atom x)
        (fun Q D x _ ↦
          (∀ E ∈ Q,
            E = .all (.imp (.bvar 0) (.atom q)) ∨ E = F ∨
              ∃ b : At, E = .imp (.atom b) (.atom q)) →
          (D = .all (.imp (.bvar 0) (.atom q)) ∨ D = F ∨
            ∃ b : At, D = .imp (.atom b) (.atom q)) → False)
        (fun hD _ ihf hQ x heq ↦ by cases heq; exact ihf hQ (hQ _ hD))
        (fun _ _ _ _ _ _ heq ↦ by cases heq)
        (fun _ _ _ _ heq ↦ by cases heq)
        (fun _ _ _ _ heq ↦ by cases heq)
        (fun _ _ _ _ heq ↦ by cases heq)
        (fun _ _ _ _ _ _ heq ↦ by cases heq)
        (fun _ hD ↦ by
          rcases hD with h | h | ⟨b, h⟩
          · cases h
          · simp only [F] at h
            cases h
          · cases h)
        (fun _ _ _ hD ↦ by
          rcases hD with h | h | ⟨b, h⟩
          · cases h
          · simp only [F] at h
            cases h
          · cases h)
        (fun _ _ _ hD ↦ by
          rcases hD with h | h | ⟨b, h⟩
          · cases h
          · simp only [F] at h
            cases h
          · cases h)
        (fun _ _ _ ihg hQ hD ↦ by
          rcases hD with h | h | ⟨b, h⟩
          · cases h
          · simp only [F] at h
            cases h
            exact ihg hQ a rfl
          · cases h
            exact ihg hQ b rfl)
        (fun _ ihf hQ hD ↦ by
          rcases hD with h | h | ⟨b, h⟩
          · cases h
            exact ihf hQ (Or.inr (Or.inr ⟨_, rfl⟩))
          · simp only [F] at h
            cases h
          · cases h)
        Q H hder
    rcases OpDerives.atom_iff.mp hSub with ⟨D, hD, hf⟩
    rcases Set.mem_insert_iff.mp hD with rfl | hDP
    · exact hqa.symm hf.imp_elim.1.atom_eq
    · rw [Set.mem_singleton_iff] at hDP
      subst hDP
      rcases hf with _ | _ | _ | _ | hfAll
      refine hRec (insert F P) (.atom _) hfAll.imp_elim.2 (fun E hE ↦ ?_) _ rfl
      rcases Set.mem_insert_iff.mp hE with rfl | hEP
      · exact Or.inr (Or.inl rfl)
      · rw [Set.mem_singleton_iff] at hEP
        exact Or.inl hEP

/-- `SearchDerives` version of Remark `rem:nosubst` ("Failure of compound instantiation"). -/
theorem not_searchDerives_substAtom_compound [Infinite At] (p q a : At)
    (hpq : p ≠ q) (hqa : q ≠ a) :
    let P : Set (LPFormula At) := {.all (.imp (.bvar 0) (.atom q))}
    let G : LPFormula At := .imp (.atom p) (.atom q)
    let F : LPFormula At := .imp (.atom a) (.atom a)
    P.Finite ∧ (∀ D ∈ P, D.IsClosed ∧ D.IsDefinite) ∧
      G.IsClosed ∧ G.IsGoal ∧ (p ∉ LPFormula.atomsSet P) ∧
      F.IsNeutral ∧ F.IsClosed ∧
      SearchDerives P G ∧ SearchDerives P (.all (.imp (.bvar 0) (.atom q))) ∧
      ¬ SearchDerives P (G.substAtom p F) := by
  simpa only [searchDerives_iff_opDerives] using
    not_opDerives_substAtom_compound p q a hpq hqa

/-- Concrete zero-hypothesis counterexample over `ℕ` (`p = 0`, `q = 1`, `a = 2`) witnessing
Remark `rem:nosubst` ("Failure of compound instantiation"). -/
theorem not_opDerives_substAtom_compound_nat :
    let P : Set (LPFormula ℕ) := {.all (.imp (.bvar 0) (.atom 1))}
    let G : LPFormula ℕ := .imp (.atom 0) (.atom 1)
    let F : LPFormula ℕ := .imp (.atom 2) (.atom 2)
    P.Finite ∧ (∀ D ∈ P, D.IsClosed ∧ D.IsDefinite) ∧
      G.IsClosed ∧ G.IsGoal ∧ (0 ∉ LPFormula.atomsSet P) ∧
      F.IsNeutral ∧ F.IsClosed ∧
      OpDerives P G ∧ OpDerives P (.all (.imp (.bvar 0) (.atom 1))) ∧
      ¬ OpDerives P (G.substAtom 0 F) :=
  not_opDerives_substAtom_compound 0 1 2 (by decide) (by decide)

/-- Atomic substitution (`lem:rename`, single-atom specialization in `rem:nosubst`): replacing an
atom `x` not occurring in `P` by an arbitrary atom `y` preserves `OpDerives` for arbitrary programs
`P` (with `(atomsSet P)ᶜ.Infinite`) and goals `G`. -/
theorem opDerives_substAtom_atomic {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {x y : At} (hx : x ∉ LPFormula.atomsSet P)
    {G : LPFormula At} (h : OpDerives P G) :
    OpDerives P (G.substAtom x (.atom y)) := by
  classical
  let f : At → At := fun z ↦ if z = x then y else z
  have hfin : {z : At | f z ≠ z}.Finite := by
    refine (Set.finite_singleton x).subset ?_
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hne
    apply hz
    simp [f, hne]
  have hPmap : (fun E : LPFormula At ↦ E.map f) '' P = P := by
    ext D
    constructor
    · rintro ⟨E, hE, rfl⟩
      have hfix : E.map f = E := LPFormula.map_id_of_eq_on fun z hz ↦ by
        have hzx : z ≠ x := fun heq ↦ hx ⟨E, hE, heq ▸ hz⟩
        simp [f, hzx]
      change E.map f ∈ P
      rwa [hfix]
    · intro hD
      refine ⟨D, hD, LPFormula.map_id_of_eq_on fun z hz ↦ ?_⟩
      have hzx : z ≠ x := fun heq ↦ hx ⟨D, hD, heq ▸ hz⟩
      simp [f, hzx]
  have hGmap : ∀ H : LPFormula At, H.map f = H.substAtom x (.atom y) := by
    intro H
    induction H with
    | atom a => by_cases hax : a = x <;> simp [f, hax]
    | bvar n => rfl
    | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | all _ ih => simp [ih]
  have hMap := opDerives_map_finiteSupport f hfin hPinf h
  rwa [hPmap, hGmap G] at hMap

/-- Atomic substitution (`lem:rename`, single-atom specialization in `rem:nosubst`) for
`SearchDerives`: replacing an atom `x` not occurring in `P` by an arbitrary atom `y` preserves
`SearchDerives` when `(atomsSet P)ᶜ.Infinite`. -/
theorem searchDerives_substAtom_atomic {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {x y : At} (hx : x ∉ LPFormula.atomsSet P)
    {G : LPFormula At} (h : SearchDerives P G) :
    SearchDerives P (G.substAtom x (.atom y)) :=
  searchDerives_iff_opDerives.mpr
    (opDerives_substAtom_atomic hPinf hx (searchDerives_iff_opDerives.mp h))

private theorem opDerives_replace_clause {P : Set (LPFormula At)} {D₀ D₁ G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hStep : ∀ R : Set (LPFormula At), ∀ a : At, insert D₁ P ⊆ R →
      (LPFormula.atomsSet R)ᶜ.Infinite → Focus R D₀ a → Focus R D₁ a)
    (h : OpDerives (insert D₀ P) G) :
    OpDerives (insert D₁ P) G := by
  classical
  have hRec :
      ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' insert D₀ P ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        OpDerives (insert D₁ R) (G.map e) := by
    refine @OpDerives.rec At
      (fun Q H _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' Q ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        OpDerives (insert D₁ R) (H.map e))
      (fun Q D a _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' Q ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        Focus (insert D₁ R) (D.map e) (e a))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (insert D₀ P) G h
    · intro Q D a hDQ _ ihf e R hSub hPR hRinf
      have hf := ihf e R hSub hPR hRinf
      have hMem : D.map e ∈ insert D₀ R := hSub (Set.mem_image_of_mem _ hDQ)
      rcases Set.mem_insert_iff.mp hMem with hEqD | hDR
      · rw [hEqD] at hf
        have hInsInf : (LPFormula.atomsSet (insert D₁ R))ᶜ.Infinite :=
          atomsSet_compl_insert hRinf D₁
        exact .focus (Set.mem_insert _ _)
          (hStep (insert D₁ R) (e a) (Set.insert_subset_insert hPR) hInsInf hf)
      · exact .focus (Set.mem_insert_of_mem _ hDR) hf
    · intro Q G₁ G₂ _ _ ih₁ ih₂ e R hSub hPR hRinf
      exact .and (ih₁ e R hSub hPR hRinf) (ih₂ e R hSub hPR hRinf)
    · intro Q G₁ G₂ _ ih e R hSub hPR hRinf
      exact .orLeft (ih e R hSub hPR hRinf)
    · intro Q G₁ G₂ _ ih e R hSub hPR hRinf
      exact .orRight (ih e R hSub hPR hRinf)
    · intro Q E₁ G₁ _ ih e R hSub hPR hRinf
      apply OpDerives.imp
      rw [Set.insert_comm]
      have hSub' :
          (fun E : LPFormula At ↦ E.map e) '' insert E₁ Q ⊆ insert D₀ (insert (E₁.map e) R) := by
        rw [Set.image_insert_eq]
        rintro φ (rfl | hφ)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · rcases hSub hφ with hEq | hR'
          · exact hEq ▸ Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hR')
      have hInsInf : (LPFormula.atomsSet (insert (E₁.map e) R))ᶜ.Infinite :=
        atomsSet_compl_insert hRinf (E₁.map e)
      exact ih e (insert (E₁.map e) R) hSub' (hPR.trans (Set.subset_insert _ _)) hInsInf
    · intro Q body a haQ hab _ ih e R hSub hPR hRinf
      have hBad : (D₁.atoms ∪ D₀.atoms ∪ (body.map e).atoms).Finite :=
        (D₁.atoms_finite.union D₀.atoms_finite).union (body.map e).atoms_finite
      obtain ⟨b, hbR, hbBad⟩ := (hRinf.sdiff hBad).nonempty
      have hbD₁ : b ∉ D₁.atoms := fun hmem ↦ hbBad (Or.inl (Or.inl hmem))
      have hbD₀ : b ∉ D₀.atoms := fun hmem ↦ hbBad (Or.inl (Or.inr hmem))
      have hbb : b ∉ (body.map e).atoms := fun hmem ↦ hbBad (Or.inr hmem)
      have hbIns₁ : b ∉ LPFormula.atomsSet (insert D₁ R) := by
        rw [LPFormula.atomsSet_insert]
        rintro (hmem | hmem)
        · exact hbD₁ hmem
        · exact hbR hmem
      let g : Equiv.Perm At := Equiv.swap (e a) b
      let e' : Equiv.Perm At := e.trans g
      have hfix : ∀ E ∈ Q, (E.map e).map g = E.map e := by
        intro E hEQ
        refine LPFormula.map_id_of_eq_on fun x hx ↦ ?_
        have hxa : x ≠ e a := by
          intro heq
          rw [LPFormula.atoms_map] at hx
          rcases hx with ⟨y, hy, hye⟩
          exact haQ ⟨E, hEQ, e.injective (hye.trans heq) ▸ hy⟩
        have hxb : x ≠ b := by
          intro heq
          rcases hSub (Set.mem_image_of_mem (LPFormula.map e) hEQ) with hEqD₀ | hER
          · exact hbD₀ (heq ▸ hEqD₀ ▸ hx)
          · exact hbR ⟨E.map e, hER, heq ▸ hx⟩
        exact Equiv.swap_apply_of_ne_of_ne hxa hxb
      have hMapEq :
          (fun E : LPFormula At ↦ E.map e') '' Q = (fun E : LPFormula At ↦ E.map e) '' Q := by
        ext φ
        simp only [Set.mem_image, e', Equiv.coe_trans]
        constructor
        · rintro ⟨E, hEQ, rfl⟩
          refine ⟨E, hEQ, ?_⟩
          change E.map e = E.map (g ∘ e)
          rw [LPFormula.map_comp]
          exact (hfix E hEQ).symm
        · rintro ⟨E, hEQ, rfl⟩
          refine ⟨E, hEQ, ?_⟩
          change E.map (g ∘ e) = E.map e
          rw [LPFormula.map_comp]
          exact hfix E hEQ
      have hfaBody : e a ∉ (body.map e).atoms := by
        rw [LPFormula.atoms_map]
        rintro ⟨y, hy, hya⟩
        exact hab (e.injective hya ▸ hy)
      have hfixBody : (body.map e).map g = body.map e := LPFormula.map_id_of_eq_on fun x hx ↦ by
        have hxa : x ≠ e a := fun heq ↦ hfaBody (heq ▸ hx)
        have hxb : x ≠ b := fun heq ↦ hbb (heq ▸ hx)
        exact Equiv.swap_apply_of_ne_of_ne hxa hxb
      have hOpen : (body.openAtom a).map e' = (body.map e).openAtom b := by
        rw [LPFormula.map_openAtom]
        have hbm : body.map e' = body.map e := by
          change body.map (g ∘ e) = body.map e
          rw [LPFormula.map_comp]
          exact hfixBody
        have heb : e' a = b := by simp [e', g]
        rw [hbm, heb]
      have hSub' : (fun E : LPFormula At ↦ E.map e') '' Q ⊆ insert D₀ R := by
        rwa [hMapEq]
      have ih' := ih e' R hSub' hPR hRinf
      rw [hOpen] at ih'
      exact .all hbIns₁ hbb ih'
    · intro _ _ _ _ _ _ _; exact .atom
    · intro Q E₁ E₂ a _ ih e R hSub hPR hRinf
      exact .andLeft (ih e R hSub hPR hRinf)
    · intro Q E₁ E₂ a _ ih e R hSub hPR hRinf
      exact .andRight (ih e R hSub hPR hRinf)
    · intro Q G₁ E₁ a _ _ ihf ihg e R hSub hPR hRinf
      exact .imp (ihf e R hSub hPR hRinf) (ihg e R hSub hPR hRinf)
    · intro Q body b a _ ih e R hSub hPR hRinf
      have hOpen : (body.openAtom b).map e = (body.map e).openAtom (e b) :=
        LPFormula.map_openAtom e body b
      have ih' := ih e R hSub hPR hRinf
      rw [hOpen] at ih'
      exact .all ih'
  have hFinal := hRec (Equiv.refl At) P (by simp) Set.Subset.rfl hPinf
  simpa using hFinal

private theorem opDerives_and_left_elim {P : Set (LPFormula At)} {D₁ D₂ G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) (h : OpDerives (insert D₁ P) G) :
    OpDerives (insert (.and D₁ D₂) P) G :=
  opDerives_replace_clause hPinf (fun _ _ _ _ hf ↦ .andLeft hf) h

private theorem opDerives_and_right_elim {P : Set (LPFormula At)} {D₁ D₂ G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) (h : OpDerives (insert D₂ P) G) :
    OpDerives (insert (.and D₁ D₂) P) G :=
  opDerives_replace_clause hPinf (fun _ _ _ _ hf ↦ .andRight hf) h

private theorem opDerives_imp_elim {P : Set (LPFormula At)} {G₀ D₀ G : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hG₀ : OpDerives P G₀) (h : OpDerives (insert D₀ P) G) :
    OpDerives (insert (.imp G₀ D₀) P) G :=
  opDerives_replace_clause hPinf
    (fun _ _ hR hRinf hf ↦ .imp hf (opDerives_mono (Set.Subset.trans (Set.subset_insert _ _) hR)
      hRinf hG₀))
    h

/-- Quantifier-free closed-neutral substitution (cf. `rem:nosubst`): substitution by any closed
neutral `F` preserves `OpDerives` when `P` and `G` are quantifier-free (and `P` leaves infinitely
many fresh atoms). -/
theorem opDerives_substAtom_of_quantifierFree {P : Set (LPFormula At)}
    {x : At} {F G : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPqf : ∀ D ∈ P, D.IsQuantifierFree) (hPc : ∀ D ∈ P, D.IsClosed)
    (hGqf : G.IsQuantifierFree) (hGc : G.IsClosed)
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hx : x ∉ LPFormula.atomsSet P) (h : OpDerives P G) :
    OpDerives P (G.substAtom x F) := by
  let substImg (Q : Set (LPFormula At)) : Set (LPFormula At) :=
    (fun E : LPFormula At ↦ E.substAtom x F) '' Q
  have hQ'inf : ∀ Q : Set (LPFormula At), (LPFormula.atomsSet Q)ᶜ.Infinite →
      (LPFormula.atomsSet (substImg Q))ᶜ.Infinite := by
    intro Q hQinf
    refine atomsSet_compl_sdiff_finite hQinf F.atoms_finite ?_
    rintro y ⟨φ, ⟨E, hEQ, rfl⟩, hy⟩
    rcases LPFormula.atoms_substAtom_subset x F E hy with ⟨hyE, _⟩ | hyF
    · exact Or.inl ⟨E, hEQ, hyE⟩
    · exact Or.inr hyF
  have hMut :
      (∀ D ∈ P, D.IsQuantifierFree ∧ D.IsClosed) →
        G.IsQuantifierFree → G.IsClosed → (LPFormula.atomsSet P)ᶜ.Infinite →
        OpDerives (substImg P) (G.substAtom x F) := by
    refine @OpDerives.rec At
      (fun Q H _ ↦ (∀ D ∈ Q, D.IsQuantifierFree ∧ D.IsClosed) →
        H.IsQuantifierFree → H.IsClosed → (LPFormula.atomsSet Q)ᶜ.Infinite →
        OpDerives (substImg Q) (H.substAtom x F))
      (fun Q D a _ ↦ (∀ E ∈ Q, E.IsQuantifierFree ∧ E.IsClosed) →
        D.IsQuantifierFree → D.IsClosed → (LPFormula.atomsSet Q)ᶜ.Infinite →
        OpDerives (insert (D.substAtom x F) (substImg Q)) ((LPFormula.atom a).substAtom x F))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P G h
    · intro Q D a hDQ _ ihf hQ _ _ hQinf
      have hD := hQ D hDQ
      have hSub := ihf hQ hD.1 hD.2 hQinf
      have hIns : insert (D.substAtom x F) (substImg Q) = substImg Q :=
        Set.insert_eq_of_mem (Set.mem_image_of_mem _ hDQ)
      rwa [hIns] at hSub
    · intro Q G₁ G₂ _ _ ih₁ ih₂ hQ hAnd hAndc hQinf
      exact .and
        (ih₁ hQ ((LPFormula.isQuantifierFree_and _ _).mp hAnd).1
          ((LPFormula.isClosed_and _ _).mp hAndc).1 hQinf)
        (ih₂ hQ ((LPFormula.isQuantifierFree_and _ _).mp hAnd).2
          ((LPFormula.isClosed_and _ _).mp hAndc).2 hQinf)
    · intro Q G₁ G₂ _ ih hQ hOr hOrc hQinf
      exact .orLeft (ih hQ ((LPFormula.isQuantifierFree_or _ _).mp hOr).1
        ((LPFormula.isClosed_or _ _).mp hOrc).1 hQinf)
    · intro Q G₁ G₂ _ ih hQ hOr hOrc hQinf
      exact .orRight (ih hQ ((LPFormula.isQuantifierFree_or _ _).mp hOr).2
        ((LPFormula.isClosed_or _ _).mp hOrc).2 hQinf)
    · intro Q D₀ G₀ _ ih hQ hImp hImpc hQinf
      have hD₀qf : D₀.IsQuantifierFree := ((LPFormula.isQuantifierFree_imp _ _).mp hImp).1
      have hG₀qf : G₀.IsQuantifierFree := ((LPFormula.isQuantifierFree_imp _ _).mp hImp).2
      have hD₀c : D₀.IsClosed := ((LPFormula.isClosed_imp _ _).mp hImpc).1
      have hG₀c : G₀.IsClosed := ((LPFormula.isClosed_imp _ _).mp hImpc).2
      have hInsInf : (LPFormula.atomsSet (insert D₀ Q))ᶜ.Infinite :=
        atomsSet_compl_insert hQinf D₀
      have hInsQ : ∀ E ∈ insert D₀ Q, E.IsQuantifierFree ∧ E.IsClosed := by
        intro E hE
        rcases Set.mem_insert_iff.mp hE with rfl | hEQ
        · exact ⟨hD₀qf, hD₀c⟩
        · exact hQ E hEQ
      have hSub := ih hInsQ hG₀qf hG₀c hInsInf
      rw [LPFormula.substAtom_imp]
      apply OpDerives.imp
      simpa [substImg, Set.image_insert_eq] using hSub
    · intro _ _ _ _ _ _ _ _ hAll _ _
      exact False.elim hAll
    · intro Q a _ hAt _ hQinf
      by_cases hax : a = x
      · subst hax
        rw [LPFormula.substAtom_atom_self]
        apply opDerives_gen_init hFn hFc
        exact atomsSet_compl_insert (hQ'inf Q hQinf) F
      · rw [LPFormula.substAtom_atom_of_ne hax]
        exact .focus (Set.mem_insert _ _) .atom
    · intro Q D₁ D₂ a _ ih hQ hAnd hAndc hQinf
      have hD₁qf : D₁.IsQuantifierFree := ((LPFormula.isQuantifierFree_and _ _).mp hAnd).1
      have hD₁c : D₁.IsClosed := ((LPFormula.isClosed_and _ _).mp hAndc).1
      rw [LPFormula.substAtom_and]
      exact opDerives_and_left_elim (hQ'inf Q hQinf) (ih hQ hD₁qf hD₁c hQinf)
    · intro Q D₁ D₂ a _ ih hQ hAnd hAndc hQinf
      have hD₂qf : D₂.IsQuantifierFree := ((LPFormula.isQuantifierFree_and _ _).mp hAnd).2
      have hD₂c : D₂.IsClosed := ((LPFormula.isClosed_and _ _).mp hAndc).2
      rw [LPFormula.substAtom_and]
      exact opDerives_and_right_elim (hQ'inf Q hQinf) (ih hQ hD₂qf hD₂c hQinf)
    · intro Q G₀ D₀ a _ _ ihf ihg hQ hImp hImpc hQinf
      have hG₀qf : G₀.IsQuantifierFree := ((LPFormula.isQuantifierFree_imp _ _).mp hImp).1
      have hD₀qf : D₀.IsQuantifierFree := ((LPFormula.isQuantifierFree_imp _ _).mp hImp).2
      have hG₀c : G₀.IsClosed := ((LPFormula.isClosed_imp _ _).mp hImpc).1
      have hD₀c : D₀.IsClosed := ((LPFormula.isClosed_imp _ _).mp hImpc).2
      rw [LPFormula.substAtom_imp]
      exact opDerives_imp_elim (hQ'inf Q hQinf) (ihg hQ hG₀qf hG₀c hQinf)
        (ihf hQ hD₀qf hD₀c hQinf)
    · intro _ _ _ _ _ _ _ hAll _ _
      exact False.elim hAll
  have hPmap : substImg P = P := by
    ext D
    constructor
    · rintro ⟨E, hEP, rfl⟩
      have hxE : x ∉ E.atoms := fun hmem ↦ hx ⟨E, hEP, hmem⟩
      change E.substAtom x F ∈ P
      rwa [LPFormula.substAtom_of_not_mem hxE]
    · intro hDP
      have hxD : x ∉ D.atoms := fun hmem ↦ hx ⟨D, hDP, hmem⟩
      exact ⟨D, hDP, LPFormula.substAtom_of_not_mem hxD⟩
  have hRes := hMut (fun D hD ↦ ⟨hPqf D hD, hPc D hD⟩) hGqf hGc hPinf
  rwa [hPmap] at hRes

/-- Quantifier-free closed-neutral substitution (cf. `rem:nosubst`) for `SearchDerives`:
substitution by any closed neutral `F` preserves `SearchDerives` when `P` and `G` are
quantifier-free and `P` leaves infinitely many fresh atoms. -/
theorem searchDerives_substAtom_of_quantifierFree {P : Set (LPFormula At)}
    {x : At} {F G : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPqf : ∀ D ∈ P, D.IsQuantifierFree) (hPc : ∀ D ∈ P, D.IsClosed)
    (hGqf : G.IsQuantifierFree) (hGc : G.IsClosed)
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hx : x ∉ LPFormula.atomsSet P) (h : SearchDerives P G) :
    SearchDerives P (G.substAtom x F) :=
  searchDerives_iff_opDerives.mpr
    (opDerives_substAtom_of_quantifierFree hFn hFc hPqf hPc hGqf hGc hPinf hx
      (searchDerives_iff_opDerives.mp h))

/-- Finite-program specialization of `opDerives_substAtom_of_quantifierFree` over
`[Infinite At]`. -/
theorem opDerives_substAtom_of_quantifierFree_finite [Infinite At] {P : Set (LPFormula At)}
    (hPfin : P.Finite) {x : At} {F G : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPqf : ∀ D ∈ P, D.IsQuantifierFree) (hPc : ∀ D ∈ P, D.IsClosed)
    (hGqf : G.IsQuantifierFree) (hGc : G.IsClosed)
    (hx : x ∉ LPFormula.atomsSet P) (h : OpDerives P G) :
    OpDerives P (G.substAtom x F) :=
  opDerives_substAtom_of_quantifierFree hFn hFc hPqf hPc hGqf hGc
    (LPFormula.atomsSet_finite hPfin).infinite_compl hx h

end Substitution

end Papers.arxiv_2603_13018
