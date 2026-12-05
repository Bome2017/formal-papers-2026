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

public import Papers.arxiv_2603_13018.Substitution

import Mathlib.Logic.Equiv.Basic

/-!
# Neutral-Instantiation Operational Semantics and General Substitution

Operational semantics `OpDerivesNeutral` (`FocusNeutral`) strengthening the atomic-instantiation
`\textsc{Instance}` rule (which fails compound substitution in Section 4 `rem:nosubst`) to permit
arbitrary closed neutral instantiations `U`, together with sound embeddings `OpDerives.toNeutral`
and `SearchDerives.toNeutral`, monotonicity (`opDerivesNeutral_mono`), and general closed-neutral
substitution (`opDerivesNeutral_substAtom`) recovered under that strengthened rule.

## Main declarations

- `Papers.«arxiv-2603.13018».OpDerivesNeutral`, `Papers.«arxiv-2603.13018».FocusNeutral`:
  operational semantics strengthening atomic instantiation (`rem:nosubst`) to arbitrary closed
  neutral formula instantiation in `\textsc{Instance}`.
- `Papers.«arxiv-2603.13018».OpDerives.toNeutral`,
  `Papers.«arxiv-2603.13018».SearchDerives.toNeutral`: sound embeddings from `OpDerives` and
  `SearchDerives`.
- `Papers.«arxiv-2603.13018».opDerivesNeutral_mono`: monotonicity under program extension.
- `Papers.«arxiv-2603.13018».opDerivesNeutral_substAtom`,
  `Papers.«arxiv-2603.13018».opDerivesNeutral_substAtom_finite`: general closed-neutral
  substitution recovered when strengthening atomic instantiation (`rem:nosubst`) to arbitrary
  closed-neutral instantiation.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 4,
  Remark `rem:nosubst`).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section NeutralSemantics

variable {At : Type u}

private theorem mem_atoms_substAtom_of_ne {x b : At} (hbx : b ≠ x) {F φ : LPFormula At}
    (hφ : b ∈ φ.atoms) : b ∈ (φ.substAtom x F).atoms := by
  induction φ with
  | atom c =>
    simp only [LPFormula.atoms_atom, Set.mem_singleton_iff] at hφ
    subst hφ
    simp [hbx]
  | bvar _ => simp at hφ
  | imp _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    rcases hφ with hφ | hφ
    · exact Or.inl (ih₁ hφ)
    · exact Or.inr (ih₂ hφ)
  | all _ ih => exact ih hφ

private theorem map_openAtom_swap [DecidableEq At] (e : Equiv.Perm At) (body : LPFormula At)
    {a b : At} (ha : a ∉ body.atoms) (hb : b ∉ (body.map e).atoms) :
    (body.openAtom a).map (e.trans (Equiv.swap (e a) b)) = (body.map e).openAtom b := by
  rw [LPFormula.map_openAtom]
  have hfa : e a ∉ (body.map e).atoms := by
    rw [LPFormula.atoms_map]
    rintro ⟨y, hy, hya⟩
    exact ha (e.injective hya ▸ hy)
  have hfix : (body.map e).map (Equiv.swap (e a) b) = body.map e :=
    LPFormula.map_id_of_eq_on fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hfa (h ▸ hx)) (fun h ↦ hb (h ▸ hx))
  have hbm : body.map (e.trans (Equiv.swap (e a) b)) = body.map e := by
    change body.map (Equiv.swap (e a) b ∘ e) = body.map e
    rw [LPFormula.map_comp]
    exact hfix
  have heb : (e.trans (Equiv.swap (e a) b)) a = b := by simp
  rw [hbm, heb]

private theorem image_map_swap [DecidableEq At] (e : Equiv.Perm At) (S : Set (LPFormula At))
    {a b : At} (ha : a ∉ LPFormula.atomsSet S)
    (hb : ∀ E ∈ S, b ∉ (E.map e).atoms) :
    (fun E : LPFormula At ↦ E.map (e.trans (Equiv.swap (e a) b))) '' S =
      (fun E : LPFormula At ↦ E.map e) '' S := by
  have hfix : ∀ E ∈ S, (E.map e).map (Equiv.swap (e a) b) = E.map e := by
    intro E hES
    refine LPFormula.map_id_of_eq_on fun x hx ↦ ?_
    have hxa : x ≠ e a := by
      intro heq
      rw [LPFormula.atoms_map] at hx
      rcases hx with ⟨y, hy, hye⟩
      exact ha ⟨E, hES, e.injective (hye.trans heq) ▸ hy⟩
    exact Equiv.swap_apply_of_ne_of_ne hxa fun heq ↦ hb E hES (heq ▸ hx)
  ext φ
  simp only [Set.mem_image, Equiv.coe_trans]
  constructor
  · rintro ⟨E, hES, rfl⟩
    refine ⟨E, hES, ?_⟩
    change E.map e = E.map (Equiv.swap (e a) b ∘ e)
    rw [LPFormula.map_comp]
    exact (hfix E hES).symm
  · rintro ⟨E, hES, rfl⟩
    refine ⟨E, hES, ?_⟩
    change E.map (Equiv.swap (e a) b ∘ e) = E.map e
    rw [LPFormula.map_comp]
    exact hfix E hES

mutual

  /-- Operational semantics strengthening atomic instantiation (`rem:nosubst`) so that
  `\textsc{Instance}` may instantiate `∀ X, body` with any closed neutral formula `U`
  (`FocusNeutral.all`). -/
  inductive OpDerivesNeutral {At : Type u} : Set (LPFormula At) → LPFormula At → Prop where
    /-- Focus on a program clause `D ∈ P` to derive an atomic goal `atom a`. -/
    | focus {P : Set (LPFormula At)} {D : LPFormula At} {a : At} :
        D ∈ P → FocusNeutral P D a → OpDerivesNeutral P (.atom a)
    /-- Conjunction introduction (`\textsc{And}`). -/
    | and {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerivesNeutral P G₁ → OpDerivesNeutral P G₂ → OpDerivesNeutral P (.and G₁ G₂)
    /-- Left disjunction introduction (`\textsc{Or}`). -/
    | orLeft {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerivesNeutral P G₁ → OpDerivesNeutral P (.or G₁ G₂)
    /-- Right disjunction introduction (`\textsc{Or}`). -/
    | orRight {P : Set (LPFormula At)} {G₁ G₂ : LPFormula At} :
        OpDerivesNeutral P G₂ → OpDerivesNeutral P (.or G₁ G₂)
    /-- Implication introduction (`\textsc{Augment}`). -/
    | imp {P : Set (LPFormula At)} {D G : LPFormula At} :
        OpDerivesNeutral (insert D P) G → OpDerivesNeutral P (.imp D G)
    /-- Second-order universal introduction (`\textsc{Generic}`). -/
    | all {P : Set (LPFormula At)} {body : LPFormula At} {a : At} :
        a ∉ LPFormula.atomsSet P → a ∉ body.atoms →
        OpDerivesNeutral P (body.openAtom a) → OpDerivesNeutral P (.all body)

  /-- Uniform left-focusing judgment with closed neutral formula instantiation at `∀`
  (strengthening atomic `\textsc{Instance}` from `rem:nosubst`). -/
  inductive FocusNeutral {At : Type u} : Set (LPFormula At) → LPFormula At → At → Prop where
    /-- Atomic match (`\textsc{Fact}`). -/
    | atom {P : Set (LPFormula At)} {a : At} : FocusNeutral P (.atom a) a
    /-- Left conjunction projection (`[P]` left). -/
    | andLeft {P : Set (LPFormula At)} {D₁ D₂ : LPFormula At} {a : At} :
        FocusNeutral P D₁ a → FocusNeutral P (.and D₁ D₂) a
    /-- Right conjunction projection (`[P]` right). -/
    | andRight {P : Set (LPFormula At)} {D₁ D₂ : LPFormula At} {a : At} :
        FocusNeutral P D₂ a → FocusNeutral P (.and D₁ D₂) a
    /-- Implication elimination / backchaining (`\textsc{Backchain}`). -/
    | imp {P : Set (LPFormula At)} {G D : LPFormula At} {a : At} :
        FocusNeutral P D a → OpDerivesNeutral P G → FocusNeutral P (.imp G D) a
    /-- Closed neutral instantiation (`\textsc{Instance}`). -/
    | all {P : Set (LPFormula At)} {body U : LPFormula At} {a : At} :
        U.IsNeutral → U.IsClosed →
        FocusNeutral P (body.openBVar 0 U) a → FocusNeutral P (.all body) a

end

/-- Every derivation in `OpDerives` embeds into `OpDerivesNeutral`. -/
theorem OpDerives.toNeutral {P : Set (LPFormula At)} {G : LPFormula At}
    (h : OpDerives P G) : OpDerivesNeutral P G := by
  exact @OpDerives.rec At
    (fun P G _ ↦ OpDerivesNeutral P G)
    (fun P D a _ ↦ FocusNeutral P D a)
    (fun hD _ ihf ↦ .focus hD ihf)
    (fun _ _ ih₁ ih₂ ↦ .and ih₁ ih₂)
    (fun _ ih ↦ .orLeft ih)
    (fun _ ih ↦ .orRight ih)
    (fun _ ih ↦ .imp ih)
    (fun haP hab _ ih ↦ .all haP hab ih)
    (.atom)
    (fun _ ih ↦ .andLeft ih)
    (fun _ ih ↦ .andRight ih)
    (fun _ _ ihf ihg ↦ .imp ihf ihg)
    (fun {P body b a} _ ih ↦
      .all ((LPFormula.isNeutral_iff_hasNoOr (.atom b)).mpr trivial) (LPFormula.isClosed_atom b) ih)
    P G h

/-- Every derivation in `SearchDerives` embeds into `OpDerivesNeutral`. -/
theorem SearchDerives.toNeutral {P : Set (LPFormula At)} {G : LPFormula At}
    (h : SearchDerives P G) : OpDerivesNeutral P G :=
  (searchDerives_to_opDerives h).toNeutral

/-- Monotonicity of `OpDerivesNeutral` when `Q` leaves infinitely many fresh atoms. -/
theorem opDerivesNeutral_mono {P Q : Set (LPFormula At)} {G : LPFormula At}
    (hPQ : P ⊆ Q) (hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite) (h : OpDerivesNeutral P G) :
    OpDerivesNeutral Q G := by
  classical
  have hRec :
      ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' P ⊆ R →
        (LPFormula.atomsSet R)ᶜ.Infinite →
        OpDerivesNeutral R (G.map e) := by
    refine @OpDerivesNeutral.rec At
      (fun S H _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' S ⊆ R →
        (LPFormula.atomsSet R)ᶜ.Infinite → OpDerivesNeutral R (H.map e))
      (fun S D a _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' S ⊆ R →
        (LPFormula.atomsSet R)ᶜ.Infinite → FocusNeutral R (D.map e) (e a))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P G h
    · intro S D a hDS _ ihf e R hSub hRinf
      exact .focus (hSub (Set.mem_image_of_mem _ hDS)) (ihf e R hSub hRinf)
    · intro S G₁ G₂ _ _ ih₁ ih₂ e R hSub hRinf
      exact .and (ih₁ e R hSub hRinf) (ih₂ e R hSub hRinf)
    · intro S G₁ G₂ _ ih e R hSub hRinf
      exact .orLeft (ih e R hSub hRinf)
    · intro S G₁ G₂ _ ih e R hSub hRinf
      exact .orRight (ih e R hSub hRinf)
    · intro S D₀ G₀ _ ih e R hSub hRinf
      apply OpDerivesNeutral.imp
      have hSub' : (fun E : LPFormula At ↦ E.map e) '' insert D₀ S ⊆ insert (D₀.map e) R := by
        rw [Set.image_insert_eq]
        exact Set.insert_subset_insert hSub
      have hInsInf : (LPFormula.atomsSet (insert (D₀.map e) R))ᶜ.Infinite :=
        atomsSet_compl_insert hRinf (D₀.map e)
      exact ih e (insert (D₀.map e) R) hSub' hInsInf
    · intro S body a haS hab _ ih e R hSub hRinf
      obtain ⟨b, hbR, hbb⟩ := (hRinf.sdiff (body.map e).atoms_finite).nonempty
      let e' : Equiv.Perm At := e.trans (Equiv.swap (e a) b)
      have hbS : ∀ E ∈ S, b ∉ (E.map e).atoms :=
        fun E hES hx ↦ hbR ⟨E.map e, hSub ⟨E, hES, rfl⟩, hx⟩
      have hMapEq := image_map_swap e S haS hbS
      have hOpen := map_openAtom_swap e body hab hbb
      have hSub' : (fun E : LPFormula At ↦ E.map e') '' S ⊆ R := by
        rwa [hMapEq]
      have ih' := ih e' R hSub' hRinf
      rw [hOpen] at ih'
      exact .all hbR hbb ih'
    · intro _ _ _ _ _ _; exact .atom
    · intro S E₁ E₂ a _ ih e R hSub hRinf
      exact .andLeft (ih e R hSub hRinf)
    · intro S E₁ E₂ a _ ih e R hSub hRinf
      exact .andRight (ih e R hSub hRinf)
    · intro S G₁ E₁ a _ _ ihf ihg e R hSub hRinf
      exact .imp (ihf e R hSub hRinf) (ihg e R hSub hRinf)
    · intro S body U a hUn hUc _ ih e R hSub hRinf
      refine .all ((LPFormula.isNeutral_map e U).mpr hUn)
        ((LPFormula.isClosed_map e U).mpr hUc) ?_
      rw [← LPFormula.map_openBVar]
      exact ih e R hSub hRinf
  have hFinal := hRec (Equiv.refl At) Q (by simpa using hPQ) hQinf
  simpa using hFinal

private theorem opDerivesNeutral_replace_clause {P : Set (LPFormula At)}
    {D₀ D₁ G : LPFormula At} (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hStep : ∀ R : Set (LPFormula At), ∀ a : At, insert D₁ P ⊆ R →
      (LPFormula.atomsSet R)ᶜ.Infinite → FocusNeutral R D₀ a → FocusNeutral R D₁ a)
    (h : OpDerivesNeutral (insert D₀ P) G) :
    OpDerivesNeutral (insert D₁ P) G := by
  classical
  have hRec :
      ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' insert D₀ P ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        OpDerivesNeutral (insert D₁ R) (G.map e) := by
    refine @OpDerivesNeutral.rec At
      (fun Q H _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' Q ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        OpDerivesNeutral (insert D₁ R) (H.map e))
      (fun Q D a _ ↦ ∀ (e : Equiv.Perm At) (R : Set (LPFormula At)),
        (fun E : LPFormula At ↦ E.map e) '' Q ⊆ insert D₀ R →
        P ⊆ R → (LPFormula.atomsSet R)ᶜ.Infinite →
        FocusNeutral (insert D₁ R) (D.map e) (e a))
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
      apply OpDerivesNeutral.imp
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
      let e' : Equiv.Perm At := e.trans (Equiv.swap (e a) b)
      have hbQ : ∀ E ∈ Q, b ∉ (E.map e).atoms := fun E hEQ hmem ↦ by
        rcases hSub (Set.mem_image_of_mem (LPFormula.map e) hEQ) with hEqD₀ | hER
        · exact hbD₀ (hEqD₀ ▸ hmem)
        · exact hbR ⟨E.map e, hER, hmem⟩
      have hMapEq := image_map_swap e Q haQ hbQ
      have hOpen := map_openAtom_swap e body hab hbb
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
    · intro Q body U a hUn hUc _ ih e R hSub hPR hRinf
      refine .all ((LPFormula.isNeutral_map e U).mpr hUn)
        ((LPFormula.isClosed_map e U).mpr hUc) ?_
      rw [← LPFormula.map_openBVar]
      exact ih e R hSub hPR hRinf
  have hFinal := hRec (Equiv.refl At) P (by simp) Set.Subset.rfl hPinf
  simpa using hFinal

private theorem opDerivesNeutral_and_left_elim {P : Set (LPFormula At)}
    {D₁ D₂ G : LPFormula At} (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (h : OpDerivesNeutral (insert D₁ P) G) : OpDerivesNeutral (insert (.and D₁ D₂) P) G :=
  opDerivesNeutral_replace_clause hPinf (fun _ _ _ _ hf ↦ .andLeft hf) h

private theorem opDerivesNeutral_and_right_elim {P : Set (LPFormula At)}
    {D₁ D₂ G : LPFormula At} (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (h : OpDerivesNeutral (insert D₂ P) G) : OpDerivesNeutral (insert (.and D₁ D₂) P) G :=
  opDerivesNeutral_replace_clause hPinf (fun _ _ _ _ hf ↦ .andRight hf) h

private theorem opDerivesNeutral_imp_elim {P : Set (LPFormula At)}
    {G₀ D₀ G : LPFormula At} (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hG₀ : OpDerivesNeutral P G₀) (h : OpDerivesNeutral (insert D₀ P) G) :
    OpDerivesNeutral (insert (.imp G₀ D₀) P) G :=
  opDerivesNeutral_replace_clause hPinf
    (fun _ _ hR hRinf hf ↦ .imp hf (opDerivesNeutral_mono
      (Set.Subset.trans (Set.subset_insert _ _) hR) hRinf hG₀))
    h

private theorem opDerivesNeutral_all_elim {P : Set (LPFormula At)}
    {body U G : LPFormula At} (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hUn : U.IsNeutral) (hUc : U.IsClosed)
    (h : OpDerivesNeutral (insert (body.openBVar 0 U) P) G) :
    OpDerivesNeutral (insert (.all body) P) G :=
  opDerivesNeutral_replace_clause hPinf (fun _ _ _ _ hf ↦ .all hUn hUc hf) h

/-- Strengthening atomic instantiation (`rem:nosubst`) to arbitrary closed-neutral instantiation
recovers general neutral substitution: substitution by any closed neutral `F` preserves
`OpDerivesNeutral` for arbitrary programs `P` (with `(atomsSet P)ᶜ.Infinite`) and arbitrary
goals `G`. -/
theorem opDerivesNeutral_substAtom {P : Set (LPFormula At)}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) {x : At} {F G : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hx : x ∉ LPFormula.atomsSet P) (h : OpDerivesNeutral P G) :
    OpDerivesNeutral P (G.substAtom x F) := by
  classical
  let img (e : Equiv.Perm At) (Q : Set (LPFormula At)) : Set (LPFormula At) :=
    (fun E : LPFormula At ↦ (E.map e).substAtom x F) '' Q
  have hImgInf : ∀ (e : Equiv.Perm At) (Q : Set (LPFormula At)),
      (LPFormula.atomsSet Q)ᶜ.Infinite → (LPFormula.atomsSet (img e Q))ᶜ.Infinite := by
    intro e Q hQinf
    have hEqCompl : (LPFormula.atomsSet ((fun E : LPFormula At ↦ E.map e) '' Q))ᶜ =
        e '' (LPFormula.atomsSet Q)ᶜ := by
      ext y
      simp only [Set.mem_compl_iff, LPFormula.mem_atomsSet_iff, Set.mem_image, not_exists,
        not_and]
      constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        intro E hEQ hmem
        refine hy (E.map e) ⟨E, hEQ, rfl⟩ ?_
        rw [LPFormula.atoms_map]
        exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
      · rintro ⟨z, hz, rfl⟩ φ ⟨E, hEQ, rfl⟩ hmem
        rw [LPFormula.atoms_map] at hmem
        rcases hmem with ⟨w, hw, hwe⟩
        exact hz E hEQ (e.injective hwe ▸ hw)
    have hMapInf : (LPFormula.atomsSet ((fun E : LPFormula At ↦ E.map e) '' Q))ᶜ.Infinite := by
      rw [hEqCompl]
      exact hQinf.image e.injective.injOn
    refine atomsSet_compl_sdiff_finite hMapInf F.atoms_finite ?_
    rintro y ⟨φ, ⟨E, hEQ, rfl⟩, hy⟩
    rcases LPFormula.atoms_substAtom_subset x F (E.map e) hy with ⟨hyE, _⟩ | hyF
    · exact Or.inl ⟨E.map e, ⟨E, hEQ, rfl⟩, hyE⟩
    · exact Or.inr hyF
  have hMut :
      OpDerivesNeutral (img (Equiv.refl At) P) ((G.map (Equiv.refl At)).substAtom x F) := by
    refine @OpDerivesNeutral.rec At
      (fun Q H _ ↦ ∀ (e : Equiv.Perm At), (LPFormula.atomsSet Q)ᶜ.Infinite →
        OpDerivesNeutral (img e Q) ((H.map e).substAtom x F))
      (fun Q D a _ ↦ ∀ (e : Equiv.Perm At), (LPFormula.atomsSet Q)ᶜ.Infinite →
        OpDerivesNeutral (insert ((D.map e).substAtom x F) (img e Q))
          (((LPFormula.atom a).map e).substAtom x F))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P G h (Equiv.refl At) hPinf
    · intro Q D a hDQ _ ihf e hQinf
      have hSub := ihf e hQinf
      have hIns : insert ((D.map e).substAtom x F) (img e Q) = img e Q :=
        Set.insert_eq_of_mem (Set.mem_image_of_mem _ hDQ)
      rwa [hIns] at hSub
    · intro Q G₁ G₂ _ _ ih₁ ih₂ e hQinf
      exact .and (ih₁ e hQinf) (ih₂ e hQinf)
    · intro Q G₁ G₂ _ ih e hQinf
      exact .orLeft (ih e hQinf)
    · intro Q G₁ G₂ _ ih e hQinf
      exact .orRight (ih e hQinf)
    · intro Q D₀ G₀ _ ih e hQinf
      have hInsInf : (LPFormula.atomsSet (insert D₀ Q))ᶜ.Infinite :=
        atomsSet_compl_insert hQinf D₀
      apply OpDerivesNeutral.imp
      simpa [img, Set.image_insert_eq] using ih e hInsInf
    · intro Q body a haQ hab _ ih e hQinf
      have hImgQInf := hImgInf e Q hQinf
      have hBad : (((body.map e).substAtom x F).atoms ∪ {x}).Finite :=
        ((body.map e).substAtom x F).atoms_finite.union (Set.finite_singleton x)
      obtain ⟨b, hbImg, hbBad⟩ := (hImgQInf.sdiff hBad).nonempty
      have hbBodySub : b ∉ ((body.map e).substAtom x F).atoms := fun hmem ↦ hbBad (Or.inl hmem)
      have hbx : b ≠ x := fun hmem ↦ hbBad (Or.inr hmem)
      have hbBody : b ∉ (body.map e).atoms :=
        fun hmem ↦ hbBodySub (mem_atoms_substAtom_of_ne hbx hmem)
      let e' : Equiv.Perm At := e.trans (Equiv.swap (e a) b)
      have hbMapAtom : ∀ E ∈ Q, b ∉ (E.map e).atoms := fun E hEQ hmem ↦
        hbImg ⟨(E.map e).substAtom x F, ⟨E, hEQ, rfl⟩, mem_atoms_substAtom_of_ne hbx hmem⟩
      have hImgEq : img e' Q = img e Q := by
        have hMapEq := image_map_swap e Q haQ hbMapAtom
        calc
          img e' Q = (fun φ : LPFormula At ↦ φ.substAtom x F) ''
              ((fun E : LPFormula At ↦ E.map e') '' Q) := by
            ext ψ
            simp [img]
          _ = (fun φ : LPFormula At ↦ φ.substAtom x F) ''
              ((fun E : LPFormula At ↦ E.map e) '' Q) := by
            rw [hMapEq]
          _ = img e Q := by
            ext ψ
            simp [img]
      have hOpen :
          ((body.openAtom a).map e').substAtom x F =
            ((body.map e).substAtom x F).openAtom b := by
        rw [map_openAtom_swap e body hab hbBody, LPFormula.substAtom_openAtom_of_ne hbx hFc]
      have hSub := ih e' hQinf
      rw [hImgEq, hOpen] at hSub
      exact .all hbImg hbBodySub hSub
    · intro Q a e hQinf
      by_cases hax : e a = x
      · simp only [LPFormula.map_atom, hax, LPFormula.substAtom_atom_self]
        apply OpDerives.toNeutral
        apply opDerives_gen_init hFn hFc
        exact atomsSet_compl_insert (hImgInf e Q hQinf) F
      · simp only [LPFormula.map_atom, LPFormula.substAtom_atom_of_ne hax]
        exact .focus (Set.mem_insert _ _) .atom
    · intro Q D₁ D₂ a _ ih e hQinf
      exact opDerivesNeutral_and_left_elim (hImgInf e Q hQinf) (ih e hQinf)
    · intro Q D₁ D₂ a _ ih e hQinf
      exact opDerivesNeutral_and_right_elim (hImgInf e Q hQinf) (ih e hQinf)
    · intro Q G₀ D₀ a _ _ ihf ihg e hQinf
      exact opDerivesNeutral_imp_elim (hImgInf e Q hQinf) (ihg e hQinf) (ihf e hQinf)
    · intro Q body U a hUn hUc _ ih e hQinf
      let U' := (U.map e).substAtom x F
      have hU'n : U'.IsNeutral :=
        LPFormula.isNeutral_substAtom hFn ((LPFormula.isNeutral_map e U).mpr hUn)
      have hU'c : U'.IsClosed :=
        LPFormula.substAtom_isClosed hFc ((LPFormula.isClosed_map e U).mpr hUc)
      have hSub := ih e hQinf
      rw [LPFormula.map_openBVar, LPFormula.substAtom_openBVar hFc] at hSub
      exact opDerivesNeutral_all_elim (hImgInf e Q hQinf) hU'n hU'c hSub
  have hPmap : img (Equiv.refl At) P = P := by
    ext D
    constructor
    · rintro ⟨E, hEP, rfl⟩
      have hxE : x ∉ E.atoms := fun hmem ↦ hx ⟨E, hEP, hmem⟩
      have hEq : (E.map (Equiv.refl At)).substAtom x F = E := by
        simpa using LPFormula.substAtom_of_not_mem (F := F) hxE
      change (E.map (Equiv.refl At)).substAtom x F ∈ P
      rwa [hEq]
    · intro hDP
      have hxD : x ∉ D.atoms := fun hmem ↦ hx ⟨D, hDP, hmem⟩
      refine ⟨D, hDP, ?_⟩
      simpa using LPFormula.substAtom_of_not_mem (F := F) hxD
  simpa [hPmap] using hMut

/-- Finite-program specialization of `opDerivesNeutral_substAtom` over `[Infinite At]`. -/
theorem opDerivesNeutral_substAtom_finite [Infinite At] {P : Set (LPFormula At)}
    (hPfin : P.Finite) {x : At} {F G : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hx : x ∉ LPFormula.atomsSet P) (h : OpDerivesNeutral P G) :
    OpDerivesNeutral P (G.substAtom x F) :=
  opDerivesNeutral_substAtom (LPFormula.atomsSet_finite hPfin).infinite_compl hFn hFc hx h

end NeutralSemantics

end Papers.arxiv_2603_13018
