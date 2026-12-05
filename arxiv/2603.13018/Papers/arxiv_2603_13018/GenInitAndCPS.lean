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

public import Papers.arxiv_2603_13018.OperationalStructural

/-!
# Identity, Elaboration, Generalized Initial Sequents, and CPS Extraction

Focusing-completeness criterion for closed neutral formulae, the identity lemma (`lem:id`),
generalized initial sequents (`P, F ⊢_O F`), singleton elaboration preservation (`lem:elab`),
neutral structural elimination rules (`opDerives_mp_neutral`, `opDerives_and_left_neutral`,
`opDerives_and_right_neutral`, `opDerives_all_inst_neutral`), and CPS continuation extraction
(`opDerives_of_cps_continuation`).

## Main declarations

- `Papers.«arxiv-2603.13018».opDerives_of_focus_all`: focusing-completeness criterion for closed
  neutral goals.
- `Papers.«arxiv-2603.13018».opDerives_of_elaboration`,
  `Papers.«arxiv-2603.13018».searchDerives_of_elaboration`: identity lemma (`lem:id`) for
  `OpDerives` and `SearchDerives`.
- `Papers.«arxiv-2603.13018».opDerives_gen_init`,
  `Papers.«arxiv-2603.13018».searchDerives_gen_init`,
  `Papers.«arxiv-2603.13018».opDerives_gen_init_finite`,
  `Papers.«arxiv-2603.13018».opDerives_gen_init_mem`: generalized initial sequents (`lem:id`).
- `Papers.«arxiv-2603.13018».elaboration_singleton_spec`,
  `Papers.«arxiv-2603.13018».elaboration_singleton_search_spec`: singleton elaboration
  preservation (`lem:elab`).
- `Papers.«arxiv-2603.13018».opDerives_mp_neutral`,
  `Papers.«arxiv-2603.13018».opDerives_and_left_neutral`,
  `Papers.«arxiv-2603.13018».opDerives_and_right_neutral`,
  `Papers.«arxiv-2603.13018».opDerives_all_inst_neutral`: derived neutral elimination rules.
- `Papers.«arxiv-2603.13018».opDerives_of_cps_continuation`: CPS continuation extraction for
  closed neutral goals.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 4,
  Lemma `lem:id` and Lemma `lem:elab`).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section GenInitAndCPS

variable {At : Type u}

/-- If `P` leaves infinitely many fresh atoms and `atomsSet Q ⊆ atomsSet P ∪ S` for a finite
atom set `S`, then `Q` also leaves infinitely many fresh atoms. -/
theorem atomsSet_compl_sdiff_finite {P : Set (LPFormula At)}
    (hP : (LPFormula.atomsSet P)ᶜ.Infinite) {S : Set At} (hS : S.Finite)
    {Q : Set (LPFormula At)} (hQ : LPFormula.atomsSet Q ⊆ LPFormula.atomsSet P ∪ S) :
    (LPFormula.atomsSet Q)ᶜ.Infinite := by
  refine (hP.sdiff hS).mono ?_
  rintro x ⟨hxP, hxS⟩ hxQ
  rcases hQ hxQ with hxP' | hxS'
  · exact hxP hxP'
  · exact hxS hxS'

/-- Inserting a single formula into a program preserves infinitude of fresh atoms. -/
theorem atomsSet_compl_insert {P : Set (LPFormula At)}
    (hP : (LPFormula.atomsSet P)ᶜ.Infinite) (D : LPFormula At) :
    (LPFormula.atomsSet (insert D P))ᶜ.Infinite :=
  atomsSet_compl_sdiff_finite hP D.atoms_finite
    (by rw [LPFormula.atomsSet_insert, Set.union_comm])

private theorem opDerives_of_focus_all_by_size (k : ℕ) :
    ∀ H : LPFormula At, H.size ≤ k → H.IsNeutral → H.IsClosed →
      ∀ P : Set (LPFormula At), (LPFormula.atomsSet P)ᶜ.Infinite →
      (∀ R : Set (LPFormula At), ∀ a : At, P ⊆ R →
        (LPFormula.atomsSet R)ᶜ.Infinite → Focus R H a → OpDerives R (.atom a)) →
      OpDerives P H := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHsize hHn hHc P hPinf hFocus
    cases H with
    | atom c => exact hFocus P c Set.Subset.rfl hPinf .atom
    | bvar n => exact False.elim ((LPFormula.not_isClosed_bvar n) hHc)
    | or _ _ => exact False.elim ((LPFormula.isNeutral_iff_hasNoOr _).mp hHn)
    | and H₁ H₂ =>
      have hH₁n : H₁.IsNeutral :=
        ⟨((LPFormula.isDefinite_and _ _).mp hHn.1).1, ((LPFormula.isGoal_and _ _).mp hHn.2).1⟩
      have hH₂n : H₂.IsNeutral :=
        ⟨((LPFormula.isDefinite_and _ _).mp hHn.1).2, ((LPFormula.isGoal_and _ _).mp hHn.2).2⟩
      have hH₁c : H₁.IsClosed := ((LPFormula.isClosed_and _ _).mp hHc).1
      have hH₂c : H₂.IsClosed := ((LPFormula.isClosed_and _ _).mp hHc).2
      have h₁lt : H₁.size < k := by
        simp only [LPFormula.size_and] at hHsize
        omega
      have h₂lt : H₂.size < k := by
        simp only [LPFormula.size_and] at hHsize
        omega
      refine .and ?_ ?_
      · exact ih H₁.size h₁lt H₁ le_rfl hH₁n hH₁c P hPinf
          (fun R a hPR hRinf hf ↦ hFocus R a hPR hRinf (.andLeft hf))
      · exact ih H₂.size h₂lt H₂ le_rfl hH₂n hH₂c P hPinf
          (fun R a hPR hRinf hf ↦ hFocus R a hPR hRinf (.andRight hf))
    | imp D H₁ =>
      have hDn : D.IsNeutral :=
        ⟨((LPFormula.isGoal_imp _ _).mp hHn.2).1, ((LPFormula.isDefinite_imp _ _).mp hHn.1).1⟩
      have hH₁n : H₁.IsNeutral :=
        ⟨((LPFormula.isDefinite_imp _ _).mp hHn.1).2, ((LPFormula.isGoal_imp _ _).mp hHn.2).2⟩
      have hDc : D.IsClosed := ((LPFormula.isClosed_imp _ _).mp hHc).1
      have hH₁c : H₁.IsClosed := ((LPFormula.isClosed_imp _ _).mp hHc).2
      have hDlt : D.size < k := by
        simp only [LPFormula.size_imp] at hHsize
        omega
      have hH₁lt : H₁.size < k := by
        simp only [LPFormula.size_imp] at hHsize
        omega
      have hPinf' : (LPFormula.atomsSet (insert D P))ᶜ.Infinite :=
        atomsSet_compl_insert hPinf D
      apply OpDerives.imp
      refine ih H₁.size hH₁lt H₁ le_rfl hH₁n hH₁c (insert D P) hPinf' ?_
      intro R a hDR hRinf hf
      have hOpD : OpDerives R D := ih D.size hDlt D le_rfl hDn hDc R hRinf
        (fun R' b hRR' _ hfD ↦ .focus (hRR' (hDR (Set.mem_insert D P))) hfD)
      exact hFocus R a (Set.Subset.trans (Set.subset_insert D P) hDR) hRinf (.imp hf hOpD)
    | all body =>
      obtain ⟨c, hcP, hcb⟩ := (hPinf.sdiff body.atoms_finite).nonempty
      have hOpenN : (body.openAtom c).IsNeutral := LPFormula.isNeutral_openAtom hHn
      have hOpenC : (body.openAtom c).IsClosed := LPFormula.openAtom_isClosed hHc
      have hOpenLt : (body.openAtom c).size < k := by
        simp only [LPFormula.size_all, LPFormula.size_openAtom] at hHsize ⊢
        omega
      refine .all hcP hcb ?_
      exact ih (body.openAtom c).size hOpenLt (body.openAtom c) le_rfl hOpenN hOpenC P hPinf
        (fun R a hPR hRinf hf ↦ hFocus R a hPR hRinf (.all hf))

/-- Focusing-completeness criterion for closed neutral formulae. -/
theorem opDerives_of_focus_all {P : Set (LPFormula At)} {H : LPFormula At}
    (hHn : H.IsNeutral) (hHc : H.IsClosed) (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hFocus : ∀ R : Set (LPFormula At), ∀ a : At, P ⊆ R →
      (LPFormula.atomsSet R)ᶜ.Infinite → Focus R H a → OpDerives R (.atom a)) :
    OpDerives P H :=
  opDerives_of_focus_all_by_size H.size H le_rfl hHn hHc P hPinf hFocus

/-- Identity lemma (`lem:id`): if `F` is closed and neutral and `F ∈ [P]`, then `P ⊢_O F`. -/
theorem opDerives_of_elaboration {P : Set (LPFormula At)} {F : LPFormula At}
    (hElab : Elaboration P F) (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) :
    OpDerives P F :=
  opDerives_of_focus_all hFn hFc hPinf
    (fun _ _ hPR _ hf ↦ OpDerives.focus_of_elaboration (hElab.mono hPR) hf)

/-- Identity lemma (`lem:id`) for `SearchDerives`: if `F` is closed and neutral and `F ∈ [P]`,
then `P ⊢_O F`. -/
theorem searchDerives_of_elaboration {P : Set (LPFormula At)} {F : LPFormula At}
    (hElab : Elaboration P F) (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) :
    SearchDerives P F :=
  opDerives_to_searchDerives (opDerives_of_elaboration hElab hFn hFc hPinf)

/-- Generalized initial sequent (`lem:id`): `P, F ⊢_O F` for any closed neutral `F`. -/
theorem opDerives_gen_init {P : Set (LPFormula At)} {F : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPinf : (LPFormula.atomsSet (insert F P))ᶜ.Infinite) :
    OpDerives (insert F P) F :=
  opDerives_of_focus_all hFn hFc hPinf
    (fun _ _ hR _ hf ↦ .focus (hR (Set.mem_insert F P)) hf)

/-- Generalized initial sequent (`lem:id`) for `SearchDerives`: `P, F ⊢_O F` for any closed
neutral `F`. -/
theorem searchDerives_gen_init {P : Set (LPFormula At)} {F : LPFormula At}
    (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPinf : (LPFormula.atomsSet (insert F P))ᶜ.Infinite) :
    SearchDerives (insert F P) F :=
  opDerives_to_searchDerives (opDerives_gen_init hFn hFc hPinf)

/-- Generalized initial sequent (`lem:id`) for finite programs over `[Infinite At]`. -/
theorem opDerives_gen_init_finite [Infinite At] {P : Set (LPFormula At)} (hP : P.Finite)
    {F : LPFormula At} (hFn : F.IsNeutral) (hFc : F.IsClosed) :
    OpDerives (insert F P) F :=
  opDerives_gen_init hFn hFc (LPFormula.atomsSet_finite (hP.insert F)).infinite_compl

/-- Generalized initial sequent when `F ∈ P`. -/
theorem opDerives_gen_init_mem {P : Set (LPFormula At)} {F : LPFormula At}
    (hFP : F ∈ P) (hFn : F.IsNeutral) (hFc : F.IsClosed)
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) :
    OpDerives P F :=
  opDerives_of_focus_all hFn hFc hPinf (fun _ _ hR _ hf ↦ .focus (hR hFP) hf)

private theorem opDerives_of_elaboration_singleton {P : Set (LPFormula At)} {F F' : LPFormula At}
    (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite) (hDer : OpDerives P F)
    (hElab : Elaboration {F} F') :
    OpDerives P F' := by
  induction hElab with
  | base hmem =>
    rw [Set.mem_singleton_iff] at hmem
    rwa [hmem]
  | andLeft _ ih =>
    exact (OpDerives.and_iff.mp ih).1
  | andRight _ ih =>
    exact (OpDerives.and_iff.mp ih).2
  | impAndLeft _ ih =>
    exact .imp (OpDerives.and_iff.mp (OpDerives.imp_iff.mp ih)).1
  | impAndRight _ ih =>
    exact .imp (OpDerives.and_iff.mp (OpDerives.imp_iff.mp ih)).2
  | @impImp G G' D _ ih =>
    have h₁ : OpDerives (insert G' (insert G P)) D :=
      OpDerives.imp_iff.mp (OpDerives.imp_iff.mp ih)
    rw [Set.insert_comm] at h₁
    exact .imp ((opDerives_insert_and_iff G G' P D).mpr h₁)
  | all a _ ih =>
    exact opDerives_all_elim_any hPinf ih a
  | @impAll G body a _ ih =>
    exact .imp (opDerives_all_elim_any (atomsSet_compl_insert hPinf G) (OpDerives.imp_iff.mp ih) a)

/-- Elaboration lemma (`lem:elab`): if `F` is neutral with `P ⊢_O F` and `F' ∈ [F]`, then `F'`
is neutral, has size at most `F.size`, and satisfies `P ⊢_O F'`. When `F` is closed, closedness
of `F'` additionally follows from `Elaboration.isClosed`. -/
theorem elaboration_singleton_spec {P : Set (LPFormula At)} {F F' : LPFormula At}
    (hFn : F.IsNeutral) (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hDer : OpDerives P F) (hElab : Elaboration {F} F') :
    F'.IsNeutral ∧ F'.size ≤ F.size ∧ OpDerives P F' :=
  ⟨hElab.isNeutral (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hFn),
    hElab.size_le,
    opDerives_of_elaboration_singleton hPinf hDer hElab⟩

/-- Elaboration lemma (`lem:elab`) for `SearchDerives`: if `F` is neutral with `P ⊢_O F` and
`F' ∈ [F]`, then `F'` is neutral, has size at most `F.size`, and satisfies `P ⊢_O F'`. When `F`
is closed, closedness of `F'` additionally follows from `Elaboration.isClosed`. -/
theorem elaboration_singleton_search_spec {P : Set (LPFormula At)} {F F' : LPFormula At}
    (hFn : F.IsNeutral) (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hDer : SearchDerives P F) (hElab : Elaboration {F} F') :
    F'.IsNeutral ∧ F'.size ≤ F.size ∧ SearchDerives P F' := by
  have ⟨hN, hSize, hOp⟩ :=
    elaboration_singleton_spec hFn hPinf (searchDerives_to_opDerives hDer) hElab
  exact ⟨hN, hSize, opDerives_to_searchDerives hOp⟩

/-- Neutral modus ponens in `OpDerives`: `P, D₁, D₁ ⊃ D₂ ⊢_O D₂`. -/
theorem opDerives_mp_neutral {P : Set (LPFormula At)} {D₁ D₂ : LPFormula At}
    (h₁n : D₁.IsNeutral) (h₁c : D₁.IsClosed)
    (h₂n : D₂.IsNeutral) (h₂c : D₂.IsClosed)
    (hPinf : (LPFormula.atomsSet (insert (.imp D₁ D₂) (insert D₁ P)))ᶜ.Infinite) :
    OpDerives (insert (.imp D₁ D₂) (insert D₁ P)) D₂ := by
  refine opDerives_of_focus_all h₂n h₂c hPinf (fun R a hR hRinf hf ↦ ?_)
  have hD₁ : OpDerives R D₁ :=
    opDerives_gen_init_mem (hR (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h₁n h₁c hRinf
  exact .focus (hR (Set.mem_insert _ _)) (.imp hf hD₁)

/-- Neutral left conjunction projection: `P, H₁ ∩ H₂ ⊢_O H₁`. -/
theorem opDerives_and_left_neutral {P : Set (LPFormula At)} {H₁ H₂ : LPFormula At}
    (h₁n : H₁.IsNeutral) (h₁c : H₁.IsClosed)
    (hPinf : (LPFormula.atomsSet (insert (.and H₁ H₂) P))ᶜ.Infinite) :
    OpDerives (insert (.and H₁ H₂) P) H₁ :=
  opDerives_of_focus_all h₁n h₁c hPinf
    (fun _ _ hR _ hf ↦ .focus (hR (Set.mem_insert _ _)) (.andLeft hf))

/-- Neutral right conjunction projection: `P, H₁ ∩ H₂ ⊢_O H₂`. -/
theorem opDerives_and_right_neutral {P : Set (LPFormula At)} {H₁ H₂ : LPFormula At}
    (h₂n : H₂.IsNeutral) (h₂c : H₂.IsClosed)
    (hPinf : (LPFormula.atomsSet (insert (.and H₁ H₂) P))ᶜ.Infinite) :
    OpDerives (insert (.and H₁ H₂) P) H₂ :=
  opDerives_of_focus_all h₂n h₂c hPinf
    (fun _ _ hR _ hf ↦ .focus (hR (Set.mem_insert _ _)) (.andRight hf))

/-- Neutral universal instantiation: `P, ∀ X, body ⊢_O body[b/X]`. -/
theorem opDerives_all_inst_neutral {P : Set (LPFormula At)} {body : LPFormula At} (b : At)
    (hbn : body.IsNeutral) (hbc : (LPFormula.all body).IsClosed)
    (hPinf : (LPFormula.atomsSet (insert (.all body) P))ᶜ.Infinite) :
    OpDerives (insert (.all body) P) (body.openAtom b) :=
  opDerives_of_focus_all (LPFormula.isNeutral_openAtom hbn) (LPFormula.openAtom_isClosed hbc)
    hPinf (fun _ _ hR _ hf ↦ .focus (hR (Set.mem_insert _ _)) (.all hf))

/-- Dropping a tautological atomic implication `(atom c) ⊃ (atom c)` from the context of
`OpDerives`. -/
theorem opDerives_drop_imp_self_atom {P : Set (LPFormula At)} {c : At} {G : LPFormula At}
    (h : OpDerives (insert (.imp (.atom c) (.atom c)) P) G) : OpDerives P G := by
  have hRec :
      ∀ P' : Set (LPFormula At),
        insert (.imp (.atom c) (.atom c)) P = insert (.imp (.atom c) (.atom c)) P' →
        OpDerives P' G := by
    refine @OpDerives.rec At
      (fun Q H _ ↦ ∀ P' : Set (LPFormula At),
        Q = insert (.imp (.atom c) (.atom c)) P' → OpDerives P' H)
      (fun Q D b _ ↦ ∀ P' : Set (LPFormula At),
        Q = insert (.imp (.atom c) (.atom c)) P' → Focus P' D b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (insert (.imp (.atom c) (.atom c)) P) G h
    · intro Q D b hDQ _ ihf P' hEq
      have hf := ihf P' hEq
      rw [hEq] at hDQ
      rcases Set.mem_insert_iff.mp hDQ with rfl | hDP'
      · rcases hf with _ | _ | _ | ⟨hfat, hPc⟩
        cases hfat
        exact hPc
      · exact .focus hDP' hf
    · intro Q G₁ G₂ _ _ ih₁ ih₂ P' hEq
      exact .and (ih₁ P' hEq) (ih₂ P' hEq)
    · intro Q G₁ G₂ _ ih P' hEq
      exact .orLeft (ih P' hEq)
    · intro Q G₁ G₂ _ ih P' hEq
      exact .orRight (ih P' hEq)
    · intro Q D G₀ _ ih P' hEq
      apply OpDerives.imp
      apply ih (insert D P')
      rw [hEq, Set.insert_comm]
    · intro Q body a haQ hab _ ih P' hEq
      have haP' : a ∉ LPFormula.atomsSet P' := by
        intro hmem
        apply haQ
        rw [hEq]
        exact LPFormula.atomsSet_mono (Set.subset_insert _ _) hmem
      exact .all haP' hab (ih P' hEq)
    · intro _ _ _ _
      exact .atom
    · intro Q D₁ D₂ b _ ih P' hEq
      exact .andLeft (ih P' hEq)
    · intro Q D₁ D₂ b _ ih P' hEq
      exact .andRight (ih P' hEq)
    · intro Q G₀ D₀ b _ _ ihf ihg P' hEq
      exact .imp (ihf P' hEq) (ihg P' hEq)
    · intro Q body b' b _ ih P' hEq
      exact .all (ih P' hEq)
  exact hRec P rfl

private theorem opDerives_of_cps_continuation_by_size (k : ℕ) :
    ∀ H : LPFormula At, H.size ≤ k → H.IsNeutral → H.IsClosed →
      ∀ P : Set (LPFormula At), (LPFormula.atomsSet P)ᶜ.Infinite →
      (∀ a : At, a ∉ LPFormula.atomsSet P → a ∉ H.atoms →
        OpDerives (insert (.imp H (.atom a)) P) (.atom a)) →
      OpDerives P H := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hHsize hHn hHc P hPinf hCPS
    cases H with
    | atom c =>
      obtain ⟨a, haP, haH⟩ := (hPinf.sdiff (LPFormula.atoms_finite (.atom c))).nonempty
      have hac : a ≠ c := fun h ↦ haH (by simp [h])
      have hDer := hCPS a haP haH
      let f : At → At := fun x ↦ if x = a then c else x
      have hfin : {x : At | f x ≠ x}.Finite := by
        refine (Set.finite_singleton a).subset ?_
        intro x hx
        rw [Set.mem_singleton_iff]
        by_contra hne
        apply hx
        simp [f, hne]
      have hInsInf : (LPFormula.atomsSet (insert (.imp (.atom c) (.atom a)) P))ᶜ.Infinite :=
        atomsSet_compl_insert hPinf _
      have hMap := opDerives_map_finiteSupport f hfin hInsInf hDer
      have hPmap : (fun E : LPFormula At ↦ E.map f) '' P = P := by
        ext D
        constructor
        · rintro ⟨E, hE, rfl⟩
          have hfix : E.map f = E := LPFormula.map_id_of_eq_on fun x hx ↦ by
            have hxa : x ≠ a := fun heq ↦ haP ⟨E, hE, heq ▸ hx⟩
            simp [f, hxa]
          change E.map f ∈ P
          rwa [hfix]
        · intro hD
          refine ⟨D, hD, LPFormula.map_id_of_eq_on fun x hx ↦ ?_⟩
          have hxa : x ≠ a := fun heq ↦ haP ⟨D, hD, heq ▸ hx⟩
          simp [f, hxa]
      have hfc : f c = c := by simp [f]
      have hfa : f a = c := by simp [f]
      rw [Set.image_insert_eq, LPFormula.map_imp, LPFormula.map_atom, LPFormula.map_atom,
        hPmap, hfc, hfa] at hMap
      exact opDerives_drop_imp_self_atom hMap
    | bvar n => exact False.elim ((LPFormula.not_isClosed_bvar n) hHc)
    | or _ _ => exact False.elim ((LPFormula.isNeutral_iff_hasNoOr _).mp hHn)
    | imp D₁ D₂ =>
      have h₁n : D₁.IsNeutral :=
        ⟨((LPFormula.isGoal_imp _ _).mp hHn.2).1, ((LPFormula.isDefinite_imp _ _).mp hHn.1).1⟩
      have h₂n : D₂.IsNeutral :=
        ⟨((LPFormula.isDefinite_imp _ _).mp hHn.1).2, ((LPFormula.isGoal_imp _ _).mp hHn.2).2⟩
      have h₁c : D₁.IsClosed := ((LPFormula.isClosed_imp _ _).mp hHc).1
      have h₂c : D₂.IsClosed := ((LPFormula.isClosed_imp _ _).mp hHc).2
      have h₂lt : D₂.size < k := by
        simp only [LPFormula.size_imp] at hHsize
        omega
      have hPinf' : (LPFormula.atomsSet (insert D₁ P))ᶜ.Infinite := atomsSet_compl_insert hPinf D₁
      apply OpDerives.imp
      refine ih D₂.size h₂lt D₂ le_rfl h₂n h₂c (insert D₁ P) hPinf' ?_
      intro a haP' haD₂
      have haP : a ∉ LPFormula.atomsSet P := fun h ↦
        haP' (LPFormula.atomsSet_mono (Set.subset_insert _ _) h)
      have haD₁ : a ∉ D₁.atoms := fun h ↦
        haP' (by rw [LPFormula.atomsSet_insert]; exact Or.inl h)
      have haImp : a ∉ (LPFormula.imp D₁ D₂).atoms := by
        simp [haD₁, haD₂]
      have hOrig := hCPS a haP haImp
      let Q : Set (LPFormula At) := insert (.imp D₂ (.atom a)) (insert D₁ P)
      have hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite := atomsSet_compl_insert hPinf' _
      have hBridge : OpDerives Q (.imp (.imp D₁ D₂) (.atom a)) := by
        apply OpDerives.imp
        refine .focus (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (.imp .atom ?_)
        have hSub : insert (.imp D₁ D₂) (insert D₁ (insert (.imp D₂ (.atom a)) P)) =
            insert (.imp D₁ D₂) Q := by
          dsimp [Q]
          rw [Set.insert_comm D₁ (.imp D₂ (.atom a))]
        rw [← hSub]
        apply opDerives_mp_neutral h₁n h₁c h₂n h₂c
        rw [hSub]
        exact atomsSet_compl_insert hQinf (LPFormula.imp D₁ D₂)
      have hQP : Q ∪ P = Q := Set.union_eq_left.mpr
        (Set.Subset.trans (Set.subset_insert D₁ P)
          (Set.subset_insert (LPFormula.imp D₂ (.atom a)) _))
      have hCut := opDerives_cut (by rwa [hQP]) hBridge hOrig
      rwa [hQP] at hCut
    | and H₁ H₂ =>
      have h₁n : H₁.IsNeutral :=
        ⟨((LPFormula.isDefinite_and _ _).mp hHn.1).1, ((LPFormula.isGoal_and _ _).mp hHn.2).1⟩
      have h₂n : H₂.IsNeutral :=
        ⟨((LPFormula.isDefinite_and _ _).mp hHn.1).2, ((LPFormula.isGoal_and _ _).mp hHn.2).2⟩
      have h₁c : H₁.IsClosed := ((LPFormula.isClosed_and _ _).mp hHc).1
      have h₂c : H₂.IsClosed := ((LPFormula.isClosed_and _ _).mp hHc).2
      have h₁lt : H₁.size < k := by
        simp only [LPFormula.size_and] at hHsize
        omega
      have h₂lt : H₂.size < k := by
        simp only [LPFormula.size_and] at hHsize
        omega
      refine .and ?_ ?_
      · refine ih H₁.size h₁lt H₁ le_rfl h₁n h₁c P hPinf ?_
        intro a haP _
        have hBad : ({a} ∪ (LPFormula.and H₁ H₂).atoms).Finite :=
          (Set.finite_singleton a).union (LPFormula.atoms_finite _)
        obtain ⟨b, hbP, hbH⟩ := (hPinf.sdiff hBad).nonempty
        have hbH' : b ∉ (LPFormula.and H₁ H₂).atoms := fun h ↦ hbH (Or.inr h)
        let Q : Set (LPFormula At) := insert (.imp H₁ (.atom a)) P
        have hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite := atomsSet_compl_insert hPinf _
        have hOrig := hCPS b hbP hbH'
        let f : At → At := fun x ↦ if x = b then a else x
        have hfin : {x : At | f x ≠ x}.Finite := by
          refine (Set.finite_singleton b).subset ?_
          intro x hx
          rw [Set.mem_singleton_iff]
          by_contra hne
          apply hx
          simp [f, hne]
        have hInsInf :
            (LPFormula.atomsSet (insert (.imp (.and H₁ H₂) (.atom b)) P))ᶜ.Infinite :=
          atomsSet_compl_insert hPinf _
        have hMap := opDerives_map_finiteSupport f hfin hInsInf hOrig
        have hPmap : (fun E : LPFormula At ↦ E.map f) '' P = P := by
          ext D
          constructor
          · rintro ⟨E, hE, rfl⟩
            have hfix : E.map f = E := LPFormula.map_id_of_eq_on fun x hx ↦ by
              have hxb : x ≠ b := fun heq ↦ hbP ⟨E, hE, heq ▸ hx⟩
              simp [f, hxb]
            change E.map f ∈ P
            rwa [hfix]
          · intro hD
            refine ⟨D, hD, LPFormula.map_id_of_eq_on fun x hx ↦ ?_⟩
            have hxb : x ≠ b := fun heq ↦ hbP ⟨D, hD, heq ▸ hx⟩
            simp [f, hxb]
        have hAndMap : (LPFormula.and H₁ H₂).map f = .and H₁ H₂ :=
          LPFormula.map_id_of_eq_on fun x hx ↦ by
            have hxb : x ≠ b := fun heq ↦ hbH' (heq ▸ hx)
            simp [f, hxb]
        have hfb : f b = a := by simp [f]
        rw [Set.image_insert_eq, LPFormula.map_imp, LPFormula.map_atom,
          hPmap, hAndMap, hfb] at hMap
        have hBridge : OpDerives Q (.imp (.and H₁ H₂) (.atom a)) := by
          apply OpDerives.imp
          refine .focus (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (.imp .atom ?_)
          exact opDerives_and_left_neutral h₁n h₁c (atomsSet_compl_insert hQinf (.and H₁ H₂))
        have hQP : Q ∪ P = Q := Set.union_eq_left.mpr (Set.subset_insert _ _)
        have hCut := opDerives_cut (by rwa [hQP]) hBridge hMap
        rwa [hQP] at hCut
      · refine ih H₂.size h₂lt H₂ le_rfl h₂n h₂c P hPinf ?_
        intro a haP _
        have hBad : ({a} ∪ (LPFormula.and H₁ H₂).atoms).Finite :=
          (Set.finite_singleton a).union (LPFormula.atoms_finite _)
        obtain ⟨b, hbP, hbH⟩ := (hPinf.sdiff hBad).nonempty
        have hbH' : b ∉ (LPFormula.and H₁ H₂).atoms := fun h ↦ hbH (Or.inr h)
        let Q : Set (LPFormula At) := insert (.imp H₂ (.atom a)) P
        have hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite := atomsSet_compl_insert hPinf _
        have hOrig := hCPS b hbP hbH'
        let f : At → At := fun x ↦ if x = b then a else x
        have hfin : {x : At | f x ≠ x}.Finite := by
          refine (Set.finite_singleton b).subset ?_
          intro x hx
          rw [Set.mem_singleton_iff]
          by_contra hne
          apply hx
          simp [f, hne]
        have hInsInf :
            (LPFormula.atomsSet (insert (.imp (.and H₁ H₂) (.atom b)) P))ᶜ.Infinite :=
          atomsSet_compl_insert hPinf _
        have hMap := opDerives_map_finiteSupport f hfin hInsInf hOrig
        have hPmap : (fun E : LPFormula At ↦ E.map f) '' P = P := by
          ext D
          constructor
          · rintro ⟨E, hE, rfl⟩
            have hfix : E.map f = E := LPFormula.map_id_of_eq_on fun x hx ↦ by
              have hxb : x ≠ b := fun heq ↦ hbP ⟨E, hE, heq ▸ hx⟩
              simp [f, hxb]
            change E.map f ∈ P
            rwa [hfix]
          · intro hD
            refine ⟨D, hD, LPFormula.map_id_of_eq_on fun x hx ↦ ?_⟩
            have hxb : x ≠ b := fun heq ↦ hbP ⟨D, hD, heq ▸ hx⟩
            simp [f, hxb]
        have hAndMap : (LPFormula.and H₁ H₂).map f = .and H₁ H₂ :=
          LPFormula.map_id_of_eq_on fun x hx ↦ by
            have hxb : x ≠ b := fun heq ↦ hbH' (heq ▸ hx)
            simp [f, hxb]
        have hfb : f b = a := by simp [f]
        rw [Set.image_insert_eq, LPFormula.map_imp, LPFormula.map_atom,
          hPmap, hAndMap, hfb] at hMap
        have hBridge : OpDerives Q (.imp (.and H₁ H₂) (.atom a)) := by
          apply OpDerives.imp
          refine .focus (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (.imp .atom ?_)
          exact opDerives_and_right_neutral h₂n h₂c (atomsSet_compl_insert hQinf (.and H₁ H₂))
        have hQP : Q ∪ P = Q := Set.union_eq_left.mpr (Set.subset_insert _ _)
        have hCut := opDerives_cut (by rwa [hQP]) hBridge hMap
        rwa [hQP] at hCut
    | all body =>
      obtain ⟨c, hcP, hcb⟩ := (hPinf.sdiff body.atoms_finite).nonempty
      have hOpenN : (body.openAtom c).IsNeutral := LPFormula.isNeutral_openAtom hHn
      have hOpenC : (body.openAtom c).IsClosed := LPFormula.openAtom_isClosed hHc
      have hOpenLt : (body.openAtom c).size < k := by
        simp only [LPFormula.size_all, LPFormula.size_openAtom] at hHsize ⊢
        omega
      refine .all hcP hcb ?_
      refine ih (body.openAtom c).size hOpenLt (body.openAtom c) le_rfl hOpenN hOpenC P hPinf ?_
      intro a haP _
      obtain ⟨b, hbP, hbAll⟩ :=
        (hPinf.sdiff ((Set.finite_singleton a).union body.atoms_finite)).nonempty
      have hbAll' : b ∉ body.atoms := fun h ↦ hbAll (Or.inr h)
      let Q : Set (LPFormula At) := insert (.imp (body.openAtom c) (.atom a)) P
      have hQinf : (LPFormula.atomsSet Q)ᶜ.Infinite := atomsSet_compl_insert hPinf _
      have hOrig := hCPS b hbP hbAll'
      let f : At → At := fun x ↦ if x = b then a else x
      have hfin : {x : At | f x ≠ x}.Finite := by
        refine (Set.finite_singleton b).subset ?_
        intro x hx
        rw [Set.mem_singleton_iff]
        by_contra hne
        apply hx
        simp [f, hne]
      have hInsInf : (LPFormula.atomsSet (insert (.imp (.all body) (.atom b)) P))ᶜ.Infinite :=
        atomsSet_compl_insert hPinf _
      have hMap := opDerives_map_finiteSupport f hfin hInsInf hOrig
      have hPmap : (fun E : LPFormula At ↦ E.map f) '' P = P := by
        ext D
        constructor
        · rintro ⟨E, hE, rfl⟩
          have hfix : E.map f = E := LPFormula.map_id_of_eq_on fun x hx ↦ by
            have hxb : x ≠ b := fun heq ↦ hbP ⟨E, hE, heq ▸ hx⟩
            simp [f, hxb]
          change E.map f ∈ P
          rwa [hfix]
        · intro hD
          refine ⟨D, hD, LPFormula.map_id_of_eq_on fun x hx ↦ ?_⟩
          have hxb : x ≠ b := fun heq ↦ hbP ⟨D, hD, heq ▸ hx⟩
          simp [f, hxb]
      have hAllMap : (LPFormula.all body).map f = .all body :=
        LPFormula.map_id_of_eq_on fun x hx ↦ by
          have hxb : x ≠ b := fun heq ↦ hbAll' (heq ▸ hx)
          simp [f, hxb]
      have hfb : f b = a := by simp [f]
      rw [Set.image_insert_eq, LPFormula.map_imp, LPFormula.map_atom,
        hPmap, hAllMap, hfb] at hMap
      have hBridge : OpDerives Q (.imp (.all body) (.atom a)) := by
        apply OpDerives.imp
        refine .focus (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (.imp .atom ?_)
        exact opDerives_all_inst_neutral c hHn hHc (atomsSet_compl_insert hQinf (.all body))
      have hQP : Q ∪ P = Q := Set.union_eq_left.mpr (Set.subset_insert _ _)
      have hCut := opDerives_cut (by rwa [hQP]) hBridge hMap
      rwa [hQP] at hCut

/-- CPS continuation extraction: if `P, H ⊃ a ⊢_O a` for all fresh atoms `a`, and `H` is
closed and neutral, then `P ⊢_O H`. -/
theorem opDerives_of_cps_continuation {P : Set (LPFormula At)} {H : LPFormula At}
    (hHn : H.IsNeutral) (hHc : H.IsClosed) (hPinf : (LPFormula.atomsSet P)ᶜ.Infinite)
    (hCPS : ∀ a : At, a ∉ LPFormula.atomsSet P → a ∉ H.atoms →
      OpDerives (insert (.imp H (.atom a)) P) (.atom a)) :
    OpDerives P H :=
  opDerives_of_cps_continuation_by_size H.size H le_rfl hHn hHc P hPinf hCPS

end GenInitAndCPS

end Papers.arxiv_2603_13018
