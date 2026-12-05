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

public import Papers.arxiv_2603_13018.HigherAtomicSystems
public import Papers.arxiv_2603_13018.OperationalSemantics

/-!
# Higher-Level Atomic Rules as Hereditary Harrop Clauses

Hallnäs–Schroeder-Heister translation of higher-level atomic rules into propositional hereditary
Harrop definite clauses, syntactic invariants of the translation, exact derivability equivalences
with both `OpDerives` and `SearchDerives`, and the Section 2.2 level-2 rule example (proved
under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2603.13018».premToGoal`,
  `Papers.«arxiv-2603.13018».HigherRule.toLPFormula`:
  translation of discharged-rule premises `(Σ, b)` into goal implications and higher-level rules
  into definite clauses.
- `Papers.«arxiv-2603.13018».higherDerives_iff_opDerives`,
  `Papers.«arxiv-2603.13018».higherDerives_iff_searchDerives`:
  rules-as-clauses equivalence between `HigherDerives S a` and operational proof search (`OpDerives`
  and `SearchDerives`) over `HigherRule.toLPFormula '' S`.
- `Papers.«arxiv-2603.13018».example_higherRule_toLPFormula`,
  `Papers.«arxiv-2603.13018».example_higherRule_derives_iff`,
  `Papers.«arxiv-2603.13018».example_higherRule_searchDerives_iff`:
  Section 2.2 Example (`ex:rules-as-clauses`) translating the level-2 rule `(A ⊃ B) ⊃ C` and
  equating derivability of `C` with derivability of `B` under `{(A ⊃ B) ⊃ C, A}`.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 2.2,
  "Rules as clauses", `ex:rules-as-clauses`, lines 469–618).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section RulesAsClauses

variable {At : Type u}

mutual
  /-- Encode a rule premise `(prems, concl)` as a nested implication goal over the clausal
  encodings of `prems`. -/
  def premToGoal : List (HigherRule At) → At → LPFormula At
    | [], concl => .atom concl
    | q :: qs, concl => .imp q.toLPFormula (premToGoal qs concl)
  termination_by prems _ => sizeOf prems

  /-- Auxiliary list-fold helper for `HigherRule.toLPFormula` over premise lists. -/
  private def premsToLPFormula : List (List (HigherRule At) × At) → At → LPFormula At
    | [], concl => .atom concl
    | (q, b) :: ps, concl => .imp (premToGoal q b) (premsToLPFormula ps concl)
  termination_by prems _ => sizeOf prems

  /-- Encode a higher-level atomic rule as a propositional hereditary Harrop definite clause. -/
  def HigherRule.toLPFormula : HigherRule At → LPFormula At
    | .mk prems concl => premsToLPFormula prems concl
  termination_by r => sizeOf r
end

@[simp, grind =]
theorem premToGoal_nil (concl : At) :
    premToGoal ([] : List (HigherRule At)) concl = .atom concl := by
  rw [premToGoal]

@[simp, grind =]
theorem premToGoal_cons (q : HigherRule At) (qs : List (HigherRule At)) (concl : At) :
    premToGoal (q :: qs) concl = .imp q.toLPFormula (premToGoal qs concl) := by
  rw [premToGoal]

theorem premToGoal_def (prems : List (HigherRule At)) (concl : At) :
    premToGoal prems concl =
      prems.foldr (fun q acc ↦ .imp q.toLPFormula acc) (.atom concl) := by
  induction prems with
  | nil => simp
  | cons q qs ih => simp [ih]

private theorem premsToLPFormula_eq_foldr (prems : List (List (HigherRule At) × At))
    (concl : At) :
    premsToLPFormula prems concl =
      prems.foldr (fun p acc ↦ .imp (premToGoal p.1 p.2) acc) (.atom concl) := by
  induction prems with
  | nil => rw [premsToLPFormula]; rfl
  | cons p ps ih =>
    cases p
    rw [premsToLPFormula, ih]
    rfl

namespace HigherRule

theorem toLPFormula_def (r : HigherRule At) :
    r.toLPFormula =
      r.premises.foldr (fun p acc ↦ .imp (premToGoal p.1 p.2) acc) (.atom r.conclusion) := by
  cases r with
  | mk prems concl =>
    rw [toLPFormula, premsToLPFormula_eq_foldr, premises_mk, conclusion_mk]

@[simp, grind =]
theorem toLPFormula_mk (prems : List (List (HigherRule At) × At)) (concl : At) :
    (HigherRule.mk prems concl).toLPFormula =
      prems.foldr (fun p acc ↦ .imp (premToGoal p.1 p.2) acc) (.atom concl) := by
  rw [toLPFormula, premsToLPFormula_eq_foldr]

@[simp, grind =]
theorem toLPFormula_ofAtom (a : At) : (ofAtom a).toLPFormula = .atom a := by
  rw [ofAtom_def, toLPFormula_mk]
  rfl

end HigherRule

theorem premToGoal_isClosed (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.IsClosed) :
    (premToGoal prems concl).IsClosed := by
  induction prems with
  | nil => simp
  | cons q qs ih =>
    simp [hprems q (List.mem_cons_self ..), ih fun r hr ↦ hprems r (List.mem_cons_of_mem _ hr)]

theorem premToGoal_isQuantifierFree (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.IsQuantifierFree) :
    (premToGoal prems concl).IsQuantifierFree := by
  induction prems with
  | nil => simp
  | cons q qs ih =>
    simp [hprems q (List.mem_cons_self ..), ih fun r hr ↦ hprems r (List.mem_cons_of_mem _ hr)]

theorem premToGoal_hasNoOr (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.HasNoOr) :
    (premToGoal prems concl).HasNoOr := by
  induction prems with
  | nil => simp
  | cons q qs ih =>
    simp [hprems q (List.mem_cons_self ..), ih fun r hr ↦ hprems r (List.mem_cons_of_mem _ hr)]

theorem premToGoal_isNeutral (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.IsNeutral) :
    (premToGoal prems concl).IsNeutral :=
  (LPFormula.isNeutral_iff_hasNoOr _).mpr
    (premToGoal_hasNoOr prems concl fun q hq ↦
      (LPFormula.isNeutral_iff_hasNoOr _).mp (hprems q hq))

theorem premToGoal_isDefinite (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.IsNeutral) :
    (premToGoal prems concl).IsDefinite :=
  LPFormula.isDefinite_of_isNeutral (premToGoal_isNeutral prems concl hprems)

theorem premToGoal_isGoal (prems : List (HigherRule At)) (concl : At)
    (hprems : ∀ q ∈ prems, q.toLPFormula.IsNeutral) :
    (premToGoal prems concl).IsGoal :=
  LPFormula.isGoal_of_isNeutral (premToGoal_isNeutral prems concl hprems)

namespace HigherRule

theorem toLPFormula_isClosed (r : HigherRule At) : r.toLPFormula.IsClosed := by
  induction r using HigherRule.recOn_strong with
  | h prems concl ih =>
    rw [toLPFormula_mk]
    induction prems with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.foldr_cons, LPFormula.isClosed_imp]
      exact ⟨premToGoal_isClosed p.1 p.2 (ih p (List.mem_cons_self ..)),
        ihps fun p' hp' ↦ ih p' (List.mem_cons_of_mem _ hp')⟩

theorem toLPFormula_isQuantifierFree (r : HigherRule At) : r.toLPFormula.IsQuantifierFree := by
  induction r using HigherRule.recOn_strong with
  | h prems concl ih =>
    rw [toLPFormula_mk]
    induction prems with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.foldr_cons, LPFormula.isQuantifierFree_imp]
      exact ⟨premToGoal_isQuantifierFree p.1 p.2 (ih p (List.mem_cons_self ..)),
        ihps fun p' hp' ↦ ih p' (List.mem_cons_of_mem _ hp')⟩

theorem toLPFormula_hasNoOr (r : HigherRule At) : r.toLPFormula.HasNoOr := by
  induction r using HigherRule.recOn_strong with
  | h prems concl ih =>
    rw [toLPFormula_mk]
    induction prems with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.foldr_cons, LPFormula.hasNoOr_imp]
      exact ⟨premToGoal_hasNoOr p.1 p.2 (ih p (List.mem_cons_self ..)),
        ihps fun p' hp' ↦ ih p' (List.mem_cons_of_mem _ hp')⟩

theorem toLPFormula_isNeutral (r : HigherRule At) : r.toLPFormula.IsNeutral :=
  (LPFormula.isNeutral_iff_hasNoOr _).mpr r.toLPFormula_hasNoOr

theorem toLPFormula_isDefinite (r : HigherRule At) : r.toLPFormula.IsDefinite :=
  LPFormula.isDefinite_of_isNeutral r.toLPFormula_isNeutral

theorem toLPFormula_isGoal (r : HigherRule At) : r.toLPFormula.IsGoal :=
  LPFormula.isGoal_of_isNeutral r.toLPFormula_isNeutral

end HigherRule

private theorem opDerives_premToGoal_of_opDerives (P : Set (LPFormula At))
    (prems : List (HigherRule At)) (concl : At)
    (h : OpDerives (P ∪ HigherRule.toLPFormula '' {q | q ∈ prems}) (.atom concl)) :
    OpDerives P (premToGoal prems concl) := by
  induction prems generalizing P with
  | nil =>
    simpa using h
  | cons q qs ih =>
    simp only [premToGoal_cons]
    refine OpDerives.imp (ih (insert q.toLPFormula P) ?_)
    have heq : insert q.toLPFormula P ∪ HigherRule.toLPFormula '' {r | r ∈ qs} =
        P ∪ HigherRule.toLPFormula '' {r | r ∈ q :: qs} := by
      ext D
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq,
        List.mem_cons]
      constructor
      · rintro ((rfl | hDP) | ⟨r, hr, rfl⟩)
        · exact Or.inr ⟨q, Or.inl rfl, rfl⟩
        · exact Or.inl hDP
        · exact Or.inr ⟨r, Or.inr hr, rfl⟩
      · rintro (hDP | ⟨r, rfl | hr, rfl⟩)
        · exact Or.inl (Or.inr hDP)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨r, hr, rfl⟩
    rwa [heq]

private theorem focus_foldr_prems (P : Set (LPFormula At))
    (prems : List (List (HigherRule At) × At)) (concl : At)
    (h : ∀ p ∈ prems, OpDerives P (premToGoal p.1 p.2)) :
    Focus P (prems.foldr (fun p acc ↦ .imp (premToGoal p.1 p.2) acc) (.atom concl)) concl := by
  induction prems with
  | nil => exact .atom
  | cons p ps ih =>
    simp only [List.foldr_cons]
    exact .imp (ih fun p' hp' ↦ h p' (List.mem_cons_of_mem _ hp')) (h p (List.mem_cons_self ..))

/-- Rules-as-clauses correspondence: an atom `a` is derivable in a higher-level atomic system
`S` if and only if the clausal encoding of `S` operationally derives `.atom a` under
`OpDerives`. -/
theorem higherDerives_iff_opDerives (S : Set (HigherRule At)) (a : At) :
    HigherDerives S a ↔ OpDerives (HigherRule.toLPFormula '' S) (.atom a) := by
  constructor
  · intro hd
    induction hd with
    | @rule S r hr _ ih =>
      rcases r with ⟨prems, concl⟩
      rw [HigherRule.conclusion_mk]
      refine OpDerives.focus (Set.mem_image_of_mem _ hr) ?_
      rw [HigherRule.toLPFormula_mk]
      refine focus_foldr_prems _ prems concl (fun p hp ↦ ?_)
      apply opDerives_premToGoal_of_opDerives
      have hp' := ih p (by rwa [HigherRule.premises_mk])
      rwa [Set.image_union] at hp'
  · intro hder
    have hRec :
        ∀ S', HigherRule.toLPFormula '' S = HigherRule.toLPFormula '' S' →
          ∀ (rs : List (HigherRule At)) (b : At),
            .atom a = premToGoal rs b → HigherDerives (S' ∪ {q | q ∈ rs}) b := by
      refine @OpDerives.rec At
        (fun P G _ ↦ ∀ S', P = HigherRule.toLPFormula '' S' →
          ∀ (rs : List (HigherRule At)) (b : At),
            G = premToGoal rs b → HigherDerives (S' ∪ {q | q ∈ rs}) b)
        (fun P D c _ ↦ ∀ S' (prems : List (List (HigherRule At) × At)) (concl : At),
          P = HigherRule.toLPFormula '' S' →
          D = prems.foldr (fun p acc ↦ .imp (premToGoal p.1 p.2) acc) (.atom concl) →
          concl = c ∧ ∀ p ∈ prems, HigherDerives (S' ∪ {q | q ∈ p.1}) p.2)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (HigherRule.toLPFormula '' S) (.atom a) hder
      · intro P D c hD _ ihf S' hP rs b hG
        cases rs with
        | nil =>
          simp only [premToGoal_nil, LPFormula.atom.injEq] at hG
          subst hG
          subst hP
          rcases hD with ⟨r, hrS, rfl⟩
          rcases r with ⟨prems, concl⟩
          obtain ⟨rfl, hprems⟩ := ihf S' prems concl rfl (HigherRule.toLPFormula_mk prems concl)
          have hS'0 : S' ∪ {q : HigherRule At | q ∈ ([] : List (HigherRule At))} = S' := by
            ext q
            simp
          rw [hS'0, ← HigherRule.conclusion_mk prems concl]
          refine .rule hrS (fun p hp' ↦ ?_)
          rw [HigherRule.premises_mk] at hp'
          exact hprems p hp'
        | cons q qs =>
          simp only [premToGoal_cons] at hG
          cases hG
      · intro _ _ _ _ _ _ _ S' _ rs b hG
        cases rs <;> simp at hG
      · intro _ _ _ _ _ S' _ rs b hG
        cases rs <;> simp at hG
      · intro _ _ _ _ _ S' _ rs b hG
        cases rs <;> simp at hG
      · intro P D G _ ih S' hP rs b hG
        cases rs with
        | nil => simp at hG
        | cons q qs =>
          simp only [premToGoal_cons, LPFormula.imp.injEq] at hG
          rcases hG with ⟨rfl, rfl⟩
          have hsub := ih (insert q S') (by rw [hP, Set.image_insert_eq]) qs b rfl
          have heq : insert q S' ∪ {r | r ∈ qs} = S' ∪ {r | r ∈ q :: qs} := by
            ext r
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
            tauto
          rwa [← heq]
      · intro _ _ _ _ _ _ _ S' _ rs b hG
        cases rs <;> simp at hG
      · intro P c S' prems concl _ hD
        cases prems with
        | nil =>
          simp only [List.foldr_nil, LPFormula.atom.injEq] at hD
          exact ⟨hD.symm, fun _ hp ↦ absurd hp List.not_mem_nil⟩
        | cons p ps => simp at hD
      · intro _ _ _ _ _ _ S' prems concl _ hD
        cases prems <;> simp at hD
      · intro _ _ _ _ _ _ S' prems concl _ hD
        cases prems <;> simp at hD
      · intro P G D c _ _ ihf ihg S' prems concl hP hD
        cases prems with
        | nil => simp at hD
        | cons p ps =>
          simp only [List.foldr_cons, LPFormula.imp.injEq] at hD
          rcases hD with ⟨rfl, rfl⟩
          obtain ⟨rfl, hps⟩ := ihf S' ps concl hP rfl
          refine ⟨rfl, fun p' hp' ↦ ?_⟩
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact ihg S' hP p'.1 p'.2 rfl
          · exact hps p' hp'
      · intro _ _ _ _ _ _ S' prems concl _ hD
        cases prems <;> simp at hD
    have h0 := hRec S rfl [] a (by simp)
    simpa using h0

/-- Rules-as-clauses correspondence for `SearchDerives`: an atom `a` is derivable in a
higher-level atomic system `S` if and only if the clausal encoding of `S` operationally derives
`.atom a` under `SearchDerives`. -/
theorem higherDerives_iff_searchDerives (S : Set (HigherRule At)) (a : At) :
    HigherDerives S a ↔ SearchDerives (HigherRule.toLPFormula '' S) (.atom a) :=
  (higherDerives_iff_opDerives S a).trans searchDerives_iff_opDerives.symm

/-- Clausal encoding of the Section 2.2 second-level rule `(c) from (b assuming [a])`
(`ex:rules-as-clauses`). -/
theorem example_higherRule_toLPFormula (a b c : At) :
    (HigherRule.mk [([HigherRule.ofAtom a], b)] c).toLPFormula =
      LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c) := by
  simp

/-- Combined rules-as-clauses correspondence for the Section 2.2 second-level rule example
(`ex:rules-as-clauses`) via `OpDerives`. -/
theorem example_higherRule_derives_iff (a b c : At) :
    HigherDerives ({HigherRule.mk [([HigherRule.ofAtom a], b)] c} : Set (HigherRule At)) c ↔
      OpDerives (insert (.atom a)
        ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At)))
        (.atom b) := by
  rw [higherDerives_iff_opDerives, Set.image_singleton, example_higherRule_toLPFormula]
  exact example_atomic_rules_as_clauses a b c

/-- Combined rules-as-clauses correspondence for the Section 2.2 second-level rule example
(`ex:rules-as-clauses`) via `SearchDerives`. -/
theorem example_higherRule_searchDerives_iff (a b c : At) :
    HigherDerives ({HigherRule.mk [([HigherRule.ofAtom a], b)] c} : Set (HigherRule At)) c ↔
      SearchDerives (insert (.atom a)
        ({LPFormula.imp (.imp (.atom a) (.atom b)) (.atom c)} : Set (LPFormula At)))
        (.atom b) := by
  rw [higherDerives_iff_searchDerives, Set.image_singleton, example_higherRule_toLPFormula]
  exact example_atomic_rules_as_clauses_search a b c

end RulesAsClauses

end Papers.arxiv_2603_13018
