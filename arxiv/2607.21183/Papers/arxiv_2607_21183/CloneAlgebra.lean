module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.BooleanRelations
public import CslibFrontier.Logics.BooleanClone.Post
import CslibFrontier.Logics.Polymorphism
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Clone Algebra, `EP⁻`/`EN⁻` Characterization, and Lemma 3.4

This module connects `BooleanRelation` co-clones (`clos`, `closNeq`) with positive-arity Boolean
polymorphism clones (`Cslib.Logic.BooleanClone`), proves the flip-to-1 / flip-to-0
characterizations of `⟨EP⁻⟩_≠` and `⟨EN⁻⟩_≠`, and proves the Inv–Pol Galois correspondence and
5-way Boolean clone dichotomy used for Lemma 3.4 and Theorems 4.5, 4.9, and 5.5 of
`arXiv:2607.21183`.

## Main definitions

- `IsFlipToOneClosed`, `IsFlipToZeroClosed`: coordinate-wise flip characterizations of `⟨EP⁻⟩_≠`
  and `⟨EN⁻⟩_≠`.
- `polClone`: the positive-arity Boolean polymorphism clone of a constraint language `Γ`.
- `IsPolEP`, `IsPolEN`: the polymorphism characterizations of `EP` (`IS₀₂`) and `EN` (`IS₁₂`).

## Main results

- `mem_closNeq_langEPMinus_iff`, `mem_closNeq_langENMinus_iff`.
- `mem_clos_iff_polymorphisms`: Inv–Pol Galois correspondence for arbitrary constraint languages.
- `clone_five_way_dichotomy`: every Boolean clone is contained in `M`, `D`, or `L`, or contains
  `Pol(EP)` or `Pol(EN)`.
- `lemma_nessp_nessn_equality`: Lemma 3.4.
- `isSchaefer_iff_exists_schaefer_op`, `not_isSchaefer_coClone_bounds`: Schaefer & non-Schaefer
  Post-lattice classification lemmas.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib Cslib.Logic Cslib.Logic.BooleanClone Cslib.Logic.PL

/-! ### Flip characterizations of `⟨EP⁻⟩_≠` and `⟨EN⁻⟩_≠` -/

/-- A Boolean relation `R` is flip-to-1 closed if whenever `t ∈ R` and some `s ∈ R` has
`s i = true`, setting coordinate `i` of `t` to `true` keeps `t` in `R`. -/
@[expose]
def IsFlipToOneClosed (R : BooleanRelation) : Prop :=
  ∀ t ∈ R.rel, ∀ i : Fin R.arity, (∃ s ∈ R.rel, s i = true) → Function.update t i true ∈ R.rel

/-- Characterization of `IsFlipToOneClosed`. -/
theorem isFlipToOneClosed_iff (R : BooleanRelation) :
    IsFlipToOneClosed R ↔
      ∀ t ∈ R.rel, ∀ i : Fin R.arity,
        (∃ s ∈ R.rel, s i = true) → Function.update t i true ∈ R.rel := Iff.rfl

/-- A Boolean relation `R` is flip-to-0 closed if whenever `t ∈ R` and some `s ∈ R` has
`s i = false`, setting coordinate `i` of `t` to `false` keeps `t` in `R`. -/
@[expose]
def IsFlipToZeroClosed (R : BooleanRelation) : Prop :=
  ∀ t ∈ R.rel, ∀ i : Fin R.arity, (∃ s ∈ R.rel, s i = false) → Function.update t i false ∈ R.rel

/-- Characterization of `IsFlipToZeroClosed`. -/
theorem isFlipToZeroClosed_iff (R : BooleanRelation) :
    IsFlipToZeroClosed R ↔
      ∀ t ∈ R.rel, ∀ i : Fin R.arity,
        (∃ s ∈ R.rel, s i = false) → Function.update t i false ∈ R.rel := Iff.rfl

/-- `trivialRel` lies in `closNeq langEPMinus` via `∃ y. (x ∨ y)`. -/
theorem trivialRel_mem_closNeq_langEPMinus : trivialRel ∈ closNeq langEPMinus := by
  refine ⟨1, [⟨posClauseRel 2, Or.inl (Or.inr ⟨2, rfl⟩),
      fun j => if j = ⟨0, Nat.zero_lt_two⟩ then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr 0⟩],
    fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
    fun a => ?_⟩
  refine ⟨fun _ => ⟨fun _ => true, fun c hc => ?_⟩, fun _ => Set.mem_univ _⟩
  rw [List.mem_singleton.mp hc]
  exact ⟨⟨1, by decide⟩, rfl⟩

/-- `trivialRel` lies in `closNeq langENMinus` via `∃ y. (¬x ∨ ¬y)`. -/
theorem trivialRel_mem_closNeq_langENMinus : trivialRel ∈ closNeq langENMinus := by
  refine ⟨1, [⟨negClauseRel 2, Or.inl (Or.inr ⟨2, rfl⟩),
      fun j => if j = ⟨0, Nat.zero_lt_two⟩ then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr 0⟩],
    fun i => ⟨_, List.mem_singleton_self _, ⟨0, Nat.zero_lt_two⟩, by fin_cases i; rfl⟩,
    fun a => ?_⟩
  refine ⟨fun _ => ⟨fun _ => false, fun c hc => ?_⟩, fun _ => Set.mem_univ _⟩
  rw [List.mem_singleton.mp hc]
  exact ⟨⟨1, by decide⟩, rfl⟩

/-- Helper: flipping a single coordinate of `t` to `true` preserves every atom in
`langEPMinus ∪ emptyRels` when witnessed by `s`. -/
private theorem isFlipToOneClosed_of_mem_closNeq {R : BooleanRelation}
    (hR : R ∈ closNeq langEPMinus) : IsFlipToOneClosed R := by
  obtain ⟨m, atoms, _, hev⟩ := hR
  intro t ht i ⟨s, hs, hsi⟩
  obtain ⟨bt, hbt⟩ := (hev t).mp ht
  obtain ⟨bs, hbs⟩ := (hev s).mp hs
  rw [hev]
  refine ⟨bt, fun c hc => ?_⟩
  have hct := hbt c hc
  have hcs := hbs c hc
  cases c with
  | mk rel mem scope =>
    rcases mem with hcEP | hce
    · rcases hcEP with hfr | ⟨k, rfl⟩
      · have hfr' := Set.mem_singleton_iff.mp hfr
        subst hfr'
        have hct0 : Sum.elim t bt (scope ⟨0, Nat.zero_lt_one⟩) = false := hct
        have hcs0 : Sum.elim s bs (scope ⟨0, Nat.zero_lt_one⟩) = false := hcs
        change Sum.elim (Function.update t i true) bt (scope ⟨0, Nat.zero_lt_one⟩) = false
        cases hsc : scope ⟨0, Nat.zero_lt_one⟩ with
        | inl p =>
          rw [hsc] at hct0 hcs0
          by_cases hpi : p = i
          · subst hpi
            rw [Sum.elim_inl, hsi] at hcs0; cases hcs0
          · simp only [Sum.elim_inl, Function.update_of_ne hpi]
            exact hct0
        | inr q =>
          rw [hsc] at hct0
          exact hct0
      · obtain ⟨j, hj⟩ := hct
        refine ⟨j, ?_⟩
        change Sum.elim (Function.update t i true) bt (scope j) = true
        have hj' : Sum.elim t bt (scope j) = true := hj
        cases hsc : scope j with
        | inl p =>
          rw [hsc] at hj'
          by_cases hpi : p = i
          · simp [hpi]
          · simp only [Sum.elim_inl, Function.update_of_ne hpi]
            exact hj'
        | inr q =>
          rw [hsc] at hj'
          exact hj'
    · change _ ∈ rel.rel at hct
      rw [show rel.rel = ∅ from hce] at hct
      exact False.elim hct

/-- Exact characterization of `closNeq langEPMinus`: a relation lies in `⟨EP⁻⟩_≠` iff it is
flip-to-1 closed. -/
theorem mem_closNeq_langEPMinus_iff (R : BooleanRelation) :
    R ∈ closNeq langEPMinus ↔ IsFlipToOneClosed R := by
  classical
  refine ⟨isFlipToOneClosed_of_mem_closNeq, fun hflip => ?_⟩
  by_cases hRne : R.rel.Nonempty
  · let Z : Set (Fin R.arity) := {i | ∀ s ∈ R.rel, s i = false}
    -- Build `R` from `falseRel` on `Z`, `posClauseRel` forbidding each non-member `u` agreeing
    -- with `Z`, and `trivialRel` padding.
    let S : Set BooleanRelation := langEPMinus ∪ {trivialRel}
    have hS : S ⊆ closNeq langEPMinus :=
      Set.union_subset (subset_closNeq _)
        (Set.singleton_subset_iff.mpr trivialRel_mem_closNeq_langEPMinus)
    let negAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).filterMap fun i =>
        if i ∈ Z then some ⟨falseRel, Or.inl (Or.inl (Or.inl rfl)), fun _ => Sum.inl i⟩
        else none
    let badTuples : List (Fin R.arity → Bool) :=
      (Finset.univ.toList : List (Fin R.arity → Bool)).filter fun u =>
        decide (u ∉ R.rel ∧ ∀ i ∈ Z, u i = false)
    let posAtom (u : Fin R.arity → Bool) : RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
      let coords : List (Fin R.arity) :=
        (List.finRange R.arity).filter fun j => decide (j ∉ Z ∧ u j = false)
      ⟨posClauseRel coords.length, Or.inl (Or.inl (Or.inr ⟨coords.length, rfl⟩)),
        fun p => Sum.inl (coords[p.val]'p.isLt)⟩
    let posAtoms := badTuples.map posAtom
    let padAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩
    have hR_in_S : R ∈ closNeq S := by
      refine ⟨0, negAtoms ++ posAtoms ++ padAtoms, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_append, padAtoms, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · constructor
        · intro ha
          refine ⟨Fin.elim0, fun c hc => ?_⟩
          simp only [List.mem_append, negAtoms, posAtoms, padAtoms, List.mem_filterMap,
            List.mem_finRange, true_and, List.mem_map] at hc
          rcases hc with (⟨i, hsome⟩ | ⟨u, hu, rfl⟩) | ⟨i, rfl⟩
          · split_ifs at hsome with hi
            cases hsome
            exact hi a ha
          · simp only [badTuples, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
              decide_eq_true_eq] at hu
            by_contra hfail
            have hle : ∀ j : Fin R.arity, j ∉ Z → u j = false → a j = false := by
              intro j hjZ huj
              let coords := (List.finRange R.arity).filter fun k => decide (k ∉ Z ∧ u k = false)
              have hjmem : j ∈ coords :=
                List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨hjZ, huj⟩⟩
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjmem
              cases haj : a j
              · rfl
              · exfalso
                apply hfail
                refine ⟨⟨idx, hidx⟩, ?_⟩
                change a (coords[idx]'hidx) = true
                rw [hget]
                exact haj
            have hstep : ∀ s : Finset (Fin R.arity),
                (∀ k ∈ s, k ∉ Z) →
                (fun k => if k ∈ s then true else a k) ∈ R.rel := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro _; simpa using ha
              | @insert k s hks ih =>
                intro hs
                have hkZ : k ∉ Z := hs k (Finset.mem_insert_self k s)
                have hex : ∃ w ∈ R.rel, w k = true := by
                  by_contra hno
                  apply hkZ
                  intro w hw
                  cases hwk : w k
                  · rfl
                  · exact (hno ⟨w, hw, hwk⟩).elim
                have hprev := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
                have hupd := hflip _ hprev k hex
                convert hupd using 1
                funext j
                by_cases hjk : j = k
                · subst hjk; simp
                · simp [hjk]
            have hu_eq : u = fun k => if k ∈ Finset.univ.filter (fun j => u j =
              true) then true else a k := by
              funext k
              by_cases hku : u k = true
              · simp [hku]
              · have hk0 : u k = false := Bool.eq_false_iff.mpr hku
                by_cases hkZ : k ∈ Z
                · simp [hku, hkZ a ha]
                · simp [hku, hle k hkZ hk0]
            have hu_mem : u ∈ R.rel := by
              rw [hu_eq]
              refine hstep _ fun k hk => ?_
              have hku : u k = true := (Finset.mem_filter.mp hk).2
              intro hkZ
              have := hu.2 k hkZ
              rw [hku] at this; cases this
            exact hu.1 hu_mem
          · exact Set.mem_univ _
        · rintro ⟨_, hb⟩
          by_contra ha
          by_cases haZ : ∀ i ∈ Z, a i = false
          · have hmem : posAtom a ∈ negAtoms ++ posAtoms ++ padAtoms := by
              simp only [List.mem_append, posAtoms, List.mem_map, badTuples, List.mem_filter,
                Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
              exact Or.inl (Or.inr ⟨a, ⟨ha, haZ⟩, rfl⟩)
            obtain ⟨idx, hidx⟩ := hb (posAtom a) hmem
            let coords := (List.finRange R.arity).filter fun j => decide (j ∉ Z ∧ a j = false)
            have hget := List.mem_filter.mp
              (List.getElem_mem (show idx.val < coords.length from idx.isLt))
            have ha0 : a (coords[idx.val]'(show idx.val < coords.length from idx.isLt)) = false :=
              (of_decide_eq_true hget.2).2
            change a (coords[idx.val]'(show idx.val < coords.length from idx.isLt)) = true at hidx
            rw [ha0] at hidx
            exact Bool.false_ne_true hidx
          · push Not at haZ
            obtain ⟨i, hiZ, hai⟩ := haZ
            have hmem : ⟨falseRel, Or.inl (Or.inl (Or.inl rfl)), fun _ => Sum.inl i⟩ ∈
                negAtoms ++ posAtoms ++ padAtoms := by
              simp only [List.mem_append, negAtoms, List.mem_filterMap, List.mem_finRange, true_and]
              exact Or.inl (Or.inl ⟨i, by simp [hiZ]⟩)
            exact hai (hb _ hmem)
    exact closNeq_idem _ ▸ closNeq_mono hS hR_in_S
  · rw [Set.not_nonempty_iff_eq_empty] at hRne
    exact mem_closNeq_of_empty hRne

/-- Dual of `isFlipToOneClosed_of_mem_closNeq` for `langENMinus`. -/
private theorem isFlipToZeroClosed_of_mem_closNeq {R : BooleanRelation}
    (hR : R ∈ closNeq langENMinus) : IsFlipToZeroClosed R := by
  obtain ⟨m, atoms, _, hev⟩ := hR
  intro t ht i ⟨s, hs, hsi⟩
  obtain ⟨bt, hbt⟩ := (hev t).mp ht
  obtain ⟨bs, hbs⟩ := (hev s).mp hs
  rw [hev]
  refine ⟨bt, fun c hc => ?_⟩
  have hct := hbt c hc
  have hcs := hbs c hc
  cases c with
  | mk rel mem scope =>
    rcases mem with hcEN | hce
    · rcases hcEN with htr | ⟨k, rfl⟩
      · have htr' := Set.mem_singleton_iff.mp htr
        subst htr'
        have hct0 : Sum.elim t bt (scope ⟨0, Nat.zero_lt_one⟩) = true := hct
        have hcs0 : Sum.elim s bs (scope ⟨0, Nat.zero_lt_one⟩) = true := hcs
        change Sum.elim (Function.update t i false) bt (scope ⟨0, Nat.zero_lt_one⟩) = true
        cases hsc : scope ⟨0, Nat.zero_lt_one⟩ with
        | inl p =>
          rw [hsc] at hct0 hcs0
          by_cases hpi : p = i
          · subst hpi
            rw [Sum.elim_inl, hsi] at hcs0; exact False.elim (Bool.false_ne_true hcs0)
          · simp only [Sum.elim_inl, Function.update_of_ne hpi]
            exact hct0
        | inr q =>
          rw [hsc] at hct0
          exact hct0
      · obtain ⟨j, hj⟩ := hct
        refine ⟨j, ?_⟩
        change Sum.elim (Function.update t i false) bt (scope j) = false
        have hj' : Sum.elim t bt (scope j) = false := hj
        cases hsc : scope j with
        | inl p =>
          rw [hsc] at hj'
          by_cases hpi : p = i
          · simp [hpi]
          · simp only [Sum.elim_inl, Function.update_of_ne hpi]
            exact hj'
        | inr q =>
          rw [hsc] at hj'
          exact hj'
    · change _ ∈ rel.rel at hct
      rw [show rel.rel = ∅ from hce] at hct
      exact False.elim hct

/-- Exact characterization of `closNeq langENMinus`: a relation lies in `⟨EN⁻⟩_≠` iff it is
flip-to-0 closed. -/
theorem mem_closNeq_langENMinus_iff (R : BooleanRelation) :
    R ∈ closNeq langENMinus ↔ IsFlipToZeroClosed R := by
  classical
  refine ⟨isFlipToZeroClosed_of_mem_closNeq, fun hflip => ?_⟩
  by_cases hRne : R.rel.Nonempty
  · let O : Set (Fin R.arity) := {i | ∀ s ∈ R.rel, s i = true}
    let S : Set BooleanRelation := langENMinus ∪ {trivialRel}
    have hS : S ⊆ closNeq langENMinus :=
      Set.union_subset (subset_closNeq _)
        (Set.singleton_subset_iff.mpr trivialRel_mem_closNeq_langENMinus)
    let posUnitAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).filterMap fun i =>
        if i ∈ O then some ⟨trueRel, Or.inl (Or.inl (Or.inl rfl)), fun _ => Sum.inl i⟩
        else none
    let badTuples : List (Fin R.arity → Bool) :=
      (Finset.univ.toList : List (Fin R.arity → Bool)).filter fun u =>
        decide (u ∉ R.rel ∧ ∀ i ∈ O, u i = true)
    let negAtom (u : Fin R.arity → Bool) : RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0) :=
      let coords : List (Fin R.arity) :=
        (List.finRange R.arity).filter fun j => decide (j ∉ O ∧ u j = true)
      ⟨negClauseRel coords.length, Or.inl (Or.inl (Or.inr ⟨coords.length, rfl⟩)),
        fun p => Sum.inl (coords[p.val]'p.isLt)⟩
    let negAtoms := badTuples.map negAtom
    let padAtoms : List (RelAtom (S ∪ emptyRels) (Fin R.arity ⊕ Fin 0)) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩
    have hR_in_S : R ∈ closNeq S := by
      refine ⟨0, posUnitAtoms ++ negAtoms ++ padAtoms, fun i => ?_, fun a => ?_⟩
      · refine ⟨⟨trivialRel, Or.inl (Or.inr rfl), fun _ => Sum.inl i⟩, ?_,
          ⟨0, Nat.zero_lt_one⟩, rfl⟩
        simp only [List.mem_append, padAtoms, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨i, rfl⟩
      · constructor
        · intro ha
          refine ⟨Fin.elim0, fun c hc => ?_⟩
          simp only [List.mem_append, posUnitAtoms, negAtoms, padAtoms, List.mem_filterMap,
            List.mem_finRange, true_and, List.mem_map] at hc
          rcases hc with (⟨i, hsome⟩ | ⟨u, hu, rfl⟩) | ⟨i, rfl⟩
          · split_ifs at hsome with hi
            cases hsome
            exact hi a ha
          · simp only [badTuples, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
              decide_eq_true_eq] at hu
            by_contra hfail
            have hge : ∀ j : Fin R.arity, j ∉ O → u j = true → a j = true := by
              intro j hjO huj
              let coords := (List.finRange R.arity).filter fun k => decide (k ∉ O ∧ u k = true)
              have hjmem : j ∈ coords :=
                List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ⟨hjO, huj⟩⟩
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hjmem
              cases haj : a j
              · exfalso; apply hfail; refine ⟨⟨idx, hidx⟩, ?_⟩
                change a (coords[idx]'hidx) = false
                rw [hget]
                exact haj
              · rfl
            have hstep : ∀ s : Finset (Fin R.arity),
                (∀ k ∈ s, k ∉ O) →
                (fun k => if k ∈ s then false else a k) ∈ R.rel := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro _; simpa using ha
              | @insert k s hks ih =>
                intro hs
                have hkO : k ∉ O := hs k (Finset.mem_insert_self k s)
                have hex : ∃ w ∈ R.rel, w k = false := by
                  by_contra hno; apply hkO; intro w hw
                  cases hwk : w k
                  · exact (hno ⟨w, hw, hwk⟩).elim
                  · rfl
                have hprev := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
                have hupd := hflip _ hprev k hex
                convert hupd using 1
                funext j
                by_cases hjk : j = k
                · subst hjk; simp
                · simp [hjk]
            have hu_eq : u = fun k => if k ∈ Finset.univ.filter (fun j => u j =
              false) then false else a k := by
              funext k
              by_cases hku : u k = false
              · simp [hku]
              · have hk1 : u k = true := by cases h : u k <;> simp_all
                by_cases hkO : k ∈ O
                · simp [hku, hkO a ha]
                · simp [hku, hge k hkO hk1]
            have hu_mem : u ∈ R.rel := by
              rw [hu_eq]
              refine hstep _ fun k hk => ?_
              have hku : u k = false := (Finset.mem_filter.mp hk).2
              intro hkO
              have := hu.2 k hkO
              rw [hku] at this; exact Bool.false_ne_true this
            exact hu.1 hu_mem
          · exact Set.mem_univ _
        · rintro ⟨_, hb⟩
          by_contra ha
          by_cases haO : ∀ i ∈ O, a i = true
          · have hmem : negAtom a ∈ posUnitAtoms ++ negAtoms ++ padAtoms := by
              simp only [List.mem_append, negAtoms, List.mem_map, badTuples, List.mem_filter,
                Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
              exact Or.inl (Or.inr ⟨a, ⟨ha, haO⟩, rfl⟩)
            obtain ⟨idx, hidx⟩ := hb (negAtom a) hmem
            let coords := (List.finRange R.arity).filter fun j => decide (j ∉ O ∧ a j = true)
            have hget := List.mem_filter.mp
              (List.getElem_mem (show idx.val < coords.length from idx.isLt))
            have ha1 : a (coords[idx.val]'(show idx.val < coords.length from idx.isLt)) = true :=
              (of_decide_eq_true hget.2).2
            change a (coords[idx.val]'(show idx.val < coords.length from idx.isLt)) = false at hidx
            rw [ha1] at hidx
            cases hidx
          · push Not at haO
            obtain ⟨i, hiO, hai⟩ := haO
            have hmem : ⟨trueRel, Or.inl (Or.inl (Or.inl rfl)), fun _ => Sum.inl i⟩ ∈
                posUnitAtoms ++ negAtoms ++ padAtoms := by
              simp only [List.mem_append, posUnitAtoms, List.mem_filterMap, List.mem_finRange,
                true_and]
              exact Or.inl (Or.inl ⟨i, by simp [hiO]⟩)
            exact hai (hb _ hmem)
    exact closNeq_idem _ ▸ closNeq_mono hS hR_in_S
  · rw [Set.not_nonempty_iff_eq_empty] at hRne
    exact mem_closNeq_of_empty hRne

/-! ### Polymorphism Clones and Inv–Pol Correspondence -/

/-- The positive-arity Boolean polymorphism clone of a constraint language `Γ`. -/
@[expose]
def polClone (Γ : Set BooleanRelation) : BooleanClone where
  operations n := {f | 0 < n ∧ ∀ R ∈ Γ, IsPolymorphism f R.rel}
  nullary := by ext f; simp
  projection {n} i := ⟨Fin.pos i, fun R _ => isPolymorphism_projection i R.rel⟩
  comp {m n} hm hn f g hf hg :=
    ⟨hn, fun R hR => (hf.2 R hR).comp fun i => (hg i).2 R hR⟩

/-- Every operation in `polClone Γ` preserves every relation in `clos Γ`. -/
theorem isPolymorphism_of_mem_clos {Γ : Set BooleanRelation} {R : BooleanRelation}
    (hR : R ∈ clos Γ) {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ (polClone Γ).operations n) :
    IsPolymorphism f R.rel := by
  obtain ⟨m, atoms, _, hev⟩ := hR
  have hpol_atom : ∀ c ∈ atoms, IsPolymorphism f c.rel.rel := by
    intro c _
    cases c with
    | mk rel mem scope =>
      dsimp only
      rcases mem with hc | hce
      · rcases hc with hcΓ | hcteq
        · exact hf.2 rel hcΓ
        · rcases hcteq with rfl | rfl
          · intro _ _; exact Set.mem_univ _
          · intro a ha
            change f (fun j => a j ⟨0, Nat.zero_lt_two⟩) = f (fun j => a j ⟨1, by decide⟩)
            congr 1; funext j; exact ha j
      · intro a ha
        have h0 : a ⟨0, hf.1⟩ ∈ rel.rel := ha ⟨0, hf.1⟩
        rw [show rel.rel = ∅ from hce] at h0; exact h0.elim
  have hR_eq : R.rel = {a : Fin R.arity → Bool |
      ∃ b : Fin m → Bool, ∀ c ∈ atoms, (Sum.elim a b ∘ c.scope) ∈ c.rel.rel} :=
    Set.ext hev
  rw [hR_eq]
  intro a ha
  choose b hb using ha
  refine ⟨fun k => f (fun j => b j k), fun c hc => ?_⟩
  have harg : (fun i => Sum.elim (fun k => f (fun j => a j k)) (fun k => f (fun j => b j k))
      (c.scope i)) = fun i => f (fun j => Sum.elim (a j) (b j) (c.scope i)) := by
    funext i; cases c.scope i <;> rfl
  change (fun i => Sum.elim (fun k => f (fun j => a j k)) (fun k => f (fun j => b j k))
    (c.scope i)) ∈ c.rel.rel
  rw [harg]
  exact hpol_atom c hc (fun j => Sum.elim (a j) (b j) ∘ c.scope) (fun j => hb j c hc)

/-- **Inv–Pol Galois correspondence (converse direction)**: every Boolean relation preserved by
all polymorphisms of `Γ` belongs to `clos Γ` (for arbitrary, possibly infinite `Γ`). -/
theorem mem_clos_of_polymorphisms {Γ : Set BooleanRelation} {R : BooleanRelation}
    (hinv : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      f ∈ (polClone Γ).operations n → IsPolymorphism f R.rel) :
    R ∈ clos Γ := by
  classical
  by_cases hRne : R.rel.Nonempty
  · -- Columns of `R`'s tuple table: `C = R.rel → Bool`.
    let C := R.rel → Bool
    let _ : Fintype R.rel := Fintype.ofFinite R.rel
    let _ : Fintype C := Fintype.ofFinite C
    let eR : R.rel ≃ Fin (Fintype.card R.rel) := Fintype.equivFin R.rel
    let eC : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    let col : Fin R.arity → C := fun i t => t.val i
    -- For every `f : C → Bool` that is NOT a polymorphism of `Γ`, pick a witnessing relation
    -- `Q_f ∈ Γ` and a witnessing scope `s_f : Fin Q_f.arity → C` that holds row-wise on `R.rel`
    -- yet is violated by `f`!
    let bad : Set (C → Bool) := {f | ¬ ∀ Q ∈ Γ, IsPolymorphism f Q.rel}
    have hbad_wit : ∀ f : C → Bool, f ∈ bad →
        ∃ (Q : BooleanRelation) (_ : Q ∈ Γ) (sc : Fin Q.arity → C),
          (∀ t : R.rel, (fun i => sc i t) ∈ Q.rel) ∧ (fun i => f (sc i)) ∉ Q.rel := by
      intro f hf
      simp only [bad, Set.mem_ofPred_eq, not_forall] at hf
      obtain ⟨Q, hQ, hnot⟩ := hf
      simp only [IsPolymorphism, not_forall] at hnot
      obtain ⟨a, ha, hfa⟩ := hnot
      exact ⟨Q, hQ, fun i t => a t i, ha, hfa⟩
    choose Qw hQw scw hscw_ok hscw_bad using hbad_wit
    let _ : Fintype bad := Fintype.ofFinite bad
    -- Build the finite conjunction of atoms on variables `Fin R.arity ⊕ Fin (Fintype.card C)`:
    -- (1) equality atoms linking `Sum.inl i` to `Sum.inr (eC (col i))`,
    -- (2) witnessing atoms `Q_f` for every `f ∈ bad`,
    -- (3) padding `trivialRel` atoms on free variables.
    let eqAtoms : List (RelAtom ((Γ ∪ {trivialRel, eqRel}) ∪ emptyRels)
        (Fin R.arity ⊕ Fin (Fintype.card C))) :=
      (List.finRange R.arity).map fun i =>
        ⟨eqRel, Or.inl (Or.inr (Or.inr rfl)), fun p =>
          if p = ⟨0, Nat.zero_lt_two⟩ then Sum.inl i else Sum.inr (eC (col i))⟩
    let witAtoms : List (RelAtom ((Γ ∪ {trivialRel, eqRel}) ∪ emptyRels)
        (Fin R.arity ⊕ Fin (Fintype.card C))) :=
      (Finset.univ.toList : List bad).map fun fb =>
        ⟨Qw fb.val fb.property, Or.inl (Or.inl (hQw fb.val fb.property)),
          fun j => Sum.inr (eC (scw fb.val fb.property j))⟩
    let padAtoms : List (RelAtom ((Γ ∪ {trivialRel, eqRel}) ∪ emptyRels)
        (Fin R.arity ⊕ Fin (Fintype.card C))) :=
      (List.finRange R.arity).map fun i =>
        ⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩
    refine ⟨Fintype.card C, eqAtoms ++ witAtoms ++ padAtoms, fun i => ?_, fun a => ?_⟩
    · refine ⟨⟨trivialRel, Or.inl (Or.inr (Or.inl rfl)), fun _ => Sum.inl i⟩, ?_,
        ⟨0, Nat.zero_lt_one⟩, rfl⟩
      simp only [List.mem_append, padAtoms, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨i, rfl⟩
    · constructor
      · intro ha
        refine ⟨fun idx => (eC.symm idx) ⟨a, ha⟩, fun c hc => ?_⟩
        simp only [List.mem_append, eqAtoms, witAtoms, padAtoms, List.mem_map,
          List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ] at hc
        rcases hc with (⟨i, rfl⟩ | ⟨fb, rfl⟩) | ⟨i, rfl⟩
        · change a i = eC.symm (eC (col i)) ⟨a, ha⟩
          simp [col]
        · change (fun j => (eC.symm (eC (scw fb.val fb.property j))) ⟨a, ha⟩) ∈
              (Qw fb.val fb.property).rel
          simpa using hscw_ok fb.val fb.property ⟨a, ha⟩
        · exact Set.mem_univ _
      · rintro ⟨b, hb⟩
        let f : C → Bool := fun c => b (eC c)
        have hf_pol : ∀ Q ∈ Γ, IsPolymorphism f Q.rel := by
          by_contra hnb
          have hmem : ⟨Qw f hnb, Or.inl (Or.inl (hQw f hnb)),
              fun j => Sum.inr (eC (scw f hnb j))⟩ ∈ eqAtoms ++ witAtoms ++ padAtoms := by
            simp only [List.mem_append, witAtoms, List.mem_map, Finset.mem_toList, Finset.mem_univ,
              true_and]
            exact Or.inl (Or.inr ⟨⟨f, hnb⟩, rfl⟩)
          exact hscw_bad f hnb (hb _ hmem)
        let g : (Fin (Fintype.card R.rel) → Bool) → Bool := fun v => f (v ∘ eR)
        have hg : g ∈ (polClone Γ).operations (Fintype.card R.rel) := by
          refine ⟨Fintype.card_pos_iff.mpr hRne.to_subtype, fun Q hQ t ht => ?_⟩
          exact hf_pol Q hQ (fun r => t (eR r)) (fun r => ht (eR r))
        have hr := hinv (Fintype.card R.rel) g hg (fun j => (eR.symm j).val)
          (fun j => (eR.symm j).property)
        have heq : (fun i => g (fun j => (eR.symm j).val i)) = a := by
          funext i
          have harg : ((fun j => (eR.symm j).val i) ∘ eR) = col i := funext fun _ => by simp [col]
          have heqi : a i = b (eC (col i)) := by
            have hmem : ⟨eqRel, Or.inl (Or.inr (Or.inr rfl)), fun p =>
                if p = ⟨0, Nat.zero_lt_two⟩ then Sum.inl i else Sum.inr (eC (col i))⟩ ∈
                eqAtoms ++ witAtoms ++ padAtoms := by
              simp only [List.mem_append, eqAtoms, List.mem_map, List.mem_finRange, true_and]
              exact Or.inl (Or.inl ⟨i, rfl⟩)
            have h5 := hb _ hmem
            change a i = b (eC (col i)) at h5
            exact h5
          simpa [g, f, harg] using heqi.symm
        rwa [heq] at hr
  · rw [Set.not_nonempty_iff_eq_empty] at hRne
    exact closNeq_subset_clos Γ (mem_closNeq_of_empty hRne)

/-- Exact Inv–Pol characterization of `clos Γ`. -/
theorem mem_clos_iff_polymorphisms {Γ : Set BooleanRelation} {R : BooleanRelation} :
    R ∈ clos Γ ↔ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      f ∈ (polClone Γ).operations n → IsPolymorphism f R.rel :=
  ⟨fun hR _ _ hf => isPolymorphism_of_mem_clos hR hf, mem_clos_of_polymorphisms⟩

/-! ### Five-Way Boolean Clone Dichotomy and Lemma 3.4 -/

/-- Polymorphism property of `EP` (`IS₀₂`): `f(0) = 0` and some coordinate `i` satisfies
`a i = true → f a = true`. -/
@[expose]
def IsPolEP {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ => false) = false ∧ ∃ i : Fin n, ∀ a, a i = true → f a = true

/-- Polymorphism property of `EN` (`IS₁₂`): `f(1) = 1` and some coordinate `i` satisfies
`a i = false → f a = false`. -/
@[expose]
def IsPolEN {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ => true) = true ∧ ∃ i : Fin n, ∀ a, a i = false → f a = false

/-- Every `IsPolEP` operation preserves `langEPMinus`, hence every relation in `coClone_IS02`. -/
theorem isPolymorphism_langEPMinus_of_isPolEP {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPolEP f) : ∀ R ∈ langEPMinus, IsPolymorphism f R.rel := by
  intro R hR
  rcases hR with rfl | ⟨k, rfl⟩
  · intro a ha
    change f (fun j => a j ⟨0, Nat.zero_lt_one⟩) = false
    have h0 : (fun j => a j ⟨0, Nat.zero_lt_one⟩) = fun _ => false := funext fun j => ha j
    rw [h0, hf.1]
  · intro a ha
    obtain ⟨i, hi⟩ := hf.2
    obtain ⟨p, hp⟩ := ha i
    exact ⟨p, hi _ hp⟩

/-- Every `IsPolEN` operation preserves `langENMinus`, hence every relation in `coClone_IS12`. -/
theorem isPolymorphism_langENMinus_of_isPolEN {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPolEN f) : ∀ R ∈ langENMinus, IsPolymorphism f R.rel := by
  intro R hR
  rcases hR with rfl | ⟨k, rfl⟩
  · intro a ha
    change f (fun j => a j ⟨0, Nat.zero_lt_one⟩) = true
    have h1 : (fun j => a j ⟨0, Nat.zero_lt_one⟩) = fun _ => true := funext fun j => ha j
    rw [h1, hf.1]
  · intro a ha
    obtain ⟨i, hi⟩ := hf.2
    obtain ⟨p, hp⟩ := ha i
    exact ⟨p, hi _ hp⟩

/-- Conjugation dual of a Boolean operation: `(dualOp f) a = !(f (!a))`. -/
@[expose]
def dualOp {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun a => !(f (fun i => !(a i)))

/-- Conjugation dual of a `BooleanClone`. -/
@[expose]
def dualClone (C : BooleanClone) : BooleanClone where
  operations n := {f | dualOp f ∈ C.operations n}
  nullary := by ext f; simp [C.nullary]
  projection {n} i := by
    have h : dualOp (fun a : Fin n → Bool => a i) = fun a => a i := by
      funext a; simp [dualOp]
    simpa [h] using C.projection i
  comp {m n} hm hn f g hf hg := by
    have h : dualOp (fun a => f (fun i => g i a)) =
      fun a => dualOp f (fun i => dualOp (g i) a) := by
      funext a; simp [dualOp]
    rw [Set.mem_ofPred_eq, h]
    exact C.comp hm hn hf hg

private theorem andOp_mem_dualClone (C : BooleanClone) :
    andOp ∈ (dualClone C).operations 2 ↔ orOp ∈ C.operations 2 := by
  have h : dualOp andOp = orOp := by decide
  simp [dualClone, h]

private theorem orOp_mem_dualClone (C : BooleanClone) :
    orOp ∈ (dualClone C).operations 2 ↔ andOp ∈ C.operations 2 := by
  have h : dualOp orOp = andOp := by decide
  simp [dualClone, h]

private theorem isPolEP_dualOp {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsPolEP (dualOp f) ↔ IsPolEN f := by
  constructor
  · rintro ⟨h0, i, hi⟩
    refine ⟨by simpa [dualOp] using h0, i, fun a ha => ?_⟩
    have h := hi (fun j => !(a j)) (by simp [ha])
    simp only [dualOp, Bool.not_not, Bool.not_eq_true'] at h; exact h
  · rintro ⟨h1, i, hi⟩
    refine ⟨by simp [dualOp, h1], i, fun a ha => ?_⟩
    have h := hi (fun j => !(a j)) (by simp [ha])
    simp [dualOp, h]

/-- Helper: `andOp` and `fun a : Fin 3 → Bool => a 0 && (!(a 1) || a 2)` generate `IsPolEN`. -/
private theorem isPolEN_subset_of_and_and_imp (C : BooleanClone)
    (hand : andOp ∈ C.operations 2)
    (himp : (fun a : Fin 3 → Bool => a 0 && (!(a 1) || a 2)) ∈ C.operations 3) :
    ∀ n, 0 < n → ∀ f : (Fin n → Bool) → Bool, IsPolEN f → f ∈ C.operations n := by
  have handOr : (fun a : Fin 3 → Bool => a 0 && (a 1 || a 2)) ∈ C.operations 3 := by
    have h := C.comp (by decide) (by decide) himp
      (g := ![fun a : Fin 3 → Bool => a 0,
              fun a : Fin 3 → Bool => a 0 && (!(a 1) || a 2),
              fun a : Fin 3 → Bool => a 2])
      (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨himp, C.projection 2⟩⟩)
    convert h using 1; decide
  intro n hn f ⟨hf1, i, hi⟩
  have hconj (s : Finset (Fin n)) (hs : s.Nonempty) :
      (fun a : Fin n → Bool => decide (∀ k ∈ s, a k = true)) ∈ C.operations n := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert k s hks ih =>
      by_cases hse : s.Nonempty
      · simpa [Finset.mem_insert] using C.comp_and hand (C.projection k) (ih hse)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
        simpa using C.projection k
  have hclause_or (s : Finset (Fin n)) (hs : s.Nonempty) :
      (fun a : Fin n → Bool => a i && decide (∃ j ∈ s, a j = true)) ∈ C.operations n := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert j s hjs ih =>
      by_cases hse : s.Nonempty
      · have h := C.comp (by decide) hn handOr
          (g := ![fun a => a i, fun a => a j, fun a => a i && decide (∃ l ∈ s, a l = true)])
          (Fin.forall_fin_succ.mpr ⟨C.projection i,
            Fin.forall_fin_two.mpr ⟨C.projection j, ih hse⟩⟩)
        convert h using 1
        funext a
        cases hai : a i <;> cases haj : a j <;> simp [Finset.mem_insert, hai, haj]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
        convert C.comp_and hand (C.projection i) (C.projection j) using 1
        funext a; simp
  have hforbid (u : Fin n → Bool) (hui : u i = true) (hfu : f u = false) :
      (fun a : Fin n → Bool =>
        a i && (!(decide (∀ k, u k = true → a k = true)) || decide (∃ j, u j = false ∧ a j = true)))
      ∈ C.operations n := by
    let s : Finset (Fin n) := Finset.univ.filter fun k => u k = true
    let t : Finset (Fin n) := Finset.univ.filter fun j => u j = false
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩⟩
    have ht : t.Nonempty := by
      by_contra hte
      have hu1 : u = fun _ => true := funext fun j => by
        cases huj : u j
        · exact (hte ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj⟩⟩).elim
        · rfl
      rw [hu1, hf1] at hfu; cases hfu
    have h := C.comp (by decide) hn himp
      (g := ![fun a => a i, fun a => decide (∀ k ∈ s, a k = true),
        fun a => a i && decide (∃ j ∈ t, a j = true)])
      (Fin.forall_fin_succ.mpr ⟨C.projection i,
        Fin.forall_fin_two.mpr ⟨hconj s hs, hclause_or t ht⟩⟩)
    convert h using 1
    funext a
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hai : a i <;> simp [hai]
  have hstep : ∀ S : Finset (Fin n → Bool),
      (∀ u ∈ S, u i = true ∧ f u = false) →
      (fun a : Fin n → Bool => a i && decide (∀ u ∈ S, a ≠ u)) ∈ C.operations n := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using C.projection i
    | @insert u S huS ih =>
      intro hS
      obtain ⟨hui, hfu⟩ := hS u (Finset.mem_insert_self u S)
      have hU := hforbid u hui hfu
      have hRest := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
      convert C.comp_and hand hU hRest using 1
      funext a
      have hcond : (a i && (!(decide (∀ k, u k = true → a k = true)) ||
          decide (∃ j, u j = false ∧ a j = true))) = (a i && decide (a ≠ u)) := by
        cases hai : a i
        · simp
        · simp only [Bool.true_and]
          by_cases hau : a = u
          · subst hau; simp
          · have hdiff : ∃ j, a j ≠ u j := by
              by_contra hall; push Not at hall; exact hau (funext hall)
            obtain ⟨j, hj⟩ := hdiff
            cases huj : u j <;> cases haj : a j
            · exact (hj (haj.trans huj.symm)).elim
            · have h2 : decide (∃ j, u j = false ∧ a j = true) = true :=
                decide_eq_true ⟨j, huj, haj⟩
              simp [hau, h2]
            · have h1 : decide (∀ k, u k = true → a k = true) = false :=
                decide_eq_false (fun h => by have := h j huj; simp [haj] at this)
              simp [hau, h1]
            · exact (hj (haj.trans huj.symm)).elim
      rw [hcond]
      cases hai : a i <;> simp [Finset.mem_insert]
  have hfinal := hstep (Finset.univ.filter fun u => u i = true ∧ f u = false)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  convert hfinal using 1
  funext a
  cases hai : a i
  · simp [hi a hai]
  · simp only [Bool.true_and, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    cases hfa : f a
    · simp [hai, hfa]
    · simp only [and_imp, true_eq_decide_iff]
      rintro u _ hfu rfl; simp [hfu] at hfa

/-- Helper: `andOp` + non-monotone `f_M ∈ C ⊆ T₀` generates `IsPolEN`. -/
private theorem isPolEN_subset_of_and_and_nonmono (C : BooleanClone)
    (_hT0 : ∀ n, 0 < n → ∀ f ∈ C.operations n, f (fun _ => false) = false)
    (hand : andOp ∈ C.operations 2)
    (hmono : ∃ n, 0 < n ∧ ∃ f ∈ C.operations n, ¬ Monotone f) :
    ∀ n, 0 < n → ∀ f : (Fin n → Bool) → Bool, IsPolEN f → f ∈ C.operations n := by
  obtain ⟨k, hk, f, hf, hnm⟩ := hmono
  simp only [Monotone, not_forall] at hnm
  obtain ⟨a, b, hab, hbad⟩ := hnm
  have hvals := Bool.lt_iff.mp (lt_of_not_ge hbad)
  have hfa : f a = true := hvals.2
  have hfb : f b = false := hvals.1
  -- Build ternary `h(x, y, z)` substituting `x` on `a=1,b=1`, `y` on `a=0,b=1`, `z` on `a=0,b=0`.
  let p : Fin k → Fin 3 := fun j => if a j then 0 else if b j then 1 else 2
  have hp_a : (![true, false, false] : Fin 3 → Bool) ∘ p = a :=
    funext fun j => by
      have := hab j
      cases ha : a j <;> cases hb : b j <;> simp_all [p, Bool.le_iff_imp]
  have hp_b : (![true, true, false] : Fin 3 → Bool) ∘ p = b :=
    funext fun j => by
      have := hab j
      cases ha : a j <;> cases hb : b j <;> simp_all [p, Bool.le_iff_imp]
  let h : (Fin 3 → Bool) → Bool := fun x => x 0 && f (x ∘ p)
  have hh_mem : h ∈ C.operations 3 :=
    C.comp_and hand (C.projection 0) (C.minor hk (by decide) hf p)
  have hh000 : h ![false, false, false] = false := by simp [h]
  have hh100 : h ![true, false, false] = true := by simp [h, hp_a, hfa]
  have hh110 : h ![true, true, false] = false := by simp [h, hp_b, hfb]
  -- Case split on `h ![true, true, true]` and `h ![true, false, true]`.
  cases hh111 : h ![true, true, true]
  · -- `h ![true, true, true] = false`: `g(x, y) := h(x, y, x && y) = x && !y`!
    have hsub : (fun x : Fin 2 → Bool => x 0 && !(x 1)) ∈ C.operations 2 := by
      have hg := C.comp (by decide) (by decide) hh_mem
        (g := ![fun x : Fin 2 → Bool => x 0,
                fun x : Fin 2 → Bool => x 1, andOp])
        (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨C.projection 1, hand⟩⟩)
      convert hg using 1
      funext x
      have hvec : (fun i : Fin 3 => ![fun x : Fin 2 → Bool => x 0,
          fun x : Fin 2 → Bool => x 1, andOp] i x) = ![x 0, x 1, x 0 && x 1] := by
        ext j; fin_cases j <;> rfl
      have h100 : f (![true, false, false] ∘ p) = true := by simpa [h] using hh100
      have h111 : f (![true, true, true] ∘ p) = false := by simpa [h] using hh111
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h, hvec, h0, h1, h100, h111]
    have himp : (fun x : Fin 3 → Bool => x 0 && (!(x 1) || x 2)) ∈ C.operations 3 := by
      have h1 := C.comp (by decide) (by decide) hsub
        (g := ![fun x : Fin 3 → Bool => x 1, fun x : Fin 3 → Bool => x 2])
        (Fin.forall_fin_two.mpr ⟨C.projection 1, C.projection 2⟩)
      have h2 := C.comp (by decide) (by decide) hsub
        (g := ![fun x : Fin 3 → Bool => x 0, fun x : Fin 3 → Bool => x 1 && !(x 2)])
        (Fin.forall_fin_two.mpr ⟨C.projection 0, h1⟩)
      convert h2 using 1; decide
    exact isPolEN_subset_of_and_and_imp C hand himp
  · cases hh101 : h ![true, false, true]
    · have himp : (fun x : Fin 3 → Bool => x 0 && (!(x 1) || x 2)) ∈ C.operations 3 := by
        have hyz := C.comp (by decide) (by decide) hand
          (g := ![fun x : Fin 3 → Bool => x 1, fun x : Fin 3 → Bool => x 2])
          (Fin.forall_fin_two.mpr ⟨C.projection 1, C.projection 2⟩)
        have h2 := C.comp (by decide) (by decide) hh_mem
          (g := ![fun x : Fin 3 → Bool => x 0, fun x : Fin 3 → Bool => x 1,
                  fun x : Fin 3 → Bool => x 1 && x 2])
          (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨C.projection 1, hyz⟩⟩)
        convert h2 using 1
        funext x
        have hvec : (fun i : Fin 3 =>
            ![fun x : Fin 3 → Bool => x 0, fun x : Fin 3 → Bool => x 1,
              fun x : Fin 3 → Bool => x 1 && x 2] i x) =
            ![x 0, x 1, x 1 && x 2] := by ext j; fin_cases j <;> rfl
        have h100 : f (![true, false, false] ∘ p) = true := by simpa [h] using hh100
        have h110 : f (![true, true, false] ∘ p) = false := by simpa [h] using hh110
        have h111 : f (![true, true, true] ∘ p) = true := by simpa [h] using hh111
        cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2' : x 2 <;>
          simp [h, hvec, h0, h1, h2', h100, h110, h111]
      exact isPolEN_subset_of_and_and_imp C hand himp
    · have himp : (fun x : Fin 3 → Bool => x 0 && (!(x 1) || x 2)) ∈ C.operations 3 := by
        convert hh_mem using 1
        funext x
        have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
        have h100 : f (![true, false, false] ∘ p) = true := by simpa [h] using hh100
        have h110 : f (![true, true, false] ∘ p) = false := by simpa [h] using hh110
        have h111 : f (![true, true, true] ∘ p) = true := by simpa [h] using hh111
        have h101 : f (![true, false, true] ∘ p) = true := by simpa [h] using hh101
        rw [hx]
        cases x 0 <;> cases x 1 <;> cases x 2 <;>
          simp [h, h100, h110, h111, h101]
      exact isPolEN_subset_of_and_and_imp C hand himp

/-- Helper: `orOp` + non-monotone `f_M ∈ C ⊆ T₀` generates `IsPolEP`. -/
private theorem isPolEP_subset_of_or_and_nonmono (C : BooleanClone)
    (hT0 : ∀ n, 0 < n → ∀ f ∈ C.operations n, f (fun _ => false) = false)
    (hor : orOp ∈ C.operations 2)
    (hmono : ∃ n, 0 < n ∧ ∃ f ∈ C.operations n, ¬ Monotone f) :
    ∀ n, 0 < n → ∀ f : (Fin n → Bool) → Bool, IsPolEP f → f ∈ C.operations n := by
  obtain ⟨k, hk, f, hf, hnm⟩ := hmono
  simp only [Monotone, not_forall] at hnm
  obtain ⟨a, b, hab, hbad⟩ := hnm
  have hvals := Bool.lt_iff.mp (lt_of_not_ge hbad)
  have hfa : f a = true := hvals.2
  have hfb : f b = false := hvals.1
  let p : Fin k → Fin 3 := fun j => if a j then 0 else if b j then 1 else 2
  have hp_a : (![true, false, false] : Fin 3 → Bool) ∘ p = a :=
    funext fun j => by
      have := hab j
      cases ha : a j <;> cases hb : b j <;> simp_all [p, Bool.le_iff_imp]
  have hp_b : (![true, true, false] : Fin 3 → Bool) ∘ p = b :=
    funext fun j => by
      have := hab j
      cases ha : a j <;> cases hb : b j <;> simp_all [p, Bool.le_iff_imp]
  let q : (Fin 3 → Bool) → Bool := fun x => x 2 || f (x ∘ p)
  have hq_mem : q ∈ C.operations 3 :=
    C.comp_or hor (C.projection 2) (C.minor hk (by decide) hf p)
  have hq000 : q ![false, false, false] = false := by
    have h0 : (![false, false, false] : Fin 3 → Bool) ∘ p = fun _ => false := by
      funext j; simp [p]; split_ifs <;> rfl
    simp [q, h0, hT0 k hk f hf]
  have hq100 : q ![true, false, false] = true := by simp [q, hp_a, hfa]
  have hq110 : q ![true, true, false] = false := by simp [q, hp_b, hfb]
  -- Derive `z || (x && !y) ∈ C.operations 3` in both cases of `q ![false, true, false]`.
  have horSub : (fun x : Fin 3 → Bool => x 2 || (x 0 && !(x 1))) ∈ C.operations 3 := by
    cases hq010 : q ![false, true, false]
    · convert hq_mem using 1
      funext x
      have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
      have h000 : f (![false, false, false] ∘ p) = false := by simpa [q] using hq000
      have h100 : f (![true, false, false] ∘ p) = true := by simpa [q] using hq100
      have h110 : f (![true, true, false] ∘ p) = false := by simpa [q] using hq110
      have h010 : f (![false, true, false] ∘ p) = false := by simpa [q] using hq010
      rw [hx]
      cases x 0 <;> cases x 1 <;> cases x 2 <;>
        simp [q, h000, h100, h110, h010]
    · have hxy : (fun x : Fin 3 → Bool => x 0 || x 1) ∈ C.operations 3 := by
        have h := C.comp (by decide) (by decide) hor
          (g := ![fun x : Fin 3 → Bool => x 0, fun x : Fin 3 → Bool => x 1])
          (Fin.forall_fin_two.mpr ⟨C.projection 0, C.projection 1⟩)
        convert h using 1
        funext x; rfl
      have h2 := C.comp (by decide) (by decide) hq_mem
        (g := ![fun x : Fin 3 → Bool => x 1, fun x : Fin 3 → Bool => x 0 || x 1,
                fun x : Fin 3 → Bool => x 2])
        (Fin.forall_fin_succ.mpr ⟨C.projection 1,
          Fin.forall_fin_two.mpr ⟨hxy, C.projection 2⟩⟩)
      convert h2 using 1
      funext x
      have hvec : (fun i : Fin 3 =>
          ![fun x : Fin 3 → Bool => x 1, fun x : Fin 3 → Bool => x 0 || x 1,
            fun x : Fin 3 → Bool => x 2] i x) =
          ![x 1, x 0 || x 1, x 2] := by ext j; fin_cases j <;> rfl
      have h000 : f (![false, false, false] ∘ p) = false := by simpa [q] using hq000
      have h110 : f (![true, true, false] ∘ p) = false := by simpa [q] using hq110
      have h010 : f (![false, true, false] ∘ p) = true := by simpa [q] using hq010
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2' : x 2 <;>
        simp [q, hvec, h0, h1, h2', h000, h110, h010]
  have horAnd : (fun x : Fin 3 → Bool => x 2 || (x 0 && x 1)) ∈ C.operations 3 := by
    have h2 := C.comp (by decide) (by decide) horSub
      (g := ![fun x : Fin 3 → Bool => x 0,
              fun x : Fin 3 → Bool => x 2 || (x 0 && !(x 1)),
              fun x : Fin 3 → Bool => x 2])
      (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨horSub, C.projection 2⟩⟩)
    convert h2 using 1; decide
  intro n hn f ⟨hf0, i, hi⟩
  have hconj (s : Finset (Fin n)) (hs : s.Nonempty) :
      (fun a : Fin n → Bool => a i || decide (∀ k ∈ s, a k = true)) ∈ C.operations n := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert k s hks ih =>
      by_cases hse : s.Nonempty
      · have h := C.comp (by decide) hn horAnd
          (g := ![fun a => a k, fun a => a i || decide (∀ l ∈ s, a l = true), fun a => a i])
          (Fin.forall_fin_succ.mpr ⟨C.projection k,
            Fin.forall_fin_two.mpr ⟨ih hse, C.projection i⟩⟩)
        convert h using 1
        funext a; cases hai : a i <;> cases hak : a k <;> simp [Finset.mem_insert, hai, hak]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
        convert C.comp_or hor (C.projection i) (C.projection k) using 1
        funext a; simp
  have hdisj (s : Finset (Fin n)) (hs : s.Nonempty) :
      (fun a : Fin n → Bool => decide (∃ j ∈ s, a j = true)) ∈ C.operations n := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert j s hjs ih =>
      by_cases hse : s.Nonempty
      · simpa [Finset.mem_insert] using C.comp_or hor (C.projection j) (ih hse)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hse]; simpa using C.projection j
  have hallow (u : Fin n → Bool) (hui : u i = false) (hfu : f u = true) :
      (fun a : Fin n → Bool => a i || decide (a = u)) ∈ C.operations n := by
    let s : Finset (Fin n) := Finset.univ.filter fun k => u k = true
    let t : Finset (Fin n) := Finset.univ.filter fun j => u j = false
    have hs : s.Nonempty := by
      by_contra hse
      have hu0 : u = fun _ => false := funext fun k => by
        cases huk : u k
        · rfl
        · exact (hse ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩⟩).elim
      rw [hu0, hf0] at hfu; exact Bool.false_ne_true hfu
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩⟩
    have h := C.comp (by decide) hn horSub
      (g := ![fun a => a i || decide (∀ k ∈ s, a k = true),
              fun a => decide (∃ j ∈ t, a j = true),
              fun a => a i])
      (Fin.forall_fin_succ.mpr ⟨hconj s hs,
        Fin.forall_fin_two.mpr ⟨hdisj t ht, C.projection i⟩⟩)
    convert h using 1
    funext a
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hai : a i
    · simp only [Bool.false_or]
      by_cases hau : a = u
      · subst hau; simp
      · have hdiff : ∃ j, a j ≠ u j := by
          by_contra hall; push Not at hall; exact hau (funext hall)
        obtain ⟨j, hj⟩ := hdiff
        cases huj : u j <;> cases haj : a j
        · exact (hj (haj.trans huj.symm)).elim
        · have h2 : decide (∃ j, u j = false ∧ a j = true) = true :=
            decide_eq_true ⟨j, huj, haj⟩
          simp [hau, hai, h2]
        · have h1 : decide (∀ k, u k = true → a k = true) = false :=
            decide_eq_false (fun h => by have := h j huj; simp [haj] at this)
          simp [hau, hai, h1]
        · exact (hj (haj.trans huj.symm)).elim
    · simp [hai]
  have hstep : ∀ S : Finset (Fin n → Bool),
      (∀ u ∈ S, u i = false ∧ f u = true) →
      (fun a : Fin n → Bool => a i || decide (a ∈ S)) ∈ C.operations n := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using C.projection i
    | @insert u S huS ih =>
      intro hS
      obtain ⟨hui, hfu⟩ := hS u (Finset.mem_insert_self u S)
      have hU := hallow u hui hfu
      have hRest := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
      convert C.comp_or hor hU hRest using 1
      funext a; cases a i <;> simp [Finset.mem_insert]
  have hfinal := hstep (Finset.univ.filter fun u => u i = false ∧ f u = true)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  convert hfinal using 1
  funext a
  cases hai : a i
  · simp [hai]
  · simp [hi a hai]

/-- Helper: under `C ⊆ T₀`, `¬(C ⊆ M)`, `¬(C ⊆ D)`, `¬(C ⊆ L)`, either `andOp` or `orOp` lies
in `C.operations 2`. -/
private theorem and_or_mem_of_T0 (C : BooleanClone)
    (hT0 : ∀ n, 0 < n → ∀ f ∈ C.operations n, f (fun _ => false) = false)
    (hself : ∃ n, 0 < n ∧ ∃ f ∈ C.operations n, ¬ ∀ a, f (fun i => !(a i)) = !(f a))
    (haff : ∃ n, 0 < n ∧ ∃ f ∈ C.operations n, ¬ BitString.IsAffine f) :
    andOp ∈ C.operations 2 ∨ orOp ∈ C.operations 2 := by
  -- From `hself` and `hT0`, extract a binary operation `g(00)=0, g(01)=g(10)=b, g(11)=c`.
  have hbin : ∃ b c : Bool, binaryTable false b b c ∈ C.operations 2 := by
    obtain ⟨n, hn, f, hf, hns⟩ := hself
    push Not at hns
    obtain ⟨a, ha⟩ := hns
    have heq : f (fun i => !(a i)) = f a := by
      cases h1 : f a <;> cases h2 : f (fun i => !(a i)) <;> simp_all
    let p : Fin n → Fin 2 := fun i => if a i then 0 else 1
    let g : (Fin 2 → Bool) → Bool := fun x => f (x ∘ p)
    have hg : g ∈ C.operations 2 := C.minor hn (by decide) hf p
    have hg00 : g ![false, false] = false := by
      have h0 : (![false, false] : Fin 2 → Bool) ∘ p = fun _ => false := by
        funext i; simp [p]; split_ifs <;> rfl
      simp [g, h0, hT0 n hn f hf]
    have hg01 : g ![false, true] = g ![true, false] := by
      have h1 : (![true, false] : Fin 2 → Bool) ∘ p = a := funext fun i => by
        cases hai : a i <;> simp [p, hai]
      have h2 : (![false, true] : Fin 2 → Bool) ∘ p = fun i => !(a i) := funext fun i => by
        cases hai : a i <;> simp [p, hai]
      simp [g, h1, h2, heq]
    refine ⟨g ![false, true], g ![true, true], ?_⟩
    rw [binaryTable_eq g] at hg
    simpa [hg00, hg01] using hg
  rcases C.classification with hunary | hand | hor | hmaj | hmin
  · obtain ⟨n, hn, f, hf, hna⟩ := haff
    obtain ⟨i, u, hu⟩ := hunary n hn f hf
    exfalso; apply hna
    intro x y z
    simp only [hu, Pi.add_apply]
    exact (show ∀ u : Bool → Bool, BitString.IsAffine u by decide) u (x i) (y i) (z i)
  · exact Or.inl hand
  · exact Or.inr hor
  · obtain ⟨b, c, hbc⟩ := hbin
    cases b <;> cases c
    · -- `const_0` + `MAJ(x, y, 0) = andOp`.
      left
      have h := C.comp (by decide) (by decide) hmaj
        (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 →
          Bool => x 1, binaryTable false false false false])
        (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨C.projection 1, hbc⟩⟩)
      convert h using 1; decide
    · left; convert hbc using 1; decide
    · -- `XOR` + `MAJ(x, y, x ^^ y) = orOp`.
      right
      have h := C.comp (by decide) (by decide) hmaj
        (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 →
          Bool => x 1, binaryTable false true true false])
        (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨C.projection 1, hbc⟩⟩)
      convert h using 1; decide
    · right; convert hbc using 1; decide
  · obtain ⟨b, c, hbc⟩ := hbin
    cases b <;> cases c
    · -- `const_0` + `PAR(x, y, 0) = XOR`; combine with `f_L ∈ T₀`!
      have hxor : (fun x : Fin 2 → Bool => x 0 ^^ x 1) ∈ C.operations 2 := by
        have h := C.comp (by decide) (by decide) hmin
          (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 → Bool => x 1,
                  binaryTable false false false false])
          (Fin.forall_fin_succ.mpr ⟨C.projection 0, Fin.forall_fin_two.mpr ⟨C.projection 1, hbc⟩⟩)
        convert h using 1; decide
      obtain ⟨n, hn, f, hf, hna⟩ := haff
      have hf0 : f (fun _ => false) = false := hT0 n hn f hf
      have hpair : ∃ u v : Fin n → Bool, f (u + v) ≠ f u + f v := by
        by_contra hall
        push Not at hall
        apply hna
        intro x y z
        rw [hall (x + y) z, hall x y]
      obtain ⟨u, v, huv⟩ := hpair
      let args (i : Fin n) (x : Fin 2 → Bool) : Bool := (x 0 && u i) ^^ (x 1 && v i)
      have hargs (i : Fin n) : args i ∈ C.operations 2 := by
        cases hui : u i <;> cases hvi : v i
        · convert hbc using 1; funext x; simp [args, hui, hvi, binaryTable]
        · convert C.projection (1 : Fin 2) using 1; funext x; simp [args, hui, hvi]
        · convert C.projection (0 : Fin 2) using 1; funext x; simp [args, hui, hvi]
        · convert hxor using 1; funext x; simp [args, hui, hvi]
      let g : (Fin 2 → Bool) → Bool := fun x => f (fun i => args i x)
      have hg : g ∈ C.operations 2 := C.comp hn (by decide) hf hargs
      have hg00 : g ![false, false] = false := by
        have : (fun i => args i ![false, false]) = fun _ => false := by funext i; simp [args]
        simp [g, this, hf0]
      have hg10 : g ![true, false] = f u := by
        have : (fun i => args i ![true, false]) = u := by funext i; simp [args]
        simp [g, this]
      have hg01 : g ![false, true] = f v := by
        have : (fun i => args i ![false, true]) = v := by funext i; simp [args]
        simp [g, this]
      have hg11 : g ![true, true] = f (u + v) := by
        have : (fun i => args i ![true, true]) = u + v := by
          funext i; simp [args, Pi.add_apply, Bool.add_eq_xor]
        simp [g, this]
      rw [binaryTable_eq g] at hg
      rw [hg00, hg01, hg10, hg11] at hg
      cases hfu : f u <;> cases hfv : f v <;> cases hfuv : f (u + v)
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · left; convert hg using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · left
        have hcomp := C.comp (by decide) (by decide) hg
          (g := ![fun x : Fin 2 → Bool => x 0 ^^ x 1, fun x : Fin 2 → Bool => x 1])
          (Fin.forall_fin_two.mpr ⟨hxor, C.projection 1⟩)
        convert hcomp using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · left
        have hcomp := C.comp (by decide) (by decide) hg
          (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 → Bool => x 0 ^^ x 1])
          (Fin.forall_fin_two.mpr ⟨C.projection 0, hxor⟩)
        convert hcomp using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · right; convert hg using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [orOp, binaryTable, hfu, hfv, hfuv]
    · left; convert hbc using 1; decide
    · -- `XOR ∈ C`, hence `XOR(x, x) = const_0 ∈ C`, same proof as `(false, false)`!
      have hxor : (fun x : Fin 2 → Bool => x 0 ^^ x 1) ∈ C.operations 2 := by
        convert hbc using 1; decide
      have h0 : binaryTable false false false false ∈ C.operations 2 := by
        have h := C.comp (by decide) (by decide) hxor
          (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 → Bool => x 0])
          (Fin.forall_fin_two.mpr ⟨C.projection 0, C.projection 0⟩)
        convert h using 1; decide
      obtain ⟨n, hn, f, hf, hna⟩ := haff
      have hf0 : f (fun _ => false) = false := hT0 n hn f hf
      have hpair : ∃ u v : Fin n → Bool, f (u + v) ≠ f u + f v := by
        by_contra hall; push Not at hall; apply hna; intro x y z; rw [hall (x + y) z, hall x y]
      obtain ⟨u, v, huv⟩ := hpair
      let args (i : Fin n) (x : Fin 2 → Bool) : Bool := (x 0 && u i) ^^ (x 1 && v i)
      have hargs (i : Fin n) : args i ∈ C.operations 2 := by
        cases hui : u i <;> cases hvi : v i
        · convert h0 using 1; funext x; simp [args, hui, hvi, binaryTable]
        · convert C.projection (1 : Fin 2) using 1; funext x; simp [args, hui, hvi]
        · convert C.projection (0 : Fin 2) using 1; funext x; simp [args, hui, hvi]
        · convert hxor using 1; funext x; simp [args, hui, hvi]
      let g : (Fin 2 → Bool) → Bool := fun x => f (fun i => args i x)
      have hg : g ∈ C.operations 2 := C.comp hn (by decide) hf hargs
      have hg00 : g ![false, false] = false := by
        have : (fun i => args i ![false, false]) = fun _ => false := by funext i; simp [args]
        simp [g, this, hf0]
      have hg10 : g ![true, false] = f u := by
        have : (fun i => args i ![true, false]) = u := by funext i; simp [args]
        simp [g, this]
      have hg01 : g ![false, true] = f v := by
        have : (fun i => args i ![false, true]) = v := by funext i; simp [args]
        simp [g, this]
      have hg11 : g ![true, true] = f (u + v) := by
        have : (fun i => args i ![true, true]) = u + v := by
          funext i; simp [args, Pi.add_apply, Bool.add_eq_xor]
        simp [g, this]
      rw [binaryTable_eq g] at hg
      rw [hg00, hg01, hg10, hg11] at hg
      cases hfu : f u <;> cases hfv : f v <;> cases hfuv : f (u + v)
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · left; convert hg using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · left
        have hcomp := C.comp (by decide) (by decide) hg
          (g := ![fun x : Fin 2 → Bool => x 0 ^^ x 1, fun x : Fin 2 → Bool => x 1])
          (Fin.forall_fin_two.mpr ⟨hxor, C.projection 1⟩)
        convert hcomp using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · left
        have hcomp := C.comp (by decide) (by decide) hg
          (g := ![fun x : Fin 2 → Bool => x 0, fun x : Fin 2 → Bool => x 0 ^^ x 1])
          (Fin.forall_fin_two.mpr ⟨C.projection 0, hxor⟩)
        convert hcomp using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [andOp, binaryTable, hfu, hfv, hfuv]
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · exact (huv (by simp [hfu, hfv, hfuv, Bool.add_eq_xor])).elim
      · right; convert hg using 1; funext x
        have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
        rw [hx]; cases x 0 <;> cases x 1 <;> simp [orOp, binaryTable, hfu, hfv, hfuv]
    · right; convert hbc using 1; decide

/-- **Five-way Boolean clone dichotomy**: every positive-arity Boolean clone `C` is either
contained in the monotone, self-dual, or affine clone, or contains `Pol(EP)` or `Pol(EN)`. -/
theorem clone_five_way_dichotomy (C : BooleanClone) :
    (∀ n, 0 < n → ∀ f ∈ C.operations n, Monotone f) ∨
    (∀ n, 0 < n → ∀ f ∈ C.operations n, ∀ a, f (fun i => !(a i)) = !(f a)) ∨
    (∀ n, 0 < n → ∀ f ∈ C.operations n, BitString.IsAffine f) ∨
    (∀ n, 0 < n → ∀ f : (Fin n → Bool) → Bool, IsPolEP f → f ∈ C.operations n) ∨
    (∀ n, 0 < n → ∀ f : (Fin n → Bool) → Bool, IsPolEN f → f ∈ C.operations n) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hmono, hself, haff, hnoEP, hnoEN⟩ := h
  have hself' : ∃ n, 0 < n ∧ ∃ f ∈ C.operations n, ¬ ∀ a, f (fun i => !(a i)) = !(f a) := by
    obtain ⟨n, hn, f, hf, a, ha⟩ := hself
    exact ⟨n, hn, f, hf, fun hall => ha (hall a)⟩
  by_cases hT0 : ∀ n, 0 < n → ∀ f ∈ C.operations n, f (fun _ => false) = false
  · rcases and_or_mem_of_T0 C hT0 hself' haff with hand | hor
    · exact (fun ⟨n, hn, f, hf,
      hnot⟩ => hnot (isPolEN_subset_of_and_and_nonmono C hT0 hand hmono n hn f hf)) hnoEN
    · exact (fun ⟨n, hn, f, hf,
      hnot⟩ => hnot (isPolEP_subset_of_or_and_nonmono C hT0 hor hmono n hn f hf)) hnoEP
  · by_cases hT1 : ∀ n, 0 < n → ∀ f ∈ C.operations n, f (fun _ => true) = true
    · -- Dualize `C` via `dualClone C` (which satisfies `T₀`!).
      let D := dualClone C
      have hDT0 : ∀ n, 0 < n → ∀ f ∈ D.operations n, f (fun _ => false) = false := by
        intro n hn f hf
        have := hT1 n hn (dualOp f) hf
        simpa [dualOp] using this
      have hDmono : ∃ n, 0 < n ∧ ∃ f ∈ D.operations n, ¬ Monotone f := by
        obtain ⟨n, hn, f, hf, hnm⟩ := hmono
        refine ⟨n, hn, dualOp f, ?_, fun hdm => hnm fun a b hab => ?_⟩
        · have : dualOp (dualOp f) = f := by funext a; simp [dualOp]
          simpa [D, dualClone, this] using hf
        · have h1 := hdm (a := fun i => !(b i)) (b := fun i => !(a i)) (fun i => by
            have := hab i; cases hai : a i <;> cases hbi : b i <;> simp_all)
          simp only [dualOp, Bool.not_not] at h1
          cases hfa : f a <;> cases hfb : f b <;> simp_all
      have hDself : ∃ n, 0 < n ∧ ∃ f ∈ D.operations n, ¬ ∀ a, f (fun i => !(a i)) = !(f a) := by
        obtain ⟨n, hn, f, hf, hns⟩ := hself'
        refine ⟨n, hn, dualOp f, ?_, fun hds => hns fun a => ?_⟩
        · have : dualOp (dualOp f) = f := by funext a; simp [dualOp]
          simpa [D, dualClone, this] using hf
        · have := hds a
          simp only [dualOp, Bool.not_not] at this; exact this.symm
      have hDaff : ∃ n, 0 < n ∧ ∃ f ∈ D.operations n, ¬ BitString.IsAffine f := by
        obtain ⟨n, hn, f, hf, hna⟩ := haff
        refine ⟨n, hn, dualOp f, ?_, fun hda => hna fun x y z => ?_⟩
        · have : dualOp (dualOp f) = f := by funext a; simp [dualOp]
          simpa [D, dualClone, this] using hf
        · have h1 := hda (fun i => !(x i)) (fun i => !(y i)) (fun i => !(z i))
          have harg : (fun i => !(x i)) + (fun i => !(y i)) + (fun i => !(z i)) =
              fun i => !((x + y + z) i) := by
            funext i; simp only [Pi.add_apply]; cases x i <;> cases y i <;> cases z i <;> decide
          have hxyz_eq : (fun i => (x + y + z) i) = x + y + z := rfl
          rw [harg] at h1
          simp only [dualOp, Bool.not_not, hxyz_eq] at h1
          cases hx : f x <;> cases hy : f y <;> cases hz : f z <;>
            cases hxyz : f (x + y + z) <;> simp_all [Bool.add_eq_xor]
      rcases and_or_mem_of_T0 D hDT0 hDself hDaff with hand | hor
      · obtain ⟨n, hn, f, hf, hnot⟩ := hnoEP
        apply hnot
        have hdd : dualOp (dualOp f) = f := by funext a; simp [dualOp]
        have hd : dualOp f ∈ D.operations n :=
          isPolEN_subset_of_and_and_nonmono D hDT0 hand hDmono n hn (dualOp f)
            (isPolEP_dualOp.mp (hdd.symm ▸ hf))
        simpa [D, dualClone, hdd] using hd
      · obtain ⟨n, hn, f, hf, hnot⟩ := hnoEN
        apply hnot
        have hd : dualOp f ∈ D.operations n :=
          isPolEP_subset_of_or_and_nonmono D hDT0 hor hDmono n hn (dualOp f)
            (isPolEP_dualOp.mpr hf)
        have hdd : dualOp (dualOp f) = f := by funext a; simp [dualOp]
        simpa [D, dualClone, hdd] using hd
    · -- Neither `T₀` nor `T₁`: by Post's completeness criterion, `C` is complete!
      push Not at hT0 hT1
      have hcomp : C.IsComplete :=
        C.isComplete_iff_postCriterion.mpr ⟨hT0, hT1, hmono, hself', haff⟩
      obtain ⟨n, hn, f, _, hnot⟩ := hnoEP
      exact hnot (hcomp n hn f)


end Papers.arxiv_2607_21183
