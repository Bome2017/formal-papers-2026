module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, Karolina Rożko, Tomasz Skura,
   "A Non-Binary Method for Finding Interpolants: Theory and Practice", arXiv:2603.15876,
   https://arxiv.org/abs/2603.15876. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15876.NormalForms

/-!
# The Extended Interpolation Theorem

This module formalizes the main theoretical result of Section 5 of Adam Trybus, Karolina Rożko,
and Tomasz Skura, *A Non-Binary Method for Finding Interpolants: Theory and Practice*
(`arXiv:2603.15876`), namely the Extended Interpolation Theorem (`main.tex:221-318`) and its
inductive construction of interpolants via non-binary literal-pair elimination.

## Main definitions

* `Papers.arxiv_2603_15876.IsInterpolant`: `I` is an interpolant of `X` and `Y` (`⊨ X → I`,
  `⊨ I → Y`, and every propositional variable of `I` occurs in both `X` and `Y`).
* `Papers.arxiv_2603_15876.IsExtendedInterpolant`: the paper's verbatim extended-interpolant
  predicate (`main.tex:215`), implied by `IsInterpolant`.
* `Papers.arxiv_2603_15876.IsNormalFormInterpolant`: interpolant relation directly on a normal
  form `G : NormalForm V`.
* `Papers.arxiv_2603_15876.combineInterpolant`: the three-branch inductive interpolant combinator
  from `main.tex:290-297`.

## Main results

* `clausalValid_lhs_or_dnfValid_rhs_of_disjoint`: disjoint-variable dichotomy (`main.tex:213`).
* `isNormalFormInterpolant_combine`: correctness of the inductive step (`main.tex:300-318`).
* `normalForm_interpolation`: every valid normal form admits an interpolant (`main.tex:226-318`).
* `extended_interpolation`: **Extended Interpolation Theorem** (`main.tex:221-224`): for all
  formulas `X` and `Y` with `⊨ X → Y`, there exists an interpolant `I`.
* `craig_interpolation`: classical propositional Craig interpolation (`main.tex:101`).
* `cnf_dnf_interpolation`: interpolation bridge for `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.DNF`.
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

section Predicates

variable {V : Type*}

/-- `I` is an (extended) interpolant of propositional formulas `X` and `Y`:
`⊨ X → I`, `⊨ I → Y`, and `propVarSet I ⊆ propVarSet X ∩ propVarSet Y`.
Notice that `⊥` and `⊤` have empty variable sets, so this condition holds uniformly even when
`X` and `Y` share no propositional variables (`main.tex:213-215`). -/
def IsInterpolant (X Y I : Proposition V) : Prop :=
  PropValid (Proposition.imp X I) ∧ PropValid (Proposition.imp I Y) ∧
    propVarSet I ⊆ propVarSet X ∩ propVarSet Y

/-- Semantic characterization of `IsInterpolant`. -/
theorem isInterpolant_iff (X Y I : Proposition V) :
    IsInterpolant X Y I ↔
      PropValid (Proposition.imp X I) ∧ PropValid (Proposition.imp I Y) ∧
        propVarSet I ⊆ propVarSet X ∩ propVarSet Y :=
  Iff.rfl

/-- The paper's verbatim extended-interpolant definition (`main.tex:215`): `⊨ X → I`, `⊨ I → Y`,
and whenever a complementary pair `l, l*` occurs in distinct clauses of the clausal normal form
of `X → Y`, the variables of `I` are common to `X` and `Y`. -/
def IsExtendedInterpolant [DecidableEq V] (X Y I : Proposition V) : Prop :=
  PropValid (Proposition.imp X I) ∧ PropValid (Proposition.imp I Y) ∧
    (0 < rank (toNormalForm X Y).toClausal → propVarSet I ⊆ propVarSet X ∩ propVarSet Y)

/-- Any `IsInterpolant` satisfies the paper's verbatim `IsExtendedInterpolant` condition. -/
theorem IsInterpolant.toExtended [DecidableEq V] {X Y I : Proposition V}
    (h : IsInterpolant X Y I) : IsExtendedInterpolant X Y I :=
  ⟨h.1, h.2.1, fun _ => h.2.2⟩

/-- `I` is an interpolant of a normal form `G = X ⟶ Y`: `⊨ ⋀ X → I`, `⊨ I → ⋁ Y`, and every
variable of `I` occurs in both `X` and `Y`. -/
def IsNormalFormInterpolant (G : NormalForm V) (I : Proposition V) : Prop :=
  (∀ v : V → Bool, G.lhs.Sat v → I.eval v = true) ∧
    (∀ v : V → Bool, I.eval v = true → DNFSetSat G.rhs v) ∧
    propVarSet I ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs

/-- Semantic characterization of `IsNormalFormInterpolant`. -/
theorem isNormalFormInterpolant_iff (G : NormalForm V) (I : Proposition V) :
    IsNormalFormInterpolant G I ↔
      (∀ v : V → Bool, G.lhs.Sat v → I.eval v = true) ∧
        (∀ v : V → Bool, I.eval v = true → DNFSetSat G.rhs v) ∧
        propVarSet I ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs :=
  Iff.rfl

/-- A normal-form interpolant of `toNormalForm X Y` is an interpolant of `X` and `Y`. -/
theorem isInterpolant_of_toNormalForm [DecidableEq V] {X Y I : Proposition V}
    (h : IsNormalFormInterpolant (toNormalForm X Y) I) : IsInterpolant X Y I := by
  obtain ⟨hXI, hIY, hvars⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [propValid_imp_iff]
    intro v hX
    exact hXI v (by rw [toNormalForm_lhs]; exact (sat_toCNF_iff X v).2 hX)
  · rw [propValid_imp_iff]
    intro v hI
    exact (sat_toDNF_iff Y v).1 (by rw [← toNormalForm_rhs X Y]; exact hIY v hI)
  · intro x hx
    obtain ⟨hxL, hxR⟩ := hvars hx
    rw [toNormalForm_lhs, ← coe_clauseSetVars] at hxL
    rw [toNormalForm_rhs, ← coe_clauseSetVars] at hxR
    rw [← coe_propVars, ← coe_propVars]
    exact ⟨Finset.mem_coe.2 (clauseSetVars_toCNF_subset X (Finset.mem_coe.1 hxL)),
      Finset.mem_coe.2 (clauseSetVars_toDNF_subset Y (Finset.mem_coe.1 hxR))⟩

/-- If `⊥ ∈ G.lhs`, then `⊥` is an interpolant of `G` (`main.tex:232`). -/
theorem isNormalFormInterpolant_bot_of_clausalValid_lhs {G : NormalForm V}
    (h : ClausalValid G.lhs) : IsNormalFormInterpolant G Proposition.falsum := by
  refine ⟨fun v hv => ((clausalValid_iff _).1 h v hv).elim, ?_, by simp⟩
  intro v hv
  simp at hv

/-- If `⋁ G.rhs` is valid, then `⊤` is an interpolant of `G` (`main.tex:234`). -/
theorem isNormalFormInterpolant_top_of_dnfValid_rhs {G : NormalForm V}
    (h : DNFSetValid G.rhs) : IsNormalFormInterpolant G Proposition.verum :=
  ⟨fun _ _ => eval_propVerum _, fun v _ => (dnfSetValid_iff _).1 h v, by simp⟩

/-- **Disjoint-variable dichotomy** (`main.tex:213`): if `G = X ⟶ Y` is valid and `X` and `Y`
share no propositional variables, then either `⊨ ¬ ⋀ X` or `⊨ ⋁ Y`. -/
theorem clausalValid_lhs_or_dnfValid_rhs_of_disjoint {G : NormalForm V}
    (hval : G.Valid) (hdisj : Disjoint (clauseSetVarSet G.lhs) (clauseSetVarSet G.rhs)) :
    ClausalValid G.lhs ∨ DNFSetValid G.rhs := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hL, hR⟩ := h
  rw [clausalValid_iff] at hL
  rw [dnfSetValid_iff] at hR
  push Not at hL hR
  obtain ⟨v₁, hv₁⟩ := hL
  obtain ⟨v₂, hv₂⟩ := hR
  let v : V → Bool := fun x => if x ∈ clauseSetVarSet G.lhs then v₁ x else v₂ x
  have hvL : G.lhs.Sat v := (clauseSet_sat_congr fun x hx => by simp [v, hx]).2 hv₁
  have hvR : ¬ DNFSetSat G.rhs v := by
    refine fun hsat => hv₂ ((dnfSetSat_congr fun x hx => ?_).1 hsat)
    have hxnot : x ∉ clauseSetVarSet G.lhs := Set.disjoint_right.1 hdisj hx
    simp [v, hxnot]
  exact hvR ((NormalForm.valid_iff G).1 hval v hvL)

end Predicates

section InductiveStep

variable {V : Type*} [DecidableEq V]

/-- The three-branch interpolant combinator `I(G)` from `main.tex:290-297`:
* `I₁ ∨ I₂` if neither `l` nor `l*` occurs in `Y*` (i.e. `l.1 ∉ vars(Y)`),
* `I₁ ∧ I₂` if neither `l` nor `l*` occurs in `X` (i.e. `l.1 ∉ vars(X)`),
* `(l ∨ I₁) ∧ (l* ∨ I₂)` otherwise. -/
def combineInterpolant (G : NormalForm V) (l : Literal V) (I₁ I₂ : Proposition V) :
    Proposition V :=
  if l.1 ∉ clauseSetVars G.rhs then
    Proposition.or I₁ I₂
  else if l.1 ∉ clauseSetVars G.lhs then
    Proposition.and I₁ I₂
  else
    Proposition.and (Proposition.or (literalToProp l) I₁)
      (Proposition.or (literalToProp l.negate) I₂)

/-- First branch of `combineInterpolant`: neither `l` nor `l*` occurs in `Y*`. -/
theorem combineInterpolant_of_not_mem_rhs {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.rhs) (I₁ I₂ : Proposition V) :
    combineInterpolant G l I₁ I₂ = Proposition.or I₁ I₂ := by
  simp [combineInterpolant, h]

/-- Second branch of `combineInterpolant`: `l.1` occurs in `Y`, but neither `l` nor `l*` occurs
in `X`. -/
theorem combineInterpolant_of_not_mem_lhs {G : NormalForm V} {l : Literal V}
    (hR : l.1 ∈ clauseSetVars G.rhs) (hL : l.1 ∉ clauseSetVars G.lhs) (I₁ I₂ : Proposition V) :
    combineInterpolant G l I₁ I₂ = Proposition.and I₁ I₂ := by
  simp [combineInterpolant, hR, hL]

/-- Third (main) branch of `combineInterpolant`: `l.1` occurs in both `X` and `Y`. -/
theorem combineInterpolant_of_mem_both {G : NormalForm V} {l : Literal V}
    (hL : l.1 ∈ clauseSetVars G.lhs) (hR : l.1 ∈ clauseSetVars G.rhs) (I₁ I₂ : Proposition V) :
    combineInterpolant G l I₁ I₂ =
      Proposition.and (Proposition.or (literalToProp l) I₁)
        (Proposition.or (literalToProp l.negate) I₂) := by
  simp [combineInterpolant, hL, hR]

/-- **Base case (`rank = 0`)** (`main.tex:228-235`): a valid normal form of rank `0` has either
`⊥` or `⊤` as an interpolant. -/
theorem exists_interpolant_of_rank_zero {G : NormalForm V}
    (hrank : rank G.toClausal = 0) (hval : G.Valid) :
    IsNormalFormInterpolant G Proposition.falsum ∨ IsNormalFormInterpolant G Proposition.verum := by
  rcases empty_mem_lhs_or_rhs_of_rank_zero hrank hval with hL | hR
  · exact Or.inl (isNormalFormInterpolant_bot_of_clausalValid_lhs (clausalValid_of_empty_mem hL))
  · exact Or.inr (isNormalFormInterpolant_top_of_dnfValid_rhs (dnfSetValid_of_empty_mem hR))

private theorem vars_subset_of_splitLeft {G : NormalForm V} {l : Literal V} {I₁ : Proposition V}
    (hvars : propVarSet I₁ ⊆
      clauseSetVarSet (G.splitLeft l).lhs ∩ clauseSetVarSet (G.splitLeft l).rhs) :
    propVarSet I₁ ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs := by
  intro x hx
  obtain ⟨hxL, hxR⟩ := hvars hx
  rw [← coe_clauseSetVars] at hxL hxR
  rw [Set.mem_inter_iff, ← coe_clauseSetVars, ← coe_clauseSetVars]
  exact ⟨Finset.mem_coe.2 (G.lhs_vars_splitLeft_subset l (Finset.mem_coe.1 hxL)),
    Finset.mem_coe.2 (G.rhs_vars_splitLeft_subset l (Finset.mem_coe.1 hxR))⟩

private theorem vars_subset_of_splitRight {G : NormalForm V} {l : Literal V} {I₂ : Proposition V}
    (hvars : propVarSet I₂ ⊆
      clauseSetVarSet (G.splitRight l).lhs ∩ clauseSetVarSet (G.splitRight l).rhs) :
    propVarSet I₂ ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs := by
  intro x hx
  obtain ⟨hxL, hxR⟩ := hvars hx
  rw [← coe_clauseSetVars] at hxL hxR
  rw [Set.mem_inter_iff, ← coe_clauseSetVars, ← coe_clauseSetVars]
  exact ⟨Finset.mem_coe.2 (G.lhs_vars_splitRight_subset l (Finset.mem_coe.1 hxL)),
    Finset.mem_coe.2 (G.rhs_vars_splitRight_subset l (Finset.mem_coe.1 hxR))⟩

/-- **Inductive step of the Extended Interpolation Theorem** (`main.tex:300-318`): if `I₁`
interpolates `G₁ = G.splitLeft l` and `I₂` interpolates `G₂ = G.splitRight l`, then
`combineInterpolant G l I₁ I₂` interpolates `G`. -/
theorem isNormalFormInterpolant_combine {G : NormalForm V} {l : Literal V}
    {I₁ I₂ : Proposition V}
    (h₁ : IsNormalFormInterpolant (G.splitLeft l) I₁)
    (h₂ : IsNormalFormInterpolant (G.splitRight l) I₂) :
    IsNormalFormInterpolant G (combineInterpolant G l I₁ I₂) := by
  obtain ⟨hL₁, hR₁, hV₁⟩ := h₁
  obtain ⟨hL₂, hR₂, hV₂⟩ := h₂
  have hV₁' := vars_subset_of_splitLeft hV₁
  have hV₂' := vars_subset_of_splitRight hV₂
  by_cases hR : l.1 ∈ clauseSetVars G.rhs
  · by_cases hL : l.1 ∈ clauseSetVars G.lhs
    · -- Main case: `l.1` occurs in both `X` and `Y`, `I(G) = (l ∨ I₁) ∧ (l* ∨ I₂)`
      rw [combineInterpolant_of_mem_both hL hR]
      refine ⟨?_, ?_, ?_⟩
      · -- Case 1: `X ⟶ I(G)`
        intro v hvX
        simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, eval_literalToProp,
          Literal.eval_negate, Bool.and_eq_true, Bool.or_eq_true]
        cases hval : Literal.eval v l
        · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
          have hI₁ : I₁.eval v = true :=
            hL₁ v (by rw [NormalForm.lhs_splitLeft]; exact sat_splitLeft_of_sat hvX hne)
          exact ⟨Or.inr hI₁, Or.inl rfl⟩
        · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
          have hne : v l.negate.1 = !l.negate.2 := by
            simpa [Std.Sat.Literal.negate] using heq
          have hI₂ : I₂.eval v = true :=
            hL₂ v (by rw [NormalForm.lhs_splitRight]; exact sat_splitLeft_of_sat hvX hne)
          exact ⟨Or.inl rfl, Or.inr hI₂⟩
      · -- Case 2: `I(G) ⟶ Y`
        intro v hvI
        simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, eval_literalToProp,
          Literal.eval_negate, Bool.and_eq_true, Bool.or_eq_true] at hvI
        obtain ⟨hleft, hright⟩ := hvI
        cases hval : Literal.eval v l
        · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
          have hI₁ : I₁.eval v = true := by simpa [hval] using hleft
          exact G.dnfSetSat_of_splitLeft (hR₁ v hI₁) hne
        · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
          have hI₂ : I₂.eval v = true := by simpa [hval] using hright
          exact G.dnfSetSat_of_splitRight (hR₂ v hI₂) heq
      · -- Variable inclusion
        intro x hx
        simp only [propVarSet_and, propVarSet_or, propVarSet_literalToProp,
          Set.mem_union, Set.mem_singleton_iff] at hx
        have hlvar : l.1 ∈ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs := by
          rw [Set.mem_inter_iff, ← coe_clauseSetVars, ← coe_clauseSetVars]
          exact ⟨Finset.mem_coe.2 hL, Finset.mem_coe.2 hR⟩
        rcases hx with (rfl | hx₁) | (hxneg | hx₂)
        · exact hlvar
        · exact hV₁' hx₁
        · rw [hxneg]
          exact hlvar
        · exact hV₂' hx₂
    · -- Second case: neither `l` nor `l*` occurs in `X`, `I(G) = I₁ ∧ I₂`
      rw [combineInterpolant_of_not_mem_lhs hR hL]
      have hX₁ : (G.splitLeft l).lhs = G.lhs := NormalForm.lhs_splitLeft_eq_of_not_mem hL
      have hX₂ : (G.splitRight l).lhs = G.lhs := NormalForm.lhs_splitRight_eq_of_not_mem hL
      refine ⟨?_, ?_, ?_⟩
      · intro v hvX
        simp only [Proposition.eval_and_bool, Bool.and_eq_true]
        exact ⟨hL₁ v (hX₁.symm ▸ hvX), hL₂ v (hX₂.symm ▸ hvX)⟩
      · intro v hvI
        simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hvI
        cases hval : Literal.eval v l
        · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
          exact G.dnfSetSat_of_splitLeft (hR₁ v hvI.1) hne
        · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
          exact G.dnfSetSat_of_splitRight (hR₂ v hvI.2) heq
      · simp only [propVarSet_and]
        exact Set.union_subset hV₁' hV₂'
  · -- First case: neither `l` nor `l*` occurs in `Y*`, `I(G) = I₁ ∨ I₂`
    rw [combineInterpolant_of_not_mem_rhs hR]
    have hY₁ : (G.splitLeft l).rhs = G.rhs := NormalForm.rhs_splitLeft_eq_of_not_mem hR
    have hY₂ : (G.splitRight l).rhs = G.rhs := NormalForm.rhs_splitRight_eq_of_not_mem hR
    refine ⟨?_, ?_, ?_⟩
    · intro v hvX
      simp only [Proposition.eval_or_bool, Bool.or_eq_true]
      cases hval : Literal.eval v l
      · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
        exact Or.inl (hL₁ v (by rw [NormalForm.lhs_splitLeft]; exact sat_splitLeft_of_sat hvX hne))
      · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
        have hne : v l.negate.1 = !l.negate.2 := by
          simpa [Std.Sat.Literal.negate] using heq
        exact Or.inr (hL₂ v (by rw [NormalForm.lhs_splitRight]; exact sat_splitLeft_of_sat hvX hne))
    · intro v hvI
      simp only [Proposition.eval_or_bool, Bool.or_eq_true] at hvI
      rcases hvI with hI₁ | hI₂
      · exact hY₁ ▸ hR₁ v hI₁
      · exact hY₂ ▸ hR₂ v hI₂
    · simp only [propVarSet_or]
      exact Set.union_subset hV₁' hV₂'

private theorem normalForm_interpolation_aux :
    ∀ n : ℕ, ∀ G : NormalForm V, rank G.toClausal = n → G.Valid →
      ∃ I : Proposition V, IsNormalFormInterpolant G I := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hrank hval
    by_cases hzero : n = 0
    · subst hzero
      rcases exists_interpolant_of_rank_zero hrank hval with hbot | htop
      · exact ⟨Proposition.falsum, hbot⟩
      · exact ⟨Proposition.verum, htop⟩
    · have hpos : 0 < rank G.toClausal := by omega
      have hne_sv : (splitVars G.toClausal).Nonempty :=
        Finset.card_pos.1 (rank_eq_card_splitVars G.toClausal ▸ hpos)
      obtain ⟨v, hv⟩ := hne_sv
      let l : Literal V := (v, true)
      have hl : l.1 ∈ splitVars G.toClausal := hv
      obtain ⟨hval₁, hval₂⟩ := (normalFormValid_iff_split G l).1 hval
      have hlt₁ : rank (G.splitLeft l).toClausal < n := by
        rw [NormalForm.toClausal_splitLeft, ← hrank]
        exact rank_splitLeft_lt hl
      have hlt₂ : rank (G.splitRight l).toClausal < n := by
        rw [NormalForm.toClausal_splitRight, ← hrank]
        exact rank_splitRight_lt hl
      obtain ⟨I₁, hI₁⟩ := ih _ hlt₁ (G.splitLeft l) rfl hval₁
      obtain ⟨I₂, hI₂⟩ := ih _ hlt₂ (G.splitRight l) rfl hval₂
      exact ⟨combineInterpolant G l I₁ I₂, isNormalFormInterpolant_combine hI₁ hI₂⟩

end InductiveStep

section MainTheorems

variable {V : Type*}

/-- **Normal-Form Interpolation Theorem** (`main.tex:226-318`): every valid normal form
`G = X ⟶ Y` admits an interpolant `I : Proposition V`. -/
theorem normalForm_interpolation (G : NormalForm V) (hval : G.Valid) :
    ∃ I : Proposition V, IsNormalFormInterpolant G I := by
  classical
  exact normalForm_interpolation_aux (rank G.toClausal) G rfl hval

/-- **Extended Interpolation Theorem** (`main.tex:221-224`): for all classical propositional
formulas `X` and `Y` such that `⊨ X → Y`, there exists an interpolant `I` with `⊨ X → I`,
`⊨ I → Y`, and `propVarSet I ⊆ propVarSet X ∩ propVarSet Y`. -/
theorem extended_interpolation (X Y : Proposition V)
    (h : PropValid (Proposition.imp X Y)) :
    ∃ I : Proposition V, IsInterpolant X Y I := by
  classical
  have hval : (toNormalForm X Y).Valid := (valid_toNormalForm_iff X Y).2 h
  obtain ⟨I, hI⟩ := normalForm_interpolation (toNormalForm X Y) hval
  exact ⟨I, isInterpolant_of_toNormalForm hI⟩

/-- **Classical Propositional Craig Interpolation** (`main.tex:101`): if `⊨ X → Y` and `X`, `Y`
share at least one propositional variable, then `X` and `Y` have an interpolant `I` whose
occurring variables form a nonempty subset of the variables common to `X` and `Y`. -/
theorem craig_interpolation (X Y : Proposition V)
    (hshared : (propVarSet X ∩ propVarSet Y).Nonempty)
    (h : PropValid (Proposition.imp X Y)) :
    ∃ I : Proposition V, IsInterpolant X Y I ∧ (propVarSet I).Nonempty := by
  obtain ⟨I, hXI, hIY, hvars⟩ := extended_interpolation X Y h
  obtain ⟨p, hp⟩ := hshared
  let I' : Proposition V :=
    Proposition.and I (Proposition.or (Proposition.atom p) (Proposition.neg (Proposition.atom p)))
  refine ⟨I', ⟨?_, ?_, ?_⟩, ⟨p, ?_⟩⟩
  · rw [propValid_imp_iff] at hXI ⊢
    intro v hX
    simp only [I', Proposition.eval_and_bool, Proposition.eval_or_bool, eval_propNeg,
      Proposition.eval_atom_bool, hXI v hX, Bool.or_not_self, Bool.and_true]
  · rw [propValid_imp_iff] at hIY ⊢
    intro v hI'
    simp only [I', Proposition.eval_and_bool, Bool.and_eq_true] at hI'
    exact hIY v hI'.1
  · intro x hx
    simp only [I', propVarSet_and, propVarSet_or, propVarSet_neg, propVarSet_atom,
      Set.union_self, Set.mem_union, Set.mem_singleton_iff] at hx
    rcases hx with hxI | rfl
    · exact hvars hxI
    · exact hp
  · simp [I']

/-- **CNF/DNF Interpolation Bridge** on `Cslib.Logic.PL.CNF` and `Cslib.Logic.PL.DNF`: if every
valuation satisfying `X : CNF V` satisfies `Y : DNF V`, there exists a propositional formula `I`
with `X.eval v = true → I.eval v = true`, `I.eval v = true → Y.eval v = true`, and every variable
of `I` occurring in both `X` and `Y`. -/
theorem cnf_dnf_interpolation (X : CNF V) (Y : DNF V)
    (h : ∀ v : V → Bool, X.eval v = true → Y.eval v = true) :
    ∃ I : Proposition V,
      (∀ v : V → Bool, X.eval v = true → I.eval v = true) ∧
      (∀ v : V → Bool, I.eval v = true → Y.eval v = true) ∧
      (∀ x ∈ propVarSet I, x ∈ X.vars ∧ ∃ t ∈ Y, ∃ b : Bool, (x, b) ∈ t) := by
  classical
  have hval : (normalFormOfCNFDNF X Y).Valid := (normalFormOfCNFDNF_valid_iff X Y).2 h
  obtain ⟨I, hXI, hIY, hvars⟩ := normalForm_interpolation (normalFormOfCNFDNF X Y) hval
  refine ⟨I,
    fun v hv => hXI v (by rw [normalFormOfCNFDNF_lhs]; exact (CNF.sat_toClauseSet_iff X v).2 hv),
    fun v hv => (dnfSetSat_of_dnf Y v).1 (by rw [← normalFormOfCNFDNF_rhs X Y]; exact hIY v hv), ?_⟩
  intro x hx
  obtain ⟨hxL, hxR⟩ := hvars hx
  rw [normalFormOfCNFDNF_lhs, mem_clauseSetVarSet] at hxL
  rw [normalFormOfCNFDNF_rhs, mem_clauseSetVarSet] at hxR
  obtain ⟨C, hC, b₁, hb₁⟩ := hxL
  obtain ⟨T, hT, b₂, hb₂⟩ := hxR
  simp only [CNF.toClauseSet, List.mem_toFinset, List.mem_map] at hC hT
  obtain ⟨c, hc, rfl⟩ := hC
  obtain ⟨t, ht, rfl⟩ := hT
  exact ⟨CNF.mem_vars.2 ⟨c, hc, b₁, List.mem_toFinset.1 hb₁⟩, t, ht, b₂, List.mem_toFinset.1 hb₂⟩

end MainTheorems

end Papers.arxiv_2603_15876
