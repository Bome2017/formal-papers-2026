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

public import Papers.arxiv_2603_15876.Algorithm
public import Papers.arxiv_2603_15876.Refutation

/-!
# Worked Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes every worked mathematical example in Sections 5 and 6 of Adam Trybus,
Karolina Rożko, and Tomasz Skura, *A Non-Binary Method for Finding Interpolants: Theory and
Practice* (`arXiv:2603.15876`), together with non-degenerate intended-domain witnesses over `ℕ`
and `Fin 4` for the main interpolation and refutation theorems.

## Main definitions

* `Papers.arxiv_2603_15876.varP`, `varQ`, `varR`, `varS`: the four propositional variables
  `p, q, r, s` encoded in `Fin 4`.
* `Papers.arxiv_2603_15876.sec5Example`, `sec5ExampleG1`, `sec5ExampleG2`,
  `sec5ExampleInterpolant`: the Section 5 Example (`main.tex:324-337`).
* `Papers.arxiv_2603_15876.sec6SingleVarExample`: the Section 6 base-case example
  `X = {p}, Y = {p}` (`main.tex:551-568`).
* `Papers.arxiv_2603_15876.footnote6Example`: the Footnote 6 simultaneous-removal example
  `X = {p ∨ ¬p, p}, Y = {p}` (`main.tex:533-549`).
* `Papers.arxiv_2603_15876.dsilvaExample`: the D'Silva et al. [DSilva2010] comparison example
  (`main.tex:570`).

## Main results

* `sec5Example_valid`, `sec5Example_rank`, `sec5Example_splitLeft_p`, `sec5Example_splitRight_p`,
  `sec5Example_interpolant`: full verification of the Section 5 Example (`main.tex:324-337`).
* `sec6SingleVarExample_algo_eq`, `sec6SingleVarExample_equiv_p`: verification of the Section 6
  `X = {p}, Y = {p}` trace (`main.tex:551-568`).
* `footnote6Example_rawSplitLeft`, `footnote6Example_rawSplitRight`, `footnote6Example_interpolant`:
  verification of Footnote 6 (`main.tex:533-549`).
* `dsilvaExample_valid`, `dsilvaExample_two_step_interpolant`: verification of the two-step
  D'Silva comparison example (`main.tex:570`).
* `witness_extended_interpolation`, `witness_craig_interpolation`, `witness_clausalRefutable`,
  `witness_normalFormRefutable`, `witness_cnf_dnf_interpolation`: non-degenerate intended-domain
  witnesses on the infinite variable type `ℕ`.
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

section FourVarExamples

/-- Variable `p` in `Fin 4`. -/
def varP : Fin 4 := 0

/-- Variable `q` in `Fin 4`. -/
def varQ : Fin 4 := 1

/-- Variable `r` in `Fin 4`. -/
def varR : Fin 4 := 2

/-- Variable `s` in `Fin 4`. -/
def varS : Fin 4 := 3

/-! ### Section 5 Example (`main.tex:324-337`) -/

/-- The Section 5 worked example (`main.tex:326`):
`X = {p ∨ ¬s, q ∨ r, ¬p ∨ ¬q, ¬r ∨ s}` and `Y = {¬p ∧ r, ¬p ∧ q, p ∧ ¬q}`. -/
def sec5Example : NormalForm (Fin 4) where
  lhs :=
    { {(varP, true), (varS, false)},
      {(varQ, true), (varR, true)},
      {(varP, false), (varQ, false)},
      {(varR, false), (varS, true)} }
  rhs :=
    { {(varP, false), (varR, true)},
      {(varP, false), (varQ, true)},
      {(varP, true), (varQ, false)} }

/-- Subproblem `G₁` of the Section 5 Example after eliminating `p, ¬p` (`main.tex:331`):
`¬s, q ∨ r, ¬r ∨ s ⟶ r, q`. -/
def sec5ExampleG1 : NormalForm (Fin 4) where
  lhs :=
    { {(varS, false)},
      {(varQ, true), (varR, true)},
      {(varR, false), (varS, true)} }
  rhs := { {(varR, true)}, {(varQ, true)} }

/-- Subproblem `G₂` of the Section 5 Example after eliminating `p, ¬p` (`main.tex:332`):
`q ∨ r, ¬q, ¬r ∨ s ⟶ ¬q`. -/
def sec5ExampleG2 : NormalForm (Fin 4) where
  lhs :=
    { {(varQ, true), (varR, true)},
      {(varQ, false)},
      {(varR, false), (varS, true)} }
  rhs := { {(varQ, false)} }

/-- The interpolant `(p ∨ (r ∨ q)) ∧ (¬p ∨ ¬q)` constructed in the Section 5 Example
(`main.tex:333`). -/
def sec5ExampleInterpolant : Proposition (Fin 4) :=
  Proposition.and
    (Proposition.or (Proposition.atom varP)
      (Proposition.or (Proposition.atom varR) (Proposition.atom varQ)))
    (Proposition.or (Proposition.neg (Proposition.atom varP))
      (Proposition.neg (Proposition.atom varQ)))

/-- The Section 5 Example normal form is classically valid (`main.tex:324-329`). -/
theorem sec5Example_valid : sec5Example.Valid := by
  rw [NormalForm.valid_iff]
  intro v hv
  have h1 : v varP = true ∨ v varS = false := by
    obtain ⟨l, hl, hvl⟩ := hv {(varP, true), (varS, false)} (by simp [sec5Example])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hvl
    · exact Or.inr hvl
  have h2 : v varQ = true ∨ v varR = true := by
    obtain ⟨l, hl, hvl⟩ := hv {(varQ, true), (varR, true)} (by simp [sec5Example])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hvl
    · exact Or.inr hvl
  have h3 : v varP = false ∨ v varQ = false := by
    obtain ⟨l, hl, hvl⟩ := hv {(varP, false), (varQ, false)} (by simp [sec5Example])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hvl
    · exact Or.inr hvl
  have h4 : v varR = false ∨ v varS = true := by
    obtain ⟨l, hl, hvl⟩ := hv {(varR, false), (varS, true)} (by simp [sec5Example])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hvl
    · exact Or.inr hvl
  rw [dnfSetSat_iff]
  cases hp : v varP
  · have hs : v varS = false := h1.resolve_left (by simp [hp])
    have hr : v varR = false := h4.resolve_right (by simp [hs])
    have hq : v varQ = true := h2.resolve_right (by simp [hr])
    refine ⟨{(varP, false), (varQ, true)}, by simp [sec5Example], (termSetSat_iff _ _).2 ?_⟩
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  · have hq : v varQ = false := h3.resolve_left (by simp [hp])
    refine ⟨{(varP, true), (varQ, false)}, by simp [sec5Example], (termSetSat_iff _ _).2 ?_⟩
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption

/-- Every variable in `Fin 4` lies in `splitVars sec5Example.toClausal`, so `sec5Example` has
rank `4` (`main.tex:329`). -/
theorem sec5Example_rank : rank sec5Example.toClausal = 4 := by
  rw [rank_eq_card_splitVars]
  have huniv : splitVars sec5Example.toClausal = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, mem_splitVars, NormalForm.toClausal_eq, Finset.mem_union]
    match x with
    | ⟨0, _⟩ =>
      exact ⟨{(varP, true), (varS, false)}, Or.inl (by simp [sec5Example]),
        {(varP, false), (varQ, false)}, Or.inl (by simp [sec5Example]),
        by decide, by simp [varP], by simp [varP]⟩
    | ⟨1, _⟩ =>
      exact ⟨{(varQ, true), (varR, true)}, Or.inl (by simp [sec5Example]),
        {(varP, false), (varQ, false)}, Or.inl (by simp [sec5Example]),
        by decide, by simp [varQ], by simp [varQ]⟩
    | ⟨2, _⟩ =>
      exact ⟨{(varQ, true), (varR, true)}, Or.inl (by simp [sec5Example]),
        {(varR, false), (varS, true)}, Or.inl (by simp [sec5Example]),
        by decide, by simp [varR], by simp [varR]⟩
    | ⟨3, _⟩ =>
      exact ⟨{(varR, false), (varS, true)}, Or.inl (by simp [sec5Example]),
        {(varP, true), (varS, false)}, Or.inl (by simp [sec5Example]),
        by decide, by simp [varS], by simp [varS]⟩
  rw [huniv]
  decide

/-- Left split of `sec5Example` on `(p, true)` equals `sec5ExampleG1` (`main.tex:331`). -/
theorem sec5Example_splitLeft_p :
    sec5Example.splitLeft (varP, true) = sec5ExampleG1 := by
  ext C
  · simp only [NormalForm.lhs_splitLeft, mem_clausalSplitLeft, sec5Example, sec5ExampleG1,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨D, rfl | rfl | rfl | rfl, hneg, rfl⟩
      · left; decide
      · right; left; decide
      · exact (hneg (by decide)).elim
      · right; right; decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨{(varP, true), (varS, false)}, Or.inl rfl, by decide, by decide⟩
      · exact ⟨{(varQ, true), (varR, true)}, Or.inr (Or.inl rfl), by decide, by decide⟩
      · exact ⟨{(varR, false), (varS, true)}, Or.inr (Or.inr (Or.inr rfl)), by decide, by decide⟩
  · simp only [NormalForm.mem_rhs_splitLeft, sec5Example, sec5ExampleG1,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨S, rfl | rfl | rfl, hnot, rfl⟩
      · left; decide
      · right; decide
      · exact (hnot (by decide)).elim
    · rintro (rfl | rfl)
      · exact ⟨{(varP, false), (varR, true)}, Or.inl rfl, by decide, by decide⟩
      · exact ⟨{(varP, false), (varQ, true)}, Or.inr (Or.inl rfl), by decide, by decide⟩

/-- Right split of `sec5Example` on `(p, true)` equals `sec5ExampleG2` (`main.tex:332`). -/
theorem sec5Example_splitRight_p :
    sec5Example.splitRight (varP, true) = sec5ExampleG2 := by
  ext C
  · simp only [NormalForm.lhs_splitRight, mem_clausalSplitLeft, sec5Example, sec5ExampleG2,
      Finset.mem_insert, Finset.mem_singleton, negate_negate]
    constructor
    · rintro ⟨D, rfl | rfl | rfl | rfl, hneg, rfl⟩
      · exact (hneg (by decide)).elim
      · left; decide
      · right; left; decide
      · right; right; decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨{(varQ, true), (varR, true)}, Or.inr (Or.inl rfl), by decide, by decide⟩
      · exact ⟨{(varP, false), (varQ, false)}, Or.inr (Or.inr (Or.inl rfl)), by decide, by decide⟩
      · exact ⟨{(varR, false), (varS, true)}, Or.inr (Or.inr (Or.inr rfl)), by decide, by decide⟩
  · simp only [NormalForm.mem_rhs_splitRight, sec5Example, sec5ExampleG2,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨S, rfl | rfl | rfl, hnot, rfl⟩
      · exact (hnot (by decide)).elim
      · exact (hnot (by decide)).elim
      · decide
    · rintro rfl
      exact ⟨{(varP, true), (varQ, false)}, Or.inr (Or.inr rfl), by decide, by decide⟩

/-- `r ∨ q` is an interpolant for `sec5ExampleG1` (`main.tex:331`). -/
theorem sec5Example_G1_interpolant :
    IsNormalFormInterpolant sec5ExampleG1
      (Proposition.or (Proposition.atom varR) (Proposition.atom varQ)) := by
  rw [isNormalFormInterpolant_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨l, hl, hvl⟩ := hv {(varQ, true), (varR, true)} (by simp [sec5ExampleG1])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    simp only [Proposition.eval_or_bool, Proposition.eval_atom_bool, Bool.or_eq_true]
    rcases hl with rfl | rfl
    · exact Or.inr hvl
    · exact Or.inl hvl
  · intro v hv
    simp only [Proposition.eval_or_bool, Proposition.eval_atom_bool, Bool.or_eq_true] at hv
    rw [dnfSetSat_iff]
    rcases hv with hr | hq
    · refine ⟨{(varR, true)}, by simp [sec5ExampleG1], (termSetSat_iff _ _).2 ?_⟩
      intro l hl
      simp only [Finset.mem_singleton] at hl
      subst hl; exact hr
    · refine ⟨{(varQ, true)}, by simp [sec5ExampleG1], (termSetSat_iff _ _).2 ?_⟩
      intro l hl
      simp only [Finset.mem_singleton] at hl
      subst hl; exact hq
  · intro x hx
    simp only [propVarSet_or, propVarSet_atom, Set.mem_union, Set.mem_singleton_iff] at hx
    rw [Set.mem_inter_iff, mem_clauseSetVarSet, mem_clauseSetVarSet]
    rcases hx with rfl | rfl
    · exact ⟨⟨{(varQ, true), (varR, true)}, by simp [sec5ExampleG1], true, by simp⟩,
        ⟨{(varR, true)}, by simp [sec5ExampleG1], true, by simp⟩⟩
    · exact ⟨⟨{(varQ, true), (varR, true)}, by simp [sec5ExampleG1], true, by simp⟩,
        ⟨{(varQ, true)}, by simp [sec5ExampleG1], true, by simp⟩⟩

/-- `¬q` is an interpolant for `sec5ExampleG2` (`main.tex:332`). -/
theorem sec5Example_G2_interpolant :
    IsNormalFormInterpolant sec5ExampleG2 (Proposition.neg (Proposition.atom varQ)) := by
  rw [isNormalFormInterpolant_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨l, hl, hvl⟩ := hv {(varQ, false)} (by simp [sec5ExampleG2])
    simp only [Finset.mem_singleton] at hl
    subst hl
    simp [hvl]
  · intro v hv
    simp only [eval_propNeg, Proposition.eval_atom_bool, Bool.not_eq_true'] at hv
    rw [dnfSetSat_iff]
    refine ⟨{(varQ, false)}, by simp [sec5ExampleG2], (termSetSat_iff _ _).2 ?_⟩
    intro l hl
    simp only [Finset.mem_singleton] at hl
    subst hl; exact hv
  · intro x hx
    simp only [propVarSet_neg, propVarSet_atom, Set.mem_singleton_iff] at hx
    subst hx
    rw [Set.mem_inter_iff, mem_clauseSetVarSet, mem_clauseSetVarSet]
    exact ⟨⟨{(varQ, false)}, by simp [sec5ExampleG2], false, by simp⟩,
      ⟨{(varQ, false)}, by simp [sec5ExampleG2], false, by simp⟩⟩

/-- `(p ∨ (r ∨ q)) ∧ (¬p ∨ ¬q)` is an interpolant of `sec5Example`, obtained by combining the
interpolants of `G₁` and `G₂` (`main.tex:333`). -/
theorem sec5Example_interpolant :
    IsNormalFormInterpolant sec5Example sec5ExampleInterpolant := by
  have hcomb := isNormalFormInterpolant_combine
    (G := sec5Example) (l := (varP, true))
    (sec5Example_splitLeft_p.symm ▸ sec5Example_G1_interpolant)
    (sec5Example_splitRight_p.symm ▸ sec5Example_G2_interpolant)
  have hL : varP ∈ clauseSetVars sec5Example.lhs :=
    mem_clauseSetVars.2 ⟨{(varP, true), (varS, false)}, by simp [sec5Example], true, by simp⟩
  have hR : varP ∈ clauseSetVars sec5Example.rhs :=
    mem_clauseSetVars.2 ⟨{(varP, true), (varQ, false)}, by simp [sec5Example], true, by simp⟩
  rw [combineInterpolant_of_mem_both hL hR] at hcomb
  simpa [Std.Sat.Literal.negate, sec5ExampleInterpolant] using hcomb

/-- The Section 6 algorithm also produces a certified interpolant for `sec5Example`. -/
theorem sec5Example_algoInterpolant :
    IsNormalFormInterpolant sec5Example (algoInterpolant sec5Example) :=
  isNormalFormInterpolant_algoInterpolant sec5Example sec5Example_valid

/-! ### Section 6 Single-Variable Example (`main.tex:551-568`) -/

/-- The single-variable example `X = {p}, Y = {p}` analyzed in Section 6 (`main.tex:551-568`). -/
def sec6SingleVarExample : NormalForm (Fin 4) where
  lhs := { {(varP, true)} }
  rhs := { {(varP, true)} }

/-- `sec6SingleVarExample` is valid. -/
theorem sec6SingleVarExample_valid : sec6SingleVarExample.Valid := by
  rw [NormalForm.valid_iff]
  intro v hv
  obtain ⟨l, hl, hvl⟩ := hv {(varP, true)} (by simp [sec6SingleVarExample])
  simp only [Finset.mem_singleton] at hl
  subst hl
  rw [dnfSetSat_iff]
  refine ⟨{(varP, true)}, by simp [sec6SingleVarExample], (termSetSat_iff _ _).2 ?_⟩
  intro k hk
  simp only [Finset.mem_singleton] at hk
  subst hk; exact hvl

/-- Left split of `X = {p}, Y = {p}` yields `X₁ = {⊥}, Y₁ = ∅` (`main.tex:564`). -/
theorem sec6SingleVarExample_splitLeft :
    sec6SingleVarExample.splitLeft (varP, true) = ⟨{∅}, ∅⟩ := by
  ext C
  · simp only [NormalForm.lhs_splitLeft, mem_clausalSplitLeft, sec6SingleVarExample,
      Finset.mem_singleton]
    constructor
    · rintro ⟨D, rfl, _, rfl⟩; decide
    · rintro rfl; exact ⟨{(varP, true)}, rfl, by decide, by decide⟩
  · simp only [NormalForm.mem_rhs_splitLeft, sec6SingleVarExample, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨S, rfl, hnot, _⟩
    exact hnot (by decide)

/-- Right split of `X = {p}, Y = {p}` yields `X₂ = ∅, Y₂ = {⊤}` (`main.tex:564`). -/
theorem sec6SingleVarExample_splitRight :
    sec6SingleVarExample.splitRight (varP, true) = ⟨∅, {∅}⟩ := by
  ext C
  · simp only [NormalForm.lhs_splitRight, mem_clausalSplitLeft, sec6SingleVarExample,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, negate_negate]
    rintro ⟨D, rfl, hnot, _⟩
    exact hnot (by decide)
  · simp only [NormalForm.mem_rhs_splitRight, sec6SingleVarExample, Finset.mem_singleton]
    constructor
    · rintro ⟨S, rfl, _, rfl⟩; decide
    · rintro rfl; exact ⟨{(varP, true)}, rfl, by decide, by decide⟩

/-- The Section 6 algorithm returns `(p ∨ ⊥) ∧ (¬p ∨ ⊤)` on `X = {p}, Y = {p}`
(`main.tex:552`, Footnote 8). -/
theorem sec6SingleVarExample_algo_eq :
    algoInterpolant sec6SingleVarExample =
      Proposition.and (Proposition.or (Proposition.atom varP) Proposition.falsum)
        (Proposition.or (Proposition.neg (Proposition.atom varP)) Proposition.verum) := by
  have hcommon : (clauseSetVars sec6SingleVarExample.lhs ∩
      clauseSetVars sec6SingleVarExample.rhs).Nonempty :=
    ⟨varP, Finset.mem_inter.2
      ⟨mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [sec6SingleVarExample], true, by simp⟩,
       mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [sec6SingleVarExample], true, by simp⟩⟩⟩
  have hsv : splitVars sec6SingleVarExample.toClausal = {varP} := by
    ext x
    simp only [mem_splitVars, NormalForm.toClausal_eq, Finset.mem_union, mem_complementSet,
      sec6SingleVarExample, Finset.mem_singleton]
    constructor
    · rintro ⟨C₁, rfl | hC₁, _, _, _, hpos, _⟩
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hpos
        exact hpos.1
      · have hC₁' : C₁ = {(varP, false)} := by
          rw [← complementClause_involutive C₁, hC₁, complementClause_singleton]
          rfl
        subst hC₁'
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hpos
        exact (Bool.noConfusion hpos.2)
    · rintro rfl
      refine ⟨{(varP, true)}, Or.inl rfl, {(varP, false)}, Or.inr ?_,
        by decide, by decide, by decide⟩
      simp [Std.Sat.Literal.negate]
  have hne : (splitVars sec6SingleVarExample.toClausal).Nonempty := by
    rw [hsv]; exact Finset.singleton_nonempty varP
  have hchoose : minSplitSelector.choose sec6SingleVarExample.toClausal hne = (varP, true) := by
    rw [minSplitSelector_choose]
    congr 1
    simp [hsv]
  have hL_step : algoInterpolantWith minSplitSelector (⟨{∅}, ∅⟩ : NormalForm (Fin 4)) =
      Proposition.falsum := by
    rw [algoInterpolantWith_eq]
    have hc : ¬ (clauseSetVars ({∅} : ClauseSet (Fin 4)) ∩ clauseSetVars ∅).Nonempty := by
      intro ⟨x, hx⟩
      have hx' := (Finset.mem_inter.1 hx).2
      obtain ⟨C, hC, _, _⟩ := mem_clauseSetVars.1 hx'
      simp at hC
    simp [hc]
  have hR_step : algoInterpolantWith minSplitSelector (⟨∅, {∅}⟩ : NormalForm (Fin 4)) =
      Proposition.verum := by
    rw [algoInterpolantWith_eq]
    have hc : ¬ (clauseSetVars (∅ : ClauseSet (Fin 4)) ∩ clauseSetVars {∅}).Nonempty := by
      intro ⟨x, hx⟩
      have hx' := (Finset.mem_inter.1 hx).1
      obtain ⟨C, hC, _, _⟩ := mem_clauseSetVars.1 hx'
      simp at hC
    simp [hc]
  rw [algoInterpolant_eq, algoInterpolantWith_eq,
    ite_eq_left_of_eq_true _ _ (eq_true hcommon),
    dite_eq_left_of_eq_true (eq_true hne)]
  simp only [hchoose, sec6SingleVarExample_splitLeft, sec6SingleVarExample_splitRight,
    hL_step, hR_step]
  have hL : varP ∈ clauseSetVars sec6SingleVarExample.lhs :=
    mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [sec6SingleVarExample], true, by simp⟩
  have hR : varP ∈ clauseSetVars sec6SingleVarExample.rhs :=
    mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [sec6SingleVarExample], true, by simp⟩
  rw [combineInterpolant_of_mem_both hL hR]
  simp [Std.Sat.Literal.negate]

/-- `(p ∨ ⊥) ∧ (¬p ∨ ⊤)` simplifies classically to `p` (`main.tex:552`, Footnote 8). -/
theorem sec6SingleVarExample_equiv_p :
    PropValid (propIff (algoInterpolant sec6SingleVarExample) (Proposition.atom varP)) := by
  rw [sec6SingleVarExample_algo_eq, propValid_iff]
  intro v
  simp

/-! ### Footnote 6 Simultaneous-Removal Example (`main.tex:533-549`) -/

/-- The Footnote 6 example (`main.tex:541`): `X = {p ∨ ¬p, p}` and `Y = {p}`. -/
def footnote6Example : NormalForm (Fin 4) where
  lhs := { {(varP, true), (varP, false)}, {(varP, true)} }
  rhs := { {(varP, true)} }

/-- `footnote6Example` is valid. -/
theorem footnote6Example_valid : footnote6Example.Valid := by
  rw [NormalForm.valid_iff]
  intro v hv
  obtain ⟨l, hl, hvl⟩ := hv {(varP, true)} (by simp [footnote6Example])
  simp only [Finset.mem_singleton] at hl
  subst hl
  rw [dnfSetSat_iff]
  refine ⟨{(varP, true)}, by simp [footnote6Example], (termSetSat_iff _ _).2 ?_⟩
  intro k hk
  simp only [Finset.mem_singleton] at hk
  subst hk; exact hvl

/-- Footnote 6 left simultaneous removal yields `X₁ = {¬p, ⊥}, Y₁ = ∅` (`main.tex:545`). -/
theorem footnote6Example_rawSplitLeft :
    footnote6Example.rawSplitLeft (varP, true) = ⟨{ {(varP, false)}, ∅ }, ∅⟩ := by
  ext C
  · simp only [NormalForm.lhs_rawSplitLeft, mem_rawClausalSplitLeft, footnote6Example,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨D, rfl | rfl, _, rfl⟩ | ⟨rfl | rfl, hnot, _⟩)
      · left; decide
      · right; decide
      · exact (hnot (by decide)).elim
      · exact (hnot (by decide)).elim
    · rintro (rfl | rfl)
      · exact Or.inl ⟨{(varP, true), (varP, false)}, Or.inl rfl, by decide, by decide⟩
      · exact Or.inl ⟨{(varP, true)}, Or.inr rfl, by decide, by decide⟩
  · simp only [NormalForm.mem_rhs_rawSplitLeft, footnote6Example, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro (⟨S, rfl, hneg, _⟩ | ⟨rfl, hnot, _⟩)
    · exact absurd hneg (by decide)
    · exact hnot (by decide)

/-- Footnote 6 right simultaneous removal yields `X₂ = {p}, Y₂ = {⊤}` (`main.tex:545`). -/
theorem footnote6Example_rawSplitRight :
    footnote6Example.rawSplitRight (varP, true) = ⟨{ {(varP, true)} }, {∅}⟩ := by
  ext C
  · simp only [NormalForm.lhs_rawSplitRight, mem_rawClausalSplitLeft, footnote6Example,
      Finset.mem_insert, Finset.mem_singleton, negate_negate]
    constructor
    · rintro (⟨D, rfl | rfl, hmem, rfl⟩ | ⟨rfl | rfl, _, hnot⟩)
      · decide
      · exact absurd hmem (by decide)
      · exact (hnot (by decide)).elim
      · exact (hnot (by decide)).elim
    · rintro rfl
      exact Or.inl ⟨{(varP, true), (varP, false)}, Or.inl rfl, by decide, by decide⟩
  · simp only [NormalForm.mem_rhs_rawSplitRight, footnote6Example, Finset.mem_singleton]
    constructor
    · rintro (⟨S, rfl, _, rfl⟩ | ⟨rfl, _, hnot⟩)
      · decide
      · exact (hnot (by decide)).elim
    · rintro rfl
      exact Or.inl ⟨{(varP, true)}, rfl, by decide, by decide⟩

/-- Combining the Footnote 6 base cases `⊥` and `⊤` via `isNormalFormInterpolant_combine_raw`
yields the interpolant `(p ∨ ⊥) ∧ (¬p ∨ ⊤)` (`main.tex:549`). -/
theorem footnote6Example_interpolant :
    IsNormalFormInterpolant footnote6Example
      (Proposition.and (Proposition.or (Proposition.atom varP) Proposition.falsum)
        (Proposition.or (Proposition.neg (Proposition.atom varP)) Proposition.verum)) := by
  have h₁ : IsNormalFormInterpolant (footnote6Example.rawSplitLeft (varP, true))
      Proposition.falsum := by
    rw [footnote6Example_rawSplitLeft]
    exact isNormalFormInterpolant_bot_of_clausalValid_lhs
      (clausalValid_of_empty_mem (by simp))
  have h₂ : IsNormalFormInterpolant (footnote6Example.rawSplitRight (varP, true))
      Proposition.verum := by
    rw [footnote6Example_rawSplitRight]
    exact isNormalFormInterpolant_top_of_dnfValid_rhs
      (dnfSetValid_of_empty_mem (by simp))
  have hcomb := isNormalFormInterpolant_combine_raw h₁ h₂
  have hL : varP ∈ clauseSetVars footnote6Example.lhs :=
    mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [footnote6Example], true, by simp⟩
  have hR : varP ∈ clauseSetVars footnote6Example.rhs :=
    mem_clauseSetVars.2 ⟨{(varP, true)}, by simp [footnote6Example], true, by simp⟩
  rw [combineInterpolant_of_mem_both hL hR] at hcomb
  simpa [Std.Sat.Literal.negate] using hcomb

/-! ### D'Silva et al. [DSilva2010] Comparison Example (`main.tex:570`) -/

/-- The D'Silva et al. [DSilva2010] comparison example from Section 6 (`main.tex:570`):
`X = {p ∨ ¬q, ¬p ∨ ¬r, q}` and `Y = {q ∧ ¬r, ¬q ∧ ¬s, s}`. -/
def dsilvaExample : NormalForm (Fin 4) where
  lhs :=
    { {(varP, true), (varQ, false)},
      {(varP, false), (varR, false)},
      {(varQ, true)} }
  rhs :=
    { {(varQ, true), (varR, false)},
      {(varQ, false), (varS, false)},
      {(varS, true)} }

/-- `dsilvaExample` is valid (`main.tex:570`). -/
theorem dsilvaExample_valid : dsilvaExample.Valid := by
  rw [NormalForm.valid_iff]
  intro v hv
  have hq : v varQ = true := by
    obtain ⟨l, hl, hvl⟩ := hv {(varQ, true)} (by simp [dsilvaExample])
    simp only [Finset.mem_singleton] at hl
    subst hl; exact hvl
  have hp : v varP = true := by
    obtain ⟨l, hl, hvl⟩ := hv {(varP, true), (varQ, false)} (by simp [dsilvaExample])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hvl
    · simp [hq] at hvl
  have hr : v varR = false := by
    obtain ⟨l, hl, hvl⟩ := hv {(varP, false), (varR, false)} (by simp [dsilvaExample])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [hp] at hvl
    · exact hvl
  rw [dnfSetSat_iff]
  refine ⟨{(varQ, true), (varR, false)}, by simp [dsilvaExample], (termSetSat_iff _ _).2 ?_⟩
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> assumption

/-- Two-step elimination on `dsilvaExample` (first eliminating `q, ¬q`, then eliminating `r, ¬r`,
matching `main.tex:570`) produces the interpolant `(q ∨ ⊥) ∧ (¬q ∨ ((r ∨ ⊤) ∧ (¬r ∨ ⊥)))`, which
is classically equivalent to `q ∧ ¬r`. -/
theorem dsilvaExample_two_step_interpolant :
    let I : Proposition (Fin 4) :=
      Proposition.and (Proposition.or (Proposition.atom varQ) Proposition.falsum)
        (Proposition.or (Proposition.neg (Proposition.atom varQ))
          (Proposition.and (Proposition.or (Proposition.atom varR) Proposition.verum)
            (Proposition.or (Proposition.neg (Proposition.atom varR)) Proposition.falsum)))
    IsNormalFormInterpolant dsilvaExample I ∧
      PropValid (propIff I
        (Proposition.and (Proposition.atom varQ) (Proposition.neg (Proposition.atom varR)))) := by
  -- Step 1: split on `q`
  have hG1 : IsNormalFormInterpolant (dsilvaExample.splitLeft (varQ, true)) Proposition.falsum := by
    refine isNormalFormInterpolant_bot_of_clausalValid_lhs (clausalValid_of_empty_mem ?_)
    rw [NormalForm.lhs_splitLeft, mem_clausalSplitLeft]
    exact ⟨{(varQ, true)}, by simp [dsilvaExample], by decide, by decide⟩
  -- Step 2: split `G₂ = dsilvaExample.splitRight (q, true)` on `r`
  let G2 := dsilvaExample.splitRight (varQ, true)
  have hG21 : IsNormalFormInterpolant (G2.splitLeft (varR, true)) Proposition.verum := by
    refine isNormalFormInterpolant_top_of_dnfValid_rhs (dnfSetValid_of_empty_mem ?_)
    rw [NormalForm.mem_rhs_splitLeft]
    refine ⟨{(varR, false)}, ?_, by decide, by decide⟩
    rw [NormalForm.mem_rhs_splitRight]
    exact ⟨{(varQ, true), (varR, false)}, by simp [dsilvaExample], by decide, by decide⟩
  have hG22 : IsNormalFormInterpolant (G2.splitRight (varR, true)) Proposition.falsum := by
    refine isNormalFormInterpolant_bot_of_clausalValid_lhs ?_
    rw [clausalValid_iff]
    intro v hv
    have hp_mem : {(varP, true)} ∈ (G2.splitRight (varR, true)).lhs := by
      rw [NormalForm.lhs_splitRight, mem_clausalSplitLeft]
      refine ⟨{(varP, true)}, ?_, by decide, by decide⟩
      rw [NormalForm.lhs_splitRight, mem_clausalSplitLeft]
      exact ⟨{(varP, true), (varQ, false)}, by simp [dsilvaExample], by decide, by decide⟩
    have hnp_mem : {(varP, false)} ∈ (G2.splitRight (varR, true)).lhs := by
      rw [NormalForm.lhs_splitRight, mem_clausalSplitLeft]
      refine ⟨{(varP, false), (varR, false)}, ?_, by decide, by decide⟩
      rw [NormalForm.lhs_splitRight, mem_clausalSplitLeft]
      exact ⟨{(varP, false), (varR, false)}, by simp [dsilvaExample], by decide, by decide⟩
    obtain ⟨l₁, hl₁, hv₁⟩ := hv _ hp_mem
    obtain ⟨l₂, hl₂, hv₂⟩ := hv _ hnp_mem
    simp only [Finset.mem_singleton] at hl₁ hl₂
    subst hl₁; subst hl₂
    simp [hv₁] at hv₂
  have hG2 : IsNormalFormInterpolant G2
      (Proposition.and (Proposition.or (Proposition.atom varR) Proposition.verum)
        (Proposition.or (Proposition.neg (Proposition.atom varR)) Proposition.falsum)) := by
    have hcomb := isNormalFormInterpolant_combine hG21 hG22
    have hL2 : varR ∈ clauseSetVars G2.lhs := by
      refine mem_clauseSetVars.2 ⟨{(varP, false), (varR, false)}, ?_, false, by simp⟩
      rw [NormalForm.lhs_splitRight, mem_clausalSplitLeft]
      exact ⟨{(varP, false), (varR, false)}, by simp [dsilvaExample], by decide, by decide⟩
    have hR2 : varR ∈ clauseSetVars G2.rhs := by
      refine mem_clauseSetVars.2 ⟨{(varR, false)}, ?_, false, by simp⟩
      rw [NormalForm.mem_rhs_splitRight]
      exact ⟨{(varQ, true), (varR, false)}, by simp [dsilvaExample], by decide, by decide⟩
    rw [combineInterpolant_of_mem_both hL2 hR2] at hcomb
    simpa [Std.Sat.Literal.negate] using hcomb
  have hG := isNormalFormInterpolant_combine hG1 hG2
  have hL : varQ ∈ clauseSetVars dsilvaExample.lhs :=
    mem_clauseSetVars.2 ⟨{(varQ, true)}, by simp [dsilvaExample], true, by simp⟩
  have hR : varQ ∈ clauseSetVars dsilvaExample.rhs :=
    mem_clauseSetVars.2 ⟨{(varQ, true), (varR, false)}, by simp [dsilvaExample], true, by simp⟩
  rw [combineInterpolant_of_mem_both hL hR] at hG
  have hG' : IsNormalFormInterpolant dsilvaExample
      (Proposition.and (Proposition.or (Proposition.atom varQ) Proposition.falsum)
        (Proposition.or (Proposition.neg (Proposition.atom varQ))
          (Proposition.and (Proposition.or (Proposition.atom varR) Proposition.verum)
            (Proposition.or (Proposition.neg (Proposition.atom varR)) Proposition.falsum)))) := by
    simpa [Std.Sat.Literal.negate] using hG
  refine ⟨hG', ?_⟩
  rw [propValid_iff]
  intro v
  simp only [eval_propIff, Proposition.eval_and_bool, Proposition.eval_or_bool, eval_propNeg,
    Proposition.eval_atom_bool, Proposition.eval_falsum_bool]
  cases v varQ <;> cases v varR <;> rfl

end FourVarExamples

section InfiniteVarWitnesses

/-- Non-degenerate intended-domain witness for `extended_interpolation` and `craig_interpolation`
on the infinite variable type `ℕ`, with private variables `0` (left-only) and `2` (right-only)
and shared variable `1`: `X = (x₀ ∧ x₁)`, `Y = (x₁ ∨ x₂)`, interpolant `I = x₁`. -/
theorem witness_extended_interpolation :
    let X : Proposition ℕ := Proposition.and (Proposition.atom 0) (Proposition.atom 1)
    let Y : Proposition ℕ := Proposition.or (Proposition.atom 1) (Proposition.atom 2)
    (propVarSet X ∩ propVarSet Y).Nonempty ∧
      PropValid (Proposition.imp X Y) ∧
      IsInterpolant X Y (Proposition.atom 1) := by
  refine ⟨⟨1, by simp⟩, ?_, ?_⟩
  · rw [propValid_imp_iff]
    intro v hv
    simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hv
    simp [hv.2]
  · rw [isInterpolant_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [propValid_imp_iff]
      intro v hv
      simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hv
      exact hv.2
    · rw [propValid_imp_iff]
      intro v hv
      simp [hv]
    · simp

/-- Non-degenerate intended-domain witness for `ClausalRefutable` on `ℕ` with positive rank:
`Z = {{x₀ ∨ x₁}, {¬x₀ ∨ x₂}}` has `rank Z = 1` and is refutable. -/
theorem witness_clausalRefutable :
    let Z : ClauseSet ℕ := { {(0, true), (1, true)}, {(0, false), (2, true)} }
    0 < rank Z ∧ ClausalRefutable Z ∧ ¬ ClausalValid Z := by
  let Z : ClauseSet ℕ := { {(0, true), (1, true)}, {(0, false), (2, true)} }
  have hpos : 0 < rank Z := by
    rw [rank_pos_iff]
    exact ⟨(0, true), {(0, true), (1, true)}, by simp [Z], {(0, false), (2, true)}, by simp [Z],
      by decide, by decide, by decide⟩
  have hnot : ¬ ClausalValid Z := by
    rw [clausalValid_iff]
    push Not
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨(0, true), by simp, rfl⟩
    · exact ⟨(2, true), by simp, rfl⟩
  exact ⟨hpos, (clausalRefutable_iff_not_clausalValid Z).2 hnot, hnot⟩

/-- Non-degenerate intended-domain witness for `NormalFormRefutable` on `ℕ` with positive rank:
`G = {{x₀ ∨ x₁}} ⟶ {{x₀ ∧ x₂}}` has `rank G.toClausal = 1` and is refutable. -/
theorem witness_normalFormRefutable :
    let G : NormalForm ℕ := ⟨{ {(0, true), (1, true)} }, { {(0, true), (2, true)} }⟩
    0 < rank G.toClausal ∧ NormalFormRefutable G ∧ ¬ G.Valid := by
  let G : NormalForm ℕ := ⟨{ {(0, true), (1, true)} }, { {(0, true), (2, true)} }⟩
  have hpos : 0 < rank G.toClausal := by
    rw [rank_pos_iff]
    refine ⟨(0, true), {(0, true), (1, true)}, ?_, {(0, false), (2, false)}, ?_,
      by decide, by decide, by decide⟩
    · rw [NormalForm.toClausal_eq]; simp [G]
    · rw [NormalForm.toClausal_eq, Finset.mem_union]
      right
      rw [mem_complementSet]
      have heq : complementClause ({(0, false), (2, false)} : Finset (Literal ℕ)) =
          {(0, true), (2, true)} := by
        simp [Std.Sat.Literal.negate]
      rw [heq]
      simp [G]
  have hnot : ¬ G.Valid := by
    rw [NormalForm.valid_iff]
    push Not
    refine ⟨fun n => n == 1, ?_, ?_⟩
    · intro C hC
      simp only [G, Finset.mem_singleton] at hC
      subst hC
      exact ⟨(1, true), by simp, rfl⟩
    · rw [dnfSetSat_iff]
      rintro ⟨T, hT, hsat⟩
      simp only [G, Finset.mem_singleton] at hT
      subst hT
      have h0 := (termSetSat_iff _ _).1 hsat (0, true) (by simp)
      simp at h0
  exact ⟨hpos, (normalFormRefutable_iff_not_valid G).2 hnot, hnot⟩

/-- Non-degenerate intended-domain witness for `cnf_dnf_interpolation` on `Cslib.Logic.PL.CNF ℕ`
and `Cslib.Logic.PL.DNF ℕ`. -/
theorem witness_cnf_dnf_interpolation :
    let X : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)]]
    let Y : DNF ℕ := [[(1, true)], [(2, true)]]
    (∀ v : ℕ → Bool, X.eval v = true → Y.eval v = true) ∧
      ∃ I : Proposition ℕ,
        (∀ v : ℕ → Bool, X.eval v = true → I.eval v = true) ∧
        (∀ v : ℕ → Bool, I.eval v = true → Y.eval v = true) ∧
        (∀ x ∈ propVarSet I, x ∈ X.vars ∧ ∃ t ∈ Y, ∃ b : Bool, (x, b) ∈ t) := by
  let X : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)]]
  let Y : DNF ℕ := [[(1, true)], [(2, true)]]
  have hXY : ∀ v : ℕ → Bool, X.eval v = true → Y.eval v = true := by
    intro v hv
    simp only [X, Y, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, DNF.eval_cons, DNF.eval_nil, Term.eval_cons, Term.eval_nil] at hv ⊢
    cases h0 : v 0 <;> cases h1 : v 1 <;> simp_all
  exact ⟨hXY, cnf_dnf_interpolation X Y hXY⟩

end InfiniteVarWitnesses

end Papers.arxiv_2603_15876
