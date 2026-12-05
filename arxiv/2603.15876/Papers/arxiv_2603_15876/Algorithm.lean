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

public import Papers.arxiv_2603_15876.Interpolation
public import Mathlib.Data.Finset.Powerset

/-!
# Constructive Interpolant-Finding Algorithm and Simultaneous-Removal Variant

This module formalizes the constructive interpolant-finding procedures of Sections 5 and 6 of
Adam Trybus, Karolina Rożko, and Tomasz Skura, *A Non-Binary Method for Finding Interpolants:
Theory and Practice* (`arXiv:2603.15876`):

1. The pure rank-recursion procedure `findInterpolantWith` / `findInterpolant` (`main.tex:226-322`),
   parameterized by an arbitrary split-literal selection strategy.
2. The Section 6 pseudocode algorithm `algoInterpolantWith` / `algoInterpolant`
   (`main.tex:454-484`), including the disjoint-variable branch, empty-side short-circuits,
   computable tautology test `isClausalValidBool`, and the invariant
   `not_lhs_empty_and_rhs_empty_of_valid` (`main.tex:551-568`).
3. The Footnote 6 simultaneous-removal variant (`main.tex:533-549`) `rawClausalSplitLeft`,
   `rawClausalSplitRight`, `NormalForm.rawSplitLeft`, `NormalForm.rawSplitRight`, proving that
   properties ($\dagger$), ($\ddag$), strict rank decrease, and interpolant soundness continue to
   hold even when input clauses contain complementary literals in the same clause.

## Main definitions

* `Papers.arxiv_2603_15876.SplitSelector`: an arbitrary literal-pair choice strategy for
  non-empty `splitVars`.
* `Papers.arxiv_2603_15876.isClausalValidBool`: computable tautology test for `¬ ⋀ X`.
* `Papers.arxiv_2603_15876.findInterpolantWith`, `findInterpolant`: constructive Section 5
  interpolant finder.
* `Papers.arxiv_2603_15876.algoInterpolantWith`, `algoInterpolant`: constructive Section 6
  pseudocode algorithm (`main.tex:454-484`).
* `Papers.arxiv_2603_15876.NormalForm.rawSplitLeft`, `NormalForm.rawSplitRight`: simultaneous
  literal-removal rules from Footnote 6 (`main.tex:533-549`).

## Main results

* `isNormalFormInterpolant_findInterpolantWith`, `isNormalFormInterpolant_findInterpolant`:
  total correctness of the Section 5 procedure for every literal selector.
* `isNormalFormInterpolant_algoInterpolantWith`, `isNormalFormInterpolant_algoInterpolant`:
  total correctness of the Section 6 pseudocode algorithm for every literal selector.
* `not_lhs_empty_and_rhs_empty_of_valid`: a valid normal form never has both sides empty
  (`main.tex:551-568`).
* `normalFormValid_iff_rawSplit`, `isNormalFormInterpolant_combine_raw`: soundness of the
  Footnote 6 simultaneous-removal variant (`main.tex:533-549`).
-/

public section

namespace Papers.arxiv_2603_15876

open Cslib.Logic.PL

section ComputableDecision

variable {V : Type*} [DecidableEq V]

/-- Computable decision procedure for `ClausalValid X` (`¬ ⋀ X` is a tautology), obtained by
checking all truth assignments on the finite set `clauseSetVars X`. -/
def isClausalValidBool (X : ClauseSet V) : Bool :=
  decide (∀ A ∈ (clauseSetVars X).powerset, ¬ X.Sat fun x => decide (x ∈ A))

/-- `isClausalValidBool X = true` iff `ClausalValid X` (`⊨ ¬ ⋀ X`). -/
theorem isClausalValidBool_eq_true_iff (X : ClauseSet V) :
    isClausalValidBool X = true ↔ ClausalValid X := by
  simp only [isClausalValidBool, decide_eq_true_eq, Finset.mem_powerset, clausalValid_iff]
  constructor
  · intro h v hv
    let A : Finset V := (clauseSetVars X).filter fun x => v x = true
    have hAsub : A ⊆ clauseSetVars X := Finset.filter_subset _ _
    have hsatA : X.Sat fun x => decide (x ∈ A) := by
      refine (clauseSet_sat_congr fun x hx => ?_).2 hv
      have hx' : x ∈ clauseSetVars X := Finset.mem_coe.1 (coe_clauseSetVars X ▸ hx)
      simp only [A, Finset.mem_filter, hx', true_and]
      cases v x <;> rfl
    exact h A hAsub hsatA
  · intro h A _
    exact h (fun x => decide (x ∈ A))

omit [DecidableEq V] in
/-- A valid normal form `G = X ⟶ Y` can never have both `G.lhs = ∅` and `G.rhs = ∅`
(`main.tex:551-568`). -/
theorem not_lhs_empty_and_rhs_empty_of_valid {G : NormalForm V} (hval : G.Valid) :
    ¬ (G.lhs = ∅ ∧ G.rhs = ∅) := by
  rintro ⟨hL, hR⟩
  have hsat : DNFSetSat G.rhs (fun _ => false) :=
    (NormalForm.valid_iff G).1 hval (fun _ => false) (by simp [hL])
  rw [hR] at hsat
  exact not_dnfSetSat_empty _ hsat

end ComputableDecision

section Procedures

/-- A literal-selection strategy chooses, for any clausal normal form `Z` of positive rank, a
literal `l` whose variable lies in `splitVars Z` (`main.tex:240, 458`). -/
structure SplitSelector (V : Type*) [DecidableEq V] where
  /-- Select a literal `l` given a clausal normal form `Z` with nonempty `splitVars Z`. -/
  choose : (Z : ClauseSet V) → (splitVars Z).Nonempty → Literal V
  /-- The variable of the chosen literal belongs to `splitVars Z`. -/
  mem_splitVars : ∀ (Z : ClauseSet V) (h : (splitVars Z).Nonempty), (choose Z h).1 ∈ splitVars Z

variable {V : Type*} [DecidableEq V]

/-- Canonical deterministic selector for linearly ordered variables, choosing the minimum split
variable as a positive literal. -/
def minSplitSelector {W : Type*} [LinearOrder W] : SplitSelector W where
  choose Z h := ((splitVars Z).min' h, true)
  mem_splitVars Z h := Finset.min'_mem (splitVars Z) h

/-- Pure Section 5 recursive interpolant-finding procedure (`main.tex:226-322`), parameterized by
an arbitrary literal-selection strategy `sel`. -/
def findInterpolantWith (sel : SplitSelector V) (G : NormalForm V) : Proposition V :=
  if h : (splitVars G.toClausal).Nonempty then
    let l := sel.choose G.toClausal h
    combineInterpolant G l
      (findInterpolantWith sel (G.splitLeft l))
      (findInterpolantWith sel (G.splitRight l))
  else if ∅ ∈ G.lhs then
    Proposition.falsum
  else
    Proposition.verum
termination_by rank G.toClausal
decreasing_by
  · rw [NormalForm.toClausal_splitLeft]
    exact rank_splitLeft_lt (sel.mem_splitVars G.toClausal h)
  · rw [NormalForm.toClausal_splitRight]
    exact rank_splitRight_lt (sel.mem_splitVars G.toClausal h)

/-- **Total correctness of the Section 5 procedure** (`main.tex:226-322`): for any literal
selection strategy `sel` and any valid normal form `G`, `findInterpolantWith sel G` is an
interpolant of `G`. -/
theorem isNormalFormInterpolant_findInterpolantWith (sel : SplitSelector V)
    (G : NormalForm V) (hval : G.Valid) :
    IsNormalFormInterpolant G (findInterpolantWith sel G) := by
  unfold findInterpolantWith
  split_ifs with h hL
  · let l := sel.choose G.toClausal h
    obtain ⟨hval₁, hval₂⟩ := (normalFormValid_iff_split G l).1 hval
    have hI₁ := isNormalFormInterpolant_findInterpolantWith sel (G.splitLeft l) hval₁
    have hI₂ := isNormalFormInterpolant_findInterpolantWith sel (G.splitRight l) hval₂
    exact isNormalFormInterpolant_combine hI₁ hI₂
  · exact isNormalFormInterpolant_bot_of_clausalValid_lhs (clausalValid_of_empty_mem hL)
  · have hrank : rank G.toClausal = 0 := by
      rw [rank_eq_card_splitVars, Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.1 h
    rcases empty_mem_lhs_or_rhs_of_rank_zero hrank hval with hmemL | hmemR
    · exact (hL hmemL).elim
    · exact isNormalFormInterpolant_top_of_dnfValid_rhs (dnfSetValid_of_empty_mem hmemR)
termination_by rank G.toClausal
decreasing_by
  · rw [NormalForm.toClausal_splitLeft]
    exact rank_splitLeft_lt (sel.mem_splitVars G.toClausal h)
  · rw [NormalForm.toClausal_splitRight]
    exact rank_splitRight_lt (sel.mem_splitVars G.toClausal h)

/-- Section 6 pseudocode interpolant-finding algorithm (`main.tex:454-484`), parameterized by an
arbitrary literal-selection strategy `sel`:
* If `X` and `Y` share variables: when `splitVars (X ∪ Y*)` is nonempty, choose a split literal
  pair, recurse on `G₁` and `G₂`, and combine; otherwise return `⊥` if `¬ ⋀ X` is a tautology
  and `⊤` otherwise.
* If `X` and `Y` share no variables: if `X ≠ ∅` and `Y ≠ ∅`, test whether `¬ ⋀ X` is a tautology;
  if `Y = ∅`, return `⊥`; if `X = ∅`, return `⊤`. -/
def algoInterpolantWith (sel : SplitSelector V) (G : NormalForm V) : Proposition V :=
  if (clauseSetVars G.lhs ∩ clauseSetVars G.rhs).Nonempty then
    if h : (splitVars G.toClausal).Nonempty then
      let l := sel.choose G.toClausal h
      combineInterpolant G l
        (algoInterpolantWith sel (G.splitLeft l))
        (algoInterpolantWith sel (G.splitRight l))
    else if isClausalValidBool G.lhs then
      Proposition.falsum
    else
      Proposition.verum
  else if G.lhs.Nonempty then
    if G.rhs.Nonempty then
      if isClausalValidBool G.lhs then Proposition.falsum else Proposition.verum
    else
      Proposition.falsum
  else
    Proposition.verum
termination_by rank G.toClausal
decreasing_by
  · rw [NormalForm.toClausal_splitLeft]
    exact rank_splitLeft_lt (sel.mem_splitVars G.toClausal h)
  · rw [NormalForm.toClausal_splitRight]
    exact rank_splitRight_lt (sel.mem_splitVars G.toClausal h)

/-- **Total correctness of the Section 6 pseudocode algorithm** (`main.tex:454-484, 551`): for
any literal selection strategy `sel` and any valid normal form `G`, `algoInterpolantWith sel G`
is an interpolant of `G`. -/
theorem isNormalFormInterpolant_algoInterpolantWith (sel : SplitSelector V)
    (G : NormalForm V) (hval : G.Valid) :
    IsNormalFormInterpolant G (algoInterpolantWith sel G) := by
  unfold algoInterpolantWith
  split_ifs with hcommon hsplit hLval hLne hRne hLval2
  · let l := sel.choose G.toClausal hsplit
    obtain ⟨hval₁, hval₂⟩ := (normalFormValid_iff_split G l).1 hval
    have hI₁ := isNormalFormInterpolant_algoInterpolantWith sel (G.splitLeft l) hval₁
    have hI₂ := isNormalFormInterpolant_algoInterpolantWith sel (G.splitRight l) hval₂
    exact isNormalFormInterpolant_combine hI₁ hI₂
  · exact isNormalFormInterpolant_bot_of_clausalValid_lhs
      ((isClausalValidBool_eq_true_iff G.lhs).1 hLval)
  · have hrank : rank G.toClausal = 0 := by
      rw [rank_eq_card_splitVars, Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.1 hsplit
    rcases empty_mem_lhs_or_rhs_of_rank_zero hrank hval with hmemL | hmemR
    · have htrue : isClausalValidBool G.lhs = true :=
        (isClausalValidBool_eq_true_iff G.lhs).2 (clausalValid_of_empty_mem hmemL)
      exact (hLval htrue).elim
    · exact isNormalFormInterpolant_top_of_dnfValid_rhs (dnfSetValid_of_empty_mem hmemR)
  · exact isNormalFormInterpolant_bot_of_clausalValid_lhs
      ((isClausalValidBool_eq_true_iff G.lhs).1 hLval2)
  · have hdisj : Disjoint (clauseSetVarSet G.lhs) (clauseSetVarSet G.rhs) := by
      rw [← coe_clauseSetVars, ← coe_clauseSetVars, Finset.disjoint_coe,
        Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hcommon
    rcases clausalValid_lhs_or_dnfValid_rhs_of_disjoint hval hdisj with hCL | hDR
    · exact (hLval2 ((isClausalValidBool_eq_true_iff G.lhs).2 hCL)).elim
    · exact isNormalFormInterpolant_top_of_dnfValid_rhs hDR
  · have hRempty : G.rhs = ∅ := Finset.not_nonempty_iff_eq_empty.1 hRne
    refine isNormalFormInterpolant_bot_of_clausalValid_lhs ?_
    rw [clausalValid_iff]
    intro v hv
    have hsatR := (NormalForm.valid_iff G).1 hval v hv
    rw [hRempty] at hsatR
    exact not_dnfSetSat_empty v hsatR
  · have hLempty : G.lhs = ∅ := Finset.not_nonempty_iff_eq_empty.1 hLne
    refine isNormalFormInterpolant_top_of_dnfValid_rhs ?_
    rw [dnfSetValid_iff]
    intro v
    exact (NormalForm.valid_iff G).1 hval v (by simp [hLempty])
termination_by rank G.toClausal
decreasing_by
  · rw [NormalForm.toClausal_splitLeft]
    exact rank_splitLeft_lt (sel.mem_splitVars G.toClausal hsplit)
  · rw [NormalForm.toClausal_splitRight]
    exact rank_splitRight_lt (sel.mem_splitVars G.toClausal hsplit)

/-- One-step recursive equation for `algoInterpolantWith`. -/
theorem algoInterpolantWith_eq (sel : SplitSelector V) (G : NormalForm V) :
    algoInterpolantWith sel G =
      if (clauseSetVars G.lhs ∩ clauseSetVars G.rhs).Nonempty then
        if h : (splitVars G.toClausal).Nonempty then
          let l := sel.choose G.toClausal h
          combineInterpolant G l
            (algoInterpolantWith sel (G.splitLeft l))
            (algoInterpolantWith sel (G.splitRight l))
        else if isClausalValidBool G.lhs then
          Proposition.falsum
        else
          Proposition.verum
      else if G.lhs.Nonempty then
        if G.rhs.Nonempty then
          if isClausalValidBool G.lhs then Proposition.falsum else Proposition.verum
        else
          Proposition.falsum
      else
        Proposition.verum := by
  conv_lhs => unfold algoInterpolantWith

/-- Canonical computable Section 5 interpolant finder on linearly ordered variables. -/
def findInterpolant {W : Type*} [LinearOrder W] (G : NormalForm W) : Proposition W :=
  findInterpolantWith minSplitSelector G

/-- Soundness of `findInterpolant`. -/
theorem isNormalFormInterpolant_findInterpolant {W : Type*} [LinearOrder W]
    (G : NormalForm W) (hval : G.Valid) :
    IsNormalFormInterpolant G (findInterpolant G) :=
  isNormalFormInterpolant_findInterpolantWith minSplitSelector G hval

/-- Canonical computable Section 6 pseudocode algorithm on linearly ordered variables. -/
def algoInterpolant {W : Type*} [LinearOrder W] (G : NormalForm W) : Proposition W :=
  algoInterpolantWith minSplitSelector G

/-- `algoInterpolant` equals `algoInterpolantWith minSplitSelector`. -/
theorem algoInterpolant_eq {W : Type*} [LinearOrder W] (G : NormalForm W) :
    algoInterpolant G = algoInterpolantWith minSplitSelector G := by rfl

/-- The literal chosen by `minSplitSelector` is `((splitVars Z).min' h, true)`. -/
theorem minSplitSelector_choose {W : Type*} [LinearOrder W] (Z : ClauseSet W)
    (h : (splitVars Z).Nonempty) :
    minSplitSelector.choose Z h = ((splitVars Z).min' h, true) := by rfl

/-- Soundness of `algoInterpolant`. -/
theorem isNormalFormInterpolant_algoInterpolant {W : Type*} [LinearOrder W]
    (G : NormalForm W) (hval : G.Valid) :
    IsNormalFormInterpolant G (algoInterpolant G) :=
  isNormalFormInterpolant_algoInterpolantWith minSplitSelector G hval

/-- End-to-end computable interpolant finder for arbitrary propositional formulas over a linearly
ordered variable type `W`. -/
def findInterpolantOfProp {W : Type*} [LinearOrder W] (X Y : Proposition W) : Proposition W :=
  algoInterpolant (toNormalForm X Y)

/-- Soundness of `findInterpolantOfProp`: whenever `⊨ X → Y`, `findInterpolantOfProp X Y` is an
interpolant of `X` and `Y`. -/
theorem isInterpolant_findInterpolantOfProp {W : Type*} [LinearOrder W]
    (X Y : Proposition W) (h : PropValid (Proposition.imp X Y)) :
    IsInterpolant X Y (findInterpolantOfProp X Y) :=
  isInterpolant_of_toNormalForm
    (isNormalFormInterpolant_algoInterpolant (toNormalForm X Y) ((valid_toNormalForm_iff X Y).2 h))

end Procedures

section SimultaneousRemoval

variable {V : Type*} [DecidableEq V]

/-- Footnote 6 simultaneous literal-removal left split (`main.tex:533-549`): keeps every clause
containing `l` (even if it also contains `l.negate`) with all occurrences of `l` erased, together
with all neutral clauses containing neither `l` nor `l.negate`. -/
def rawClausalSplitLeft (Z : ClauseSet V) (l : Literal V) : ClauseSet V :=
  ((Z.filter fun C => l ∈ C).image (·.erase l)) ∪
    (Z.filter fun C => l ∉ C ∧ l.negate ∉ C)

/-- Footnote 6 simultaneous literal-removal right split (`main.tex:533-549`). -/
def rawClausalSplitRight (Z : ClauseSet V) (l : Literal V) : ClauseSet V :=
  rawClausalSplitLeft Z l.negate

/-- Membership in `rawClausalSplitLeft Z l`. -/
theorem mem_rawClausalSplitLeft {Z : ClauseSet V} {l : Literal V} {C : Finset (Literal V)} :
    C ∈ rawClausalSplitLeft Z l ↔
      (∃ D ∈ Z, l ∈ D ∧ D.erase l = C) ∨ (C ∈ Z ∧ l ∉ C ∧ l.negate ∉ C) := by
  simp [rawClausalSplitLeft, and_assoc]

/-- `l` itself never occurs in any clause of `rawClausalSplitLeft Z l`. -/
theorem literal_not_mem_rawClausalSplitLeft {Z : ClauseSet V} {l : Literal V}
    {C : Finset (Literal V)} (hC : C ∈ rawClausalSplitLeft Z l) : l ∉ C := by
  rcases mem_rawClausalSplitLeft.1 hC with ⟨D, _, _, rfl⟩ | ⟨_, hl, _⟩
  · exact Finset.notMem_erase l D
  · exact hl

/-- `rawClausalSplitLeft` introduces no new variables. -/
theorem clauseSetVars_rawClausalSplitLeft_subset (Z : ClauseSet V) (l : Literal V) :
    clauseSetVars (rawClausalSplitLeft Z l) ⊆ clauseSetVars Z := by
  intro x hx
  obtain ⟨C, hC, b, hb⟩ := mem_clauseSetVars.1 hx
  rcases mem_rawClausalSplitLeft.1 hC with ⟨D, hD, _, rfl⟩ | ⟨hCZ, _, _⟩
  · exact mem_clauseSetVars.2 ⟨D, hD, b, Finset.mem_of_mem_erase hb⟩
  · exact mem_clauseSetVars.2 ⟨C, hCZ, b, hb⟩

/-- Every split variable of `rawClausalSplitLeft Z l` is a split variable of `Z` other than
`l.1`. -/
theorem splitVars_rawClausalSplitLeft_subset_erase (Z : ClauseSet V) (l : Literal V) :
    splitVars (rawClausalSplitLeft Z l) ⊆ (splitVars Z).erase l.1 := by
  intro x hx
  have hne_x : x ≠ l.1 := by
    intro heq
    obtain ⟨C₁, hC₁, C₂, hC₂, _, hpos, hneg⟩ := mem_splitVars.1 hx
    rcases l with ⟨v, b⟩
    have hxv : x = v := heq
    subst hxv
    cases b
    · exact literal_not_mem_rawClausalSplitLeft hC₂ hneg
    · exact literal_not_mem_rawClausalSplitLeft hC₁ hpos
  refine Finset.mem_erase.2 ⟨hne_x, ?_⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hCne, hpos, hneg⟩ := mem_splitVars.1 hx
  have extract : ∀ C ∈ rawClausalSplitLeft Z l,
      ∃ D ∈ Z, C ⊆ D ∧ (l ∈ D → D.erase l = C) ∧ (l ∉ D → D = C) := by
    intro C hC
    rcases mem_rawClausalSplitLeft.1 hC with ⟨D, hD, hlD, rfl⟩ | ⟨hCZ, hlC, _⟩
    · exact ⟨D, hD, Finset.erase_subset _ _, fun _ => rfl, fun hn => (hn hlD).elim⟩
    · exact ⟨C, hCZ, Finset.Subset.refl _, fun hl => (hlC hl).elim, fun _ => rfl⟩
  obtain ⟨D₁, hD₁, hsub₁, hif₁, hnot₁⟩ := extract C₁ hC₁
  obtain ⟨D₂, hD₂, hsub₂, hif₂, hnot₂⟩ := extract C₂ hC₂
  have hDne : D₁ ≠ D₂ := by
    intro hEq
    subst hEq
    by_cases hlD : l ∈ D₁
    · exact hCne ((hif₁ hlD).symm.trans (hif₂ hlD))
    · exact hCne ((hnot₁ hlD).symm.trans (hnot₂ hlD))
  exact mem_splitVars.2 ⟨D₁, hD₁, D₂, hD₂, hDne, hsub₁ hpos, hsub₂ hneg⟩

/-- Footnote 6 simultaneous removal still strictly decreases rank (`main.tex:533`). -/
theorem rank_rawClausalSplitLeft_lt {Z : ClauseSet V} {l : Literal V}
    (hl : l.1 ∈ splitVars Z) : rank (rawClausalSplitLeft Z l) < rank Z := by
  rw [rank_eq_card_splitVars, rank_eq_card_splitVars]
  exact (Finset.card_le_card (splitVars_rawClausalSplitLeft_subset_erase Z l)).trans_lt
    (Finset.card_erase_lt_of_mem hl)

/-- Footnote 6 simultaneous removal on the right also strictly decreases rank. -/
theorem rank_rawClausalSplitRight_lt {Z : ClauseSet V} {l : Literal V}
    (hl : l.1 ∈ splitVars Z) : rank (rawClausalSplitRight Z l) < rank Z :=
  rank_rawClausalSplitLeft_lt (l := l.negate) hl

/-- If `v` satisfies `Z` and falsifies `l`, then `v` satisfies `rawClausalSplitLeft Z l`. -/
theorem sat_rawClausalSplitLeft_of_sat {Z : ClauseSet V} {l : Literal V} {v : V → Bool}
    (hZ : Z.Sat v) (hl : v l.1 = !l.2) : (rawClausalSplitLeft Z l).Sat v := by
  intro C hC
  rcases mem_rawClausalSplitLeft.1 hC with ⟨D, hD, _, rfl⟩ | ⟨hCZ, _, _⟩
  · obtain ⟨k, hkD, hvk⟩ := hZ D hD
    refine ⟨k, Finset.mem_erase.2 ⟨?_, hkD⟩, hvk⟩
    intro hkl
    subst hkl
    simp [hl] at hvk
  · exact hZ C hCZ

/-- If `v` satisfies `rawClausalSplitLeft Z l`, then updating `v` at `l.1` to `!l.2` satisfies
`Z`. -/
theorem sat_of_sat_rawClausalSplitLeft {Z : ClauseSet V} {l : Literal V} {v : V → Bool}
    (h : (rawClausalSplitLeft Z l).Sat v) : Z.Sat (Function.update v l.1 (!l.2)) := by
  intro D hD
  by_cases hneg : l.negate ∈ D
  · exact ⟨l.negate, hneg, by simp [Std.Sat.Literal.negate]⟩
  · by_cases hlD : l ∈ D
    · have hmem : D.erase l ∈ rawClausalSplitLeft Z l :=
        mem_rawClausalSplitLeft.2 (Or.inl ⟨D, hD, hlD, rfl⟩)
      obtain ⟨k, hk, hvk⟩ := h (D.erase l) hmem
      have hkne : k.1 ≠ l.1 := by
        intro heq
        rcases k with ⟨x, b⟩
        rcases l with ⟨y, a⟩
        have hxy : x = y := heq
        subst hxy
        have hne_pair : (x, b) ≠ (x, a) := (Finset.mem_erase.1 hk).1
        have hmemD : (x, b) ∈ D := Finset.mem_of_mem_erase hk
        cases a <;> cases b
        · exact hne_pair rfl
        · exact hneg hmemD
        · exact hneg hmemD
        · exact hne_pair rfl
      exact ⟨k, Finset.mem_of_mem_erase hk, by simpa [Function.update_of_ne hkne] using hvk⟩
    · have hmem : D ∈ rawClausalSplitLeft Z l :=
        mem_rawClausalSplitLeft.2 (Or.inr ⟨hD, hlD, hneg⟩)
      obtain ⟨k, hk, hvk⟩ := h D hmem
      have hkne : k.1 ≠ l.1 := by
        intro heq
        rcases k with ⟨x, b⟩
        rcases l with ⟨y, a⟩
        have hxy : x = y := heq
        subst hxy
        cases a <;> cases b
        · exact hlD hk
        · exact hneg hk
        · exact hneg hk
        · exact hlD hk
      exact ⟨k, hk, by simpa [Function.update_of_ne hkne] using hvk⟩

/-- **Property ($\dagger$) for Footnote 6 simultaneous removal**: `ClausalValid Z` iff both
`rawClausalSplitLeft Z l` and `rawClausalSplitRight Z l` are valid. -/
theorem rawClausalValid_iff_split (Z : ClauseSet V) (l : Literal V) :
    ClausalValid Z ↔
      ClausalValid (rawClausalSplitLeft Z l) ∧ ClausalValid (rawClausalSplitRight Z l) := by
  constructor
  · intro hZ
    constructor
    · rw [clausalValid_iff]
      intro v hv
      exact (clausalValid_iff Z).1 hZ _ (sat_of_sat_rawClausalSplitLeft hv)
    · rw [clausalValid_iff]
      intro v hv
      exact (clausalValid_iff Z).1 hZ _ (sat_of_sat_rawClausalSplitLeft hv)
  · rintro ⟨h₁, h₂⟩
    rw [clausalValid_iff]
    intro v hv
    cases hval : Literal.eval v l
    · exact (clausalValid_iff _).1 h₁ v
        (sat_rawClausalSplitLeft_of_sat hv ((literal_eval_eq_false_iff v l).1 hval))
    · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
      have hne : v l.negate.1 = !l.negate.2 := by
        simpa [Std.Sat.Literal.negate] using heq
      exact (clausalValid_iff _).1 h₂ v (sat_rawClausalSplitLeft_of_sat (l := l.negate) hv hne)

/-- Normal-form left split using Footnote 6 simultaneous literal removal (`main.tex:533-549`). -/
def NormalForm.rawSplitLeft (G : NormalForm V) (l : Literal V) : NormalForm V where
  lhs := rawClausalSplitLeft G.lhs l
  rhs := ((G.rhs.filter fun T => l.negate ∈ T).image (·.erase l.negate)) ∪
    (G.rhs.filter fun T => l ∉ T ∧ l.negate ∉ T)

/-- Normal-form right split using Footnote 6 simultaneous literal removal (`main.tex:533-549`). -/
def NormalForm.rawSplitRight (G : NormalForm V) (l : Literal V) : NormalForm V :=
  G.rawSplitLeft l.negate

/-- Membership in `(G.rawSplitLeft l).rhs`. -/
theorem NormalForm.mem_rhs_rawSplitLeft {G : NormalForm V} {l : Literal V}
    {T : Finset (Literal V)} :
    T ∈ (G.rawSplitLeft l).rhs ↔
      (∃ S ∈ G.rhs, l.negate ∈ S ∧ S.erase l.negate = T) ∨
        (T ∈ G.rhs ∧ l ∉ T ∧ l.negate ∉ T) := by
  simp [NormalForm.rawSplitLeft, and_assoc]

/-- Membership in `(G.rawSplitRight l).rhs`. -/
theorem NormalForm.mem_rhs_rawSplitRight {G : NormalForm V} {l : Literal V}
    {T : Finset (Literal V)} :
    T ∈ (G.rawSplitRight l).rhs ↔
      (∃ S ∈ G.rhs, l ∈ S ∧ S.erase l = T) ∨
        (T ∈ G.rhs ∧ l.negate ∉ T ∧ l ∉ T) := by
  simpa [NormalForm.rawSplitRight, negate_negate] using
    (NormalForm.mem_rhs_rawSplitLeft (G := G) (l := l.negate) (T := T))

/-- Left component of `G.rawSplitLeft l`. -/
@[simp]
theorem NormalForm.lhs_rawSplitLeft (G : NormalForm V) (l : Literal V) :
    (G.rawSplitLeft l).lhs = rawClausalSplitLeft G.lhs l := by rfl

/-- Left component of `G.rawSplitRight l`. -/
@[simp]
theorem NormalForm.lhs_rawSplitRight (G : NormalForm V) (l : Literal V) :
    (G.rawSplitRight l).lhs = rawClausalSplitLeft G.lhs l.negate := by rfl

/-- `rawClausalSplitLeft` distributes over union. -/
theorem rawClausalSplitLeft_union (Z₁ Z₂ : ClauseSet V) (l : Literal V) :
    rawClausalSplitLeft (Z₁ ∪ Z₂) l =
      rawClausalSplitLeft Z₁ l ∪ rawClausalSplitLeft Z₂ l := by
  ext C
  simp only [mem_rawClausalSplitLeft, Finset.mem_union]
  constructor
  · rintro (⟨D, hD | hD, hlD, rfl⟩ | ⟨hC | hC, hl, hn⟩)
    · exact Or.inl (Or.inl ⟨D, hD, hlD, rfl⟩)
    · exact Or.inr (Or.inl ⟨D, hD, hlD, rfl⟩)
    · exact Or.inl (Or.inr ⟨hC, hl, hn⟩)
    · exact Or.inr (Or.inr ⟨hC, hl, hn⟩)
  · rintro ((⟨D, hD, hlD, rfl⟩ | ⟨hC, hl, hn⟩) | (⟨D, hD, hlD, rfl⟩ | ⟨hC, hl, hn⟩))
    · exact Or.inl ⟨D, Or.inl hD, hlD, rfl⟩
    · exact Or.inr ⟨Or.inl hC, hl, hn⟩
    · exact Or.inl ⟨D, Or.inr hD, hlD, rfl⟩
    · exact Or.inr ⟨Or.inr hC, hl, hn⟩

/-- Normal-form simultaneous removal corresponds directly to clausal simultaneous removal. -/
theorem NormalForm.toClausal_rawSplitLeft (G : NormalForm V) (l : Literal V) :
    (G.rawSplitLeft l).toClausal = rawClausalSplitLeft G.toClausal l := by
  rw [NormalForm.toClausal_eq, NormalForm.toClausal_eq, NormalForm.lhs_rawSplitLeft,
    rawClausalSplitLeft_union]
  congr 1
  ext C
  simp only [mem_complementSet, NormalForm.mem_rhs_rawSplitLeft, mem_rawClausalSplitLeft]
  constructor
  · rintro (⟨S, hS, hnegS, hC⟩ | ⟨hC, hlC, hnegC⟩)
    · left
      refine ⟨complementClause S, by simpa using hS, ?_, ?_⟩
      · simpa [mem_complementClause, negate_negate] using hnegS
      · rw [← complementClause_involutive C, ← hC, complementClause_erase, negate_negate]
    · right
      refine ⟨hC, ?_, ?_⟩
      · simpa [mem_complementClause] using hnegC
      · simpa [mem_complementClause, negate_negate] using hlC
  · rintro (⟨D, hD, hlD, rfl⟩ | ⟨hC, hlC, hnegC⟩)
    · left
      refine ⟨complementClause D, hD, ?_, ?_⟩
      · simpa [mem_complementClause, negate_negate] using hlD
      · rw [complementClause_erase]
    · right
      refine ⟨hC, ?_, ?_⟩
      · simpa [mem_complementClause, negate_negate] using hnegC
      · simpa [mem_complementClause] using hlC

/-- Normal-form simultaneous right removal corresponds to clausal simultaneous right removal. -/
theorem NormalForm.toClausal_rawSplitRight (G : NormalForm V) (l : Literal V) :
    (G.rawSplitRight l).toClausal = rawClausalSplitRight G.toClausal l :=
  G.toClausal_rawSplitLeft l.negate

/-- **Property ($\ddag$) for Footnote 6 simultaneous removal**. -/
theorem normalFormValid_iff_rawSplit (G : NormalForm V) (l : Literal V) :
    G.Valid ↔ (G.rawSplitLeft l).Valid ∧ (G.rawSplitRight l).Valid := by
  rw [NormalForm.valid_iff_clausalValid, NormalForm.valid_iff_clausalValid,
    NormalForm.valid_iff_clausalValid, NormalForm.toClausal_rawSplitLeft,
    NormalForm.toClausal_rawSplitRight]
  exact rawClausalValid_iff_split G.toClausal l

/-- Satisfaction of `(G.rawSplitLeft l).rhs` with `l` false implies satisfaction of `G.rhs`. -/
theorem NormalForm.dnfSetSat_of_rawSplitLeft {G : NormalForm V} {l : Literal V} {v : V → Bool}
    (h : DNFSetSat (G.rawSplitLeft l).rhs v) (hl : v l.1 = !l.2) : DNFSetSat G.rhs v := by
  obtain ⟨T, hT, hvT⟩ := (dnfSetSat_iff _ _).1 h
  rcases NormalForm.mem_rhs_rawSplitLeft.1 hT with ⟨S, hS, _, rfl⟩ | ⟨hTG, _, _⟩
  · refine (dnfSetSat_iff _ _).2 ⟨S, hS, (termSetSat_iff _ _).2 fun k hkS => ?_⟩
    by_cases hk : k = l.negate
    · subst hk
      simpa [Std.Sat.Literal.negate] using hl
    · exact (termSetSat_iff _ _).1 hvT k (Finset.mem_erase.2 ⟨hk, hkS⟩)
  · exact (dnfSetSat_iff _ _).2 ⟨T, hTG, hvT⟩

/-- Satisfaction of `(G.rawSplitRight l).rhs` with `l` true implies satisfaction of `G.rhs`. -/
theorem NormalForm.dnfSetSat_of_rawSplitRight {G : NormalForm V} {l : Literal V} {v : V → Bool}
    (h : DNFSetSat (G.rawSplitRight l).rhs v) (hl : v l.1 = l.2) : DNFSetSat G.rhs v :=
  NormalForm.dnfSetSat_of_rawSplitLeft (l := l.negate) h
    (by simpa [Std.Sat.Literal.negate] using hl)

/-- Variables of `(G.rawSplitLeft l).rhs` are contained in those of `G.rhs`. -/
theorem NormalForm.rhs_vars_rawSplitLeft_subset (G : NormalForm V) (l : Literal V) :
    clauseSetVars (G.rawSplitLeft l).rhs ⊆ clauseSetVars G.rhs := by
  intro x hx
  obtain ⟨T, hT, b, hb⟩ := mem_clauseSetVars.1 hx
  rcases NormalForm.mem_rhs_rawSplitLeft.1 hT with ⟨S, hS, _, rfl⟩ | ⟨hTG, _, _⟩
  · exact mem_clauseSetVars.2 ⟨S, hS, b, Finset.mem_of_mem_erase hb⟩
  · exact mem_clauseSetVars.2 ⟨T, hTG, b, hb⟩

/-- If `l.1` does not occur in `G.lhs`, then `(G.rawSplitLeft l).lhs = G.lhs`. -/
theorem NormalForm.lhs_rawSplitLeft_eq_of_not_mem {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.lhs) : (G.rawSplitLeft l).lhs = G.lhs := by
  ext C
  simp only [NormalForm.lhs_rawSplitLeft, mem_rawClausalSplitLeft]
  constructor
  · rintro (⟨D, hD, hlD, _⟩ | ⟨hC, _, _⟩)
    · exact (h (mem_clauseSetVars.2 ⟨D, hD, l.2, hlD⟩)).elim
    · exact hC
  · intro hC
    exact Or.inr ⟨hC, fun hl => h (mem_clauseSetVars.2 ⟨C, hC, l.2, hl⟩),
      fun hn => h (mem_clauseSetVars.2 ⟨C, hC, l.negate.2, hn⟩)⟩

/-- If `l.1` does not occur in `G.rhs`, then `(G.rawSplitLeft l).rhs = G.rhs`. -/
theorem NormalForm.rhs_rawSplitLeft_eq_of_not_mem {G : NormalForm V} {l : Literal V}
    (h : l.1 ∉ clauseSetVars G.rhs) : (G.rawSplitLeft l).rhs = G.rhs := by
  ext T
  simp only [NormalForm.mem_rhs_rawSplitLeft]
  constructor
  · rintro (⟨S, hS, hnS, _⟩ | ⟨hT, _, _⟩)
    · exact (h (mem_clauseSetVars.2 ⟨S, hS, l.negate.2, hnS⟩)).elim
    · exact hT
  · intro hT
    exact Or.inr ⟨hT, fun hl => h (mem_clauseSetVars.2 ⟨T, hT, l.2, hl⟩),
      fun hn => h (mem_clauseSetVars.2 ⟨T, hT, l.negate.2, hn⟩)⟩

/-- **Soundness of interpolant combination under Footnote 6 simultaneous removal**
(`main.tex:533-549`): if `I₁` interpolates `G.rawSplitLeft l` and `I₂` interpolates
`G.rawSplitRight l`, then `combineInterpolant G l I₁ I₂` interpolates `G`. -/
theorem isNormalFormInterpolant_combine_raw {G : NormalForm V} {l : Literal V}
    {I₁ I₂ : Proposition V}
    (h₁ : IsNormalFormInterpolant (G.rawSplitLeft l) I₁)
    (h₂ : IsNormalFormInterpolant (G.rawSplitRight l) I₂) :
    IsNormalFormInterpolant G (combineInterpolant G l I₁ I₂) := by
  obtain ⟨hL₁, hR₁, hV₁⟩ := (isNormalFormInterpolant_iff _ _).1 h₁
  obtain ⟨hL₂, hR₂, hV₂⟩ := (isNormalFormInterpolant_iff _ _).1 h₂
  have hV₁' : propVarSet I₁ ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs := by
    intro x hx
    obtain ⟨hxL, hxR⟩ := hV₁ hx
    rw [← coe_clauseSetVars] at hxL hxR
    rw [Set.mem_inter_iff, ← coe_clauseSetVars, ← coe_clauseSetVars]
    exact ⟨Finset.mem_coe.2 (clauseSetVars_rawClausalSplitLeft_subset G.lhs l
        (Finset.mem_coe.1 hxL)),
      Finset.mem_coe.2 (G.rhs_vars_rawSplitLeft_subset l (Finset.mem_coe.1 hxR))⟩
  have hV₂' : propVarSet I₂ ⊆ clauseSetVarSet G.lhs ∩ clauseSetVarSet G.rhs := by
    intro x hx
    obtain ⟨hxL, hxR⟩ := hV₂ hx
    rw [← coe_clauseSetVars] at hxL hxR
    rw [Set.mem_inter_iff, ← coe_clauseSetVars, ← coe_clauseSetVars]
    exact ⟨Finset.mem_coe.2 (clauseSetVars_rawClausalSplitLeft_subset G.lhs l.negate
        (Finset.mem_coe.1 hxL)),
      Finset.mem_coe.2 (G.rhs_vars_rawSplitLeft_subset l.negate (Finset.mem_coe.1 hxR))⟩
  rw [isNormalFormInterpolant_iff]
  by_cases hR : l.1 ∈ clauseSetVars G.rhs
  · by_cases hL : l.1 ∈ clauseSetVars G.lhs
    · rw [combineInterpolant_of_mem_both hL hR]
      refine ⟨?_, ?_, ?_⟩
      · intro v hvX
        simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, eval_literalToProp,
          Literal.eval_negate, Bool.and_eq_true, Bool.or_eq_true]
        cases hval : Literal.eval v l
        · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
          have hsat : (G.rawSplitLeft l).lhs.Sat v := by
            rw [NormalForm.lhs_rawSplitLeft]
            exact sat_rawClausalSplitLeft_of_sat hvX hne
          exact ⟨Or.inr (hL₁ v hsat), Or.inl rfl⟩
        · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
          have hne : v l.negate.1 = !l.negate.2 := by
            simpa [Std.Sat.Literal.negate] using heq
          have hsat : (G.rawSplitRight l).lhs.Sat v := by
            rw [NormalForm.lhs_rawSplitRight]
            exact sat_rawClausalSplitLeft_of_sat hvX hne
          exact ⟨Or.inl rfl, Or.inr (hL₂ v hsat)⟩
      · intro v hvI
        simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, eval_literalToProp,
          Literal.eval_negate, Bool.and_eq_true, Bool.or_eq_true] at hvI
        obtain ⟨hleft, hright⟩ := hvI
        cases hval : Literal.eval v l
        · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
          exact G.dnfSetSat_of_rawSplitLeft (hR₁ v (by simpa [hval] using hleft)) hne
        · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
          exact G.dnfSetSat_of_rawSplitRight (hR₂ v (by simpa [hval] using hright)) heq
      · intro x hx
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
    · rw [combineInterpolant_of_not_mem_lhs hR hL]
      have hX₁ : (G.rawSplitLeft l).lhs = G.lhs := NormalForm.lhs_rawSplitLeft_eq_of_not_mem hL
      have hX₂ : (G.rawSplitRight l).lhs = G.lhs :=
        NormalForm.lhs_rawSplitLeft_eq_of_not_mem (l := l.negate) hL
      refine ⟨?_, ?_, ?_⟩
      · intro v hvX
        simp only [Proposition.eval_and_bool, Bool.and_eq_true]
        exact ⟨hL₁ v (hX₁.symm ▸ hvX), hL₂ v (hX₂.symm ▸ hvX)⟩
      · intro v hvI
        simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hvI
        cases hval : Literal.eval v l
        · exact G.dnfSetSat_of_rawSplitLeft (hR₁ v hvI.1) ((literal_eval_eq_false_iff v l).1 hval)
        · exact G.dnfSetSat_of_rawSplitRight (hR₂ v hvI.2) ((Literal.eval_eq_true_iff v l).1 hval)
      · simp only [propVarSet_and]
        exact Set.union_subset hV₁' hV₂'
  · rw [combineInterpolant_of_not_mem_rhs hR]
    have hY₁ : (G.rawSplitLeft l).rhs = G.rhs := NormalForm.rhs_rawSplitLeft_eq_of_not_mem hR
    have hY₂ : (G.rawSplitRight l).rhs = G.rhs :=
      NormalForm.rhs_rawSplitLeft_eq_of_not_mem (l := l.negate) hR
    refine ⟨?_, ?_, ?_⟩
    · intro v hvX
      simp only [Proposition.eval_or_bool, Bool.or_eq_true]
      cases hval : Literal.eval v l
      · have hne : v l.1 = !l.2 := (literal_eval_eq_false_iff v l).1 hval
        have hsat : (G.rawSplitLeft l).lhs.Sat v := by
          rw [NormalForm.lhs_rawSplitLeft]
          exact sat_rawClausalSplitLeft_of_sat hvX hne
        exact Or.inl (hL₁ v hsat)
      · have heq : v l.1 = l.2 := (Literal.eval_eq_true_iff v l).1 hval
        have hne : v l.negate.1 = !l.negate.2 := by
          simpa [Std.Sat.Literal.negate] using heq
        have hsat : (G.rawSplitRight l).lhs.Sat v := by
          rw [NormalForm.lhs_rawSplitRight]
          exact sat_rawClausalSplitLeft_of_sat hvX hne
        exact Or.inr (hL₂ v hsat)
    · intro v hvI
      simp only [Proposition.eval_or_bool, Bool.or_eq_true] at hvI
      rcases hvI with hI₁ | hI₂
      · exact hY₁ ▸ hR₁ v hI₁
      · exact hY₂ ▸ hR₂ v hI₂
    · simp only [propVarSet_or]
      exact Set.union_subset hV₁' hV₂'

end SimultaneousRemoval

end Papers.arxiv_2603_15876
