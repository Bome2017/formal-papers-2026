module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Rucy Carneiro Alves de Lima, Victor
   Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske, "Towards Datalog on Quantum
   Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising
   Models", arXiv:2608.04645, https://arxiv.org/abs/2608.04645. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import Papers.arxiv_2608_04645.Grounding

/-!
# Stage 3: Ground Program to Min-Ones SAT CNF (`C3 : P^gnd → CNF`)

Formalizes Stage 3 of the compiler from Section 3.3 and Appendix A of `arXiv:2608.04645`, reusing
`Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.ClauseSet`, and `Cslib.Logic.PL.ClauseSet.Sat`
from `CslibFrontier.Logics.Propositional.ClauseSet.Basic`.

## Main definitions

* `Literal`, `Clause`, `CNF`: propositional literals, clauses, and CNF formulas over ground atoms
  (reusing `Cslib.Logic.PL.Literal` and `Cslib.Logic.PL.ClauseSet`).
* `interpAssign`, `clauseSat`, `Sat`, `IsMinOnes`: clause/CNF satisfaction and unique
  Min-Ones SAT optimality.
* `C3.ruleToClause`, `C3.run`, `C3.posAtoms`, `C3.negAtoms`: Horn-clause translation and polarity
  decomposition.

## Main results

* `C3.sat`: Lemma 3, satisfaction half.
* `C3.minOnes`: Lemma 3, unique Min-Ones optimality.
* `C3.sat_edb`, `C3.minOnes_edb`: explicit-EDB companions.
-/

public section

namespace Papers.arxiv_2608_04645

universe u v w

/-- A propositional literal over ground atoms (reusing `Cslib.Logic.PL.Literal`). -/
abbrev Literal (S : Signature.{u, v, w}) := Cslib.Logic.PL.Literal (GroundAtom S)

/-- A propositional clause is a finite set of literals. -/
abbrev Clause (S : Signature.{u, v, w}) := Finset (Literal S)

/-- A propositional CNF formula over ground atoms (reusing `Cslib.Logic.PL.ClauseSet`). -/
abbrev CNF (S : Signature.{u, v, w}) := Cslib.Logic.PL.ClauseSet (GroundAtom S)

/-- Boolean truth assignment corresponding to a Herbrand interpretation `I`. -/
def interpAssign {S : Signature.{u, v, w}}
    (I : Interpretation S) : GroundAtom S → Bool :=
  fun g ↦ decide (g ∈ I)

/-- Evaluation of `interpAssign I` on an atom. -/
@[simp]
theorem interpAssign_apply {S : Signature.{u, v, w}}
    (I : Interpretation S) (g : GroundAtom S) :
    interpAssign I g = decide (g ∈ I) := by
  rfl

/-- Clause-level satisfaction under interpretation `I`. -/
def clauseSat {S : Signature.{u, v, w}}
    (I : Interpretation S) (c : Clause S) : Prop :=
  ∃ l ∈ c, interpAssign I l.1 = l.2

/-- Characterization of `clauseSat`. -/
theorem clauseSat_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (c : Clause S) :
    clauseSat I c ↔ ∃ l ∈ c, interpAssign I l.1 = l.2 :=
  Iff.rfl

/-- CNF satisfaction under interpretation `I`, delegating to `Cslib.Logic.PL.ClauseSet.Sat`. -/
def Sat {S : Signature.{u, v, w}}
    (I : Interpretation S) (φ : CNF S) : Prop :=
  φ.Sat (interpAssign I)

/-- Characterization of `Sat` in terms of `clauseSat`. -/
theorem sat_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (φ : CNF S) :
    Sat I φ ↔ ∀ c ∈ φ, clauseSat I c :=
  Iff.rfl

/-- `I` is the unique Min-Ones SAT solution of `φ`: it satisfies `φ` and has strictly smaller
cardinality than every other satisfying interpretation. -/
def IsMinOnes {S : Signature.{u, v, w}}
    (φ : CNF S) (I : Interpretation S) : Prop :=
  Sat I φ ∧ ∀ J : Interpretation S, Sat J φ → J ≠ I → I.card < J.card

/-- Characterization of `IsMinOnes`. -/
theorem isMinOnes_iff {S : Signature.{u, v, w}}
    (φ : CNF S) (I : Interpretation S) :
    IsMinOnes φ I ↔ Sat I φ ∧ ∀ J : Interpretation S, Sat J φ → J ≠ I → I.card < J.card :=
  Iff.rfl

namespace C3

/-- Positive-polarity atoms of a clause `c`. -/
def posAtoms {S : Signature.{u, v, w}}
    (c : Clause S) : Interpretation S :=
  (c.filter fun l ↦ l.2 = true).image Prod.fst

/-- Negative-polarity atoms of a clause `c`. -/
def negAtoms {S : Signature.{u, v, w}}
    (c : Clause S) : Interpretation S :=
  (c.filter fun l ↦ l.2 = false).image Prod.fst

/-- Translate a ground binary rule `h ← b₁, ..., b_k` into the Horn clause
`¬b₁ ∨ ⋯ ∨ ¬b_k ∨ h`. -/
def ruleToClause {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) : Clause S :=
  insert (gr.head, true) (gr.body.image fun b ↦ (b, false))

/-- Positive atoms of `ruleToClause gr` are precisely `{gr.head}`. -/
@[simp]
theorem posAtoms_ruleToClause {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) :
    posAtoms (ruleToClause gr) = {gr.head} := by
  ext g
  simp only [posAtoms, ruleToClause, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩
    rcases hmem with h1 | h2
    · exact (Prod.mk.inj h1).1
    · obtain ⟨x, _, hx⟩ := h2
      cases (Prod.mk.inj hx).2
  · rintro rfl
    exact ⟨gr.head, true, ⟨Or.inl rfl, rfl⟩, rfl⟩

/-- Negative atoms of `ruleToClause gr` are precisely `gr.body`. -/
@[simp]
theorem negAtoms_ruleToClause {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) :
    negAtoms (ruleToClause gr) = gr.body := by
  ext g
  simp only [negAtoms, ruleToClause, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩
    rcases hmem with h1 | h2
    · cases (Prod.mk.inj h1).2
    · obtain ⟨x, hx, heq⟩ := h2
      rcases Prod.mk.inj heq with ⟨rfl, _⟩
      exact hx
  · intro hg
    exact ⟨g, false, ⟨Or.inr ⟨g, hg, rfl⟩, rfl⟩, rfl⟩

/-- Every clause produced by `ruleToClause` has at most two negative literals. -/
theorem card_negAtoms_ruleToClause_le {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) :
    (negAtoms (ruleToClause gr)).card ≤ 2 := by
  rw [negAtoms_ruleToClause]
  exact gr.card_body_le

/-- Clause satisfaction for `ruleToClause gr` coincides with ground rule satisfaction. -/
theorem clauseSat_ruleToClause_iff {S : Signature.{u, v, w}}
    (I : Interpretation S) (gr : GroundBinaryRule S) :
    clauseSat I (ruleToClause gr) ↔ gr.Satisfies I := by
  rw [clauseSat_iff, GroundBinaryRule.satisfies_iff]
  simp only [ruleToClause, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, hval⟩ hbody
    rcases hl with rfl | ⟨b, hb, rfl⟩
    · simpa using hval
    · have hbI : b ∈ I := hbody b hb
      simp [hbI] at hval
  · intro h
    by_cases hbody : ∀ b ∈ gr.body, b ∈ I
    · exact ⟨(gr.head, true), Or.inl rfl, by simpa using h hbody⟩
    · push Not at hbody
      obtain ⟨b, hb, hbNot⟩ := hbody
      exact ⟨(b, false), Or.inr ⟨b, hb, rfl⟩, by simp [hbNot]⟩

/-- Stage 3 compiler `C3.run`: maps a ground binary program to its Horn CNF formula. -/
def run {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) : CNF S :=
  P.image ruleToClause

/-- Stage 3 on an empty program produces the empty CNF. -/
@[simp]
theorem run_empty {S : Signature.{u, v, w}}
 :
    run (∅ : GroundBinaryProgram S) = ∅ := by
  simp [run]

/-- Stage 3 on a singleton program produces the singleton CNF `{ruleToClause gr}`. -/
@[simp]
theorem run_singleton {S : Signature.{u, v, w}}
 (gr : GroundBinaryRule S) :
    run ({gr} : GroundBinaryProgram S) = {ruleToClause gr} := by
  simp [run]

/-- Stage 3 distributes over rule insertion. -/
@[simp]
theorem run_insert {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) (P : GroundBinaryProgram S) :
    run (insert gr P) = insert (ruleToClause gr) (run P) := by
  simp [run]

/-- Membership in `C3.run P`. -/
theorem mem_run_iff {S : Signature.{u, v, w}}
    {P : GroundBinaryProgram S} {c : Clause S} :
    c ∈ run P ↔ ∃ gr ∈ P, ruleToClause gr = c :=
  Finset.mem_image

/-- Lemma 3, satisfaction half:
the satisfying interpretations of `C3.run P` are exactly the models of `P` (at empty EDB). -/
theorem sat {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (I : Interpretation S) :
    Sat I (run P) ↔ IsModel (GroundBinaryProgram.toProgram P) ∅ I := by
  rw [sat_iff, GroundBinaryProgram.isModel_toProgram_iff]
  constructor
  · intro h
    refine ⟨Finset.empty_subset I, fun gr hgr ↦ ?_⟩
    exact (clauseSat_ruleToClause_iff I gr).1 (h (ruleToClause gr) (mem_run_iff.2 ⟨gr, hgr, rfl⟩))
  · rintro ⟨_, hP⟩ c hc
    obtain ⟨gr, hgr, rfl⟩ := mem_run_iff.1 hc
    exact (clauseSat_ruleToClause_iff I gr).2 (hP gr hgr)

/-- Lemma 3, minimality half:
the minimal Herbrand model of `P` is the unique Min-Ones SAT solution of `C3.run P`. -/
theorem minOnes {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) :
    IsMinOnes (run P) (minimalModel (GroundBinaryProgram.toProgram P) ∅) := by
  rw [isMinOnes_iff]
  refine ⟨(sat P _).2 (isModel_minimalModel _ ∅), ?_⟩
  intro J hJ hne
  have hsub : minimalModel (GroundBinaryProgram.toProgram P) ∅ ⊆ J :=
    minimalModel_subset_of_isModel ((sat P J).1 hJ)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩)

/-- Explicit-EDB Stage 3 translation: conjoins `C3.run P` with unit clauses for `D`. -/
def runWithEDB {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (D : Interpretation S) : CNF S :=
  run P ∪ D.image fun d ↦ {(d, true)}

/-- Explicit-EDB satisfaction half of Lemma 3. -/
theorem sat_edb {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (D I : Interpretation S) :
    Sat I (runWithEDB P D) ↔ IsModel (GroundBinaryProgram.toProgram P) D I := by
  rw [sat_iff, GroundBinaryProgram.isModel_toProgram_iff]
  constructor
  · intro h
    refine ⟨fun d hd ↦ ?_, fun gr hgr ↦ ?_⟩
    · have hunit := h {(d, true)}
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))
      obtain ⟨l, hl, hval⟩ := (clauseSat_iff I _).1 hunit
      rw [Finset.mem_singleton] at hl
      subst hl
      simpa using hval
    · exact (clauseSat_ruleToClause_iff I gr).1
        (h (ruleToClause gr) (Finset.mem_union_left _ (mem_run_iff.2 ⟨gr, hgr, rfl⟩)))
  · rintro ⟨hD, hP⟩ c hc
    rcases Finset.mem_union.1 hc with hcP | hcD
    · obtain ⟨gr, hgr, rfl⟩ := mem_run_iff.1 hcP
      exact (clauseSat_ruleToClause_iff I gr).2 (hP gr hgr)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hcD
      exact (clauseSat_iff I _).2 ⟨(d, true), Finset.mem_singleton_self _, by simpa using hD hd⟩

/-- Explicit-EDB minimality half of Lemma 3. -/
theorem minOnes_edb {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (D : Interpretation S) :
    IsMinOnes (runWithEDB P D) (minimalModel (GroundBinaryProgram.toProgram P) D) := by
  rw [isMinOnes_iff]
  refine ⟨(sat_edb P D _).2 (isModel_minimalModel _ D), ?_⟩
  intro J hJ hne
  have hsub : minimalModel (GroundBinaryProgram.toProgram P) D ⊆ J :=
    minimalModel_subset_of_isModel ((sat_edb P D J).1 hJ)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩)

end C3

end Papers.arxiv_2608_04645
