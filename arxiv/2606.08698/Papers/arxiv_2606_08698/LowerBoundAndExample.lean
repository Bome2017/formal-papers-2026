module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Quotient Admission Algorithms
   for Witness-Supported Graph Windows", arXiv:2606.08698, https://arxiv.org/abs/2606.08698.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08698.Algorithms
public import Papers.arxiv_2606_08698.Atoms
public import Papers.arxiv_2606_08698.ComplexityHashing
public import Papers.arxiv_2606_08698.ComplexitySorting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Magnitude-Only Indistinguishability Lower Bound and Section 8 Finite Example

This module formalizes Sections 7 and 8 of Yushan Li, "Quotient Admission Algorithms for
Witness-Supported Graph Windows" (`arXiv:2606.08698`):

## Main results

- `magnitude_only_oracle_lower_bound` (`thm:magnitude-lower`): if a residual-magnitude map `μ`
  collapses an atom `A` satisfying the residual label and guard with an atom `B` failing the
  residual label or guard, then no magnitude-only evaluator agrees with the maximal quotient
  admission map on `A ∪ B`.
- `support_compat_not_recoverable_after_collapse` (Section 7 Corollary): after magnitude
  collapse of two atoms differing in support compatibility and residual admissibility, residual
  admission is neither matched by a magnitude-only evaluator nor `σ(μ)`-identifiable.
- `collapseWitness_satisfies_lower_bound`: unconditional non-degenerate witness inhabiting all
  hypotheses of `thm:magnitude-lower` and its corollary.
- `exampleInput` and `exampleInput_table_decisions` (Section 8, Table 1): full formalization
  of the 7-row, 5-atom finite example (including concrete `GraphWindowRow` and
  `WitnessHypergraph` realizations), verifying guard measurability, the 5 atoms, `2^5 = 32`
  identifiable classes, the `{d, e} ↦ L` and `{u, v} ↦ block` atoms, and all quotient decisions
  produced by `BuildAtoms` and `QuotientAdmission`.
-/

public section

namespace Papers.arxiv_2606_08698

section Section7LowerBound

/-- **Theorem (Magnitude-only oracle lower bound, `thm:magnitude-lower`).**
Suppose atoms `A, B ∈ P_e` and `m₀ ∈ M` satisfy `μ(r) = m₀` for every `r ∈ A ∪ B`, where `A` has
projected residual label `PLab(A) = {R}` and satisfies the residual guard `adm_res(A) = 1`,
`κ(A) = 1`, while `B` fails either `PLab(B) = {R}` or the residual guard. Then no magnitude-only
evaluator `g ∘ μ` agrees with a maximal feasible quotient admission map `F` on `A ∪ B`. -/
theorem magnitude_only_oracle_lower_bound {R E V M : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V}
    {F : EvidenceAtom I.evidence → AdmissionDecision}
    (hF : I.IsMaximalFeasible F)
    (μ : R → M) (A B : EvidenceAtom I.evidence) (m₀ : M)
    (hμ : ∀ r, r ∈ (A : Set R) ∪ (B : Set R) → μ r = m₀)
    (hA_label : I.atomProjLabels A = {.res})
    (hA_guard : ∀ r ∈ (A : Set R), I.resAdm r = true ∧ I.resCompat r = true)
    (hB : ¬ (I.atomProjLabels B = {.res} ∧
      ∀ r ∈ (B : Set R), I.resAdm r = true ∧ I.resCompat r = true)) :
    ∀ D : R → AdmissionDecision, IsMagnitudeOnlyEvaluator μ D →
      ¬ ∀ r ∈ (A : Set R) ∪ (B : Set R), D r = F (quotientMap I.evidence r) := by
  intro D hD hagree
  rcases isMagnitudeOnlyEvaluator_iff.mp hD with ⟨g, rfl⟩
  rcases A.nonempty with ⟨rA, hrA⟩
  rcases B.nonempty with ⟨rB, hrB⟩
  have hFA : F A = .res := hF.res_of_guard A hA_label hA_guard
  have hFB_ne : F B ≠ .res := fun hFB ↦ hB (hF.res_guard B hFB)
  have h1 : g m₀ = .res := by
    have hμA : μ rA = m₀ := hμ rA (Or.inl hrA)
    have hagA : g (μ rA) = F (quotientMap I.evidence rA) := hagree rA (Or.inl hrA)
    rw [hμA, quotientMap_eq_of_mem hrA, hFA] at hagA
    exact hagA
  have h2 : g m₀ = F B := by
    have hμB : μ rB = m₀ := hμ rB (Or.inr hrB)
    have hagB : g (μ rB) = F (quotientMap I.evidence rB) := hagree rB (Or.inr hrB)
    rw [hμB, quotientMap_eq_of_mem hrB] at hagB
    exact hagB
  exact hFB_ne (h2.symm.trans h1)

/-- **Corollary (Support compatibility cannot be recovered after collapse, Section 7).**
If residual magnitudes collapse two atoms `A, B ∈ P_e` where `A` has projected residual label
and satisfies `κ` and `adm_res` while `B` fails `κ` or `adm_res`, then:
1. no magnitude-only evaluator agrees with the maximal quotient admission map `F` on `A ∪ B`;
2. the residual-admission class `{r : R | F (q_e r) = R}` is not `σ(μ)`-identifiable. -/
theorem support_compat_not_recoverable_after_collapse {R E V M : Type*} [DecidableEq V]
    {I : QuotientAdmissionInput R E V}
    {F : EvidenceAtom I.evidence → AdmissionDecision}
    (hF : I.IsMaximalFeasible F)
    (μ : R → M) (A B : EvidenceAtom I.evidence) (m₀ : M)
    (hμ : ∀ r, r ∈ (A : Set R) ∪ (B : Set R) → μ r = m₀)
    (hA_label : I.atomProjLabels A = {.res})
    (hA_guard : ∀ r ∈ (A : Set R), I.resAdm r = true ∧ I.resCompat r = true)
    (hB_fail : ∃ r ∈ (B : Set R), I.resCompat r = false ∨ I.resAdm r = false) :
    (∀ D : R → AdmissionDecision, IsMagnitudeOnlyEvaluator μ D →
      ¬ ∀ r ∈ (A : Set R) ∪ (B : Set R), D r = F (quotientMap I.evidence r)) ∧
    ¬ @MeasurableSet R (evidenceSigmaAlgebra μ) {r : R | F (quotientMap I.evidence r) = .res} := by
  have hB : ¬ (I.atomProjLabels B = {.res} ∧
      ∀ r ∈ (B : Set R), I.resAdm r = true ∧ I.resCompat r = true) := by
    rintro ⟨-, hguard⟩
    rcases hB_fail with ⟨r, hr, hfalse | hfalse⟩
    · exact Bool.false_ne_true (hfalse.symm.trans (hguard r hr).2)
    · exact Bool.false_ne_true (hfalse.symm.trans (hguard r hr).1)
  refine ⟨magnitude_only_oracle_lower_bound hF μ A B m₀ hμ hA_label hA_guard hB, ?_⟩
  intro hmeas
  rcases measurableSet_evidenceSigmaAlgebra_iff.mp hmeas with ⟨S, hS⟩
  rcases A.nonempty with ⟨rA, hrA⟩
  rcases B.nonempty with ⟨rB, hrB⟩
  have hFA : F A = .res := hF.res_of_guard A hA_label hA_guard
  have hFB_ne : F B ≠ .res := fun hFB ↦ hB (hF.res_guard B hFB)
  have hrA_mem : rA ∈ μ ⁻¹' S := by
    rw [hS]
    change F (quotientMap I.evidence rA) = .res
    rw [quotientMap_eq_of_mem hrA]
    exact hFA
  have hrB_mem : rB ∈ μ ⁻¹' S := by
    change μ rB ∈ S
    rw [hμ rB (Or.inr hrB), ← hμ rA (Or.inl hrA)]
    exact hrA_mem
  rw [hS] at hrB_mem
  change F (quotientMap I.evidence rB) = .res at hrB_mem
  rw [quotientMap_eq_of_mem hrB] at hrB_mem
  exact hFB_ne hrB_mem

/-- Concrete witness hypergraph with nonempty support (`{1}`) not containing candidate `0`. -/
def supportOnlyHypergraph : WitnessHypergraph (Fin 2) where
  vertices := {0, 1}
  edges := {{1}}
  candidate := 0
  candidate_mem := by simp
  edge_subset := by
    intro W hW
    simp only [Finset.mem_singleton] at hW
    subst hW
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp

/-- Concrete witness hypergraph with nonempty support containing candidate `0`. -/
def participatingHypergraph : WitnessHypergraph (Fin 2) where
  vertices := {0, 1}
  edges := {{0, 1}}
  candidate := 0
  candidate_mem := by simp
  edge_subset := by
    intro W hW
    simp only [Finset.mem_singleton] at hW
    subst hW
    exact Finset.Subset.refl _

/-- Concrete witness hypergraph with empty edge set (`supp = 0`, `part = 0`). -/
def emptySupportHypergraph : WitnessHypergraph (Fin 2) where
  vertices := {0}
  edges := ∅
  candidate := 0
  candidate_mem := by simp
  edge_subset := by
    intro W hW
    simp at hW

/-- Concrete finite instance witnessing joint non-vacuity of `thm:magnitude-lower` and its
corollary: two distinct `R`-labeled atoms share scalar residual magnitude `μ = 24/100` while
differing in support compatibility `κ` and residual admissibility `adm_res`. -/
def collapseWitnessInput : QuotientAdmissionInput Bool (ℚ × Bool × Bool) (Fin 2) where
  evidence b := ((24 : ℚ) / 100, b, b)
  label _ := .res
  hypergraph _ := supportOnlyHypergraph
  certAdm _ := false
  resCompat b := b
  resAdm b := b

/-- Joint non-vacuity witness verifying that `collapseWitnessInput` satisfies all hypotheses of
`thm:magnitude-lower` and `support_compat_not_recoverable_after_collapse`. -/
theorem collapseWitness_satisfies_lower_bound :
    ∃ (recs : List (AtomRecord Bool (ℚ × Bool × Bool))),
      buildAtoms collapseWitnessInput [true, false] = .ok recs ∧
      collapseWitnessInput.IsGuardMeasurable ∧
      let F := quotientAdmissionMap collapseWitnessInput recs
      collapseWitnessInput.IsMaximalFeasible F ∧
      (∀ D : Bool → AdmissionDecision,
        IsMagnitudeOnlyEvaluator (fun b ↦ (collapseWitnessInput.evidence b).1) D →
        ¬ ∀ r ∈ (quotientMap collapseWitnessInput.evidence true : Set Bool) ∪
            (quotientMap collapseWitnessInput.evidence false : Set Bool),
          D r = F (quotientMap collapseWitnessInput.evidence r)) ∧
      ¬ @MeasurableSet Bool (evidenceSigmaAlgebra (fun b ↦ (collapseWitnessInput.evidence b).1))
        {r : Bool | F (quotientMap collapseWitnessInput.evidence r) = .res} := by
  have hcov : ∀ b : Bool, b ∈ ([true, false] : List Bool) := by
    intro b; cases b <;> simp
  have hm : collapseWitnessInput.IsGuardMeasurable := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun _ _ _ ↦ rfl)
    · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun _ _ _ ↦ rfl)
    · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun _ _ _ ↦ rfl)
    · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun _ _ h ↦ congrArg (fun x ↦ x.2.1) h)
    · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun _ _ h ↦ congrArg (fun x ↦ x.2.2) h)
  rcases (buildAtoms_ok_iff_isGuardMeasurable collapseWitnessInput [true, false] hcov).mpr hm
    with ⟨recs, hok⟩
  have hmax : collapseWitnessInput.IsMaximalFeasible
      (quotientAdmissionMap collapseWitnessInput recs) :=
    quotientAdmission_maximal hcov hok
  have hres := support_compat_not_recoverable_after_collapse hmax
    (fun b ↦ (collapseWitnessInput.evidence b).1)
    (quotientMap collapseWitnessInput.evidence true)
    (quotientMap collapseWitnessInput.evidence false)
    ((24 : ℚ) / 100)
    (fun _ _ ↦ rfl)
    (collapseWitnessInput.atomProjLabels_eq_singleton_iff.mpr (fun _ _ ↦ rfl))
    (fun r hr ↦ by
      have heq : collapseWitnessInput.evidence r = collapseWitnessInput.evidence true :=
        mem_quotientMap_iff.mp hr
      have hr_true : r = true := by simpa [collapseWitnessInput] using heq
      subst hr_true
      exact ⟨rfl, rfl⟩)
    ⟨false, mem_quotientMap_self collapseWitnessInput.evidence false, Or.inl rfl⟩
  exact ⟨recs, hok, hm, hmax, hres.1, hres.2⟩

end Section7LowerBound

section Section8FiniteExample

/-- The seven rows `{a, b, c, d, e, u, v}` of the Section 8 finite example (Table 1). -/
inductive ExampleRow : Type
  /-- Row `a` (atom `A₁`, label `C`, decision `C`). -/
  | a
  /-- Row `b` (atom `A₂`, label `R`, decision `R`). -/
  | b
  /-- Row `c` (atom `A₃`, label `D`, decision `L`). -/
  | c
  /-- Row `d` (atom `A₄`, label `D`, decision `L`). -/
  | d
  /-- Row `e` (atom `A₄`, label `L`, decision `L`). -/
  | e
  /-- Row `u` (atom `A₅`, label `C`, decision `block`). -/
  | u
  /-- Row `v` (atom `A₅`, label `R`, decision `block`). -/
  | v
  deriving DecidableEq, Repr

/-- Explicit enumeration of the seven rows in Table 1. -/
@[expose]
def exampleRows : List ExampleRow :=
  [.a, .b, .c, .d, .e, .u, .v]

/-- `Fintype` instance for `ExampleRow`. -/
instance instFintypeExampleRow : Fintype ExampleRow where
  elems := {.a, .b, .c, .d, .e, .u, .v}
  complete x := by cases x <;> decide

/-- Explicit evidence vector type `(μ, supp, part, adm_cert, κ, adm_res)` for Table 1. -/
abbrev ExampleEvidence : Type :=
  ℚ × Bool × Bool × Bool × Bool × Bool

/-- Residual magnitude `μ(r) ∈ ℚ` for each row in Table 1. -/
@[expose]
def exampleResidualMag : ExampleRow → ℚ
  | .a => (8 : ℚ) / 100
  | .b => (24 : ℚ) / 100
  | .c => (31 : ℚ) / 100
  | .d => (19 : ℚ) / 100
  | .e => (19 : ℚ) / 100
  | .u => (11 : ℚ) / 100
  | .v => (11 : ℚ) / 100

/-- Concrete `GraphWindowRow` realization for every row of Table 1. -/
def exampleGraphWindowRow (r : ExampleRow) : GraphWindowRow (Fin 2) (Fin 2) ℚ where
  windowVertices := {0, 1}
  graph := SimpleGraph.fromRel (fun x y : Fin 2 ↦ x ≠ y)
  adj_mem_window := by
    intro u _ _
    fin_cases u <;> simp
  candidate := 0
  witnessPool :=
    match r with
    | .d | .e => ∅
    | .b => {1}
    | .a | .c | .u | .v => {0, 1}
  metadata := exampleResidualMag r

/-- Witness-support hypergraph `H_r` for each row in Table 1, reproducing the exact `(supp, part)`
entries of Table 1. -/
def exampleHypergraph : ExampleRow → WitnessHypergraph (Fin 2)
  | .a => participatingHypergraph
  | .b => supportOnlyHypergraph
  | .c => participatingHypergraph
  | .d => emptySupportHypergraph
  | .e => emptySupportHypergraph
  | .u => participatingHypergraph
  | .v => participatingHypergraph

/-- Semantic labeling `ℓ` of Table 1. -/
@[expose]
def exampleLabel : ExampleRow → SemanticLabel
  | .a => .cert
  | .b => .res
  | .c => .dual
  | .d => .dual
  | .e => .low
  | .u => .cert
  | .v => .res

/-- Certificate admissibility predicate `adm_cert` of Table 1. -/
@[expose]
def exampleCertAdm : ExampleRow → Bool
  | .a => true
  | .b => false
  | .c => true
  | .d => false
  | .e => false
  | .u => true
  | .v => true

/-- Residual support compatibility predicate `κ` of Table 1. -/
@[expose]
def exampleResCompat : ExampleRow → Bool
  | .a => false
  | .b => true
  | .c => true
  | .d => false
  | .e => false
  | .u => true
  | .v => true

/-- Residual admissibility predicate `adm_res` of Table 1. -/
@[expose]
def exampleResAdm : ExampleRow → Bool
  | .a => false
  | .b => true
  | .c => true
  | .d => false
  | .e => false
  | .u => true
  | .v => true

/-- The complete Section 8 quotient admission instance (Table 1). -/
def exampleInput : QuotientAdmissionInput ExampleRow ExampleEvidence (Fin 2) where
  evidence r :=
    (exampleResidualMag r,
      (exampleHypergraph r).supp,
      (exampleHypergraph r).partic,
      exampleCertAdm r,
      exampleResCompat r,
      exampleResAdm r)
  label := exampleLabel
  hypergraph := exampleHypergraph
  certAdm := exampleCertAdm
  resCompat := exampleResCompat
  resAdm := exampleResAdm

private theorem participatingHypergraph_supp : participatingHypergraph.supp = true :=
  participatingHypergraph.supp_eq_true_iff.mpr
    (participatingHypergraph.supportSurface_nonempty_iff.mpr
      ⟨{0, 1}, by simp [participatingHypergraph], 0, by simp⟩)

private theorem participatingHypergraph_partic : participatingHypergraph.partic = true :=
  participatingHypergraph.partic_eq_true_iff.mpr
    (participatingHypergraph.candidateSupportSurface_nonempty_iff.mpr
      ⟨{0, 1}, by simp [participatingHypergraph], by simp [participatingHypergraph]⟩)

private theorem supportOnlyHypergraph_supp : supportOnlyHypergraph.supp = true :=
  supportOnlyHypergraph.supp_eq_true_iff.mpr
    (supportOnlyHypergraph.supportSurface_nonempty_iff.mpr
      ⟨{1}, by simp [supportOnlyHypergraph], 1, by simp⟩)

private theorem supportOnlyHypergraph_partic : supportOnlyHypergraph.partic = false :=
  supportOnlyHypergraph.partic_eq_false_iff.mpr (by
    rw [WitnessHypergraph.candidateSupportSurface_nonempty_iff]
    simp [supportOnlyHypergraph])

private theorem emptySupportHypergraph_supp : emptySupportHypergraph.supp = false :=
  emptySupportHypergraph.supp_eq_false_iff.mpr (by
    rw [WitnessHypergraph.supportSurface_nonempty_iff]
    simp [emptySupportHypergraph])

private theorem emptySupportHypergraph_partic : emptySupportHypergraph.partic = false :=
  emptySupportHypergraph.partic_eq_false_iff.mpr (by
    rw [WitnessHypergraph.candidateSupportSurface_nonempty_iff]
    simp [emptySupportHypergraph])

/-- The hypergraph-derived `(supp, part)` values match Table 1 on all seven rows. -/
theorem exampleInput_supp_partic :
    (exampleInput.supp .a, exampleInput.partic .a) = (true, true) ∧
    (exampleInput.supp .b, exampleInput.partic .b) = (true, false) ∧
    (exampleInput.supp .c, exampleInput.partic .c) = (true, true) ∧
    (exampleInput.supp .d, exampleInput.partic .d) = (false, false) ∧
    (exampleInput.supp .e, exampleInput.partic .e) = (false, false) ∧
    (exampleInput.supp .u, exampleInput.partic .u) = (true, true) ∧
    (exampleInput.supp .v, exampleInput.partic .v) = (true, true) := by
  simp only [QuotientAdmissionInput.supp_eq_hypergraph_supp,
    QuotientAdmissionInput.partic_eq_hypergraph_partic,
    exampleInput, exampleHypergraph,
    participatingHypergraph_supp, participatingHypergraph_partic,
    supportOnlyHypergraph_supp, supportOnlyHypergraph_partic,
    emptySupportHypergraph_supp, emptySupportHypergraph_partic, and_self]

/-- All five guard predicates are `F_adm`-measurable in the Section 8 finite example (joint
non-vacuity witness for `IsGuardMeasurable`). -/
theorem exampleInput_isGuardMeasurable : exampleInput.IsGuardMeasurable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ by
      rw [QuotientAdmissionInput.supp_eq_hypergraph_supp,
        QuotientAdmissionInput.supp_eq_hypergraph_supp]
      simpa [exampleInput] using congrArg (fun x ↦ x.2.1) h)
  · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ by
      rw [QuotientAdmissionInput.partic_eq_hypergraph_partic,
        QuotientAdmissionInput.partic_eq_hypergraph_partic]
      simpa [exampleInput] using congrArg (fun x ↦ x.2.2.1) h)
  · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ by
      simpa [exampleInput] using congrArg (fun x ↦ x.2.2.2.1) h)
  · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ by
      simpa [exampleInput] using congrArg (fun x ↦ x.2.2.2.2.1) h)
  · exact measurable_evidenceSigmaAlgebra_iff.mpr (fun r₁ r₂ h ↦ by
      simpa [exampleInput] using congrArg (fun x ↦ x.2.2.2.2.2) h)

/-- Rows `d` and `e` belong to the same atom `A₄` while carrying different semantic labels
(`D ≠ L`) that project to the same conservative label `L`. -/
theorem exampleInput_atom_d_eq_e :
    quotientMap exampleInput.evidence .d = quotientMap exampleInput.evidence .e ∧
    exampleInput.label .d ≠ exampleInput.label .e ∧
    exampleInput.projLabel .d = exampleInput.projLabel .e := by
  refine ⟨quotientMap_eq_iff.mpr rfl, by decide, rfl⟩

/-- Rows `u` and `v` belong to the same atom `A₅` and carry conflicting projected labels
(`C ≠ R`). -/
theorem exampleInput_atom_u_eq_v :
    quotientMap exampleInput.evidence .u = quotientMap exampleInput.evidence .v ∧
    exampleInput.projLabel .u ≠ exampleInput.projLabel .v := by
  refine ⟨quotientMap_eq_iff.mpr rfl, by decide⟩

/-- The Section 8 finite example has exactly 5 evidence atoms (`A₁, A₂, A₃, A₄, A₅`). -/
theorem exampleInput_natCard_atoms :
    Nat.card (EvidenceAtom exampleInput.evidence) = 5 := by
  let f : Fin 5 → EvidenceAtom exampleInput.evidence
    | 0 => quotientMap exampleInput.evidence .a
    | 1 => quotientMap exampleInput.evidence .b
    | 2 => quotientMap exampleInput.evidence .c
    | 3 => quotientMap exampleInput.evidence .d
    | 4 => quotientMap exampleInput.evidence .u
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, quotientMap_eq_iff] at hij <;>
        try rfl
      all_goals
        exfalso
        have hq := congrArg Prod.fst hij
        norm_num [exampleInput, exampleResidualMag] at hq
    · intro A
      rcases quotientMap_surjective exampleInput.evidence A with ⟨r, rfl⟩
      cases r with
      | a => exact ⟨0, rfl⟩
      | b => exact ⟨1, rfl⟩
      | c => exact ⟨2, rfl⟩
      | d => exact ⟨3, rfl⟩
      | e => exact ⟨3, quotientMap_eq_iff.mpr rfl⟩
      | u => exact ⟨4, rfl⟩
      | v => exact ⟨4, quotientMap_eq_iff.mpr rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- By `cor:count`, the Section 8 finite example has exactly `2^5 = 32` identifiable classes. -/
theorem exampleInput_natCard_identifiable :
    Nat.card (identifiableSubclasses exampleInput.evidence) = 32 := by
  rw [natCard_identifiableSubclasses, exampleInput_natCard_atoms]
  norm_num

/-- Verification of every row of Table 1: `BuildAtoms` succeeds on `exampleInput`, and
`QuotientAdmission` outputs the exact maximal feasible decisions
`a ↦ C`, `b ↦ R`, `c ↦ L`, `d ↦ L`, `e ↦ L`, `u ↦ block`, `v ↦ block`. -/
theorem exampleInput_table_decisions :
    ∃ recs : List (AtomRecord ExampleRow ExampleEvidence),
      buildAtoms exampleInput exampleRows = .ok recs ∧
      let F := quotientAdmissionMap exampleInput recs
      exampleInput.IsMaximalFeasible F ∧
      F (quotientMap exampleInput.evidence .a) = .cert ∧
      F (quotientMap exampleInput.evidence .b) = .res ∧
      F (quotientMap exampleInput.evidence .c) = .low ∧
      F (quotientMap exampleInput.evidence .d) = .low ∧
      F (quotientMap exampleInput.evidence .e) = .low ∧
      F (quotientMap exampleInput.evidence .u) = .block ∧
      F (quotientMap exampleInput.evidence .v) = .block := by
  have hcov : ∀ r : ExampleRow, r ∈ exampleRows := by
    intro r; cases r <;> simp [exampleRows]
  rcases (buildAtoms_ok_iff_isGuardMeasurable exampleInput exampleRows hcov).mpr
    exampleInput_isGuardMeasurable with ⟨recs, hok⟩
  have hmax : exampleInput.IsMaximalFeasible (quotientAdmissionMap exampleInput recs) :=
    quotientAdmission_maximal hcov hok
  have hsupp := exampleInput_supp_partic
  have hA1 : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .a) =
      .cert := by
    refine hmax.cert_of_guard _ ?_ ?_
    · rw [exampleInput.atomProjLabels_eq_singleton_iff]
      intro r hr
      have hev := mem_quotientMap_iff.mp hr
      have hr' : r = .a := by
        cases r <;> try rfl
        all_goals
          exfalso
          have hq := congrArg Prod.fst hev
          norm_num [exampleInput, exampleResidualMag] at hq
      subst hr'; rfl
    · intro r hr
      have hev := mem_quotientMap_iff.mp hr
      have hr' : r = .a := by
        cases r <;> try rfl
        all_goals
          exfalso
          have hq := congrArg Prod.fst hev
          norm_num [exampleInput, exampleResidualMag] at hq
      subst hr'
      exact ⟨rfl, (Prod.mk.inj hsupp.1).1, (Prod.mk.inj hsupp.1).2⟩
  have hA2 : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .b) =
      .res := by
    refine hmax.res_of_guard _ ?_ ?_
    · rw [exampleInput.atomProjLabels_eq_singleton_iff]
      intro r hr
      have hev := mem_quotientMap_iff.mp hr
      have hr' : r = .b := by
        cases r <;> try rfl
        all_goals
          exfalso
          have hq := congrArg Prod.fst hev
          norm_num [exampleInput, exampleResidualMag] at hq
      subst hr'; rfl
    · intro r hr
      have hev := mem_quotientMap_iff.mp hr
      have hr' : r = .b := by
        cases r <;> try rfl
        all_goals
          exfalso
          have hq := congrArg Prod.fst hev
          norm_num [exampleInput, exampleResidualMag] at hq
      subst hr'
      exact ⟨rfl, rfl⟩
  have hA3 : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .c) =
      .low := by
    refine hmax.low_of_proj_low _ ?_
    rw [exampleInput.atomProjLabels_eq_singleton_iff]
    intro r hr
    have hev := mem_quotientMap_iff.mp hr
    have hr' : r = .c := by
      cases r <;> try rfl
      all_goals
        exfalso
        have hq := congrArg Prod.fst hev
        norm_num [exampleInput, exampleResidualMag] at hq
    subst hr'; rfl
  have hA4d : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .d) =
      .low := by
    refine hmax.low_of_proj_low _ ?_
    rw [exampleInput.atomProjLabels_eq_singleton_iff]
    intro r hr
    have hev := mem_quotientMap_iff.mp hr
    cases r with
    | d | e => rfl
    | a | b | c | u | v =>
      exfalso
      have hq := congrArg Prod.fst hev
      norm_num [exampleInput, exampleResidualMag] at hq
  have hA4e : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .e) =
      .low := by
    rw [← exampleInput_atom_d_eq_e.1]
    exact hA4d
  have hA5u : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .u) =
      .block :=
    feasible_eq_block_of_twin_conflict hmax.toIsFeasible (r' := .v) rfl (by decide)
  have hA5v : quotientAdmissionMap exampleInput recs (quotientMap exampleInput.evidence .v) =
      .block := by
    rw [← exampleInput_atom_u_eq_v.1]
    exact hA5u
  exact ⟨recs, hok, hmax, hA1, hA2, hA3, hA4d, hA4e, hA5u, hA5v⟩

end Section8FiniteExample

section ProbeInstantiations

/-- Concrete instantiation of Theorem 1 (`thm:atom-union`) on `exampleInput.evidence`:
the set `{a, d, e}` is `F_adm`-measurable, a union of evidence atoms, and a preimage of a subset
of `Set.range exampleInput.evidence`; `evidenceSigmaAlgebra` equals `generateFrom`; and
`exampleResidualMag` factors uniquely through `quotientMap exampleInput.evidence`. -/
theorem probe_theorem1_exampleInput :
    let P : Set ExampleRow := {.a, .d, .e}
    @MeasurableSet ExampleRow (evidenceSigmaAlgebra exampleInput.evidence) P ∧
    (∃ C : Set (Set ExampleRow), C ⊆ evidencePartition exampleInput.evidence ∧ P = ⋃₀ C) ∧
    (evidenceSigmaAlgebra exampleInput.evidence =
      MeasurableSpace.generateFrom (evidencePartition exampleInput.evidence)) ∧
    (∃! fbar : EvidenceAtom exampleInput.evidence → ℚ,
      exampleResidualMag = fbar ∘ quotientMap exampleInput.evidence) := by
  intro P
  have hpre : ∃ S : Set ExampleEvidence,
      S ⊆ Set.range exampleInput.evidence ∧ P = exampleInput.evidence ⁻¹' S := by
    refine ⟨{exampleInput.evidence .a, exampleInput.evidence .d}, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨.a, rfl⟩
      · exact ⟨.d, rfl⟩
    · ext r
      simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
      · intro hr
        cases r with
        | a => exact Or.inl rfl
        | d => exact Or.inr (Or.inl rfl)
        | e => exact Or.inr (Or.inr rfl)
        | b | c | u | v =>
          exfalso
          rcases hr with h | h <;>
            · have hq := congrArg Prod.fst h
              norm_num [exampleInput, exampleResidualMag] at hq
  have hmeas : @MeasurableSet ExampleRow (evidenceSigmaAlgebra exampleInput.evidence) P :=
    ((atom_union_characterization exampleInput.evidence P).out 3 1).mp hpre
  have hunion : ∃ C : Set (Set ExampleRow),
      C ⊆ evidencePartition exampleInput.evidence ∧ P = ⋃₀ C :=
    ((atom_union_characterization exampleInput.evidence P).out 1 2).mp hmeas
  have hgen := evidenceSigmaAlgebra_eq_generateFrom exampleInput.evidence
  have hfac : ∃! fbar : EvidenceAtom exampleInput.evidence → ℚ,
      exampleResidualMag = fbar ∘ quotientMap exampleInput.evidence := by
    refine existsUnique_factor_quotientMap exampleInput.evidence exampleResidualMag ?_
    intro A hA r hr r' hr'
    rcases mem_evidencePartition_iff.mp hA with ⟨v, -, rfl⟩
    have heq : exampleInput.evidence r = exampleInput.evidence r' :=
      (mem_evidenceAtom_iff.mp hr).trans (mem_evidenceAtom_iff.mp hr').symm
    exact congrArg Prod.fst heq
  exact ⟨hmeas, hunion, hgen, hfac⟩

/-- Concrete instantiation of Corollary 1 (`cor:boolean`) on `exampleInput.evidence`:
the identifiable subclass `{a, d, e}` maps under `identifiableSubclassesOrderIso` to the
2-atom set `{q_e(a), q_e(d)}`, and its complement maps to the complementary atom set. -/
theorem probe_corollary1_exampleInput :
    let P : identifiableSubclasses exampleInput.evidence :=
      ⟨{.a, .d, .e}, mem_identifiableSubclasses_iff.mpr (probe_theorem1_exampleInput).1⟩
    identifiableSubclassesOrderIso exampleInput.evidence P =
      {quotientMap exampleInput.evidence .a, quotientMap exampleInput.evidence .d} ∧
    identifiableSubclassesOrderIso exampleInput.evidence Pᶜ =
      ({quotientMap exampleInput.evidence .a, quotientMap exampleInput.evidence .d} :
        Set (EvidenceAtom exampleInput.evidence))ᶜ := by
  intro P
  have hmap : identifiableSubclassesOrderIso exampleInput.evidence P =
      {quotientMap exampleInput.evidence .a, quotientMap exampleInput.evidence .d} := by
    ext A
    rcases quotientMap_surjective exampleInput.evidence A with ⟨r, rfl⟩
    rw [mem_identifiableSubclassesOrderIso_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, quotientMap_eq_iff]
    constructor
    · intro hsub
      have hr : r ∈ ({.a, .d, .e} : Set ExampleRow) := hsub (mem_quotientMap_self _ r)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    · rintro (heq | heq) x hx
      · have hxa : exampleInput.evidence x = exampleInput.evidence .a :=
          (mem_quotientMap_iff.mp hx).trans heq
        cases x with
        | a => simp [P]
        | b | c | d | e | u | v =>
          exfalso
          have hq := congrArg Prod.fst hxa
          norm_num [exampleInput, exampleResidualMag] at hq
      · have hxd : exampleInput.evidence x = exampleInput.evidence .d :=
          (mem_quotientMap_iff.mp hx).trans heq
        cases x with
        | d | e => simp [P]
        | a | b | c | u | v =>
          exfalso
          have hq := congrArg Prod.fst hxd
          norm_num [exampleInput, exampleResidualMag] at hq
  refine ⟨hmap, ?_⟩
  rw [identifiableSubclassesOrderIso_map_compl, hmap]

/-- Concrete instantiation of Corollary 3 (`cor:twins`) and `IsFeasibleRowEvaluator` on rows `u`
and `v` of `exampleInput`: every admissible evaluator assigns `u` and `v` the same decision, no
admissible evaluator separates their projected labels, and every feasible row evaluator blocks
both `u` and `v`. -/
theorem probe_corollary3_exampleInput :
    (∀ D : ExampleRow → AdmissionDecision,
      @Measurable ExampleRow AdmissionDecision (evidenceSigmaAlgebra exampleInput.evidence) ⊤ D →
      D .u = D .v) ∧
    (¬ ∃ D : ExampleRow → AdmissionDecision,
      @Measurable ExampleRow AdmissionDecision (evidenceSigmaAlgebra exampleInput.evidence) ⊤ D ∧
      D .u = conservativeProj (exampleInput.label .u) ∧
      D .v = conservativeProj (exampleInput.label .v)) ∧
    (∀ D : ExampleRow → AdmissionDecision,
      exampleInput.IsFeasibleRowEvaluator D → D .u = .block ∧ D .v = .block) := by
  have htwin : exampleInput.evidence .u = exampleInput.evidence .v := rfl
  have hdiff :
      conservativeProj (exampleInput.label .u) ≠ conservativeProj (exampleInput.label .v) := by
    decide
  refine ⟨fun D hD ↦ exact_twin_indistinguishability hD htwin,
    not_exists_admissible_separating_twins htwin hdiff, ?_⟩
  intro D hD
  rcases hD with ⟨F, rfl, hF⟩
  have hu : F (quotientMap exampleInput.evidence .u) = .block :=
    feasible_eq_block_of_twin_conflict hF htwin hdiff
  have hv : F (quotientMap exampleInput.evidence .v) = .block := by
    rw [← quotientMap_eq_iff.mpr htwin]
    exact hu
  exact ⟨hu, hv⟩

/-- Concrete 2-row binary-encoded input instantiating all three complexity modes of Theorem 3
(`thm:complexity`) across module boundaries. -/
@[expose]
def probeEncodedRows : List (EncodedRow Bool (Fin 2)) :=
  [ { evidence := [false]
      label := .cert
      candidate := 0
      edges := [[0, 1]]
      certAdm := true
      resCompat := false
      resAdm := false },
    { evidence := [true]
      label := .res
      candidate := 0
      edges := [[1]]
      certAdm := false
      resCompat := true
      resAdm := true } ]

/-- Concrete instantiation of Theorem 3 (`thm:complexity`) across all three modes (2-universal
`LinearHash` hashing, deterministic `binTrieKeyLinearSorter`, and deterministic `mergeSort`
fallback), verifying `HasSetSystemEdges` construction and explicit time and space bounds. -/
theorem probe_theorem3_encoded :
    HasSetSystemEdges probeEncodedRows ∧
    (∃ tbl, (pipelineHashM (boundedBitListHash 1 1 (fun _ _ ↦ false)) probeEncodedRows).ret =
      .ok tbl) ∧
    (let L := maxEvidenceLen probeEncodedRows
     let seed := Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Cslib.BitString (L + 1))
     ∑ s, (seed s).toReal *
       ((pipelineHashM (boundedBitListHash L 1 s) probeEncodedRows).time : ℝ) ≤ 37) ∧
    hashPipelineSpace 2 probeEncodedRows = 15 ∧
    (∃ tbl, (pipelineKeyLinearM binTrieKeyLinearSorter probeEncodedRows).ret = .ok tbl) ∧
    (pipelineKeyLinearM binTrieKeyLinearSorter probeEncodedRows).time ≤ 45 ∧
    sortPipelineSpace probeEncodedRows = 13 ∧
    (∃ tbl, (pipelineSortFallbackM probeEncodedRows).ret = .ok tbl) ∧
    (pipelineSortFallbackM probeEncodedRows).time ≤ 4 * Nat.clog 2 2 + 26 ∧
    (pipelineSortFallbackM probeEncodedRows).time ≤ 24 * Nat.clog 2 2 + 36 := by
  have hnum : numRows probeEncodedRows = 2 := rfl
  have hB : totalEvidenceLen probeEncodedRows = 2 := rfl
  have hI : totalIncidenceSize probeEncodedRows = 3 := rfl
  have hL : maxEvidenceLen probeEncodedRows = 1 := rfl
  have hset : HasSetSystemEdges probeEncodedRows := by
    refine hasSetSystemEdges_of_nodup ?_
    intro r hr
    simp only [probeEncodedRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact List.nodup_singleton _
  have hinj : ∀ i₁ i₂ : Fin probeEncodedRows.length,
      (toQuotientAdmissionInput probeEncodedRows).evidence i₁ =
        (toQuotientAdmissionInput probeEncodedRows).evidence i₂ → i₁ = i₂ := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
    have hlen : probeEncodedRows.length = 2 := rfl
    rw [hlen] at hk₁ hk₂
    match k₁, k₂ with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 =>
      rw [toQuotientAdmissionInput_evidence, toQuotientAdmissionInput_evidence] at heq
      simp [probeEncodedRows] at heq
    | 1, 0 =>
      rw [toQuotientAdmissionInput_evidence, toQuotientAdmissionInput_evidence] at heq
      simp [probeEncodedRows] at heq
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  have hm : (toQuotientAdmissionInput probeEncodedRows).IsGuardMeasurable :=
    { measurable_supp :=
        measurable_evidenceSigmaAlgebra_iff.mpr (fun i₁ i₂ h ↦ by rw [hinj i₁ i₂ h])
      measurable_partic :=
        measurable_evidenceSigmaAlgebra_iff.mpr (fun i₁ i₂ h ↦ by rw [hinj i₁ i₂ h])
      measurable_certAdm :=
        measurable_evidenceSigmaAlgebra_iff.mpr (fun i₁ i₂ h ↦ by rw [hinj i₁ i₂ h])
      measurable_resCompat :=
        measurable_evidenceSigmaAlgebra_iff.mpr (fun i₁ i₂ h ↦ by rw [hinj i₁ i₂ h])
      measurable_resAdm :=
        measurable_evidenceSigmaAlgebra_iff.mpr (fun i₁ i₂ h ↦ by rw [hinj i₁ i₂ h]) }
  have hhash_ok :
      ∃ tbl, (pipelineHashM (boundedBitListHash 1 1 (fun _ _ ↦ false)) probeEncodedRows).ret =
        .ok tbl :=
    (pipelineHashM_correct _ probeEncodedRows).1.mpr hm
  have hhash_time :
      let L := maxEvidenceLen probeEncodedRows
      let seed := Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Cslib.BitString (L + 1))
      ∑ s, (seed s).toReal *
        ((pipelineHashM (boundedBitListHash L 1 s) probeEncodedRows).time : ℝ) ≤ 37 := by
    have h := expected_time_pipelineHashM_linearHash (b := 1) hset (by rw [hnum]; decide)
    rw [hB, hI, hnum] at h
    exact h.trans (by norm_num)
  have hkl_ok :
      ∃ tbl, (pipelineKeyLinearM binTrieKeyLinearSorter probeEncodedRows).ret = .ok tbl :=
    (pipelineKeyLinearM_correct binTrieKeyLinearSorter probeEncodedRows).1.mpr hm
  have hkl_time : (pipelineKeyLinearM binTrieKeyLinearSorter probeEncodedRows).time ≤ 45 := by
    have h := time_pipelineKeyLinearM_le binTrieKeyLinearSorter hset
    rw [binTrieKeyLinearSorter_cB, binTrieKeyLinearSorter_cNLogN, binTrieKeyLinearSorter_cN,
      binTrieKeyLinearSorter_c0, hB, hI, hnum] at h
    simp only [zero_mul] at h
    omega
  have hfb_ok : ∃ tbl, (pipelineSortFallbackM probeEncodedRows).ret = .ok tbl :=
    (pipelineSortFallbackM_correct probeEncodedRows).1.mpr hm
  have hfb_time : (pipelineSortFallbackM probeEncodedRows).time ≤ 4 * Nat.clog 2 2 + 26 := by
    have h := time_pipelineSortFallbackM_le hset
    rw [hL, hnum, hB, hI] at h
    omega
  have hfb_mul : (pipelineSortFallbackM probeEncodedRows).time ≤ 24 * Nat.clog 2 2 + 36 := by
    have h := time_pipelineSortFallbackM_mul_le hset (by rw [hnum]) (by rw [hL])
    rw [hI, hnum, hL] at h
    omega
  exact ⟨hset, hhash_ok, hhash_time, rfl, hkl_ok, hkl_time, rfl, hfb_ok, hfb_time, hfb_mul⟩

/-- Direct instantiation of Theorem 4 (`thm:magnitude-lower`) on `collapseWitnessInput`:
no magnitude-only evaluator `g ∘ μ` agrees with a maximal feasible map on `A_true ∪ A_false`. -/
theorem probe_theorem4_collapseWitness
    {F : EvidenceAtom collapseWitnessInput.evidence → AdmissionDecision}
    (hF : collapseWitnessInput.IsMaximalFeasible F) :
    ∀ D : Bool → AdmissionDecision,
      IsMagnitudeOnlyEvaluator (fun b ↦ (collapseWitnessInput.evidence b).1) D →
      ¬ ∀ r ∈ (quotientMap collapseWitnessInput.evidence true : Set Bool) ∪
          (quotientMap collapseWitnessInput.evidence false : Set Bool),
        D r = F (quotientMap collapseWitnessInput.evidence r) := by
  refine magnitude_only_oracle_lower_bound hF
    (fun b ↦ (collapseWitnessInput.evidence b).1)
    (quotientMap collapseWitnessInput.evidence true)
    (quotientMap collapseWitnessInput.evidence false)
    ((24 : ℚ) / 100)
    (fun _ _ ↦ rfl)
    (collapseWitnessInput.atomProjLabels_eq_singleton_iff.mpr (fun _ _ ↦ rfl))
    (fun r hr ↦ by
      have heq : collapseWitnessInput.evidence r = collapseWitnessInput.evidence true :=
        mem_quotientMap_iff.mp hr
      have hr_true : r = true := by simpa [collapseWitnessInput] using heq
      subst hr_true
      exact ⟨rfl, rfl⟩)
    (by
      rintro ⟨-, hguard⟩
      have h := hguard false (mem_quotientMap_self collapseWitnessInput.evidence false)
      exact Bool.false_ne_true h.1)

end ProbeInstantiations

end Papers.arxiv_2606_08698
