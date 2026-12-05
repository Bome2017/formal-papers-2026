module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10936.Defs
public import Papers.arxiv_2603_10936.SequenceDefs
public import PaperLib.Logic.Constructive.Omniscience.Searchable

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive and Classical Notions of Well-Foundedness

Formalization of Section 5 of Sam Arkle and Andrew Polonsky, *A Formalization of Abstract
Rewriting in Agda* (`arXiv:2603.10936v1`), comparing eleven formulations of well-foundedness for
`r : α → α → Prop` on `α : Type u`: positive properties (`WFAcc`, `WFInd`, `WFCor`, `WFMin`,
`WFMinDNE`, `WFSeq`) and weak/`¬¬`-counterparts (`WFAccNeg`, `WFCorNeg`, `WFMinNeg`,
`WFMinDNENeg`, `WFSeqNeg`). Constructive implications, Observations 1–5, and constructive taboos
are verified free of `Classical.choice` via `@[constructive_zf]`; full classical equivalence of
all eleven notions (`wfNotions_tfae`) is proved under standard Lean axioms.

## Main declarations

* `IsAccessible`, `IsInductive`, `IsPMinimal`, `IsCoreductive`, `CoreductiveWitness`,
  `isAccessible_iff_mem_wellFoundedPart`.
* `WFAcc`, `WFInd`, `WFCor`, `WFMin`, `WFMinDNE`, `WFSeq`, `WFAccNeg`, `WFCorNeg`,
  `WFCorNegWitness`, `WFMinNeg`, `WFMinDNENeg`, `WFSeqNeg`.
* `RDec`, `FBPred`, `MPEq`, `CorDNE`, `AccDNE`, `AccCor`, `AccCorWitness`, `WeakDecAcc`,
  `WeakExcludedMiddleProp`.
* `wfAcc_iff_wfInd`, `all_notions_imp_wfCorNeg`, `wfWeakNotions_tfae_of_accCor_constructive`,
  `wfWeakNotions_witness_tfae_of_accCorWitness`, `wfWeakNotions_tfae_of_accCor`,
  `accCor_of_fbPred_of_rDec_of_weakDecAcc`, `wfNotions_tfae`.
* `wfAcc_nat_lt`, `excludedMiddleProp_of_wfMin_nat_lt`, `excludedMiddleProp_of_wfAcc_imp_wfMin`,
  `excludedMiddleProp_iff_wfMin_nat_lt`, `excludedMiddleProp_iff_wfAcc_imp_wfMin`,
  `weakExcludedMiddle_iff_wfMinDNE_nat_lt`, `weakExcludedMiddle_of_wfAcc_imp_wfMinDNE`,
  `wfMinDNE_nat_lt_iff_weakly_decidable`, `isWeaklyNormalizing_of_wfMin_flip`.

## Source correspondence

* `Well-foundedness.tex:27-43`: `IsAccessible`,
  `isAccessible_iff_mem_wellFoundedPart`, `IsInductive`, `IsPMinimal`, `IsCoreductive`,
  `CoreductiveWitness`.
* `Well-foundedness.tex:49-68, 107-124`: `WFAcc`, `WFInd`, `WFCor`, `WFMin`, `WFMinDNE`, `WFSeq`,
  `WFAccNeg`, `WFCorNeg`, `WFCorNegWitness`, `WFMinNeg`, `WFMinDNENeg`, `WFSeqNeg`.
* `Well-foundedness.tex:224-289, 300-331, 350-376` (`\label{fig:WF}`,
  Observations 1–5, `Coreductive.agda`): `RDec`, `FBPred`, `MPEq`, `CorDNE`, `AccDNE`, `AccCor`,
  `AccCorWitness`, `WeakDecAcc`, Figure 2 implication arrows, `all_notions_imp_wfCorNeg`,
  `wfWeakNotions_tfae_of_accCor_constructive`, `wfWeakNotions_witness_tfae_of_accCorWitness`,
  `wfWeakNotions_tfae_of_accCor`, `accCor_of_fbPred_of_rDec_of_weakDecAcc`, `wfNotions_tfae`.
* `Well-foundedness.tex:94-98, 434-458` (`WFCounters.agda`): `wfAcc_nat_lt`,
  `excludedMiddleProp_of_wfMin_nat_lt`, `excludedMiddleProp_of_wfAcc_imp_wfMin`,
  `excludedMiddleProp_iff_wfMin_nat_lt`, `excludedMiddleProp_iff_wfAcc_imp_wfMin`,
  `weakExcludedMiddle_iff_wfMinDNE_nat_lt`, `weakExcludedMiddle_of_wfAcc_imp_wfMinDNE`,
  `wfMinDNE_nat_lt_iff_weakly_decidable`, `isWeaklyNormalizing_of_wfMin_flip`.

## Formalization Notes

Note on `tab:cprop` (`Well-foundedness.tex:314-315`): Section 5 uses the converse convention
`r y x` for a reduction step `x → y` (`Well-foundedness.tex:25-26`), whereas `tab:cprop` writes
`FB` using `∀ a, Σ [xs ∈ List A] (∀ b → R a b → b ∈List xs)` copied from `Definitions.tex:201`
(`IsFinitelyBranching r`). Under Section 5's converse convention, `IsFinitelyBranching r` bounds
ancestors rather than reducts; both `WFMinDNENeg ∧ FB → WFAccNeg` and Observation 5
(`FB ∧ Rdec ∧ WeakDec Acc → accCor`) require finitely many `r`-predecessors, formalized here as
`FBPred r := IsFinitelyBranching (flip r)`.
-/

public section

namespace Papers.arxiv_2603_10936

open PaperLib (ExcludedMiddleProp)

universe u

section WellFoundednessDefs

variable {α : Type u}

/-- Accessibility of `x : α` with respect to `r`. -/
def IsAccessible (r : α → α → Prop) (x : α) : Prop := Acc r x
/-- Definitional unfolding of `IsAccessible`. -/
@[constructive_zf] theorem isAccessible_def (r : α → α → Prop) (x : α) :
    IsAccessible r x = Acc r x := by rw [IsAccessible]
/-- Characterization of `IsAccessible`. -/
@[simp, grind =, constructive_zf] theorem isAccessible_iff {r : α → α → Prop} {x : α} :
    IsAccessible r x ↔ Acc r x := by rw [isAccessible_def]
/-- Bridge between `IsAccessible` and membership in `Relation.wellFoundedPart`. -/
@[constructive_zf] theorem isAccessible_iff_mem_wellFoundedPart {r : α → α → Prop} {x : α} :
    IsAccessible r x ↔ x ∈ Relation.wellFoundedPart r := Iff.rfl

/-- Inductive predicate: whenever all `r`-predecessors of `x` satisfy `P`, `x` satisfies `P`. -/
def IsInductive (r : α → α → Prop) (P : α → Prop) : Prop := ∀ x, (∀ y, r y x → P y) → P x
/-- Definitional unfolding of `IsInductive`. -/
@[constructive_zf] theorem isInductive_def (r : α → α → Prop) (P : α → Prop) :
    IsInductive r P = ∀ x, (∀ y, r y x → P y) → P x := by rw [IsInductive]
/-- Characterization of `IsInductive`. -/
@[simp, grind =, constructive_zf] theorem isInductive_iff {r : α → α → Prop} {P : α → Prop} :
    IsInductive r P ↔ ∀ x, (∀ y, r y x → P y) → P x := by rw [isInductive_def]

/-- `P`-minimality: `x ∈ P` and no `r`-predecessor of `x` lies in `P`. -/
def IsPMinimal (r : α → α → Prop) (P : α → Prop) (x : α) : Prop := P x ∧ ∀ y, r y x → ¬ P y
/-- Definitional unfolding of `IsPMinimal`. -/
@[constructive_zf] theorem isPMinimal_def (r : α → α → Prop) (P : α → Prop) (x : α) :
    IsPMinimal r P x = (P x ∧ ∀ y, r y x → ¬ P y) := by rw [IsPMinimal]
/-- Characterization of `IsPMinimal`. -/
@[simp, grind =, constructive_zf] theorem isPMinimal_iff {r : α → α → Prop} {P : α → Prop}
    {x : α} : IsPMinimal r P x ↔ P x ∧ ∀ y, r y x → ¬ P y := by rw [isPMinimal_def]

/-- Coreductive predicate: every `x ∉ P` has an `r`-predecessor `y ∉ P`. -/
def IsCoreductive (r : α → α → Prop) (P : α → Prop) : Prop := ∀ x, ¬ P x → ∃ y, r y x ∧ ¬ P y
/-- Definitional unfolding of `IsCoreductive`. -/
@[constructive_zf] theorem isCoreductive_def (r : α → α → Prop) (P : α → Prop) :
    IsCoreductive r P = ∀ x, ¬ P x → ∃ y, r y x ∧ ¬ P y := by rw [IsCoreductive]
/-- Characterization of `IsCoreductive`. -/
@[simp, grind =, constructive_zf] theorem isCoreductive_iff {r : α → α → Prop} {P : α → Prop} :
    IsCoreductive r P ↔ ∀ x, ¬ P x → ∃ y, r y x ∧ ¬ P y := by rw [isCoreductive_def]

/-- Type-valued coreductive witness assigning an explicit `r`-predecessor outside `P`. -/
def CoreductiveWitness (r : α → α → Prop) (P : α → Prop) : Type u :=
  ∀ x, ¬ P x → { y : α // r y x ∧ ¬ P y }
/-- Definitional unfolding of `CoreductiveWitness`. -/
@[constructive_zf] theorem coreductiveWitness_def (r : α → α → Prop) (P : α → Prop) :
    CoreductiveWitness r P = (∀ x, ¬ P x → { y : α // r y x ∧ ¬ P y }) := by
  rw [CoreductiveWitness]
/-- Any `CoreductiveWitness` yields `IsCoreductive`. -/
@[constructive_zf] theorem CoreductiveWitness.isCoreductive {r : α → α → Prop} {P : α → Prop}
    (cw : CoreductiveWitness r P) : IsCoreductive r P := by
  rw [coreductiveWitness_def] at cw; exact fun x hx ↦ ⟨(cw x hx).1, (cw x hx).2⟩

/-- Accessible well-foundedness (`WFacc`): every element is accessible. -/
def WFAcc (r : α → α → Prop) : Prop := ∀ x, Acc r x
/-- Definitional unfolding of `WFAcc`. -/
@[constructive_zf] theorem wfAcc_def (r : α → α → Prop) : WFAcc r = ∀ x, Acc r x := by rw [WFAcc]
/-- Characterization of `WFAcc`. -/
@[simp, grind =, constructive_zf] theorem wfAcc_iff {r : α → α → Prop} :
    WFAcc r ↔ ∀ x, Acc r x := by rw [wfAcc_def]
/-- `WFAcc r` coincides constructively with `WellFounded r`. -/
@[constructive_zf] theorem wfAcc_iff_wellFounded {r : α → α → Prop} :
    WFAcc r ↔ WellFounded r := ⟨fun h ↦ WellFounded.intro h, fun h x ↦ h.apply x⟩
/-- `WFAcc (flip r)` coincides constructively with `Relation.IsTerminating r`. -/
@[constructive_zf] theorem wfAcc_flip_iff_isTerminating {r : α → α → Prop} :
    WFAcc (flip r) ↔ Relation.IsTerminating r := by
  rw [wfAcc_iff_wellFounded, Relation.isTerminating_iff]; rfl

/-- Inductive well-foundedness (`WFind`): every inductive predicate holds everywhere. -/
def WFInd (r : α → α → Prop) : Prop := ∀ P : α → Prop, IsInductive r P → ∀ x, P x
/-- Definitional unfolding of `WFInd`. -/
@[constructive_zf] theorem wfInd_def (r : α → α → Prop) :
    WFInd r = ∀ P : α → Prop, IsInductive r P → ∀ x, P x := by rw [WFInd]
/-- Characterization of `WFInd`. -/
@[simp, grind =, constructive_zf] theorem wfInd_iff {r : α → α → Prop} :
    WFInd r ↔ ∀ P : α → Prop, IsInductive r P → ∀ x, P x := by rw [wfInd_def]

/-- Coreductive well-foundedness (`WFcor`): every coreductive predicate holds everywhere. -/
def WFCor (r : α → α → Prop) : Prop := ∀ P : α → Prop, IsCoreductive r P → ∀ x, P x
/-- Definitional unfolding of `WFCor`. -/
@[constructive_zf] theorem wfCor_def (r : α → α → Prop) :
    WFCor r = ∀ P : α → Prop, IsCoreductive r P → ∀ x, P x := by rw [WFCor]
/-- Characterization of `WFCor`. -/
@[simp, grind =, constructive_zf] theorem wfCor_iff {r : α → α → Prop} :
    WFCor r ↔ ∀ P : α → Prop, IsCoreductive r P → ∀ x, P x := by rw [wfCor_def]

/-- Minimality well-foundedness (`WFmin`): every inhabited predicate has a minimal element. -/
def WFMin (r : α → α → Prop) : Prop := ∀ P : α → Prop, (∃ x, P x) → ∃ x, IsPMinimal r P x
/-- Definitional unfolding of `WFMin`. -/
@[constructive_zf] theorem wfMin_def (r : α → α → Prop) :
    WFMin r = ∀ P : α → Prop, (∃ x, P x) → ∃ x, IsPMinimal r P x := by rw [WFMin]
/-- Characterization of `WFMin`. -/
@[simp, grind =, constructive_zf] theorem wfMin_iff {r : α → α → Prop} :
    WFMin r ↔ ∀ P : α → Prop, (∃ x, P x) → ∃ x, IsPMinimal r P x := by rw [wfMin_def]

/-- Minimality well-foundedness for `¬¬`-closed predicates (`WFminDNE`). -/
def WFMinDNE (r : α → α → Prop) : Prop :=
  ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ∃ x, IsPMinimal r P x
/-- Definitional unfolding of `WFMinDNE`. -/
@[constructive_zf] theorem wfMinDNE_def (r : α → α → Prop) :
    WFMinDNE r = ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ∃ x, IsPMinimal r P x := by
  rw [WFMinDNE]
/-- Characterization of `WFMinDNE`. -/
@[simp, grind =, constructive_zf] theorem wfMinDNE_iff {r : α → α → Prop} :
    WFMinDNE r ↔ ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ∃ x, IsPMinimal r P x := by
  rw [wfMinDNE_def]

/-- Sequential well-foundedness (`WFseq`): every sequence has a non-decreasing index. -/
def WFSeq (r : α → α → Prop) : Prop := ∀ s : ℕ → α, ∃ k : ℕ, ¬ r (s (k + 1)) (s k)
/-- Definitional unfolding of `WFSeq`. -/
@[constructive_zf] theorem wfSeq_def (r : α → α → Prop) :
    WFSeq r = ∀ s : ℕ → α, ∃ k : ℕ, ¬ r (s (k + 1)) (s k) := by rw [WFSeq]
/-- Characterization of `WFSeq`. -/
@[simp, grind =, constructive_zf] theorem wfSeq_iff {r : α → α → Prop} :
    WFSeq r ↔ ∀ s : ℕ → α, ∃ k : ℕ, ¬ r (s (k + 1)) (s k) := by rw [wfSeq_def]

/-- Weak accessible well-foundedness (`WFacc¬¬`): every element is `¬¬`-accessible. -/
def WFAccNeg (r : α → α → Prop) : Prop := ∀ x, ¬¬ Acc r x
/-- Definitional unfolding of `WFAccNeg`. -/
@[constructive_zf] theorem wfAccNeg_def (r : α → α → Prop) :
    WFAccNeg r = ∀ x, ¬¬ Acc r x := by rw [WFAccNeg]
/-- Characterization of `WFAccNeg`. -/
@[simp, grind =, constructive_zf] theorem wfAccNeg_iff {r : α → α → Prop} :
    WFAccNeg r ↔ ∀ x, ¬¬ Acc r x := by rw [wfAccNeg_def]

/-- Weak coreductive well-foundedness (`WFcor¬¬`). -/
def WFCorNeg (r : α → α → Prop) : Prop := ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x
/-- Definitional unfolding of `WFCorNeg`. -/
@[constructive_zf] theorem wfCorNeg_def (r : α → α → Prop) :
    WFCorNeg r = ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x := by rw [WFCorNeg]
/-- Characterization of `WFCorNeg`. -/
@[simp, grind =, constructive_zf] theorem wfCorNeg_iff {r : α → α → Prop} :
    WFCorNeg r ↔ ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x := by rw [wfCorNeg_def]

/-- Weak coreductive well-foundedness for Type-valued `CoreductiveWitness`. -/
def WFCorNegWitness (r : α → α → Prop) : Prop :=
  ∀ P : α → Prop, CoreductiveWitness r P → ∀ x, ¬¬ P x
/-- Definitional unfolding of `WFCorNegWitness`. -/
@[constructive_zf] theorem wfCorNegWitness_def (r : α → α → Prop) :
    WFCorNegWitness r = ∀ P : α → Prop, CoreductiveWitness r P → ∀ x, ¬¬ P x := by
      rw [WFCorNegWitness]
/-- Characterization of `WFCorNegWitness`. -/
@[simp, grind =, constructive_zf] theorem wfCorNegWitness_iff {r : α → α → Prop} :
    WFCorNegWitness r ↔ ∀ P : α → Prop, CoreductiveWitness r P → ∀ x, ¬¬ P x := by
      rw [wfCorNegWitness_def]
/-- `WFCorNeg` implies `WFCorNegWitness` constructively. -/
@[constructive_zf] theorem wfCorNegWitness_of_wfCorNeg {r : α → α → Prop}
    (h : WFCorNeg r) : WFCorNegWitness r := fun P cw x ↦ h P cw.isCoreductive x

/-- Weak minimality well-foundedness (`WFmin¬¬`). -/
def WFMinNeg (r : α → α → Prop) : Prop := ∀ P : α → Prop, (∃ x, P x) → ¬¬ ∃ x, IsPMinimal r P x
/-- Definitional unfolding of `WFMinNeg`. -/
@[constructive_zf] theorem wfMinNeg_def (r : α → α → Prop) :
    WFMinNeg r = ∀ P : α → Prop, (∃ x, P x) → ¬¬ ∃ x, IsPMinimal r P x := by rw [WFMinNeg]
/-- Characterization of `WFMinNeg`. -/
@[simp, grind =, constructive_zf] theorem wfMinNeg_iff {r : α → α → Prop} :
    WFMinNeg r ↔ ∀ P : α → Prop, (∃ x, P x) → ¬¬ ∃ x, IsPMinimal r P x := by rw [wfMinNeg_def]

/-- Weak minimality well-foundedness for `¬¬`-closed predicates (`WFminDNE¬¬`). -/
def WFMinDNENeg (r : α → α → Prop) : Prop :=
  ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ¬¬ ∃ x, IsPMinimal r P x
/-- Definitional unfolding of `WFMinDNENeg`. -/
@[constructive_zf] theorem wfMinDNENeg_def (r : α → α → Prop) :
    WFMinDNENeg r =
      ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ¬¬ ∃ x, IsPMinimal r P x := by
  rw [WFMinDNENeg]
/-- Characterization of `WFMinDNENeg`. -/
@[simp, grind =, constructive_zf] theorem wfMinDNENeg_iff {r : α → α → Prop} :
    WFMinDNENeg r ↔
      ∀ P : α → Prop, (∃ x, P x) → (∀ x, ¬¬ P x → P x) → ¬¬ ∃ x, IsPMinimal r P x := by
  rw [wfMinDNENeg_def]

/-- Weak sequential well-foundedness (`WFseq--`): no sequence is `r`-decreasing. -/
def WFSeqNeg (r : α → α → Prop) : Prop := ∀ s : ℕ → α, ¬ IsDecreasingSeq r s
/-- Definitional unfolding of `WFSeqNeg`. -/
@[constructive_zf] theorem wfSeqNeg_def (r : α → α → Prop) :
    WFSeqNeg r = ∀ s : ℕ → α, ¬ IsDecreasingSeq r s := by rw [WFSeqNeg]
/-- Characterization of `WFSeqNeg`. -/
@[simp, grind =, constructive_zf] theorem wfSeqNeg_iff {r : α → α → Prop} :
    WFSeqNeg r ↔ ∀ s : ℕ → α, ¬ IsDecreasingSeq r s := by rw [wfSeqNeg_def]

/-- Decidability of the binary relation `r` (`Rdec`). -/
def RDec (r : α → α → Prop) : Prop := ∀ x y, r x y ∨ ¬ r x y
/-- Definitional unfolding of `RDec`. -/
@[constructive_zf] theorem rDec_def (r : α → α → Prop) :
    RDec r = ∀ x y, r x y ∨ ¬ r x y := by rw [RDec]
/-- Characterization of `RDec`. -/
@[simp, grind =, constructive_zf] theorem rDec_iff {r : α → α → Prop} :
    RDec r ↔ ∀ x y, r x y ∨ ¬ r x y := by rw [rDec_def]

/-- Predecessor-finite branching: every element has finitely many `r`-predecessors
(`IsFinitelyBranching (flip r)`). -/
def FBPred (r : α → α → Prop) : Prop := IsFinitelyBranching (flip r)
/-- Definitional unfolding of `FBPred`. -/
@[constructive_zf] theorem fbPred_def (r : α → α → Prop) :
    FBPred r = IsFinitelyBranching (flip r) := by rw [FBPred]
/-- Characterization of `FBPred`. -/
@[simp, grind =, constructive_zf] theorem fbPred_iff {r : α → α → Prop} :
    FBPred r ↔ IsFinitelyBranching (flip r) := by rw [fbPred_def]
/-- List characterization of `FBPred`: every `a` has a list containing all `b` with `r b a`. -/
@[constructive_zf] theorem fbPred_iff_exists_list {r : α → α → Prop} :
    FBPred r ↔ ∀ a, ∃ xs : List α, ∀ b, r b a → b ∈ xs := by
  simp only [fbPred_iff, isFinitelyBranching_iff, isFinitelyBranchingAt_iff]; rfl

/-- `¬¬`-closure of sequence membership (`MP≡`). -/
def MPEq (α : Type u) : Prop := ∀ (f : ℕ → α) (x : α), ¬¬ (∃ k, f k = x) → ∃ k, f k = x
/-- Definitional unfolding of `MPEq`. -/
@[constructive_zf] theorem mpEq_def (α : Type u) :
    MPEq α = ∀ (f : ℕ → α) (x : α), ¬¬ (∃ k, f k = x) → ∃ k, f k = x := by rw [MPEq]
/-- Characterization of `MPEq`. -/
@[simp, grind =, constructive_zf] theorem mpEq_iff {α : Type u} :
    MPEq α ↔ ∀ (f : ℕ → α) (x : α), ¬¬ (∃ k, f k = x) → ∃ k, f k = x := by rw [mpEq_def]

/-- `¬¬`-closure of all `r`-coreductive predicates (`corDNE`). -/
def CorDNE (r : α → α → Prop) : Prop := ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x → P x
/-- Definitional unfolding of `CorDNE`. -/
@[constructive_zf] theorem corDNE_def (r : α → α → Prop) :
    CorDNE r = ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x → P x := by rw [CorDNE]
/-- Characterization of `CorDNE`. -/
@[simp, grind =, constructive_zf] theorem corDNE_iff {r : α → α → Prop} :
    CorDNE r ↔ ∀ P : α → Prop, IsCoreductive r P → ∀ x, ¬¬ P x → P x := by rw [corDNE_def]

/-- `¬¬`-closure of accessibility (`accDNE`). -/
def AccDNE (r : α → α → Prop) : Prop := ∀ x, ¬¬ Acc r x → Acc r x
/-- Definitional unfolding of `AccDNE`. -/
@[constructive_zf] theorem accDNE_def (r : α → α → Prop) :
    AccDNE r = ∀ x, ¬¬ Acc r x → Acc r x := by rw [AccDNE]
/-- Characterization of `AccDNE`. -/
@[simp, grind =, constructive_zf] theorem accDNE_iff {r : α → α → Prop} :
    AccDNE r ↔ ∀ x, ¬¬ Acc r x → Acc r x := by rw [accDNE_def]

/-- Coreductivity of accessibility (`accCor`). -/
def AccCor (r : α → α → Prop) : Prop := IsCoreductive r (Acc r)
/-- Definitional unfolding of `AccCor`. -/
@[constructive_zf] theorem accCor_def (r : α → α → Prop) :
    AccCor r = IsCoreductive r (Acc r) := by rw [AccCor]
/-- Characterization of `AccCor`. -/
@[simp, grind =, constructive_zf] theorem accCor_iff {r : α → α → Prop} :
    AccCor r ↔ IsCoreductive r (Acc r) := by rw [accCor_def]

/-- Type-valued coreductive witness for accessibility (`AccCorWitness`). -/
def AccCorWitness (r : α → α → Prop) : Type u := CoreductiveWitness r (Acc r)
/-- Definitional unfolding of `AccCorWitness`. -/
@[constructive_zf] theorem accCorWitness_def (r : α → α → Prop) :
    AccCorWitness r = CoreductiveWitness r (Acc r) := by rw [AccCorWitness]
/-- Every `AccCorWitness` yields `AccCor`. -/
@[constructive_zf] theorem AccCorWitness.accCor {r : α → α → Prop}
    (cw : AccCorWitness r) : AccCor r := cw.isCoreductive

/-- Weak decidability of accessibility (`∀ x, ¬¬ Acc r x ∨ ¬ Acc r x`). -/
def WeakDecAcc (r : α → α → Prop) : Prop := ∀ x, ¬¬ Acc r x ∨ ¬ Acc r x
/-- Definitional unfolding of `WeakDecAcc`. -/
@[constructive_zf] theorem weakDecAcc_def (r : α → α → Prop) :
    WeakDecAcc r = ∀ x, ¬¬ Acc r x ∨ ¬ Acc r x := by rw [WeakDecAcc]
/-- Characterization of `WeakDecAcc`. -/
@[simp, grind =, constructive_zf] theorem weakDecAcc_iff {r : α → α → Prop} :
    WeakDecAcc r ↔ ∀ x, ¬¬ Acc r x ∨ ¬ Acc r x := by rw [weakDecAcc_def]

/-- Weak excluded middle (`WEM`): every proposition `P` satisfies `¬¬ P ∨ ¬ P`. -/
def WeakExcludedMiddleProp : Prop := ∀ P : Prop, ¬¬ P ∨ ¬ P
/-- Definitional unfolding of `WeakExcludedMiddleProp`. -/
@[constructive_zf] theorem weakExcludedMiddleProp_def :
    WeakExcludedMiddleProp = ∀ P : Prop, ¬¬ P ∨ ¬ P := by rw [WeakExcludedMiddleProp]
/-- Characterization of `WeakExcludedMiddleProp`. -/
@[simp, grind =, constructive_zf] theorem weakExcludedMiddleProp_iff :
    WeakExcludedMiddleProp ↔ ∀ P : Prop, ¬¬ P ∨ ¬ P := by rw [weakExcludedMiddleProp_def]

end WellFoundednessDefs

section ConstructiveImplications

variable {α : Type u}

/-- Constructive equivalence of accessible and inductive well-foundedness (`WFAcc ↔ WFInd`). -/
@[constructive_zf] theorem wfAcc_iff_wfInd {r : α → α → Prop} : WFAcc r ↔ WFInd r := by
  rw [wfAcc_iff, wfInd_iff]
  exact ⟨fun h P hind x ↦ Acc.rec (motive := fun z _ ↦ P z) (fun z _ ih ↦ hind z ih) (h x),
    fun h x ↦ h (Acc r) (fun z hz ↦ Acc.intro z hz) x⟩

/-- Vertical arrow: `WFMin → WFMinNeg`. -/
@[constructive_zf] theorem wfMin_imp_wfMinNeg {r : α → α → Prop} (h : WFMin r) : WFMinNeg r :=
  fun P hne hnot ↦ hnot (h P hne)

/-- Vertical arrow: `WFMinDNE → WFMinDNENeg`. -/
@[constructive_zf] theorem wfMinDNE_imp_wfMinDNENeg {r : α → α → Prop} (h : WFMinDNE r) :
    WFMinDNENeg r := fun P hne hdne hnot ↦ hnot (h P hne hdne)

/-- Vertical arrow: `WFAcc → WFAccNeg`. -/
@[constructive_zf] theorem wfAcc_imp_wfAccNeg {r : α → α → Prop} (h : WFAcc r) : WFAccNeg r :=
  fun x hnot ↦ hnot (h x)

/-- Vertical arrow: `WFSeq → WFSeqNeg`. -/
@[constructive_zf] theorem wfSeq_imp_wfSeqNeg {r : α → α → Prop} (h : WFSeq r) : WFSeqNeg r :=
  wfSeqNeg_iff.mpr fun s hs ↦ let ⟨k, hk⟩ := h s; hk (isDecreasingSeq_iff.mp hs k)

/-- Vertical arrow: `WFCor → WFCorNeg`. -/
@[constructive_zf] theorem wfCor_imp_wfCorNeg {r : α → α → Prop} (h : WFCor r) : WFCorNeg r :=
  fun P hcor x hnot ↦ hnot (h P hcor x)

/-- `WFMin → WFMinDNE`. -/
@[constructive_zf] theorem wfMin_imp_wfMinDNE {r : α → α → Prop} (h : WFMin r) : WFMinDNE r :=
  fun P hne _ ↦ h P hne

/-- Unconditional constructive implication: `WFMin → WFSeq`. -/
@[constructive_zf] theorem wfMin_imp_wfSeq {r : α → α → Prop} (h : WFMin r) : WFSeq r :=
  fun s ↦ let ⟨_, ⟨k, hk⟩, hm⟩ := h (fun y ↦ ∃ k, s k = y) ⟨s 0, 0, rfl⟩
    ⟨k, fun hr ↦ hm (s (k + 1)) (hk ▸ hr) ⟨k + 1, rfl⟩⟩

/-- `WFMin r` constructively implies decidability of `r` (`RDec r`). -/
@[constructive_zf] theorem rDec_of_wfMin {r : α → α → Prop} (h : WFMin r) : RDec r := by
  intro a b
  obtain ⟨m, hmP, hmmin⟩ := h (fun z ↦ z = b ∨ (r a b ∧ z = a)) ⟨b, Or.inl rfl⟩
  rcases hmP with rfl | ⟨hab, _⟩
  · exact Or.inr fun hab ↦ hmmin a hab (Or.inr ⟨hab, rfl⟩)
  · exact Or.inl hab

@[constructive_zf] private lemma excludedMiddleProp_of_wfMin_rel {r : α → α → Prop}
    (h : WFMin r) {x y : α} (hyx : r y x) : ExcludedMiddleProp := by
  intro Q
  obtain ⟨m, hmP, hmmin⟩ := h (fun z ↦ z = x ∨ (Q ∧ z = y)) ⟨x, Or.inl rfl⟩
  rcases hmP with rfl | ⟨hQ, _⟩
  · exact Or.inr fun hQ ↦ hmmin y hyx (Or.inr ⟨hQ, rfl⟩)
  · exact Or.inl hQ

/-- Unconditional constructive implication: `WFMin → WFAcc`. -/
@[constructive_zf] theorem wfMin_imp_wfAcc {r : α → α → Prop} (h : WFMin r) : WFAcc r := by
  intro x
  refine Acc.intro x fun y hyx ↦ ?_
  have hem := excludedMiddleProp_of_wfMin_rel h hyx
  rcases hem (Acc r y) with hy | hny
  · exact hy
  · obtain ⟨m, hnm, hmmin⟩ := h (fun z ↦ ¬ Acc r z) ⟨y, hny⟩
    exact False.elim (hnm (Acc.intro m fun z hzm ↦
      (hem (Acc r z)).elim id fun hnz ↦ False.elim (hmmin z hzm hnz)))

/-- `WFMinNeg → WFMinDNENeg`. -/
@[constructive_zf] theorem wfMinNeg_imp_wfMinDNENeg {r : α → α → Prop} (h : WFMinNeg r) :
    WFMinDNENeg r := fun P hne _ ↦ h P hne

/-- `WFMinDNENeg → WFMinNeg`. -/
@[constructive_zf] theorem wfMinDNENeg_imp_wfMinNeg {r : α → α → Prop} (h : WFMinDNENeg r) :
    WFMinNeg r := fun P ⟨x₀, hx₀⟩ hno ↦
  h (fun y ↦ ¬¬ P y) ⟨x₀, fun hnx ↦ hnx hx₀⟩ (fun _ hn3 hn1 ↦ hn3 fun hn2 ↦ hn2 hn1)
    fun ⟨m, hm, hmmin⟩ ↦ hm fun hpm ↦
      hno ⟨m, hpm, fun y hym hpy ↦ hmmin y hym fun hny ↦ hny hpy⟩

/-- Constructive equivalence `WFMinNeg ↔ WFMinDNENeg`. -/
@[constructive_zf] theorem wfMinNeg_iff_wfMinDNENeg {r : α → α → Prop} :
    WFMinNeg r ↔ WFMinDNENeg r := ⟨wfMinNeg_imp_wfMinDNENeg, wfMinDNENeg_imp_wfMinNeg⟩

@[constructive_zf] private lemma not_isDecreasingSeq_of_acc {r : α → α → Prop} :
    ∀ {x : α}, Acc r x → ∀ s : ℕ → α, s 0 = x → ¬ IsDecreasingSeq r s := by
  intro x hx; induction hx with
  | intro x _ ih =>
    intro s hs0 hs; rw [isDecreasingSeq_iff] at hs
    exact ih (s 1) (hs0 ▸ hs 0) (fun k ↦ s (k + 1)) rfl
      (isDecreasingSeq_iff.mpr fun k ↦ hs (k + 1))

/-- Constructive implication `WFAccNeg → WFSeqNeg` without decidability. -/
@[constructive_zf] theorem wfAccNeg_imp_wfSeqNeg {r : α → α → Prop} (h : WFAccNeg r) :
    WFSeqNeg r := fun s hs ↦ h (s 0) fun hacc ↦ not_isDecreasingSeq_of_acc hacc s rfl hs

@[constructive_zf] private lemma not_mem_of_not_exists_isPMinimal_of_acc {r : α → α → Prop}
    {P : α → Prop} (hno : ¬ ∃ m, IsPMinimal r P m) : ∀ x, Acc r x → ¬ P x := by
  intro x hx; induction hx with
  | intro x _ ih => exact fun hpx ↦ hno ⟨x, hpx, fun y hyx hpy ↦ ih y hyx hpy⟩

/-- `WFAccNeg → WFMinNeg` constructively. -/
@[constructive_zf] theorem wfAccNeg_imp_wfMinNeg {r : α → α → Prop} (h : WFAccNeg r) :
    WFMinNeg r :=
  fun _ ⟨x₀, hx₀⟩ hno ↦ h x₀ fun hacc ↦ not_mem_of_not_exists_isPMinimal_of_acc hno x₀ hacc hx₀

/-- `WFAccNeg → WFMinDNENeg` constructively. -/
@[constructive_zf] theorem wfAccNeg_imp_wfMinDNENeg {r : α → α → Prop} (h : WFAccNeg r) :
    WFMinDNENeg r := wfMinNeg_imp_wfMinDNENeg (wfAccNeg_imp_wfMinNeg h)

/-- `WFMinNeg → WFSeqNeg` constructively. -/
@[constructive_zf] theorem wfMinNeg_imp_wfSeqNeg {r : α → α → Prop} (h : WFMinNeg r) :
    WFSeqNeg r :=
  wfSeqNeg_iff.mpr fun s hs ↦ h (fun y ↦ ∃ k, s k = y) ⟨s 0, 0, rfl⟩
    fun ⟨_, ⟨k, hk⟩, hm⟩ ↦ hm (s (k + 1)) (hk ▸ isDecreasingSeq_iff.mp hs k) ⟨k + 1, rfl⟩

/-- `WFMinDNENeg → WFSeqNeg` constructively. -/
@[constructive_zf] theorem wfMinDNENeg_imp_wfSeqNeg {r : α → α → Prop} (h : WFMinDNENeg r) :
    WFSeqNeg r := wfMinNeg_imp_wfSeqNeg (wfMinDNENeg_imp_wfMinNeg h)

private def iterCoreductive {r : α → α → Prop} {P : α → Prop}
    (step : ∀ x, ¬ P x → { y : α // r y x ∧ ¬ P y }) (x : α) (hx : ¬ P x) :
    ℕ → { y : α // ¬ P y }
  | 0 => ⟨x, hx⟩
  | k + 1 =>
    let cur := iterCoreductive step x hx k; let nxt := step cur.1 cur.2; ⟨nxt.1, nxt.2.2⟩

/-- Constructive `WFSeqNeg → WFCorNeg` via a Type-valued `CoreductiveWitness`. -/
@[constructive_zf] theorem wfSeqNeg_imp_wfCorNeg_witness {r : α → α → Prop} (h : WFSeqNeg r)
    {P : α → Prop} (cw : CoreductiveWitness r P) (x : α) : ¬¬ P x := by
  rw [coreductiveWitness_def] at cw; rw [wfSeqNeg_iff] at h
  intro hnpx
  refine h (fun k ↦ (iterCoreductive cw x hnpx k).1) (isDecreasingSeq_iff.mpr fun k ↦ ?_)
  exact (cw (iterCoreductive cw x hnpx k).1 (iterCoreductive cw x hnpx k).2).2.1

/-- `WFSeqNeg → WFCorNeg` for `Prop`-valued `IsCoreductive` (uses `Classical.choice`). -/
theorem wfSeqNeg_imp_wfCorNeg {r : α → α → Prop} (h : WFSeqNeg r) : WFCorNeg r := by
  classical
  intro P hcor x
  exact wfSeqNeg_imp_wfCorNeg_witness h
    (fun z hz ↦ ⟨Classical.choose (hcor z hz), Classical.choose_spec (hcor z hz)⟩) x

@[constructive_zf] private lemma not_not_forall_mem_list {Q : α → Prop} (xs : List α)
    (hall : ∀ y ∈ xs, ¬¬ Q y) : ¬¬ (∀ y ∈ xs, Q y) := by
  induction xs with
  | nil => exact fun hno ↦ hno fun _ hmem ↦ False.elim (List.not_mem_nil hmem)
  | cons a t ih =>
    intro hno
    refine hall a List.mem_cons_self fun ha ↦
      ih (fun y hy ↦ hall y (List.mem_cons_of_mem a hy)) fun ht ↦ hno fun y hy ↦ ?_
    exact (List.mem_cons.mp hy).elim (fun e ↦ e ▸ ha) (ht y)

/-- Conditional constructive implication: `WFMinDNENeg ∧ FBPred → WFAccNeg`. -/
@[constructive_zf] theorem wfMinDNENeg_and_fbPred_imp_wfAccNeg {r : α → α → Prop}
    (hmin : WFMinDNENeg r) (hfb : FBPred r) : WFAccNeg r := by
  intro x hnx
  refine hmin (fun y ↦ ¬ Acc r y) ⟨x, hnx⟩ (fun y hn3 ha ↦ hn3 fun hna ↦ hna ha) ?_
  rintro ⟨m, hnm, hmmin⟩
  obtain ⟨xs, hxs⟩ := fbPred_iff_exists_list.mp hfb m
  have hmem : ∀ y ∈ xs, ¬¬ (r y m → Acc r y) := fun y _ hn ↦
    hn fun hrm ↦ False.elim (hmmin y hrm fun hacc ↦ hn fun _ ↦ hacc)
  exact not_not_forall_mem_list xs hmem fun hall ↦
    hnm (Acc.intro m fun y hrm ↦ hall y (hxs y hrm) hrm)

/-- Conditional constructive implication: `WFMinDNENeg ∧ AccDNE → WFAccNeg`. -/
@[constructive_zf] theorem wfMinDNENeg_and_accDNE_imp_wfAccNeg {r : α → α → Prop}
    (hmin : WFMinDNENeg r) (hdne : AccDNE r) : WFAccNeg r := by
  intro x hnx
  refine hmin (fun y ↦ ¬ Acc r y) ⟨x, hnx⟩ (fun y hn3 ha ↦ hn3 fun hna ↦ hna ha) ?_
  rintro ⟨m, hnm, hmmin⟩
  exact hnm (Acc.intro m fun y hy ↦ hdne y (hmmin y hy))

/-- Conditional constructive implication: `WFMinDNENeg ∧ (FBPred ∨ AccDNE) → WFAccNeg`. -/
@[constructive_zf] theorem wfMinDNENeg_imp_wfAccNeg_of_fbPred_or_accDNE {r : α → α → Prop}
    (hmin : WFMinDNENeg r) (h : FBPred r ∨ AccDNE r) : WFAccNeg r :=
  h.elim (wfMinDNENeg_and_fbPred_imp_wfAccNeg hmin) (wfMinDNENeg_and_accDNE_imp_wfAccNeg hmin)

/-- Conditional constructive implication: `WFCorNeg ∧ MPEq → WFSeqNeg`. -/
@[constructive_zf] theorem wfCorNeg_and_mpEq_imp_wfSeqNeg {r : α → α → Prop}
    (hcor : WFCorNeg r) (hmp : MPEq α) : WFSeqNeg r :=
  wfSeqNeg_iff.mpr fun s hs ↦ hcor (fun y ↦ ¬ (∃ k, s k = y))
    (fun x hnx ↦ let ⟨k, hk⟩ := hmp s x hnx
      ⟨s (k + 1), hk ▸ isDecreasingSeq_iff.mp hs k, fun hnp ↦ hnp ⟨k + 1, rfl⟩⟩)
    (s 0) fun hp0 ↦ hp0 ⟨0, rfl⟩

/-- Conditional constructive implication: `WFCor ∧ AccCor → WFAcc` for `Prop`-`IsCoreductive`. -/
@[constructive_zf] theorem wfCor_and_accCor_imp_wfAcc {r : α → α → Prop}
    (hcor : WFCor r) (hacc : AccCor r) : WFAcc r := hcor (Acc r) hacc

/-- Conditional constructive implication: `WFMinDNE ∧ AccDNE → WFAcc`. -/
@[constructive_zf] theorem wfMinDNE_and_accDNE_imp_wfAcc {r : α → α → Prop}
    (hmin : WFMinDNE r) (hdne : AccDNE r) : WFAcc r := fun x ↦ hdne x fun hnx ↦
  let ⟨m, hnm, hmmin⟩ :=
    hmin (fun y ↦ ¬ Acc r y) ⟨x, hnx⟩ (fun _ hn3 ha ↦ hn3 fun hna ↦ hna ha)
  hnm (Acc.intro m fun y hy ↦ hdne y (hmmin y hy))

/-- Conditional constructive implication: `WFMinDNE ∧ MPEq → WFSeq`. -/
@[constructive_zf] theorem wfMinDNE_and_mpEq_imp_wfSeq {r : α → α → Prop}
    (hmin : WFMinDNE r) (hmp : MPEq α) : WFSeq r := fun s ↦
  let ⟨_, ⟨k, hk⟩, hm⟩ := hmin (fun y ↦ ∃ k, s k = y) ⟨s 0, 0, rfl⟩ (hmp s)
  ⟨k, fun hr ↦ hm (s (k + 1)) (hk ▸ hr) ⟨k + 1, rfl⟩⟩

/-- Conditional constructive implication: `WFCorNeg ∧ CorDNE → WFCor`. -/
@[constructive_zf] theorem wfCorNeg_and_corDNE_imp_wfCor {r : α → α → Prop}
    (hcneg : WFCorNeg r) (hdne : CorDNE r) : WFCor r :=
  fun P hcor x ↦ hdne P hcor x (hcneg P hcor x)

/-- Conditional constructive implication: `WFAccNeg ∧ AccDNE → WFAcc`. -/
@[constructive_zf] theorem wfAccNeg_and_accDNE_imp_wfAcc {r : α → α → Prop}
    (han : WFAccNeg r) (hdne : AccDNE r) : WFAcc r := fun x ↦ hdne x (han x)

@[constructive_zf] private lemma wfSeq_at_of_acc_of_rDec {r : α → α → Prop} (hrdec : RDec r) :
    ∀ {x : α}, Acc r x → ∀ s : ℕ → α, s 0 = x → ∃ k, ¬ r (s (k + 1)) (s k) := by
  intro x hx; induction hx with
  | intro x _ ih =>
    intro s hs0
    rcases hrdec (s 1) x with h1 | hn1
    · obtain ⟨k, hk⟩ := ih (s 1) h1 (fun k ↦ s (k + 1)) rfl; exact ⟨k + 1, hk⟩
    · exact ⟨0, hs0 ▸ hn1⟩

/-- Conditional constructive implication: `WFAcc ∧ RDec → WFSeq`. -/
@[constructive_zf] theorem wfAcc_and_rDec_imp_wfSeq {r : α → α → Prop}
    (hacc : WFAcc r) (hrdec : RDec r) : WFSeq r :=
  fun s ↦ wfSeq_at_of_acc_of_rDec hrdec (hacc (s 0)) s rfl

/-- Conditional constructive implication: `WFCorNeg ∧ AccCor → WFAccNeg` for
`Prop`-`IsCoreductive`. -/
@[constructive_zf] theorem wfCorNeg_and_accCor_imp_wfAccNeg {r : α → α → Prop}
    (hcneg : WFCorNeg r) (hacc : AccCor r) : WFAccNeg r := hcneg (Acc r) hacc

end ConstructiveImplications

section ObservationsAndCorNeg

variable {α : Type u}

@[constructive_zf] private lemma not_not_of_isCoreductive_of_acc {r : α → α → Prop}
    {P : α → Prop} (hcor : IsCoreductive r P) : ∀ {x : α}, Acc r x → ¬¬ P x := by
  intro x hx; induction hx with
  | intro x _ ih => exact fun hnx ↦ let ⟨y, hyx, hny⟩ := hcor x hnx; ih y hyx hny

/-- Constructive coreductivity negation: `WFAccNeg → WFCorNeg` for `Prop`-`IsCoreductive`. -/
@[constructive_zf] theorem wfAccNeg_imp_wfCorNeg {r : α → α → Prop} (h : WFAccNeg r) :
    WFCorNeg r := fun _ hcor x hnx ↦ h x fun hacc ↦ not_not_of_isCoreductive_of_acc hcor hacc hnx

/-- `WFMinDNENeg → WFCorNeg` constructively for `Prop`-`IsCoreductive`. -/
@[constructive_zf] theorem wfMinDNENeg_imp_wfCorNeg {r : α → α → Prop} (h : WFMinDNENeg r) :
    WFCorNeg r := fun P hcor x hnx ↦
  h (fun y ↦ ¬ P y) ⟨x, hnx⟩ (fun _ hn3 hpy ↦ hn3 fun hnp ↦ hnp hpy)
    fun ⟨m, hnm, hmmin⟩ ↦ let ⟨y, hym, hny⟩ := hcor m hnm; hmmin y hym hny

/-- `WFMinNeg → WFCorNeg` constructively. -/
@[constructive_zf] theorem wfMinNeg_imp_wfCorNeg {r : α → α → Prop} (h : WFMinNeg r) :
    WFCorNeg r := wfMinDNENeg_imp_wfCorNeg (wfMinNeg_imp_wfMinDNENeg h)

/-- `WFMinDNE → WFCorNeg` constructively. -/
@[constructive_zf] theorem wfMinDNE_imp_wfCorNeg {r : α → α → Prop} (h : WFMinDNE r) :
    WFCorNeg r := wfMinDNENeg_imp_wfCorNeg (wfMinDNE_imp_wfMinDNENeg h)

/-- `WFMin → WFCorNeg` constructively. -/
@[constructive_zf] theorem wfMin_imp_wfCorNeg {r : α → α → Prop} (h : WFMin r) : WFCorNeg r :=
  wfMinNeg_imp_wfCorNeg (wfMin_imp_wfMinNeg h)

/-- `WFAcc → WFCorNeg` constructively. -/
@[constructive_zf] theorem wfAcc_imp_wfCorNeg {r : α → α → Prop} (h : WFAcc r) : WFCorNeg r :=
  wfAccNeg_imp_wfCorNeg (wfAcc_imp_wfAccNeg h)

/-- `WFInd → WFCorNeg` constructively. -/
@[constructive_zf] theorem wfInd_imp_wfCorNeg {r : α → α → Prop} (h : WFInd r) : WFCorNeg r :=
  wfAcc_imp_wfCorNeg (wfAcc_iff_wfInd.mpr h)

/-- `WFSeq → WFCorNeg` via `CoreductiveWitness` constructively. -/
@[constructive_zf] theorem wfSeq_imp_wfCorNeg_witness {r : α → α → Prop} (h : WFSeq r)
    {P : α → Prop} (cw : CoreductiveWitness r P) (x : α) : ¬¬ P x :=
  wfSeqNeg_imp_wfCorNeg_witness (wfSeq_imp_wfSeqNeg h) cw x

/-- `WFSeq → WFCorNeg` for `Prop`-`IsCoreductive` (uses `Classical.choice`). -/
theorem wfSeq_imp_wfCorNeg {r : α → α → Prop} (h : WFSeq r) : WFCorNeg r :=
  wfSeqNeg_imp_wfCorNeg (wfSeq_imp_wfSeqNeg h)

/-- Every one of the eleven well-foundedness properties implies `WFCorNeg` (`WFSeq`/`WFSeqNeg`
use `Classical.choice` for `Prop`-valued `IsCoreductive`). -/
theorem all_notions_imp_wfCorNeg {r : α → α → Prop} :
    (WFAcc r → WFCorNeg r) ∧ (WFInd r → WFCorNeg r) ∧ (WFCor r → WFCorNeg r) ∧
      (WFMin r → WFCorNeg r) ∧ (WFMinDNE r → WFCorNeg r) ∧ (WFSeq r → WFCorNeg r) ∧
      (WFAccNeg r → WFCorNeg r) ∧ (WFCorNeg r → WFCorNeg r) ∧ (WFMinNeg r → WFCorNeg r) ∧
      (WFMinDNENeg r → WFCorNeg r) ∧ (WFSeqNeg r → WFCorNeg r) :=
  ⟨wfAcc_imp_wfCorNeg, wfInd_imp_wfCorNeg, wfCor_imp_wfCorNeg, wfMin_imp_wfCorNeg,
    wfMinDNE_imp_wfCorNeg, wfSeq_imp_wfCorNeg, wfAccNeg_imp_wfCorNeg, id,
    wfMinNeg_imp_wfCorNeg, wfMinDNENeg_imp_wfCorNeg, wfSeqNeg_imp_wfCorNeg⟩

/-- Weak equivalence under `AccCor`: `WFAccNeg r ↔ WFCorNeg r` constructively. -/
@[constructive_zf] theorem wfAccNeg_iff_wfCorNeg_of_accCor {r : α → α → Prop} (h : AccCor r) :
    WFAccNeg r ↔ WFCorNeg r :=
  ⟨wfAccNeg_imp_wfCorNeg, fun c ↦ wfCorNeg_and_accCor_imp_wfAccNeg c h⟩

/-- Constructive 4-way equivalence of weak well-foundedness notions under `AccCor`. -/
@[constructive_zf] theorem wfWeakNotions_tfae_of_accCor_constructive {r : α → α → Prop}
    (h : AccCor r) : List.TFAE [WFAccNeg r, WFCorNeg r, WFMinNeg r, WFMinDNENeg r] := by
  refine List.tfae_of_forall (b := WFAccNeg r) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [Iff.rfl, (wfAccNeg_iff_wfCorNeg_of_accCor h).symm,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinNeg_imp_wfCorNeg m) h, wfAccNeg_imp_wfMinNeg⟩,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinDNENeg_imp_wfCorNeg m) h,
      wfAccNeg_imp_wfMinDNENeg⟩]

/-- Constructive 5-way equivalence of weak notions under `AccCorWitness`. -/
@[constructive_zf] theorem wfWeakNotions_witness_tfae_of_accCorWitness {r : α → α → Prop}
    (cw : AccCorWitness r) :
    List.TFAE [WFAccNeg r, WFCorNegWitness r, WFMinNeg r, WFMinDNENeg r, WFSeqNeg r] := by
  refine List.tfae_of_forall (b := WFAccNeg r) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl,
    ⟨fun c ↦ c (Acc r) cw, fun ha ↦ wfCorNegWitness_of_wfCorNeg (wfAccNeg_imp_wfCorNeg ha)⟩,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinNeg_imp_wfCorNeg m) cw.accCor,
      wfAccNeg_imp_wfMinNeg⟩,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinDNENeg_imp_wfCorNeg m) cw.accCor,
      wfAccNeg_imp_wfMinDNENeg⟩,
    ⟨fun s ↦ wfSeqNeg_imp_wfCorNeg_witness s cw, wfAccNeg_imp_wfSeqNeg⟩]

/-- 5-way equivalence of weak notions under `AccCor` (uses `Classical.choice` for `WFSeqNeg`). -/
theorem wfWeakNotions_tfae_of_accCor {r : α → α → Prop} (h : AccCor r) :
    List.TFAE [WFAccNeg r, WFCorNeg r, WFMinNeg r, WFMinDNENeg r, WFSeqNeg r] := by
  refine List.tfae_of_forall (b := WFAccNeg r) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, (wfAccNeg_iff_wfCorNeg_of_accCor h).symm,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinNeg_imp_wfCorNeg m) h, wfAccNeg_imp_wfMinNeg⟩,
    ⟨fun m ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfMinDNENeg_imp_wfCorNeg m) h,
      wfAccNeg_imp_wfMinDNENeg⟩,
    ⟨fun s ↦ wfCorNeg_and_accCor_imp_wfAccNeg (wfSeqNeg_imp_wfCorNeg s) h, wfAccNeg_imp_wfSeqNeg⟩]

@[constructive_zf] private lemma coreductive_split_list {r : α → α → Prop} (hrdec : RDec r)
    (hwda : WeakDecAcc r) (x : α) (l : List α) :
    (∃ y ∈ l, r y x ∧ ¬ Acc r y) ∨ (∀ y ∈ l, r y x → ¬¬ Acc r y) := by
  induction l with
  | nil => exact Or.inr fun _ hmem ↦ False.elim (List.not_mem_nil hmem)
  | cons a t ih =>
    rcases hwda a with hnna | hna
    · exact ih.elim (fun ⟨y, hy, h⟩ ↦ Or.inl ⟨y, List.mem_cons_of_mem a hy, h⟩) fun ht ↦
        Or.inr fun y hy ↦ (List.mem_cons.mp hy).elim (fun e _ ↦ e ▸ hnna) (ht y)
    · rcases hrdec a x with hax | hnax
      · exact Or.inl ⟨a, List.mem_cons_self, hax, hna⟩
      · exact ih.elim (fun ⟨y, hy, h⟩ ↦ Or.inl ⟨y, List.mem_cons_of_mem a hy, h⟩) fun ht ↦
          Or.inr fun y hy ↦ (List.mem_cons.mp hy).elim
            (fun e hx ↦ False.elim (hnax (e ▸ hx))) (ht y)

/-- Under `FBPred`, `RDec`, and `WeakDecAcc`, accessibility is constructively coreductive
(`AccCor`). -/
@[constructive_zf] theorem accCor_of_fbPred_of_rDec_of_weakDecAcc {r : α → α → Prop}
    (hfb : FBPred r) (hrdec : RDec r) (hwda : WeakDecAcc r) : AccCor r := fun x hnx ↦
  let ⟨xs, hxs⟩ := fbPred_iff_exists_list.mp hfb x
  (coreductive_split_list hrdec hwda x xs).elim (fun ⟨y, _, h⟩ ↦ ⟨y, h⟩) fun hall ↦
    False.elim (not_not_forall_mem_list xs (fun y hy hn ↦
      hn fun hrx ↦ False.elim (hall y hy hrx fun hacc ↦ hn fun _ ↦ hacc))
      fun hacc ↦ hnx (Acc.intro x fun y hyx ↦ hacc y (hxs y hyx) hyx))

end ObservationsAndCorNeg

section ClassicalEquivalence

variable {α : Type u}

/-- Classical proof of `AccCor r` under standard Lean axioms. -/
theorem accCor_classical (r : α → α → Prop) : AccCor r := by
  classical
  exact fun x hnx ↦ Classical.byContradiction fun hno ↦
    hnx (Acc.intro x fun y hyx ↦ Classical.byContradiction fun hny ↦ hno ⟨y, hyx, hny⟩)

/-- Classical proof of `WFAcc r → WFMin r`. -/
theorem wfAcc_imp_wfMin_classical {r : α → α → Prop} (h : WFAcc r) : WFMin r := by
  classical
  intro P ⟨x₀, hx₀⟩
  refine Acc.rec (motive := fun x _ ↦ P x → ∃ m, IsPMinimal r P m) (fun x _ ih hpx ↦ ?_)
    (h x₀) hx₀
  by_cases hex : ∃ y, r y x ∧ P y
  · exact let ⟨y, hyx, hpy⟩ := hex; ih y hyx hpy
  · exact ⟨x, hpx, fun y hyx hpy ↦ hex ⟨y, hyx, hpy⟩⟩

/-- Classical proof of `WFAcc r → WFCor r`. -/
theorem wfAcc_imp_wfCor_classical {r : α → α → Prop} (h : WFAcc r) : WFCor r := by
  classical
  exact fun P hcor x ↦ not_not.mp (wfAcc_imp_wfCorNeg h P hcor x)

/-- Classical equivalence of all eleven well-foundedness properties (`List.TFAE`). -/
theorem wfNotions_tfae (r : α → α → Prop) :
    List.TFAE
      [WFAcc r, WFInd r, WFCor r, WFMin r, WFMinDNE r, WFSeq r,
       WFAccNeg r, WFCorNeg r, WFMinNeg r, WFMinDNENeg r, WFSeqNeg r] := by
  classical
  have hc : WFCorNeg r → WFAcc r := fun h ↦
    wfAccNeg_and_accDNE_imp_wfAcc (wfCorNeg_and_accCor_imp_wfAccNeg h (accCor_classical r))
      (fun _ ↦ not_not.mp)
  refine List.tfae_of_forall (b := WFAcc r) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, wfAcc_iff_wfInd.symm,
    ⟨fun h ↦ hc (wfCor_imp_wfCorNeg h), wfAcc_imp_wfCor_classical⟩,
    ⟨wfMin_imp_wfAcc, wfAcc_imp_wfMin_classical⟩,
    ⟨fun h ↦ wfMinDNE_and_accDNE_imp_wfAcc h (fun _ ↦ not_not.mp),
      fun h ↦ wfMin_imp_wfMinDNE (wfAcc_imp_wfMin_classical h)⟩,
    ⟨fun h ↦ hc (wfSeq_imp_wfCorNeg h), fun h ↦ wfAcc_and_rDec_imp_wfSeq h (fun _ _ ↦ em _)⟩,
    ⟨fun h ↦ wfAccNeg_and_accDNE_imp_wfAcc h (fun _ ↦ not_not.mp), wfAcc_imp_wfAccNeg⟩,
    ⟨hc, wfAcc_imp_wfCorNeg⟩,
    ⟨fun h ↦ hc (wfMinNeg_imp_wfCorNeg h), fun h ↦ wfAccNeg_imp_wfMinNeg (wfAcc_imp_wfAccNeg h)⟩,
    ⟨fun h ↦ hc (wfMinDNENeg_imp_wfCorNeg h),
      fun h ↦ wfAccNeg_imp_wfMinDNENeg (wfAcc_imp_wfAccNeg h)⟩,
    ⟨fun h ↦ hc (wfSeqNeg_imp_wfCorNeg h), fun h ↦ wfAccNeg_imp_wfSeqNeg (wfAcc_imp_wfAccNeg h)⟩]

end ClassicalEquivalence

section ConstructiveTaboosAndRewriting

/-- Strict order `(· < ·)` on `ℕ` is accessibly well-founded (`WFAcc`). -/
@[constructive_zf] theorem wfAcc_nat_lt : WFAcc (· < · : ℕ → ℕ → Prop) :=
  Nat.lt_wfRel.wf.apply

/-- Constructive taboo: `WFMin (· < · : ℕ → ℕ → Prop)` implies `ExcludedMiddleProp`. -/
@[constructive_zf] theorem excludedMiddleProp_of_wfMin_nat_lt
    (hmin : WFMin (· < · : ℕ → ℕ → Prop)) : ExcludedMiddleProp := fun P ↦
  let ⟨_, hmP, hm⟩ := hmin (fun n : ℕ ↦ (n = 0 ∧ P) ∨ n = 1) ⟨1, Or.inr rfl⟩
  hmP.elim (fun h ↦ Or.inl h.2)
    fun h1 ↦ Or.inr fun hP ↦ hm 0 (h1 ▸ Nat.zero_lt_one) (Or.inl ⟨rfl, hP⟩)

/-- Constructive taboo: `WFAcc r → WFMin r` on `ℕ` implies `ExcludedMiddleProp`. -/
@[constructive_zf] theorem excludedMiddleProp_of_wfAcc_imp_wfMin
    (h : ∀ r : ℕ → ℕ → Prop, WFAcc r → WFMin r) : ExcludedMiddleProp :=
  excludedMiddleProp_of_wfMin_nat_lt (h _ wfAcc_nat_lt)

@[constructive_zf] private lemma wfMinDNE_nat_lt_aux (P : ℕ → Prop) (hdec : ∀ n, P n ∨ ¬ P n) :
    ∀ n : ℕ, (∃ m ≤ n, IsPMinimal (· < · : ℕ → ℕ → Prop) P m) ∨ ∀ m ≤ n, ¬ P m := by
  intro n; induction n with
  | zero =>
    exact (hdec 0).elim
      (fun h0 ↦ Or.inl ⟨0, Nat.le_refl 0, h0, fun k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩)
      fun hn0 ↦ Or.inr fun m hm ↦ (Nat.eq_zero_of_le_zero hm) ▸ hn0
  | succ n ih =>
    exact ih.elim (fun ⟨m, hmn, hm⟩ ↦ Or.inl ⟨m, Nat.le_succ_of_le hmn, hm⟩)
      fun hno ↦ (hdec (n + 1)).elim
        (fun h1 ↦ Or.inl ⟨n + 1, Nat.le_refl (n + 1), h1,
          fun k hk ↦ hno k (Nat.le_of_lt_succ hk)⟩)
        fun hn1 ↦ Or.inr fun m hm ↦ (Nat.eq_or_lt_of_le hm).elim
          (fun h ↦ h ▸ hn1) (fun hlt ↦ hno m (Nat.le_of_lt_succ hlt))

/-- Constructive equivalence: `ExcludedMiddleProp ↔ WFMin (· < · : ℕ → ℕ → Prop)`. -/
@[constructive_zf] theorem excludedMiddleProp_iff_wfMin_nat_lt :
    ExcludedMiddleProp ↔ WFMin (· < · : ℕ → ℕ → Prop) := by
  refine ⟨fun hem P ⟨n₀, hn₀⟩ ↦ ?_, excludedMiddleProp_of_wfMin_nat_lt⟩
  exact (wfMinDNE_nat_lt_aux P (fun n ↦ hem (P n)) n₀).elim (fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩)
    fun hno ↦ False.elim (hno n₀ (Nat.le_refl n₀) hn₀)

/-- Constructive equivalence: `WFAcc r → WFMin r` on `ℕ` is equivalent to
`ExcludedMiddleProp`. -/
@[constructive_zf] theorem excludedMiddleProp_iff_wfAcc_imp_wfMin :
    ExcludedMiddleProp ↔ ∀ r : ℕ → ℕ → Prop, WFAcc r → WFMin r := by
  refine ⟨fun hem r hacc P ⟨x₀, hx₀⟩ ↦ ?_, excludedMiddleProp_of_wfAcc_imp_wfMin⟩
  refine Acc.rec (motive := fun x _ ↦ P x → ∃ m, IsPMinimal r P m) (fun x _ ih hpx ↦ ?_)
    (hacc x₀) hx₀
  exact (hem (∃ y, r y x ∧ P y)).elim (fun ⟨y, hyx, hpy⟩ ↦ ih y hyx hpy)
    fun hno ↦ ⟨x, hpx, fun y hyx hpy ↦ hno ⟨y, hyx, hpy⟩⟩

/-- Constructive reversal: `WFMinDNE (· < · : ℕ → ℕ → Prop)` is constructively equivalent to
`WeakExcludedMiddleProp`. -/
@[constructive_zf] theorem weakExcludedMiddle_iff_wfMinDNE_nat_lt :
    WeakExcludedMiddleProp ↔ WFMinDNE (· < · : ℕ → ℕ → Prop) := by
  constructor
  · intro hwem P ⟨n₀, hn₀⟩ hdne
    have hdec : ∀ n, P n ∨ ¬ P n := fun n ↦
      (hwem (P n)).elim (fun hnnp ↦ Or.inl (hdne n hnnp)) Or.inr
    exact (wfMinDNE_nat_lt_aux P hdec n₀).elim (fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩)
      fun hno ↦ False.elim (hno n₀ (Nat.le_refl n₀) hn₀)
  · intro hmin Q
    let P : ℕ → Prop := fun n ↦ (n = 0 ∧ ¬¬ Q) ∨ n = 1
    have hdne : ∀ n, ¬¬ P n → P n := fun n hn ↦
      if hn1 : n = 1 then Or.inr hn1
      else if hn0 : n = 0 then Or.inl ⟨hn0, fun hnq ↦ hn fun h ↦
        h.elim (fun h0 ↦ h0.2 hnq) (fun h1 ↦ hn1 h1)⟩
      else False.elim (hn fun h ↦ h.elim (fun h0 ↦ hn0 h0.1) hn1)
    obtain ⟨_, hmP, hm⟩ := hmin P ⟨1, Or.inr rfl⟩ hdne
    exact hmP.elim (fun h ↦ Or.inl h.2)
      fun h1 ↦ Or.inr fun hQ ↦ hm 0 (h1 ▸ Nat.zero_lt_one) (Or.inl ⟨rfl, fun hnq ↦ hnq hQ⟩)

/-- Constructive taboo: `WFAcc r → WFMinDNE r` on `ℕ` implies `WeakExcludedMiddleProp`. -/
@[constructive_zf] theorem weakExcludedMiddle_of_wfAcc_imp_wfMinDNE
    (h : ∀ r : ℕ → ℕ → Prop, WFAcc r → WFMinDNE r) : WeakExcludedMiddleProp :=
  weakExcludedMiddle_iff_wfMinDNE_nat_lt.mpr (h _ wfAcc_nat_lt)

/-- `WFMinDNE (· < · : ℕ → ℕ → Prop)` implies weak decidability of every predicate on `ℕ`. -/
@[constructive_zf] theorem wfMinDNE_nat_lt_imp_weakly_decidable
    (hmin : WFMinDNE (· < · : ℕ → ℕ → Prop)) (P : ℕ → Prop) (n : ℕ) : ¬¬ P n ∨ ¬ P n :=
  weakExcludedMiddle_iff_wfMinDNE_nat_lt.mpr hmin (P n)

/-- Constructive equivalence of `WFMinDNE (· < ·)` with weak decidability on `ℕ`. -/
@[constructive_zf] theorem wfMinDNE_nat_lt_iff_weakly_decidable :
    WFMinDNE (· < · : ℕ → ℕ → Prop) ↔ ∀ (P : ℕ → Prop) (n : ℕ), ¬¬ P n ∨ ¬ P n :=
  ⟨wfMinDNE_nat_lt_imp_weakly_decidable,
    fun hw ↦ weakExcludedMiddle_iff_wfMinDNE_nat_lt.mp fun Q ↦ hw (fun _ ↦ Q) 0⟩

/-- Constructively, `WFMin (flip r)` implies global weak normalization `IsWeaklyNormalizing r`. -/
@[constructive_zf] theorem isWeaklyNormalizing_of_wfMin_flip {α : Type u} {r : α → α → Prop}
    (hmin : WFMin (flip r)) : IsWeaklyNormalizing r := by
  rw [isWeaklyNormalizing_iff]; intro x; rw [isWeaklyNormalizingAt_iff]
  obtain ⟨n, hxn, hminn⟩ := hmin (fun y ↦ Relation.ReflTransGen r x y) ⟨x, .refl⟩
  exact ⟨n, hxn, fun y hny ↦ hminn y hny (hxn.tail hny)⟩

end ConstructiveTaboosAndRewriting

section Witnesses

/-- Non-vacuity witness: strict order on `ℕ` satisfies `WFAcc`, `WFInd`, and `AccCor`. -/
@[constructive_zf] theorem witness_wfAcc_nat :
    WFAcc (· < · : ℕ → ℕ → Prop) ∧ WFInd (· < · : ℕ → ℕ → Prop) ∧
      AccCor (· < · : ℕ → ℕ → Prop) :=
  ⟨wfAcc_nat_lt, wfAcc_iff_wfInd.mp wfAcc_nat_lt, fun x hnx ↦ False.elim (hnx (wfAcc_nat_lt x))⟩

/-- Negative witness on `Bool`: a reflexive relation failing `WFAcc` and `WFSeqNeg`. -/
@[constructive_zf] theorem witness_not_wfAcc_bool :
    ∃ r : Bool → Bool → Prop, ¬ WFAcc r ∧ ¬ WFSeqNeg r := by
  refine ⟨fun x y ↦ x = true ∧ y = true, fun h ↦ ?_, fun h ↦
    wfSeqNeg_iff.mp h (fun _ ↦ true) (isDecreasingSeq_iff.mpr fun _ ↦ ⟨rfl, rfl⟩)⟩
  have hloop : ∀ b : Bool, Acc (fun x y : Bool ↦ x = true ∧ y = true) b → b = true → False := by
    intro b hb; induction hb with | intro x _ ih => exact fun hx ↦ ih x ⟨hx, hx⟩ hx
  exact hloop true (h true) rfl

end Witnesses

end Papers.arxiv_2603_10936
