module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "A Non-CDCL SAT Solver with
   Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver", arXiv:2608.24255,
   https://arxiv.org/abs/2608.24255, DOI: https://doi.org/10.4204/EPTCS.451.15. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.ClauseSet.Satisfiable
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise

/-!
# Core Definitions for CSFLOC and Watched-Literal Prefix Propagation

This module defines the propositional carriers, counter-to-full-length-clause encoding, block
arithmetic, subsumption, semantic entailment, resolution derivations, partial-assignment unit and
conflict predicates, and prefix-valid causes from Sections 3 and 4.1 of Gábor Kusper,
*A Non-CDCL SAT Solver with Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver*
(`arXiv:2608.24255`).

Variables $x_1, \dots, x_n$ are indexed by `Fin n` (zero-based, so `i : Fin n` corresponds to
$x_{i+1}$ and level-$i$ blocks have size $2^{n - 1 - i}$). Clauses are represented as finite sets
of literals `Finset (Cslib.Logic.PL.Literal (Fin n))` and CNF formulas as
`Cslib.Logic.PL.ClauseSet (Fin n)`.

## Main definitions

* `ClauseSat`, `Entails`, `IsTautology`, `resolvent`, `resolutionStep`, `Derives`: clause
  semantics, entailment ($S \models D$), tautologies, and resolution derivations.
* `IsFullLengthClause`, `fullLengthClauses`, `counterBit`, `flc`, `flcComplement`,
  `counterAssign`: full-length clauses, MSB-first binary counter encoding $\mathsf{FLC}(b)$, and
  complement assignment $\alpha(b) = \overline{\mathsf{FLC}(b)}$.
* `lastVar`, `lastPos`, `blockSize`, `nextBoundary`, `jumpIncrement`: last variable $\mathsf{last}$,
  last positive bit $\mathsf{lastpos}$, level-$j$ block size $B = 2^{n-1-j}$, next block boundary
  $(q+1)B$, and jump increment $B - (\mathit{count} \bmod B)$.
* `Subsumes`, `IsJumpCause`: Definition 1 (subsumption and counter-jump cause).
* `prefixAssign`, `LitTrueUnder`, `LitFalseUnder`, `LitUnassignedUnder`, `IsUnitUnder`,
  `IsConflictUnder`, `IsRelevantLit`: Section 4.1 prefix-propagation terminology.
* `IsPrefixValid`, `OppositePrefixValid`: Definition 2 (`def:prefix-valid`, prefix-valid causes
  and opposite prefix-valid causes).
-/

public section

namespace Papers.arxiv_2608_24255

open Cslib.Logic.PL
open Cslib.BitString

/-! ### Clause Semantics, Entailment, Tautologies, and Resolution -/

section ClauseSemantics

variable {V : Type*}

/-- A truth assignment `α` satisfies a clause `D` when some literal in `D` holds under `α`. -/
@[expose] def ClauseSat (D : Finset (Literal V)) (α : V → Bool) : Prop :=
  ∃ l ∈ D, α l.1 = l.2

instance (D : Finset (Literal V)) (α : V → Bool) : Decidable (ClauseSat D α) :=
  inferInstanceAs (Decidable (∃ l ∈ D, α l.1 = l.2))

/-- A clause set `S` satisfies `α` if and only if every clause in `S` is satisfied by `α`. -/
theorem clauseSet_sat_iff_forall_clauseSat (S : ClauseSet V) (α : V → Bool) :
    S.Sat α ↔ ∀ D ∈ S, ClauseSat D α :=
  Iff.rfl

/-- An empty clause is never satisfied. -/
@[simp] theorem not_clauseSat_empty (α : V → Bool) : ¬ ClauseSat (∅ : Finset (Literal V)) α := by
  simp [ClauseSat]

/-- Clause satisfaction is monotone with respect to subset inclusion. -/
theorem ClauseSat.mono {D C : Finset (Literal V)} {α : V → Bool} (hsub : D ⊆ C)
    (hD : ClauseSat D α) : ClauseSat C α := by
  obtain ⟨l, hl, hval⟩ := hD
  exact ⟨l, hsub hl, hval⟩

/-- Semantic entailment $S \models D$: every model of the clause set `S` satisfies `D`. -/
def Entails (S : ClauseSet V) (D : Finset (Literal V)) : Prop :=
  ∀ α : V → Bool, S.Sat α → ClauseSat D α

/-- Characterization of semantic entailment `Entails S D`. -/
theorem entails_iff {S : ClauseSet V} {D : Finset (Literal V)} :
    Entails S D ↔ ∀ α : V → Bool, S.Sat α → ClauseSat D α :=
  Iff.rfl

/-- Applying semantic entailment to a model of `S`. -/
theorem Entails.apply {S : ClauseSet V} {D : Finset (Literal V)} (h : Entails S D)
    {α : V → Bool} (hα : S.Sat α) : ClauseSat D α :=
  h α hα

/-- Every clause in `S` is entailed by `S`. -/
theorem entails_of_mem {S : ClauseSet V} {D : Finset (Literal V)} (hD : D ∈ S) :
    Entails S D :=
  fun _ hα => hα D hD

/-- Entailment is monotone with respect to clause inclusion. -/
theorem Entails.mono_clause {S : ClauseSet V} {D C : Finset (Literal V)} (hsub : D ⊆ C)
    (hD : Entails S D) : Entails S C :=
  fun α hα => (hD α hα).mono hsub

/-- Entailment of the empty clause implies unsatisfiability of `S`. -/
theorem not_satisfiable_of_entails_empty {S : ClauseSet V} (h : Entails S ∅) :
    ¬ S.Satisfiable := by
  rintro ⟨α, hα⟩
  exact not_clauseSat_empty α (h α hα)

/-- A clause is tautological if it contains both a literal and its negation. -/
def IsTautology (D : Finset (Literal V)) : Prop :=
  ∃ l ∈ D, l.negate ∈ D

/-- Characterization of tautological clauses. -/
theorem isTautology_iff {D : Finset (Literal V)} :
    IsTautology D ↔ ∃ l ∈ D, l.negate ∈ D :=
  Iff.rfl

instance [DecidableEq V] (D : Finset (Literal V)) : Decidable (IsTautology D) :=
  inferInstanceAs (Decidable (∃ l ∈ D, l.negate ∈ D))

/-- Every truth assignment satisfies a tautological clause. -/
theorem clauseSat_of_isTautology {D : Finset (Literal V)} (htaut : IsTautology D)
    (α : V → Bool) : ClauseSat D α := by
  obtain ⟨⟨v, b⟩, hl, hneg⟩ := htaut
  by_cases h : α v = b
  · exact ⟨(v, b), hl, h⟩
  · refine ⟨(v, !b), hneg, ?_⟩
    cases hα : α v <;> cases b <;> simp_all

/-- Standard set-based resolution of `P` (containing `(v, true)`) and `N` (containing
`(v, false)`) on variable `v`: $(P \setminus \{x_v\}) \cup (N \setminus \{\bar{x}_v\})$. -/
@[expose] def resolutionStep [DecidableEq V] (P N : Finset (Literal V)) (v : V) :
    Finset (Literal V) :=
  P.erase (v, true) ∪ N.erase (v, false)

/-- The symmetric resolvent formula from Theorem 1 (`thm:early-conflict-detection`):
$\mathsf{Res}_v(N, P) = (N \cup P) \setminus \{\bar{x}_v, x_v\}$, with duplicate literals
removed automatically by the `Finset` representation. -/
@[expose] def resolvent [DecidableEq V] (N P : Finset (Literal V)) (v : V) :
    Finset (Literal V) :=
  ((N ∪ P).erase (v, false)).erase (v, true)

/-- Membership in `resolutionStep P N v`. -/
theorem mem_resolutionStep [DecidableEq V] {P N : Finset (Literal V)} {v : V} {l : Literal V} :
    l ∈ resolutionStep P N v ↔ (l ∈ P ∧ l ≠ (v, true)) ∨ (l ∈ N ∧ l ≠ (v, false)) := by
  simp [resolutionStep, and_comm]

/-- Membership in `resolvent N P v`. -/
theorem mem_resolvent [DecidableEq V] {N P : Finset (Literal V)} {v : V} {l : Literal V} :
    l ∈ resolvent N P v ↔ (l ∈ N ∨ l ∈ P) ∧ l ≠ (v, false) ∧ l ≠ (v, true) := by
  simp [resolvent, and_assoc, and_comm]

/-- When `P` does not contain `(v, false)` and `N` does not contain `(v, true)`, the symmetric
resolvent `resolvent N P v` coincides with `resolutionStep P N v`. -/
theorem resolvent_eq_resolutionStep [DecidableEq V] {P N : Finset (Literal V)} {v : V}
    (hP : (v, false) ∉ P) (hN : (v, true) ∉ N) :
    resolvent N P v = resolutionStep P N v := by
  ext l
  simp only [mem_resolvent, mem_resolutionStep]
  constructor
  · rintro ⟨hN' | hP', hnf, hnt⟩
    · exact Or.inr ⟨hN', hnf⟩
    · exact Or.inl ⟨hP', hnt⟩
  · rintro (⟨hP', hnt⟩ | ⟨hN', hnf⟩)
    · refine ⟨Or.inr hP', ?_, hnt⟩
      rintro rfl
      exact hP hP'
    · refine ⟨Or.inl hN', hnf, ?_⟩
      rintro rfl
      exact hN hN'

/-- Soundness of one resolution step on truth assignments. -/
theorem clauseSat_resolutionStep [DecidableEq V] {P N : Finset (Literal V)} {v : V}
    {α : V → Bool} (hP : ClauseSat P α) (hN : ClauseSat N α) :
    ClauseSat (resolutionStep P N v) α := by
  cases hv : α v
  · obtain ⟨l, hl, hval⟩ := hP
    refine ⟨l, mem_resolutionStep.mpr (Or.inl ⟨hl, ?_⟩), hval⟩
    rintro rfl
    simp [hv] at hval
  · obtain ⟨l, hl, hval⟩ := hN
    refine ⟨l, mem_resolutionStep.mpr (Or.inr ⟨hl, ?_⟩), hval⟩
    rintro rfl
    simp [hv] at hval

/-- Soundness of one resolution step with respect to semantic entailment. -/
theorem entails_resolutionStep [DecidableEq V] {S : ClauseSet V} {P N : Finset (Literal V)}
    {v : V} (hP : Entails S P) (hN : Entails S N) :
    Entails S (resolutionStep P N v) :=
  fun α hα => clauseSat_resolutionStep (hP α hα) (hN α hα)

/-- Clauses derivable from a clause set `S` by resolution steps. -/
inductive Derives [DecidableEq V] (S : ClauseSet V) : Finset (Literal V) → Prop
  /-- Every clause of `S` is derivable. -/
  | mem {C : Finset (Literal V)} (hC : C ∈ S) : Derives S C
  /-- The resolution of two derivable clauses on a variable `v` appearing positively in `P`
  and negatively in `N` is derivable. -/
  | resolve {P N : Finset (Literal V)} (v : V) (hP : Derives S P) (hN : Derives S N)
      (hvP : (v, true) ∈ P) (hvN : (v, false) ∈ N) :
      Derives S (resolutionStep P N v)

/-- Every clause derivable by resolution from `S` is semantically entailed by `S`. -/
theorem Derives.entails [DecidableEq V] {S : ClauseSet V} {D : Finset (Literal V)}
    (h : Derives S D) : Entails S D := by
  induction h with
  | mem hC => exact entails_of_mem hC
  | resolve _ _ _ _ _ ihP ihN => exact entails_resolutionStep ihP ihN

end ClauseSemantics

/-! ### Full-Length Clauses and Counter Encoding -/

section FullLengthClauses

/-- A clause `C` over `Fin n` is a *full-length clause* if it contains exactly one literal over
every variable `i : Fin n` (Section 3, `main.tex`). -/
@[expose] def IsFullLengthClause {n : ℕ} (C : Finset (Literal (Fin n))) : Prop :=
  ∀ i : Fin n, (i, true) ∈ C ↔ (i, false) ∉ C

instance {n : ℕ} (C : Finset (Literal (Fin n))) : Decidable (IsFullLengthClause C) :=
  inferInstanceAs (Decidable (∀ i : Fin n, (i, true) ∈ C ↔ (i, false) ∉ C))

/-- Equivalent unique-polarity characterization of a full-length clause: for each variable `i`,
there is a unique Boolean polarity `b` such that `(i, b) ∈ C`. -/
theorem isFullLengthClause_iff_existsUnique {n : ℕ} {C : Finset (Literal (Fin n))} :
    IsFullLengthClause C ↔ ∀ i : Fin n, ∃! b : Bool, (i, b) ∈ C := by
  constructor
  · intro h i
    by_cases ht : (i, true) ∈ C
    · refine ⟨true, ht, ?_⟩
      intro b hb
      cases b
      · exact absurd hb ((h i).mp ht)
      · rfl
    · have hf : (i, false) ∈ C := by
        by_contra hnf
        exact ht ((h i).mpr hnf)
      refine ⟨false, hf, ?_⟩
      intro b hb
      cases b
      · rfl
      · exact absurd hb ht
  · intro h i
    obtain ⟨b, hb, huniq⟩ := h i
    cases b
    · constructor
      · intro ht
        exact absurd (huniq true ht) (by decide)
      · intro hnf
        exact absurd hb hnf
    · constructor
      · intro _ hf
        exact absurd (huniq false hf) (by decide)
      · intro _
        exact hb

/-- A full-length clause is never tautological. -/
theorem not_isTautology_of_isFullLengthClause {n : ℕ} {C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) : ¬ IsTautology C := by
  rintro ⟨⟨i, b⟩, hl, hneg⟩
  cases b
  · exact (hC i).mp hneg hl
  · exact (hC i).mp hl hneg

/-- Any subclause of a full-length clause is non-tautological. -/
theorem not_isTautology_of_subset_fullLength {n : ℕ} {D C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) (hsub : D ⊆ C) : ¬ IsTautology D := by
  rintro ⟨l, hl, hneg⟩
  exact not_isTautology_of_isFullLengthClause hC ⟨l, hsub hl, hsub hneg⟩

/-- The finite set of all full-length clauses over `Fin n`. -/
def fullLengthClauses (n : ℕ) : Finset (Finset (Literal (Fin n))) :=
  Finset.univ.filter IsFullLengthClause

/-- Membership in `fullLengthClauses n`. -/
@[simp] theorem mem_fullLengthClauses {n : ℕ} {C : Finset (Literal (Fin n))} :
    C ∈ fullLengthClauses n ↔ IsFullLengthClause C := by
  simp [fullLengthClauses]

/-- The `i`-th bit of an `n`-bit counter `count` in MSB-first order: bit `0` is the most
significant bit (weight $2^{n-1}$) and bit `n - 1` is the least significant bit (weight $2^0$). -/
@[expose] def counterBit (n count : ℕ) (i : Fin n) : Bool :=
  count.testBit (n - 1 - i.val)

/-- The full-length clause $\mathsf{FLC}(b)$ represented by the `n`-bit counter value `count`:
$\{x_i \mid b_i = 1\} \cup \{\bar{x}_i \mid b_i = 0\}$. -/
@[expose] def flc (n count : ℕ) : Finset (Literal (Fin n)) :=
  Finset.univ.image fun i : Fin n => (i, counterBit n count i)

/-- The candidate complement assignment $\overline{C}$ associated with a full-length clause `C`,
assigning each variable `i` to make its literal in `C` false. -/
@[expose] def flcComplement {n : ℕ} (C : Finset (Literal (Fin n))) (i : Fin n) : Bool :=
  decide ((i, false) ∈ C)

/-- The candidate assignment $\alpha(b) = \overline{\mathsf{FLC}(b)}$ for counter value `count`. -/
@[expose] def counterAssign (n count : ℕ) (i : Fin n) : Bool :=
  !(counterBit n count i)

/-- Every bit of the zero counter is `false`. -/
theorem counterBit_zero (n : ℕ) (i : Fin n) : counterBit n 0 i = false :=
  Nat.zero_testBit _

/-- The candidate assignment negates the counter bit. -/
theorem counterAssign_eq_not_counterBit (n count : ℕ) (i : Fin n) :
    counterAssign n count i = !(counterBit n count i) :=
  rfl

/-- A literal belongs to `flc n count` if and only if its polarity equals `counterBit n count`. -/
theorem mem_flc_iff {n count : ℕ} {l : Literal (Fin n)} :
    l ∈ flc n count ↔ counterBit n count l.1 = l.2 := by
  rcases l with ⟨i, b⟩
  simp only [flc, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨i, rfl, h⟩

/-- A literal does not belong to `flc n count` iff its polarity matches `counterAssign n count`. -/
theorem notMem_flc_iff_eq_counterAssign {n count : ℕ} {l : Literal (Fin n)} :
    l ∉ flc n count ↔ l.2 = counterAssign n count l.1 := by
  rw [mem_flc_iff, counterAssign_eq_not_counterBit]
  cases counterBit n count l.1 <;> cases l.2 <;> decide

/-- Every `flc n count` is a full-length clause. -/
theorem isFullLengthClause_flc (n count : ℕ) : IsFullLengthClause (flc n count) := by
  intro i
  simp only [mem_flc_iff]
  cases counterBit n count i <;> decide

/-- Every `flc n count` belongs to `fullLengthClauses n`. -/
theorem flc_mem_fullLengthClauses (n count : ℕ) : flc n count ∈ fullLengthClauses n :=
  mem_fullLengthClauses.mpr (isFullLengthClause_flc n count)

/-- For a full-length clause `C`, a literal belongs to `C` if and only if it evaluates to `false`
under the complement assignment `flcComplement C`. -/
theorem mem_iff_eval_flcComplement_false {n : ℕ} {C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) (l : Literal (Fin n)) :
    l ∈ C ↔ Literal.eval (flcComplement C) l = false := by
  rcases l with ⟨i, b⟩
  simp only [Literal.eval, flcComplement, beq_eq_false_iff_ne]
  cases b
  · constructor
    · intro hf
      simp [hf]
    · intro h
      by_contra hnf
      simp [hnf] at h
  · constructor
    · intro ht
      have hnf : (i, false) ∉ C := (hC i).mp ht
      simp [hnf]
    · intro h
      have hnf : (i, false) ∉ C := by
        intro hf
        simp [hf] at h
      exact (hC i).mpr hnf

/-- For a full-length clause `C`, a literal evaluates to `true` under `flcComplement C` if and only
if it does not belong to `C`. -/
theorem eval_flcComplement_true_iff_notMem {n : ℕ} {C : Finset (Literal (Fin n))}
    (hC : IsFullLengthClause C) (l : Literal (Fin n)) :
    Literal.eval (flcComplement C) l = true ↔ l ∉ C := by
  have h := mem_iff_eval_flcComplement_false hC l
  cases he : Literal.eval (flcComplement C) l <;> simp_all

/-- The complement assignment of `flc n count` is `counterAssign n count`. -/
theorem flcComplement_flc (n count : ℕ) : flcComplement (flc n count) = counterAssign n count := by
  funext i
  simp only [flcComplement, counterAssign, mem_flc_iff]
  cases counterBit n count i <;> decide

/-- A literal belongs to `flc n count` if and only if it is false under `counterAssign n count`. -/
theorem mem_flc_iff_eval_counterAssign_false {n count : ℕ} (l : Literal (Fin n)) :
    l ∈ flc n count ↔ Literal.eval (counterAssign n count) l = false := by
  rw [← flcComplement_flc]
  exact mem_iff_eval_flcComplement_false (isFullLengthClause_flc n count) l

/-- Distinct `n`-bit counters have distinct MSB-first bit vectors. -/
theorem counterBit_inj {n c₁ c₂ : ℕ} (h₁ : c₁ < 2 ^ n) (h₂ : c₂ < 2 ^ n)
    (heq : ∀ i : Fin n, counterBit n c₁ i = counterBit n c₂ i) : c₁ = c₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have h := heq ⟨n - 1 - k, by omega⟩
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    simpa [counterBit, hidx] using h
  · have hlt₁ : c₁ < 2 ^ k := lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt₂ : c₂ < 2 ^ k := lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt₁, Nat.testBit_lt_two_pow hlt₂]

/-- The map `count ↦ flc n count` is injective on `{0, …, 2^n - 1}`. -/
theorem flc_inj {n c₁ c₂ : ℕ} (h₁ : c₁ < 2 ^ n) (h₂ : c₂ < 2 ^ n)
    (heq : flc n c₁ = flc n c₂) : c₁ = c₂ := by
  apply counterBit_inj h₁ h₂
  intro i
  have hm : (i, counterBit n c₁ i) ∈ flc n c₂ := heq ▸ mem_flc_iff.mpr rfl
  exact (mem_flc_iff.mp hm).symm

/-- Every Boolean assignment to `Fin n` is the bit vector of a unique `n`-bit counter. -/
theorem exists_counterBit_eq {n : ℕ} (f : Fin n → Bool) :
    ∃ count < 2 ^ n, ∀ i : Fin n, counterBit n count i = f i := by
  let g : Fin (2 ^ n) → (Fin n → Bool) := fun c => counterBit n c.val
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ heq
    exact Fin.ext (counterBit_inj c₁.isLt c₂.isLt (congrFun heq))
  have hcard : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hg_surj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩ |>.2
  obtain ⟨⟨count, hlt⟩, hc⟩ := hg_surj f
  exact ⟨count, hlt, congrFun hc⟩

/-- Every truth assignment `α : Fin n → Bool` is `counterAssign n count` for some `count < 2^n`. -/
theorem exists_counterAssign_eq {n : ℕ} (α : Fin n → Bool) :
    ∃ count < 2 ^ n, counterAssign n count = α := by
  obtain ⟨count, hlt, hbits⟩ := exists_counterBit_eq (fun i => !(α i))
  refine ⟨count, hlt, ?_⟩
  funext i
  simp [counterAssign, hbits i]

/-- Every full-length clause over `Fin n` equals `flc n count` for some `count < 2^n`. -/
theorem exists_flc_eq {n : ℕ} {C : Finset (Literal (Fin n))} (hC : IsFullLengthClause C) :
    ∃ count < 2 ^ n, flc n count = C := by
  obtain ⟨count, hlt, hbits⟩ := exists_counterBit_eq (fun i => decide ((i, true) ∈ C))
  refine ⟨count, hlt, ?_⟩
  ext ⟨i, b⟩
  rw [mem_flc_iff, hbits i]
  cases b
  · simp [hC i]
  · simp

/-- `fullLengthClauses n` is the image of `Finset.range (2 ^ n)` under `flc n`. -/
theorem fullLengthClauses_eq_image_flc (n : ℕ) :
    fullLengthClauses n = (Finset.range (2 ^ n)).image (flc n) := by
  ext C
  simp only [mem_fullLengthClauses, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hC
    exact exists_flc_eq hC
  · rintro ⟨c, _, rfl⟩
    exact isFullLengthClause_flc n c

/-- There are exactly $2^n$ full-length clauses over $n$ variables. -/
theorem card_fullLengthClauses (n : ℕ) : (fullLengthClauses n).card = 2 ^ n := by
  rw [fullLengthClauses_eq_image_flc, Finset.card_image_of_injOn]
  · simp
  · intro c₁ hc₁ c₂ hc₂ heq
    exact flc_inj (Finset.mem_range.mp hc₁) (Finset.mem_range.mp hc₂) heq

/-- Two full-length clauses with equal complement assignments are equal. -/
theorem eq_of_flcComplement_eq {n : ℕ} {C₁ C₂ : Finset (Literal (Fin n))}
    (h₁ : IsFullLengthClause C₁) (h₂ : IsFullLengthClause C₂)
    (heq : flcComplement C₁ = flcComplement C₂) : C₁ = C₂ := by
  ext l
  rw [mem_iff_eval_flcComplement_false h₁, mem_iff_eval_flcComplement_false h₂, heq]

/-- Every truth assignment `α : Fin n → Bool` is `flcComplement C` for a full-length clause `C`. -/
theorem exists_flcComplement_eq {n : ℕ} (α : Fin n → Bool) :
    ∃ C, IsFullLengthClause C ∧ flcComplement C = α := by
  obtain ⟨count, _, hα⟩ := exists_counterAssign_eq α
  exact ⟨flc n count, isFullLengthClause_flc n count, by rw [flcComplement_flc, hα]⟩

end FullLengthClauses

/-! ### Last Variable, Last Positive Bit, and Block Arithmetic -/

section BlockArithmetic

/-- The largest variable index occurring in a non-empty clause `D`:
$\mathsf{last}(D) = \max \{i \mid D \text{ contains a literal over } x_i\}$. -/
@[expose] def lastVar {n : ℕ} (D : Finset (Literal (Fin n))) (hD : D.Nonempty) : Fin n :=
  (D.image Prod.fst).max' (hD.image Prod.fst)

/-- Every literal in `D` has variable index at most `lastVar D hD`. -/
theorem fst_le_lastVar {n : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty)
    {l : Literal (Fin n)} (hl : l ∈ D) : l.1 ≤ lastVar D hD :=
  Finset.le_max' (D.image Prod.fst) l.1 (Finset.mem_image_of_mem Prod.fst hl)

/-- `D` contains some literal over `lastVar D hD`. -/
theorem exists_mem_fst_eq_lastVar {n : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty) :
    ∃ l ∈ D, l.1 = lastVar D hD := by
  have hmem : lastVar D hD ∈ D.image Prod.fst := Finset.max'_mem (D.image Prod.fst) _
  exact Finset.mem_image.mp hmem

/-- Characterization of `lastVar D hD ≤ i`. -/
theorem lastVar_le_iff {n : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty) {i : Fin n} :
    lastVar D hD ≤ i ↔ ∀ l ∈ D, l.1 ≤ i := by
  constructor
  · intro h l hl
    exact le_trans (fst_le_lastVar hD hl) h
  · intro h
    exact Finset.max'_le _ _ _ (by
      intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      exact h l hl)

/-- Characterization of `lastVar D hD < i`. -/
theorem lastVar_lt_iff {n : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty) {i : Fin n} :
    lastVar D hD < i ↔ ∀ l ∈ D, l.1 < i := by
  constructor
  · intro h l hl
    exact lt_of_le_of_lt (fst_le_lastVar hD hl) h
  · intro h
    obtain ⟨l, hl, hlast⟩ := exists_mem_fst_eq_lastVar hD
    rw [← hlast]
    exact h l hl

/-- Equality criterion for `lastVar D hD = i`. -/
theorem lastVar_eq_of_mem_of_le {n : ℕ} {D : Finset (Literal (Fin n))} (hD : D.Nonempty)
    {i : Fin n} {l : Literal (Fin n)} (hl : l ∈ D) (hli : l.1 = i) (hle : ∀ m ∈ D, m.1 ≤ i) :
    lastVar D hD = i :=
  le_antisymm ((lastVar_le_iff hD).mpr hle) (hli ▸ fst_le_lastVar hD hl)

/-- The last positive bit index of a clause `C` over `n > 0` variables:
$\mathsf{lastpos}(C) = \max(\{i \mid x_i \in C\} \cup \{0\})$ (zero-based equivalent of
$\max(\{i \mid x_i \in C\} \cup \{1\})$). -/
@[expose] def lastPos {n : ℕ} (hn : 0 < n) (C : Finset (Literal (Fin n))) : Fin n :=
  (insert ⟨0, hn⟩ (Finset.univ.filter fun i : Fin n => (i, true) ∈ C)).max'
    (Finset.insert_nonempty _ _)

/-- Every positive literal `(i, true) ∈ C` satisfies `i ≤ lastPos hn C`. -/
theorem le_lastPos_of_pos_mem {n : ℕ} (hn : 0 < n) {C : Finset (Literal (Fin n))} {i : Fin n}
    (hi : (i, true) ∈ C) : i ≤ lastPos hn C :=
  Finset.le_max' _ i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

/-- Any variable strictly after `lastPos hn C` does not occur positively in `C`. -/
theorem not_pos_mem_of_lastPos_lt {n : ℕ} (hn : 0 < n) {C : Finset (Literal (Fin n))} {i : Fin n}
    (hi : lastPos hn C < i) : (i, true) ∉ C :=
  fun hmem => not_le_of_gt hi (le_lastPos_of_pos_mem hn hmem)

/-- If `lastPos hn C` is strictly positive, then `(lastPos hn C, true) ∈ C`. -/
theorem pos_mem_lastPos_of_pos {n : ℕ} (hn : 0 < n) {C : Finset (Literal (Fin n))}
    (hpos : 0 < (lastPos hn C).val) : (lastPos hn C, true) ∈ C := by
  have hmem := Finset.max'_mem
    (insert ⟨0, hn⟩ (Finset.univ.filter fun i : Fin n => (i, true) ∈ C))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | hfilt
  · have : (lastPos hn C).val = 0 := congrArg Fin.val h0
    omega
  · exact (Finset.mem_filter.mp hfilt).2

/-- Upper bound criterion for `lastPos hn C ≤ j`. -/
theorem lastPos_le_iff {n : ℕ} (hn : 0 < n) {C : Finset (Literal (Fin n))} {j : Fin n} :
    lastPos hn C ≤ j ↔ ∀ i : Fin n, (i, true) ∈ C → i ≤ j := by
  constructor
  · intro h i hi
    exact le_trans (le_lastPos_of_pos_mem hn hi) h
  · intro h
    refine Finset.max'_le _ _ _ ?_
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hfilt
    · exact Nat.zero_le j.val
    · exact h i (Finset.mem_filter.mp hfilt).2

/-- Size $B = 2^{n - 1 - i}$ of a level-`i` block (zero-based equivalent of $2^{n - i}$). -/
@[expose] def blockSize (n : ℕ) (i : Fin n) : ℕ :=
  2 ^ (n - 1 - i.val)

/-- Every block size is positive. -/
theorem blockSize_pos (n : ℕ) (i : Fin n) : 0 < blockSize n i :=
  Nat.two_pow_pos _

/-- Smaller variable index yields a strictly larger block size. -/
theorem blockSize_lt_of_lt {n : ℕ} {j i : Fin n} (hji : j < i) :
    blockSize n i < blockSize n j :=
  Nat.pow_lt_pow_right (by omega) (by omega)

/-- Smaller or equal variable index yields a greater or equal block size. -/
theorem blockSize_le_of_le {n : ℕ} {j i : Fin n} (hji : j ≤ i) :
    blockSize n i ≤ blockSize n j :=
  Nat.pow_le_pow_right (by omega) (by omega)

/-- A deeper level's block size divides any shallower level's block size. -/
theorem blockSize_dvd_of_le {n : ℕ} {j i : Fin n} (hji : j ≤ i) :
    blockSize n i ∣ blockSize n j :=
  Nat.pow_dvd_pow 2 (by omega)

/-- Every block size divides $2^n$. -/
theorem blockSize_dvd_two_pow (n : ℕ) (i : Fin n) : blockSize n i ∣ 2 ^ n :=
  Nat.pow_dvd_pow 2 (by omega)

/-- Stepping one level earlier doubles the block size. -/
theorem blockSize_pred {n : ℕ} {s : Fin n} (hs : 0 < s.val) :
    blockSize n ⟨s.val - 1, by omega⟩ = 2 * blockSize n s := by
  simp only [blockSize]
  have hexp : n - 1 - (s.val - 1) = (n - 1 - s.val) + 1 := by omega
  rw [hexp, Nat.pow_succ, Nat.mul_comm]

/-- For strictly shallower level `j < m`, twice the level-`m` block size divides the level-`j`
block size. -/
theorem two_mul_blockSize_dvd_of_lt {n : ℕ} {j m : Fin n} (hjm : j < m) :
    2 * blockSize n m ∣ blockSize n j := by
  have hpow : 2 * blockSize n m = 2 ^ (n - 1 - m.val + 1) := by
    rw [blockSize, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, blockSize]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Bit `i` of `b` is `true` iff `(b / blockSize n i) % 2 = 1`. -/
theorem counterBit_eq_true_iff_div_mod {n b : ℕ} {i : Fin n} :
    counterBit n b i = true ↔ (b / blockSize n i) % 2 = 1 := by
  rw [counterBit, blockSize, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- Bit `i` of `b` is `false` iff `(b / blockSize n i) % 2 = 0`. -/
theorem counterBit_eq_false_iff_div_mod {n b : ℕ} {i : Fin n} :
    counterBit n b i = false ↔ (b / blockSize n i) % 2 = 0 := by
  rw [counterBit, blockSize, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

/-- The next level-`i` block boundary $(q + 1) B$ where $q = \lfloor \mathit{count} / B \rfloor$
and $B = 2^{n - 1 - i}$. -/
@[expose] def nextBoundary (n count : ℕ) (i : Fin n) : ℕ :=
  (count / blockSize n i + 1) * blockSize n i

/-- Dividing `nextBoundary n count i` by `blockSize n i` yields `count / blockSize n i + 1`. -/
theorem div_blockSize_nextBoundary (n count : ℕ) (i : Fin n) :
    nextBoundary n count i / blockSize n i = count / blockSize n i + 1 :=
  Nat.mul_div_cancel _ (blockSize_pos n i)

/-- The general CSFLOC-WL counter increment $B - (\mathit{count} \bmod B)$ moving `count` to
`nextBoundary n count i`. -/
@[expose] def jumpIncrement (n count : ℕ) (i : Fin n) : ℕ :=
  blockSize n i - count % blockSize n i

/-- Adding `jumpIncrement n count i` to `count` lands exactly on `nextBoundary n count i`. -/
theorem count_add_jumpIncrement (n count : ℕ) (i : Fin n) :
    count + jumpIncrement n count i = nextBoundary n count i := by
  have hmod : count % blockSize n i < blockSize n i := Nat.mod_lt count (blockSize_pos n i)
  have hdiv : blockSize n i * (count / blockSize n i) + count % blockSize n i = count :=
    Nat.div_add_mod count (blockSize n i)
  unfold jumpIncrement nextBoundary
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (count / blockSize n i)]
  omega

/-- Every `jumpIncrement` is strictly positive. -/
theorem jumpIncrement_pos (n count : ℕ) (i : Fin n) : 0 < jumpIncrement n count i := by
  have hmod : count % blockSize n i < blockSize n i := Nat.mod_lt count (blockSize_pos n i)
  unfold jumpIncrement
  omega

/-- Every `jumpIncrement` is at most `blockSize n i`. -/
theorem jumpIncrement_le_blockSize (n count : ℕ) (i : Fin n) :
    jumpIncrement n count i ≤ blockSize n i :=
  Nat.sub_le _ _

/-- `count` is strictly below `nextBoundary n count i`. -/
theorem lt_nextBoundary (n count : ℕ) (i : Fin n) : count < nextBoundary n count i := by
  rw [← count_add_jumpIncrement]
  have := jumpIncrement_pos n count i
  omega

/-- For `count < 2^n`, the next level-`i` boundary never exceeds `2^n`. -/
theorem nextBoundary_le_two_pow {n count : ℕ} (hcount : count < 2 ^ n) (i : Fin n) :
    nextBoundary n count i ≤ 2 ^ n := by
  obtain ⟨k, hk⟩ := blockSize_dvd_two_pow n i
  have hB : 0 < blockSize n i := blockSize_pos n i
  have hq : count / blockSize n i < k := by
    rw [Nat.div_lt_iff_lt_mul hB]
    rw [Nat.mul_comm, ← hk]
    exact hcount
  unfold nextBoundary
  calc
    (count / blockSize n i + 1) * blockSize n i ≤ k * blockSize n i :=
      Nat.mul_le_mul_right _ hq
    _ = 2 ^ n := by rw [Nat.mul_comm, ← hk]

/-- For any `c` between `count` and `nextBoundary n count i`, `c` has the same level-`i` block
quotient as `count`. -/
theorem div_blockSize_eq_of_mem_jump {n count c : ℕ} {i : Fin n} (hle : count ≤ c)
    (hlt : c < nextBoundary n count i) : c / blockSize n i = count / blockSize n i := by
  have hB : 0 < blockSize n i := blockSize_pos n i
  have h1 : count / blockSize n i ≤ c / blockSize n i := Nat.div_le_div_right hle
  have h2 : c / blockSize n i < count / blockSize n i + 1 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    exact hlt
  omega

/-- Bit `j` (`j ≤ i`) of `count` equals bit `i - j` of `count / blockSize n i`. -/
theorem counterBit_eq_testBit_div_blockSize {n count : ℕ} {j i : Fin n} (hji : j ≤ i) :
    counterBit n count j = (count / blockSize n i).testBit (i.val - j.val) := by
  have hsum : i.val - j.val + (n - 1 - i.val) = n - 1 - j.val := by omega
  rw [counterBit, blockSize, Nat.testBit_div_two_pow, hsum]

/-- Two counter values in the same level-`i` block agree on the first `i + 1` bits. -/
theorem counterBit_eq_of_div_blockSize_eq {n c₁ c₂ : ℕ} {i : Fin n}
    (hdiv : c₁ / blockSize n i = c₂ / blockSize n i) {j : Fin n} (hji : j ≤ i) :
    counterBit n c₁ j = counterBit n c₂ j := by
  rw [counterBit_eq_testBit_div_blockSize hji, counterBit_eq_testBit_div_blockSize hji, hdiv]

/-- Conversely, two `n`-bit counters agreeing on the first `i + 1` bits lie in the same
level-`i` block. -/
theorem div_blockSize_eq_of_counterBit_eq {n c₁ c₂ : ℕ} {i : Fin n}
    (h₁ : c₁ < 2 ^ n) (h₂ : c₂ < 2 ^ n)
    (hbits : ∀ j : Fin n, j ≤ i → counterBit n c₁ j = counterBit n c₂ j) :
    c₁ / blockSize n i = c₂ / blockSize n i := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k ≤ i.val
  · let j : Fin n := ⟨i.val - k, by omega⟩
    have hji : j ≤ i := Fin.mk_le_mk.mpr (by omega)
    have hsub : i.val - j.val = k := by simp [j]; omega
    rw [← hsub, ← counterBit_eq_testBit_div_blockSize hji,
      ← counterBit_eq_testBit_div_blockSize hji]
    exact hbits j hji
  · have hpow : 2 ^ (i.val + 1) * blockSize n i = 2 ^ n := by
      rw [blockSize, ← Nat.pow_add]
      congr 1
      omega
    have hd₁ : c₁ / blockSize n i < 2 ^ k := by
      have hlt : c₁ / blockSize n i < 2 ^ (i.val + 1) := by
        rw [Nat.div_lt_iff_lt_mul (blockSize_pos n i), hpow]
        exact h₁
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have hd₂ : c₂ / blockSize n i < 2 ^ k := by
      have hlt : c₂ / blockSize n i < 2 ^ (i.val + 1) := by
        rw [Nat.div_lt_iff_lt_mul (blockSize_pos n i), hpow]
        exact h₂
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hd₁, Nat.testBit_lt_two_pow hd₂]

/-- Suffix bits strictly after `i` are all zero if and only if `count % blockSize n i = 0`. -/
theorem mod_blockSize_eq_zero_iff {n count : ℕ} {i : Fin n} :
    count % blockSize n i = 0 ↔ ∀ j : Fin n, i < j → counterBit n count j = false := by
  constructor
  · intro hmod j hij
    have hk : n - 1 - j.val < n - 1 - i.val := by omega
    have htb := Nat.testBit_mod_two_pow count (n - 1 - i.val) (n - 1 - j.val)
    rw [← blockSize, hmod, Nat.zero_testBit, decide_eq_true hk, Bool.true_and] at htb
    exact htb.symm
  · intro hsuf
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, blockSize, Nat.testBit_mod_two_pow]
    by_cases hk : k < n - 1 - i.val
    · let j : Fin n := ⟨n - 1 - k, by omega⟩
      have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
      have hidx : n - 1 - j.val = k := by dsimp [j]; omega
      have hj := hsuf j hij
      rw [counterBit, hidx] at hj
      simp [hk, hj]
    · simp [hk]

/-- When `j ≥ lastPos hn (flc n count)`, all suffix bits after `j` are zero, so
`blockSize n j ∣ count` and `jumpIncrement n count j = blockSize n j` (Section 4.2, `main.tex`). -/
theorem mod_blockSize_eq_zero_of_lastPos_le {n count : ℕ} (hn : 0 < n) {j : Fin n}
    (hj : lastPos hn (flc n count) ≤ j) : count % blockSize n j = 0 := by
  rw [mod_blockSize_eq_zero_iff]
  intro k hjk
  have hnot : (k, true) ∉ flc n count := not_pos_mem_of_lastPos_lt hn (lt_of_le_of_lt hj hjk)
  rw [mem_flc_iff] at hnot
  cases h : counterBit n count k
  · rfl
  · exact absurd h hnot

/-- In the classical CSFLOC range `j ≥ lastPos hn (flc n count)`, the general increment
`jumpIncrement n count j` equals the classical increment `blockSize n j`. -/
theorem jumpIncrement_eq_blockSize_of_lastPos_le {n count : ℕ} (hn : 0 < n) {j : Fin n}
    (hj : lastPos hn (flc n count) ≤ j) : jumpIncrement n count j = blockSize n j := by
  simp [jumpIncrement, mod_blockSize_eq_zero_of_lastPos_le hn hj]

/-- For `j ≤ i`, the level-`j` next boundary is at least the level-`i` next boundary, so
`jumpIncrement n count i ≤ jumpIncrement n count j`. -/
theorem nextBoundary_le_of_le {n count : ℕ} {j i : Fin n} (hji : j ≤ i) :
    nextBoundary n count i ≤ nextBoundary n count j := by
  have hBi : 0 < blockSize n i := blockSize_pos n i
  have hlt : count < nextBoundary n count j := lt_nextBoundary n count j
  have hdvd : blockSize n i ∣ nextBoundary n count j :=
    dvd_trans (blockSize_dvd_of_le hji) ⟨count / blockSize n j + 1, by
      unfold nextBoundary; rw [Nat.mul_comm]⟩
  obtain ⟨r, hr⟩ := hdvd
  have hq : count / blockSize n i < r := by
    rw [Nat.div_lt_iff_lt_mul hBi, Nat.mul_comm, ← hr]
    exact hlt
  unfold nextBoundary
  calc
    (count / blockSize n i + 1) * blockSize n i ≤ r * blockSize n i :=
      Nat.mul_le_mul_right _ hq
    _ = nextBoundary n count j := by rw [Nat.mul_comm, ← hr]

/-- Smaller level index yields a greater or equal jump increment. -/
theorem jumpIncrement_le_of_le {n count : ℕ} {j i : Fin n} (hji : j ≤ i) :
    jumpIncrement n count i ≤ jumpIncrement n count j := by
  have h := nextBoundary_le_of_le (count := count) hji
  rw [← count_add_jumpIncrement, ← count_add_jumpIncrement] at h
  omega

end BlockArithmetic

/-! ### Definition 1 (Subsumption and Jump Cause) and Section 4.1 Terminology -/

section SubsumptionAndPrefix

variable {V : Type*}

/-- Definition 1 (`main.tex`): a clause set `S` subsumes a clause `C` if some clause `E ∈ S`
satisfies `E ⊆ C`. -/
@[expose] def Subsumes (S : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ E ∈ S, E ⊆ C

instance [DecidableEq V] (S : ClauseSet V) (C : Finset (Literal V)) :
    Decidable (Subsumes S C) :=
  inferInstanceAs (Decidable (∃ E ∈ S, E ⊆ C))

/-- Definition 1 (`main.tex`): a clause `D` is a *counter-jump cause* for `count` if
$S \models D$ and $D \subseteq \mathsf{FLC}(\mathit{count})$. -/
structure IsJumpCause {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ)
    (D : Finset (Literal (Fin n))) : Prop where
  /-- `D` is semantically entailed by `S`. -/
  entails : Entails S D
  /-- `D` subsumes $\mathsf{FLC}(\mathit{count})$. -/
  subset_flc : D ⊆ flc n count

/-- The prefix restriction $\alpha_{<k}(b)$ of `counterAssign n count` to variables with index
strictly smaller than `k` (Section 4.1, `main.tex`). -/
@[expose] def prefixAssign (n count k : ℕ) : PartialAssignment (Fin n) :=
  fun j => if j.val < k then some (counterAssign n count j) else none

/-- A literal `l` is *true* under partial assignment `A`. -/
@[expose] def LitTrueUnder (A : PartialAssignment V) (l : Literal V) : Prop :=
  A l.1 = some l.2

/-- A literal `l` is *false* under partial assignment `A`. -/
@[expose] def LitFalseUnder (A : PartialAssignment V) (l : Literal V) : Prop :=
  A l.1 = some (!l.2)

/-- A literal `l` is *unassigned* under partial assignment `A`. -/
@[expose] def LitUnassignedUnder (A : PartialAssignment V) (l : Literal V) : Prop :=
  A l.1 = none

/-- Characterization of `LitTrueUnder A l`. -/
theorem litTrueUnder_iff {A : PartialAssignment V} {l : Literal V} :
    LitTrueUnder A l ↔ A l.1 = some l.2 :=
  Iff.rfl

/-- Characterization of `LitFalseUnder A l`. -/
theorem litFalseUnder_iff {A : PartialAssignment V} {l : Literal V} :
    LitFalseUnder A l ↔ A l.1 = some (!l.2) :=
  Iff.rfl

/-- Characterization of `LitUnassignedUnder A l`. -/
theorem litUnassignedUnder_iff {A : PartialAssignment V} {l : Literal V} :
    LitUnassignedUnder A l ↔ A l.1 = none :=
  Iff.rfl

/-- No literal is false under the empty partial assignment. -/
theorem not_litFalseUnder_empty (l : Literal V) :
    ¬ LitFalseUnder (PartialAssignment.empty : PartialAssignment V) l := by
  simp [LitFalseUnder, PartialAssignment.empty]

/-- A literal cannot be simultaneously true and false under a partial assignment `A`. -/
theorem not_litFalseUnder_of_litTrueUnder {A : PartialAssignment V} {l : Literal V}
    (ht : LitTrueUnder A l) : ¬ LitFalseUnder A l := by
  intro hf
  rw [litTrueUnder_iff] at ht
  rw [litFalseUnder_iff, ht] at hf
  cases l.2 <;> simp at hf

instance (A : PartialAssignment V) (l : Literal V) : Decidable (LitTrueUnder A l) :=
  inferInstanceAs (Decidable (A l.1 = some l.2))

instance (A : PartialAssignment V) (l : Literal V) : Decidable (LitFalseUnder A l) :=
  inferInstanceAs (Decidable (A l.1 = some (!l.2)))

instance (A : PartialAssignment V) (l : Literal V) : Decidable (LitUnassignedUnder A l) :=
  inferInstanceAs (Decidable (A l.1 = none))

/-- A literal `l` is false under `A` if and only if its negation is true under `A`. -/
theorem litFalseUnder_iff_negate_true (A : PartialAssignment V) (l : Literal V) :
    LitFalseUnder A l ↔ LitTrueUnder A l.negate := by
  rcases l with ⟨v, b⟩
  rfl

/-- A literal is false under `prefixAssign n count k` if and only if its variable has index
strictly below `k` and it belongs to `flc n count`. -/
theorem litFalseUnder_prefixAssign_iff {n count k : ℕ} {l : Literal (Fin n)} :
    LitFalseUnder (prefixAssign n count k) l ↔ l.1.val < k ∧ l ∈ flc n count := by
  rcases l with ⟨i, b⟩
  simp only [LitFalseUnder, prefixAssign, mem_flc_iff, counterAssign]
  split_ifs with hlt
  · simp only [Option.some.injEq, Bool.not_inj_iff, hlt, true_and]
  · simp [hlt]

/-- A literal is unassigned under `prefixAssign n count k` if and only if its variable has index
at least `k`. -/
theorem litUnassignedUnder_prefixAssign_iff {n count k : ℕ} {l : Literal (Fin n)} :
    LitUnassignedUnder (prefixAssign n count k) l ↔ k ≤ l.1.val := by
  simp only [LitUnassignedUnder, prefixAssign]
  split_ifs with hlt
  · simp [Nat.not_le_of_gt hlt]
  · simp [Nat.le_of_not_lt hlt]

/-- Section 4.1 (`main.tex`): a clause `D` is *unit* under partial assignment `A` with unit literal
`u` if `u ∈ D`, `u` is unassigned under `A`, and every literal in `D \ {u}` is false under `A`. -/
structure IsUnitUnder [DecidableEq V] (A : PartialAssignment V) (D : Finset (Literal V))
    (u : Literal V) : Prop where
  /-- The unit literal belongs to `D`. -/
  mem : u ∈ D
  /-- The unit literal is unassigned under `A`. -/
  unassigned : LitUnassignedUnder A u
  /-- Every other literal of `D` is false under `A`. -/
  rest_false : ∀ l ∈ D.erase u, LitFalseUnder A l

/-- Section 4.1 (`main.tex`): a clause `D` is *conflicting* under partial assignment `A` if every
literal of `D` is false under `A`. -/
def IsConflictUnder (A : PartialAssignment V) (D : Finset (Literal V)) : Prop :=
  ∀ l ∈ D, LitFalseUnder A l

/-- Characterization of `IsConflictUnder A D`. -/
theorem isConflictUnder_iff {A : PartialAssignment V} {D : Finset (Literal V)} :
    IsConflictUnder A D ↔ ∀ l ∈ D, LitFalseUnder A l :=
  Iff.rfl

/-- No tautological clause is conflicting under any partial assignment `A`. -/
theorem not_isConflictUnder_of_isTautology {A : PartialAssignment V} {D : Finset (Literal V)}
    (htaut : IsTautology D) : ¬ IsConflictUnder A D := by
  intro hconf
  obtain ⟨⟨v, b⟩, hl, hneg⟩ := htaut
  have h1 : A v = some (!b) := hconf (v, b) hl
  have h2 : A v = some (!(!b)) := hconf (v, !b) hneg
  rw [h1] at h2
  cases b <;> simp at h2

/-- No tautological clause is unit under any partial assignment `A`. -/
theorem not_isUnitUnder_of_isTautology [DecidableEq V] {A : PartialAssignment V}
    {D : Finset (Literal V)} {u : Literal V} (htaut : IsTautology D) :
    ¬ IsUnitUnder A D u := by
  rintro ⟨_, hu_none, hrest⟩
  obtain ⟨⟨v, b⟩, hl, hneg⟩ := htaut
  by_cases hv : v = u.1
  · subst hv
    rcases u with ⟨v, bu⟩
    cases b <;> cases bu
    · have hf := hrest (v, true) (Finset.mem_erase.mpr ⟨by simp, hneg⟩)
      rw [LitFalseUnder, hu_none] at hf
      simp at hf
    · have hf := hrest (v, false) (Finset.mem_erase.mpr ⟨by simp, hl⟩)
      rw [LitFalseUnder, hu_none] at hf
      simp at hf
    · have hf := hrest (v, true) (Finset.mem_erase.mpr ⟨by simp, hl⟩)
      rw [LitFalseUnder, hu_none] at hf
      simp at hf
    · have hf := hrest (v, false) (Finset.mem_erase.mpr ⟨by simp, hneg⟩)
      rw [LitFalseUnder, hu_none] at hf
      simp at hf
  · have hne1 : (v, b) ≠ u := fun h => hv (congrArg Prod.fst h)
    have hne2 : (v, !b) ≠ u := fun h => hv (congrArg Prod.fst h)
    have h1 : A v = some (!b) := hrest (v, b) (Finset.mem_erase.mpr ⟨hne1, hl⟩)
    have h2 : A v = some (!(!b)) := hrest (v, !b) (Finset.mem_erase.mpr ⟨hne2, hneg⟩)
    rw [h1] at h2
    cases b <;> simp at h2

/-- Section 4.1 (`main.tex`): for the current full-length clause `C`, a propagated literal `u` is
*relevant* if `u ∈ C` (equivalently, $\overline{C}$ makes `u` false). -/
@[expose] def IsRelevantLit {n : ℕ} (C : Finset (Literal (Fin n))) (u : Literal (Fin n)) : Prop :=
  u ∈ C

/-- Definition 2 (`def:prefix-valid`, `main.tex`): a non-empty clause `D` is *prefix-valid at level
`i` for counter value `count` with pivot literal `p`* if $S \models D$, $i = \mathsf{last}(D)$,
`p` is the unique literal of `D` over $x_i$, and $D \setminus \{p\} \subseteq \mathsf{FLC}(b)$. -/
structure IsPrefixValid {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) (i : Fin n)
    (D : Finset (Literal (Fin n))) (p : Literal (Fin n)) : Prop where
  /-- `D` is semantically entailed by `S`. -/
  entails : Entails S D
  /-- The pivot literal `p` is over variable `i`. -/
  pivot_var : p.1 = i
  /-- The pivot literal `p` belongs to `D`. -/
  pivot_mem : p ∈ D
  /-- `p` is the unique literal of `D` over variable `i` (so `p.negate ∉ D`). -/
  pivot_neg_notMem : p.negate ∉ D
  /-- Every literal of `D` has variable index at most `i` (so `lastVar D _ = i`). -/
  vars_le : ∀ l ∈ D, l.1 ≤ i
  /-- All non-pivot literals of `D` belong to $\mathsf{FLC}(\mathit{count})$. -/
  rest_subset_flc : D.erase p ⊆ flc n count

/-- A prefix-valid cause is non-empty. -/
theorem IsPrefixValid.nonempty {n : ℕ} {S : ClauseSet (Fin n)} {count : ℕ} {i : Fin n}
    {D : Finset (Literal (Fin n))} {p : Literal (Fin n)}
    (h : IsPrefixValid S count i D p) : D.Nonempty :=
  ⟨p, h.pivot_mem⟩

/-- The last variable of a prefix-valid cause at level `i` is `i`. -/
theorem IsPrefixValid.lastVar_eq {n : ℕ} {S : ClauseSet (Fin n)} {count : ℕ} {i : Fin n}
    {D : Finset (Literal (Fin n))} {p : Literal (Fin n)}
    (h : IsPrefixValid S count i D p) : lastVar D h.nonempty = i :=
  lastVar_eq_of_mem_of_le h.nonempty h.pivot_mem h.pivot_var h.vars_le

/-- Every non-pivot literal of a prefix-valid cause at level `i` has variable index strictly
smaller than `i`. -/
theorem IsPrefixValid.fst_lt_of_mem_erase {n : ℕ} {S : ClauseSet (Fin n)} {count : ℕ} {i : Fin n}
    {D : Finset (Literal (Fin n))} {p : Literal (Fin n)}
    (h : IsPrefixValid S count i D p) {l : Literal (Fin n)} (hl : l ∈ D.erase p) : l.1 < i := by
  have ⟨hlne, hlD⟩ := Finset.mem_erase.mp hl
  have hle : l.1 ≤ i := h.vars_le l hlD
  apply lt_of_le_of_ne hle
  intro hli
  rcases l with ⟨vl, bl⟩
  rcases p with ⟨vp, bp⟩
  have hv : vl = vp := hli.trans h.pivot_var.symm
  subst hv
  cases bl <;> cases bp
  · exact hlne rfl
  · exact h.pivot_neg_notMem hlD
  · exact h.pivot_neg_notMem hlD
  · exact hlne rfl

/-- Section 4.1 (`main.tex`, L322–323): a prefix-valid cause becomes an ordinary counter-jump
cause if and only if its pivot literal also belongs to $\mathsf{FLC}(\mathit{count})$. -/
theorem IsPrefixValid.isJumpCause_iff {n : ℕ} {S : ClauseSet (Fin n)} {count : ℕ} {i : Fin n}
    {D : Finset (Literal (Fin n))} {p : Literal (Fin n)}
    (h : IsPrefixValid S count i D p) : IsJumpCause S count D ↔ p ∈ flc n count := by
  constructor
  · intro hjc
    exact hjc.subset_flc h.pivot_mem
  · intro hp
    refine ⟨h.entails, ?_⟩
    intro l hl
    by_cases hlp : l = p
    · exact hlp ▸ hp
    · exact h.rest_subset_flc (Finset.mem_erase.mpr ⟨hlp, hl⟩)

/-- Section 4.1 (`main.tex`, L327–328): two prefix-valid causes `P` and `N` at level `i` for
`count` are *opposite* if their pivot literals are $x_i$ and $\bar{x}_i$, respectively. -/
structure OppositePrefixValid {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) (i : Fin n)
    (P N : Finset (Literal (Fin n))) : Prop where
  /-- `P` is a prefix-valid cause at level `i` with positive pivot `(i, true)`. -/
  pos : IsPrefixValid S count i P (i, true)
  /-- `N` is a prefix-valid cause at level `i` with negative pivot `(i, false)`. -/
  neg : IsPrefixValid S count i N (i, false)

end SubsumptionAndPrefix

end Papers.arxiv_2608_24255
