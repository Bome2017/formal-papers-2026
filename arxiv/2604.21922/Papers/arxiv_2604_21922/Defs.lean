module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CSP Constraint Languages, Instances, Non-Redundancy, and Streaming Problems

This module defines the finite-domain Constraint Satisfaction Problem (CSP) framework of Section 2
of `arXiv:2604.21922` (`main.tex:380-452`):

* Finite-domain `k`-ary relations and constraint languages over `ZMod q` (`q ≥ 2`);
* General constraints `{R, (x_{i_1} + λ_1, ..., x_{i_k} + λ_k)}` and positive constraints
  `{R, (x_{i_1}, ..., x_{i_k})}`;
* Satisfying assignment sets `Sat(I)`, equivalence of instances, redundancy, witness assignments,
  and the non-redundancy parameters `nrd Γ n` and `posNrd Γ n`;
* The linear lower bound `⌊n / k⌋ ≤ posNrd Γ n ≤ nrd Γ n` for every non-trivial language `Γ`
  (`main.tex:436-438`) and the `2-SAT` / `k-SAT` lower bound `C(n, k) ≤ nrd` (`main.tex:84-88`);
* The single-pass streaming problem relations for satisfiability, exact sparsification, and
  enumeration (`main.tex:445-451`).

## Main definitions

* `Papers.arxiv_2604_21922.Relation`, `Papers.arxiv_2604_21922.Language`: `k`-ary relations
  and finite constraint languages over `ZMod q`.
* `Papers.arxiv_2604_21922.Language.NonTrivial`,
  `Papers.arxiv_2604_21922.Language.ConstantSatisfiable`: non-triviality and constant
  satisfiability.
* `Papers.arxiv_2604_21922.LangConstraint`, `Papers.arxiv_2604_21922.PosConstraint`:
  general (shifted) and positive constraints.
* `Papers.arxiv_2604_21922.NonRedundant`, `Papers.arxiv_2604_21922.nrd`,
  `Papers.arxiv_2604_21922.PosNonRedundant`, `Papers.arxiv_2604_21922.posNrd`:
  non-redundancy and the non-redundancy parameter `NRD_n(Γ)`.
* `Papers.arxiv_2604_21922.streamSatRel`, `Papers.arxiv_2604_21922.posStreamSatRel`,
  `Papers.arxiv_2604_21922.streamExactSparsifierRel`, `Papers.arxiv_2604_21922.streamEnumRel`.

## Main results

* `Papers.arxiv_2604_21922.nonRedundant_subset`: sub-instances of non-redundant instances are
  non-redundant.
* `Papers.arxiv_2604_21922.div_le_posNrd_of_nonTrivial`,
  `Papers.arxiv_2604_21922.div_le_nrd_of_nonTrivial`: `⌊n / k⌋ ≤ posNrd Γ n ≤ nrd Γ n`.
* `Papers.arxiv_2604_21922.choose_le_posNrd_kSAT`: `Nat.choose n k ≤ posNrd (kSATLang k) n`.
-/

public section

namespace Papers.arxiv_2604_21922

open Finset

/-! ### Relations and constraint languages -/

/-- A `k`-ary relation over the finite domain `ZMod q` (for `q ≥ 2`, `[NeZero q]`). -/
abbrev Relation (q k : ℕ) : Type :=
  Finset (Fin k → ZMod q)

/-- A finite constraint language of `k`-ary relations over `ZMod q`. -/
abbrev Language (q k : ℕ) : Type :=
  Finset (Relation q k)

namespace Language

variable {q k : ℕ}

/-- A relation `R ⊆ (ZMod q)^k` is proper if it omits at least one tuple. -/
@[expose] def IsProper (R : Relation q k) : Prop :=
  ∃ u : Fin k → ZMod q, u ∉ R

/-- A constraint language `Γ` is **non-trivial** (`main.tex:392`) if every relation in `Γ` is
non-empty and at least one relation in `Γ` is proper (not trivially satisfiable). -/
@[expose] def NonTrivial (Γ : Language q k) : Prop :=
  (∀ R ∈ Γ, R.Nonempty) ∧ ∃ R ∈ Γ, IsProper R

/-- A constraint language `Γ` is **constant-satisfiable** (`main.tex:411`) if some constant tuple
`c^k` belongs to every relation `R ∈ Γ`. -/
@[expose] def ConstantSatisfiable (Γ : Language q k) : Prop :=
  ∃ c : ZMod q, ∀ R ∈ Γ, (fun _ : Fin k => c) ∈ R

/-- `Γ` is **non constant-satisfiable** (`main.tex:411`) if no constant tuple lies in every
relation of `Γ`. -/
@[expose] def NonConstantSatisfiable (Γ : Language q k) : Prop :=
  ¬ ConstantSatisfiable Γ

/-- Any non-trivial constraint language has positive arity `0 < k`. -/
theorem arity_pos_of_nonTrivial {Γ : Language q k} (hΓ : Γ.NonTrivial) : 0 < k := by
  rcases hΓ with ⟨hne, R, hR, v, hv⟩
  obtain ⟨u, hu⟩ := hne R hR
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact hv (Subsingleton.elim v u ▸ hu)

/-- A non-empty-relation language that is non constant-satisfiable is automatically non-trivial. -/
theorem nonTrivial_of_nonConstantSatisfiable {Γ : Language q k}
    (hne : ∀ R ∈ Γ, R.Nonempty) (hnc : Γ.NonConstantSatisfiable) : Γ.NonTrivial := by
  refine ⟨hne, ?_⟩
  have h0 : ¬ ∀ R ∈ Γ, (fun _ : Fin k => (0 : ZMod q)) ∈ R := fun h => hnc ⟨0, h⟩
  push Not at h0
  obtain ⟨R, hR, hR0⟩ := h0
  exact ⟨R, hR, fun _ => 0, hR0⟩

end Language

/-! ### General constraints and instances -/

/-- A general constraint in `CSP(Γ)` on `n` variables (`main.tex:389`): a relation `rel ∈ Γ`,
a `k`-tuple of variable indices `scope : Fin k → Fin n`, and additive shifts `shift` modulo `q`. -/
@[ext]
structure LangConstraint {q k : ℕ} (Γ : Language q k) (n : ℕ) where
  /-- The relation from `Γ`. -/
  rel : Γ
  /-- The ordered `k`-tuple of variables. -/
  scope : Fin k → Fin n
  /-- The additive shifts modulo `q`. -/
  shift : Fin k → ZMod q
  deriving DecidableEq

/-- Equivalence packaging a `LangConstraint` as a triple for cardinality and `Fintype`. -/
def LangConstraint.equivProd {q k n : ℕ} (Γ : Language q k) :
    LangConstraint Γ n ≃ Γ × (Fin k → Fin n) × (Fin k → ZMod q) where
  toFun c := (c.rel, c.scope, c.shift)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {q k n : ℕ} [NeZero q] (Γ : Language q k) : Fintype (LangConstraint Γ n) :=
  Fintype.ofEquiv _ (LangConstraint.equivProd Γ).symm

/-- Number of distinct general constraints on `n` variables over `Γ`. -/
theorem card_langConstraint {q k n : ℕ} [NeZero q] (Γ : Language q k) :
    Fintype.card (LangConstraint Γ n) = Γ.card * n ^ k * q ^ k := by
  rw [Fintype.card_congr (LangConstraint.equivProd Γ), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, mul_assoc]

/-- An assignment `a : Fin n → ZMod q` satisfies constraint `c` iff the shifted scope tuple lies
in `c.rel` (`main.tex:389`). -/
@[expose] def satisfiesConstraint {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (c : LangConstraint Γ n) : Prop :=
  (fun j => a (c.scope j) + c.shift j) ∈ c.rel.1

/-- Characterization of constraint satisfaction by membership in `c.rel`. -/
theorem satisfiesConstraint_iff {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (c : LangConstraint Γ n) :
    satisfiesConstraint a c ↔ (fun j => a (c.scope j) + c.shift j) ∈ c.rel.1 :=
  Iff.rfl

instance {q k n : ℕ} {Γ : Language q k} (a : Fin n → ZMod q)
    (c : LangConstraint Γ n) : Decidable (satisfiesConstraint a c) :=
  inferInstanceAs (Decidable ((fun j => a (c.scope j) + c.shift j) ∈ c.rel.1))

/-- An assignment satisfies a finite instance `I` iff it satisfies every constraint in `I`. -/
@[expose] def satisfiesInst {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (I : Finset (LangConstraint Γ n)) : Prop :=
  ∀ c ∈ I, satisfiesConstraint a c

/-- Characterization of instance satisfaction as satisfaction of every constraint in `I`. -/
theorem satisfiesInst_iff {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (I : Finset (LangConstraint Γ n)) :
    satisfiesInst a I ↔ ∀ c ∈ I, satisfiesConstraint a c :=
  Iff.rfl

instance {q k n : ℕ} {Γ : Language q k} (a : Fin n → ZMod q)
    (I : Finset (LangConstraint Γ n)) : Decidable (satisfiesInst a I) :=
  inferInstanceAs (Decidable (∀ c ∈ I, satisfiesConstraint a c))

/-- The set `Sat(I)` of satisfying assignments of an instance `I` (`main.tex:389`). -/
def satSet {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) : Finset (Fin n → ZMod q) :=
  univ.filter fun a => satisfiesInst a I

@[simp] theorem mem_satSet {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (LangConstraint Γ n)} {a : Fin n → ZMod q} :
    a ∈ satSet I ↔ satisfiesInst a I := by
  simp [satSet]

/-- An instance is satisfiable iff `Sat(I)` is nonempty (`main.tex:59`). -/
@[expose] def Satisfiable {q k n : ℕ} {Γ : Language q k} (I : Finset (LangConstraint Γ n)) :
    Prop :=
  ∃ a : Fin n → ZMod q, satisfiesInst a I

instance {q k n : ℕ} [NeZero q] {Γ : Language q k} (I : Finset (LangConstraint Γ n)) :
    Decidable (Satisfiable I) :=
  inferInstanceAs (Decidable (∃ a : Fin n → ZMod q, satisfiesInst a I))

theorem satisfiable_iff_satSet_nonempty {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) :
    Satisfiable I ↔ (satSet I).Nonempty := by
  simp [Satisfiable, Finset.Nonempty]

theorem satSet_union {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I J : Finset (LangConstraint Γ n)) :
    satSet (I ∪ J) = satSet I ∩ satSet J := by
  ext a
  simp only [mem_satSet, mem_inter, satisfiesInst, mem_union]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun ⟨hI, hJ⟩ c hc => hc.elim (hI c) (hJ c)⟩

theorem satSet_insert {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (c : LangConstraint Γ n) (I : Finset (LangConstraint Γ n)) :
    satSet (insert c I) = (satSet I).filter (fun a => satisfiesConstraint a c) := by
  ext a
  simp [satisfiesInst, and_comm]

/-- `a` is a **witness assignment** for `c` in `I` (`main.tex:434`): `a` satisfies every
constraint in `I \ {c}` and falsifies `c`. -/
@[expose] def IsWitness {q k n : ℕ} {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) (c : LangConstraint Γ n) (a : Fin n → ZMod q) : Prop :=
  satisfiesInst a (I.erase c) ∧ ¬ satisfiesConstraint a c

/-- A constraint `c ∈ I` is **redundant** in `I` (`main.tex:428`) iff deleting `c` does not
change `Sat(I)`. -/
@[expose] def Redundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) (c : LangConstraint Γ n) : Prop :=
  satSet (I.erase c) = satSet I

instance {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) (c : LangConstraint Γ n) :
    Decidable (Redundant I c) :=
  inferInstanceAs (Decidable (satSet (I.erase c) = satSet I))

/-- `c ∈ I` is non-redundant in `I` iff it admits a witness assignment (`main.tex:428, 434`). -/
theorem not_redundant_iff_exists_witness {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (LangConstraint Γ n)} {c : LangConstraint Γ n} (hc : c ∈ I) :
    ¬ Redundant I c ↔ ∃ a : Fin n → ZMod q, IsWitness I c a := by
  constructor
  · intro hnr
    by_contra h
    push Not at h
    apply hnr
    ext a
    simp only [mem_satSet, satisfiesInst]
    refine ⟨fun ha d hd => ?_, fun ha d hd => ha d (mem_of_mem_erase hd)⟩
    by_cases hdc : d = c
    · subst hdc
      by_contra hnc
      exact h a ⟨ha, hnc⟩
    · exact ha d (mem_erase.2 ⟨hdc, hd⟩)
  · rintro ⟨a, ha_rest, ha_not⟩ hred
    have ha_in : a ∈ satSet (I.erase c) := mem_satSet.2 ha_rest
    rw [hred, mem_satSet] at ha_in
    exact ha_not (ha_in c hc)

/-- An instance `I` is **non-redundant** (`main.tex:428`) iff none of its constraints is
redundant in `I`. -/
@[expose] def NonRedundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) : Prop :=
  ∀ c ∈ I, ¬ Redundant I c

theorem nonRedundant_empty {q k n : ℕ} [NeZero q] {Γ : Language q k} :
    NonRedundant (∅ : Finset (LangConstraint Γ n)) :=
  fun c hc => absurd hc (notMem_empty c)

instance {q k n : ℕ} [NeZero q] {Γ : Language q k} (I : Finset (LangConstraint Γ n)) :
    Decidable (NonRedundant I) :=
  inferInstanceAs (Decidable (∀ c ∈ I, ¬ Redundant I c))

theorem nonRedundant_iff_forall_exists_witness {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (LangConstraint Γ n)} :
    NonRedundant I ↔ ∀ c ∈ I, ∃ a : Fin n → ZMod q, IsWitness I c a :=
  ⟨fun h c hc => (not_redundant_iff_exists_witness hc).1 (h c hc),
   fun h c hc => (not_redundant_iff_exists_witness hc).2 (h c hc)⟩

/-- Any sub-instance of a non-redundant instance is non-redundant (`main.tex:434`). -/
theorem nonRedundant_subset {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I J : Finset (LangConstraint Γ n)} (hJ : J ⊆ I) (hI : NonRedundant I) :
    NonRedundant J := by
  rw [nonRedundant_iff_forall_exists_witness] at hI ⊢
  intro c hc
  obtain ⟨a, ha_rest, ha_not⟩ := hI c (hJ hc)
  exact ⟨a, fun d hd => ha_rest d (mem_erase.2 ⟨(mem_erase.1 hd).1, hJ (mem_erase.1 hd).2⟩), ha_not⟩

/-- The **non-redundancy parameter** `NRD_n(Γ)` (`main.tex:432`): the maximum cardinality of a
non-redundant instance of `CSP(Γ)` on `n` variables. -/
def nrd {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) : ℕ :=
  (univ.filter fun I : Finset (LangConstraint Γ n) => NonRedundant I).sup Finset.card

/-- Every non-redundant instance has cardinality at most `nrd Γ n`. -/
theorem card_le_nrd {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (LangConstraint Γ n)} (hI : NonRedundant I) :
    I.card ≤ nrd Γ n :=
  Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ I, hI⟩)

/-- The maximum `nrd Γ n` is attained by some non-redundant instance. -/
theorem exists_nonRedundant_card_eq_nrd {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    ∃ I : Finset (LangConstraint Γ n), NonRedundant I ∧ I.card = nrd Γ n := by
  have hne : (univ.filter fun I : Finset (LangConstraint Γ n) => NonRedundant I).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := exists_max_image _ Finset.card hne
  refine ⟨I, (mem_filter.1 hI_mem).2, le_antisymm (card_le_nrd (mem_filter.1 hI_mem).2) ?_⟩
  exact Finset.sup_le fun J hJ => hI_max J hJ

/-- Trivial upper bound `nrd Γ n ≤ |Γ| * n ^ k * q ^ k`. -/
theorem nrd_le_card {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    nrd Γ n ≤ Γ.card * n ^ k * q ^ k := by
  obtain ⟨I, _, hI⟩ := exists_nonRedundant_card_eq_nrd Γ n
  rw [← hI, ← card_langConstraint]
  exact card_le_univ I

/-! ### Positive constraints and instances -/

/-- A positive constraint in positive `CSP(Γ)` on `n` variables (`main.tex:406`): a relation
`rel ∈ Γ` and a `k`-tuple of variable indices `scope : Fin k → Fin n` with all shifts zero. -/
@[ext]
structure PosConstraint {q k : ℕ} (Γ : Language q k) (n : ℕ) where
  /-- The relation from `Γ`. -/
  rel : Γ
  /-- The ordered `k`-tuple of variables. -/
  scope : Fin k → Fin n
  deriving DecidableEq

/-- Equivalence packaging a `PosConstraint` as a pair for cardinality and `Fintype`. -/
def PosConstraint.equivProd {q k n : ℕ} (Γ : Language q k) :
    PosConstraint Γ n ≃ Γ × (Fin k → Fin n) where
  toFun c := (c.rel, c.scope)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {q k n : ℕ} (Γ : Language q k) : Fintype (PosConstraint Γ n) :=
  Fintype.ofEquiv _ (PosConstraint.equivProd Γ).symm

/-- Number of distinct positive constraints on `n` variables over `Γ`. -/
theorem card_posConstraint {q k n : ℕ} (Γ : Language q k) :
    Fintype.card (PosConstraint Γ n) = Γ.card * n ^ k := by
  rw [Fintype.card_congr (PosConstraint.equivProd Γ), Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Embedding of positive constraints into general constraints with zero shifts. -/
def PosConstraint.toLangConstraint {q k n : ℕ} {Γ : Language q k} :
    PosConstraint Γ n ↪ LangConstraint Γ n where
  toFun c := ⟨c.rel, c.scope, fun _ => 0⟩
  inj' := fun c₁ c₂ h => by
    cases c₁; cases c₂
    simp only [LangConstraint.mk.injEq] at h
    exact congrArg₂ PosConstraint.mk h.1 h.2.1

/-- An assignment `a` satisfies a positive constraint `c` iff `(a (c.scope 0), ...) ∈ c.rel`. -/
@[expose] def satisfiesPosConstraint {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (c : PosConstraint Γ n) : Prop :=
  (fun j => a (c.scope j)) ∈ c.rel.1

/-- Characterization of positive constraint satisfaction by membership in `c.rel`. -/
theorem satisfiesPosConstraint_iff {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (c : PosConstraint Γ n) :
    satisfiesPosConstraint a c ↔ (fun j => a (c.scope j)) ∈ c.rel.1 :=
  Iff.rfl

instance {q k n : ℕ} {Γ : Language q k} (a : Fin n → ZMod q)
    (c : PosConstraint Γ n) : Decidable (satisfiesPosConstraint a c) :=
  inferInstanceAs (Decidable ((fun j => a (c.scope j)) ∈ c.rel.1))

theorem satisfiesConstraint_toLangConstraint {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (c : PosConstraint Γ n) :
    satisfiesConstraint a (PosConstraint.toLangConstraint c) ↔ satisfiesPosConstraint a c := by
  change (fun j => a (c.scope j) + 0) ∈ c.rel.1 ↔ (fun j => a (c.scope j)) ∈ c.rel.1
  simp only [add_zero]

/-- An assignment satisfies a positive instance `I` iff it satisfies every constraint in `I`. -/
@[expose] def satisfiesPosInst {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (I : Finset (PosConstraint Γ n)) : Prop :=
  ∀ c ∈ I, satisfiesPosConstraint a c

/-- Characterization of positive instance satisfaction as satisfaction of every constraint. -/
theorem satisfiesPosInst_iff {q k n : ℕ} {Γ : Language q k}
    (a : Fin n → ZMod q) (I : Finset (PosConstraint Γ n)) :
    satisfiesPosInst a I ↔ ∀ c ∈ I, satisfiesPosConstraint a c :=
  Iff.rfl

instance {q k n : ℕ} {Γ : Language q k} (a : Fin n → ZMod q)
    (I : Finset (PosConstraint Γ n)) : Decidable (satisfiesPosInst a I) :=
  inferInstanceAs (Decidable (∀ c ∈ I, satisfiesPosConstraint a c))

/-- The set `Sat(I)` of satisfying assignments of a positive instance `I`. -/
def posSatSet {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) : Finset (Fin n → ZMod q) :=
  univ.filter fun a => satisfiesPosInst a I

@[simp] theorem mem_posSatSet {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (PosConstraint Γ n)} {a : Fin n → ZMod q} :
    a ∈ posSatSet I ↔ satisfiesPosInst a I := by
  simp [posSatSet]

/-- Satisfiability of a positive instance `I`. -/
@[expose] def PosSatisfiable {q k n : ℕ} {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) : Prop :=
  ∃ a : Fin n → ZMod q, satisfiesPosInst a I

instance {q k n : ℕ} [NeZero q] {Γ : Language q k} (I : Finset (PosConstraint Γ n)) :
    Decidable (PosSatisfiable I) :=
  inferInstanceAs (Decidable (∃ a : Fin n → ZMod q, satisfiesPosInst a I))

theorem posSatisfiable_iff_posSatSet_nonempty {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) :
    PosSatisfiable I ↔ (posSatSet I).Nonempty := by
  simp [PosSatisfiable, Finset.Nonempty]

theorem posSatSet_union {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I J : Finset (PosConstraint Γ n)) :
    posSatSet (I ∪ J) = posSatSet I ∩ posSatSet J := by
  ext a
  simp only [mem_posSatSet, mem_inter, satisfiesPosInst, mem_union]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun ⟨hI, hJ⟩ c hc => hc.elim (hI c) (hJ c)⟩

theorem posSatSet_insert {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (c : PosConstraint Γ n) (I : Finset (PosConstraint Γ n)) :
    posSatSet (insert c I) = (posSatSet I).filter (fun a => satisfiesPosConstraint a c) := by
  ext a
  simp [satisfiesPosInst, and_comm]

/-- A witness assignment for a positive constraint `c` in `I`. -/
@[expose] def IsPosWitness {q k n : ℕ} {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) (c : PosConstraint Γ n) (a : Fin n → ZMod q) : Prop :=
  satisfiesPosInst a (I.erase c) ∧ ¬ satisfiesPosConstraint a c

/-- Redundancy of a constraint `c` in a positive instance `I`. -/
@[expose] def PosRedundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) (c : PosConstraint Γ n) : Prop :=
  posSatSet (I.erase c) = posSatSet I

instance {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) (c : PosConstraint Γ n) :
    Decidable (PosRedundant I c) :=
  inferInstanceAs (Decidable (posSatSet (I.erase c) = posSatSet I))

theorem not_posRedundant_iff_exists_witness {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (PosConstraint Γ n)} {c : PosConstraint Γ n} (hc : c ∈ I) :
    ¬ PosRedundant I c ↔ ∃ a : Fin n → ZMod q, IsPosWitness I c a := by
  constructor
  · intro hnr
    by_contra h
    push Not at h
    apply hnr
    ext a
    simp only [mem_posSatSet, satisfiesPosInst]
    refine ⟨fun ha d hd => ?_, fun ha d hd => ha d (mem_of_mem_erase hd)⟩
    by_cases hdc : d = c
    · subst hdc
      by_contra hnc
      exact h a ⟨ha, hnc⟩
    · exact ha d (mem_erase.2 ⟨hdc, hd⟩)
  · rintro ⟨a, ha_rest, ha_not⟩ hred
    have ha_in : a ∈ posSatSet (I.erase c) := mem_posSatSet.2 ha_rest
    rw [hred, mem_posSatSet] at ha_in
    exact ha_not (ha_in c hc)

/-- Non-redundancy of a positive instance `I`. -/
@[expose] def PosNonRedundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) : Prop :=
  ∀ c ∈ I, ¬ PosRedundant I c

theorem posNonRedundant_empty {q k n : ℕ} [NeZero q] {Γ : Language q k} :
    PosNonRedundant (∅ : Finset (PosConstraint Γ n)) :=
  fun c hc => absurd hc (notMem_empty c)

instance {q k n : ℕ} [NeZero q] {Γ : Language q k} (I : Finset (PosConstraint Γ n)) :
    Decidable (PosNonRedundant I) :=
  inferInstanceAs (Decidable (∀ c ∈ I, ¬ PosRedundant I c))

theorem posNonRedundant_iff_forall_exists_witness {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (PosConstraint Γ n)} :
    PosNonRedundant I ↔ ∀ c ∈ I, ∃ a : Fin n → ZMod q, IsPosWitness I c a :=
  ⟨fun h c hc => (not_posRedundant_iff_exists_witness hc).1 (h c hc),
   fun h c hc => (not_posRedundant_iff_exists_witness hc).2 (h c hc)⟩

/-- Any sub-instance of a non-redundant positive instance is non-redundant. -/
theorem posNonRedundant_subset {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I J : Finset (PosConstraint Γ n)} (hJ : J ⊆ I) (hI : PosNonRedundant I) :
    PosNonRedundant J := by
  rw [posNonRedundant_iff_forall_exists_witness] at hI ⊢
  intro c hc
  obtain ⟨a, ha_rest, ha_not⟩ := hI c (hJ hc)
  exact ⟨a, fun d hd => ha_rest d (mem_erase.2 ⟨(mem_erase.1 hd).1, hJ (mem_erase.1 hd).2⟩), ha_not⟩

/-- Non-redundancy parameter for positive `CSP(Γ)` on `n` variables. -/
def posNrd {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) : ℕ :=
  (univ.filter fun I : Finset (PosConstraint Γ n) => PosNonRedundant I).sup Finset.card

theorem card_le_posNrd {q k n : ℕ} [NeZero q] {Γ : Language q k}
    {I : Finset (PosConstraint Γ n)} (hI : PosNonRedundant I) :
    I.card ≤ posNrd Γ n :=
  Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ I, hI⟩)

theorem exists_posNonRedundant_card_eq_posNrd {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    ∃ I : Finset (PosConstraint Γ n), PosNonRedundant I ∧ I.card = posNrd Γ n := by
  have hne : (univ.filter fun I : Finset (PosConstraint Γ n) => PosNonRedundant I).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := exists_max_image _ Finset.card hne
  refine ⟨I, (mem_filter.1 hI_mem).2, le_antisymm (card_le_posNrd (mem_filter.1 hI_mem).2) ?_⟩
  exact Finset.sup_le fun J hJ => hI_max J hJ

theorem posNrd_le_card {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    posNrd Γ n ≤ Γ.card * n ^ k := by
  obtain ⟨I, _, hI⟩ := exists_posNonRedundant_card_eq_posNrd Γ n
  rw [← hI, ← card_posConstraint]
  exact card_le_univ I

/-- Positive non-redundancy is bounded above by general non-redundancy. -/
theorem posNrd_le_nrd {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    posNrd Γ n ≤ nrd Γ n := by
  obtain ⟨I, hI_nr, hI_card⟩ := exists_posNonRedundant_card_eq_posNrd Γ n
  let I' : Finset (LangConstraint Γ n) := I.map PosConstraint.toLangConstraint
  have hI'_nr : NonRedundant I' := by
    rw [nonRedundant_iff_forall_exists_witness]
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hc'
    obtain ⟨a, ha_rest, ha_not⟩ :=
      (posNonRedundant_iff_forall_exists_witness.1 hI_nr) c hc
    refine ⟨a, fun d' hd' => ?_, by rwa [satisfiesConstraint_toLangConstraint]⟩
    obtain ⟨hne, hd'_mem⟩ := mem_erase.1 hd'
    obtain ⟨d, hd, rfl⟩ := mem_map.1 hd'_mem
    rw [satisfiesConstraint_toLangConstraint]
    exact ha_rest d (mem_erase.2 ⟨fun h => hne (congrArg _ h), hd⟩)
  calc posNrd Γ n = I.card := hI_card.symm
    _ = I'.card := (card_map _).symm
    _ ≤ nrd Γ n := card_le_nrd hI'_nr

/-! ### Linear lower bound `⌊n / k⌋ ≤ posNrd Γ n ≤ nrd Γ n` (`main.tex:436-438`) -/

/-- **Linear lower bound on positive non-redundancy (`main.tex:436-438`)**: for every non-trivial
constraint language `Γ` of `k`-ary relations over `ZMod q`, partitioning the `n` variables into
`⌊n / k⌋` disjoint blocks of size `k` yields a non-redundant positive instance of size `⌊n / k⌋`. -/
theorem div_le_posNrd_of_nonTrivial {q k : ℕ} [NeZero q] {Γ : Language q k}
    (hΓ : Γ.NonTrivial) (n : ℕ) : n / k ≤ posNrd Γ n := by
  have hk : 0 < k := Language.arity_pos_of_nonTrivial hΓ
  rcases hΓ with ⟨hne, R, hR, v, hv⟩
  obtain ⟨u, hu⟩ := hne R hR
  let m := n / k
  let block : Fin m → PosConstraint Γ n := fun b =>
    ⟨⟨R, hR⟩, fun j => ⟨b.1 * k + j.1, by
      have hb : b.1 + 1 ≤ n / k := b.2
      have hmul : (b.1 + 1) * k ≤ n := (Nat.mul_le_mul_right k hb).trans (Nat.div_mul_le_self n k)
      have : b.1 * k + j.1 < b.1 * k + k := Nat.add_lt_add_left j.2 _
      linarith⟩⟩
  have hblock_inj : Function.Injective block := by
    intro b₁ b₂ h
    have hscope : (block b₁).scope ⟨0, hk⟩ = (block b₂).scope ⟨0, hk⟩ :=
      congrArg (fun c => c.scope ⟨0, hk⟩) h
    have hval : b₁.1 * k = b₂.1 * k := by simpa [block, Fin.ext_iff] using hscope
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk hval)
  let I : Finset (PosConstraint Γ n) := univ.image block
  have hcard : I.card = m := by
    rw [card_image_of_injective _ hblock_inj, card_univ, Fintype.card_fin]
  have hnr : PosNonRedundant I := by
    rw [posNonRedundant_iff_forall_exists_witness]
    intro c hc
    obtain ⟨b, -, rfl⟩ := mem_image.1 hc
    let a : Fin n → ZMod q := fun idx =>
      if idx.1 / k = b.1 then v ⟨idx.1 % k, Nat.mod_lt _ hk⟩
      else u ⟨idx.1 % k, Nat.mod_lt _ hk⟩
    refine ⟨a, ?_, ?_⟩
    · intro d hd
      obtain ⟨hdne, hdmem⟩ := mem_erase.1 hd
      obtain ⟨b', -, rfl⟩ := mem_image.1 hdmem
      have hbb' : b' ≠ b := fun h => hdne (congrArg block h)
      have heval : (fun j : Fin k => a ((block b').scope j)) = u := by
        funext j
        have hdiv : (b'.1 * k + j.1) / k = b'.1 := by
          rw [mul_comm b'.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (b'.1 * k + j.1) % k = j.1 := by
          rw [mul_comm b'.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hne_b : (b'.1 * k + j.1) / k ≠ b.1 := by
          rw [hdiv]
          exact fun h => hbb' (Fin.ext h)
        simp only [a, block, hne_b, ↓reduceIte, hmod]
      simpa only [satisfiesPosConstraint, heval] using hu
    · have heval : (fun j : Fin k => a ((block b).scope j)) = v := by
        funext j
        have hdiv : (b.1 * k + j.1) / k = b.1 := by
          rw [mul_comm b.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (b.1 * k + j.1) % k = j.1 := by
          rw [mul_comm b.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        simp only [a, block, hdiv, ↓reduceIte, hmod]
      simpa only [satisfiesPosConstraint, heval] using hv
  calc n / k = m := rfl
    _ = I.card := hcard.symm
    _ ≤ posNrd Γ n := card_le_posNrd hnr

/-- **Linear lower bound on general non-redundancy (`main.tex:436-438`)**: `⌊n / k⌋ ≤ nrd Γ n`. -/
theorem div_le_nrd_of_nonTrivial {q k : ℕ} [NeZero q] {Γ : Language q k}
    (hΓ : Γ.NonTrivial) (n : ℕ) : n / k ≤ nrd Γ n :=
  (div_le_posNrd_of_nonTrivial hΓ n).trans (posNrd_le_nrd Γ n)

/-! ### `k-SAT` and `2-SAT` example (`main.tex:84-88`) -/

/-- The `k`-ary Boolean OR relation `{0,1}^k \ {0^k}` representing `k-SAT`. -/
def kSATRel (k : ℕ) : Relation 2 k :=
  univ.erase (fun _ => 0)

/-- The singleton `k-SAT` constraint language `{OR_k}` over `ZMod 2`. -/
def kSATLang (k : ℕ) : Language 2 k :=
  {kSATRel k}

/-- For `k ≥ 1`, `k-SAT` is non-trivial. -/
theorem kSATLang_nonTrivial {k : ℕ} (hk : 0 < k) : (kSATLang k).NonTrivial := by
  refine ⟨fun R hR => ?_, kSATRel k, mem_singleton_self _, fun _ => 0, by simp [kSATRel]⟩
  rw [mem_singleton.1 hR]
  refine ⟨fun _ => 1, mem_erase.2 ⟨?_, mem_univ _⟩⟩
  intro h
  have h0 := congrFun h ⟨0, hk⟩
  exact one_ne_zero h0

/-- **`k-SAT` non-redundancy lower bound (`main.tex:84-88`)**: `C(n, k) ≤ posNrd (kSATLang k) n`
(and hence `C(n, 2) ≤ nrd (kSATLang 2) n` for `2-SAT`). -/
theorem choose_le_posNrd_kSAT (k n : ℕ) :
    Nat.choose n k ≤ posNrd (kSATLang k) n := by
  classical
  let mkScope : (S : Finset (Fin n)) → S.card = k → Fin k → Fin n := fun S hS =>
    fun j => (S.orderEmbOfFin hS) j
  let toCons : {S : Finset (Fin n) // S.card = k} → PosConstraint (kSATLang k) n := fun S =>
    ⟨⟨kSATRel k, mem_singleton_self _⟩, mkScope S.1 S.2⟩
  have hrange (S : {S : Finset (Fin n) // S.card = k}) :
      univ.image (mkScope S.1 S.2) = S.1 := by
    ext x
    simp only [mem_image, mem_univ, true_and, mkScope]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem S.1 S.2 j,
      fun hx => by
        obtain ⟨j, hj⟩ := (S.1.orderIsoOfFin S.2).surjective ⟨x, hx⟩
        exact ⟨j, congrArg Subtype.val hj⟩⟩
  have hinj : Function.Injective toCons := by
    intro S₁ S₂ h
    have hsc : mkScope S₁.1 S₁.2 = mkScope S₂.1 S₂.2 := congrArg PosConstraint.scope h
    apply Subtype.ext
    rw [← hrange S₁, ← hrange S₂, hsc]
  let I : Finset (PosConstraint (kSATLang k) n) := univ.image toCons
  have hcard : I.card = Nat.choose n k := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_subtype]
    have hpow : (univ.filter fun S : Finset (Fin n) => S.card = k) = powersetCard k univ := by
      ext S; simp [mem_powersetCard]
    rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]
  have hnr : PosNonRedundant I := by
    rw [posNonRedundant_iff_forall_exists_witness]
    intro c hc
    obtain ⟨S, -, rfl⟩ := mem_image.1 hc
    let a : Fin n → ZMod 2 := fun x => if x ∈ S.1 then 0 else 1
    refine ⟨a, ?_, ?_⟩
    · intro d hd
      obtain ⟨hdne, hdmem⟩ := mem_erase.1 hd
      obtain ⟨T, -, rfl⟩ := mem_image.1 hdmem
      have hTS : T ≠ S := fun h => hdne (congrArg toCons h)
      have hnot_sub : ¬ T.1 ⊆ S.1 := by
        intro hsub
        exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])))
      obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.1 hnot_sub
      have hx_img : x ∈ univ.image (mkScope T.1 T.2) := by rwa [hrange T]
      obtain ⟨j, -, hj⟩ := mem_image.1 hx_img
      simp only [satisfiesPosConstraint, toCons, kSATRel, mem_erase, mem_univ, and_true]
      intro hzero
      have hj0 := congrFun hzero j
      simp only [hj, a, hxS, ↓reduceIte] at hj0
      exact one_ne_zero hj0
    · simp only [satisfiesPosConstraint, toCons, kSATRel, mem_erase, mem_univ, and_true, not_not]
      funext j
      have hjS : mkScope S.1 S.2 j ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 j
      simp [a, hjS]
  exact hcard ▸ card_le_posNrd hnr

/-- For `2-SAT`, `C(n, 2) ≤ nrd (kSATLang 2) n` (`main.tex:84-88`). -/
theorem choose_two_le_nrd_twoSAT (n : ℕ) :
    Nat.choose n 2 ≤ nrd (kSATLang 2) n :=
  (choose_le_posNrd_kSAT 2 n).trans (posNrd_le_nrd _ n)

/-! ### Streaming problem specifications (`main.tex:445-451`) -/

/-- Streaming satisfiability relation for general `CSP(Γ)` on `n` variables. -/
@[expose] def streamSatRel {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    List (LangConstraint Γ n) → Bool → Prop :=
  fun s b => b = decide (Satisfiable s.toFinset)

/-- Streaming satisfiability relation for positive `CSP(Γ)` on `n` variables. -/
@[expose] def posStreamSatRel {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    List (PosConstraint Γ n) → Bool → Prop :=
  fun s b => b = decide (PosSatisfiable s.toFinset)

/-- Streaming exact sparsification relation (`main.tex:448`): output a sub-instance `J ⊆ I`
with `Sat(J) = Sat(I)`. -/
@[expose] def streamExactSparsifierRel {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    List (LangConstraint Γ n) → Finset (LangConstraint Γ n) → Prop :=
  fun s J => J ⊆ s.toFinset ∧ satSet J = satSet s.toFinset

/-- Streaming enumeration relation (`main.tex:448`): output the full satisfying set `Sat(I)`. -/
@[expose] def streamEnumRel {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    List (LangConstraint Γ n) → Finset (Fin n → ZMod q) → Prop :=
  fun s S => S = satSet s.toFinset

end Papers.arxiv_2604_21922
