module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.CNF.Simplification
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Core Definitions for Cardinality Constraint Encodings

This module formalizes the foundational definitions from Section 2 (`sec-prelim`) of
*Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`, `main.tex:250-280`),
built on the canonical propositional CNF (`Cslib.Logic.PL.CNF`), clause set
(`Cslib.Logic.PL.ClauseSet`), unit propagation (`Cslib.Logic.PL.CNF.unitPropagate`), and monotone
Boolean circuit (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Monotone`) carriers.

## Main definitions

* `Papers.arxiv_2603_28954.atMostK`, `atMostOne`, `atMostTwo`, `exactlyOne`,
  `atMostOneIndicator`, `threshold2`: cardinality and threshold Boolean functions.
* `Papers.arxiv_2603_28954.Encodes`, `ClauseSetEncodes`: CNF and clause-set encoding definitions
  (`main.tex:261-267`).
* `Papers.arxiv_2603_28954.UnitForced`, `UnitRefutes`, `IsPropagationComplete`: unit-propagation
  derivability and propagation completeness (`main.tex:271-277`).
* `Papers.arxiv_2603_28954.gatedCNF`, `relabelEnc`: compositional combinators for CNF encodings.

## Main results

* `Papers.arxiv_2603_28954.encodes_iff`: semantic extension characterization of `Encodes`.
* `Papers.arxiv_2603_28954.unitForced_or_unitRefutes_iff_unitPropagate`: exact equivalence between
  order-independent inductive unit propagation and `Cslib.Logic.PL.CNF.unitPropagate`.
* `Papers.arxiv_2603_28954.isPropagationComplete_atMostOne_iff`,
  `isPropagationComplete_atMostOneIndicator_iff`, `isPropagationComplete_atMostTwo_iff`:
  characterizations of propagation completeness for $\mathsf{AtMostOne}$, $\mathsf{AtMostOne}'$,
  and $\mathsf{AtMost}_2$.
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Cardinality and threshold Boolean functions -/

/-- The Boolean function asserting that at most `k` coordinates of `x : Fin n → Bool` are `true`. -/
def atMostK (k n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card ≤ k)

/-- The Boolean function `AtMostOne(x₁, ..., xₙ)` asserting that at most one input is `true`. -/
abbrev atMostOne (n : ℕ) : (Fin n → Bool) → Bool := atMostK 1 n

/-- The Boolean function `AtMost₂(x₁, ..., xₙ)` asserting that at most two inputs are `true`. -/
abbrev atMostTwo (n : ℕ) : (Fin n → Bool) → Bool := atMostK 2 n

/-- The Boolean function `ExactlyOne(x₁, ..., xₙ)` asserting that exactly one input is `true`. -/
def exactlyOne (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card = 1)

/-- The Boolean function `AtMostOne'(x₁, ..., xₙ; z)` asserting that at most one of `x₁, ..., xₙ`
is `true` and every `xᵢ` implies `z` (`main.tex:342`). Here `Sum.inl i` is `xᵢ` and `Sum.inr ()`
is the indicator variable `z`. -/
def atMostOneIndicator (n : ℕ) (x : Fin n ⊕ Unit → Bool) : Bool :=
  atMostOne n (x ∘ Sum.inl) && decide (∀ i : Fin n, x (Sum.inl i) = true → x (Sum.inr ()) = true)

/-- The monotone threshold-2 Boolean function `T₂(x₁, ..., xₙ)`, the negation of
`AtMostOne(x₁, ..., xₙ)` (`main.tex:383`). -/
def threshold2 (n : ℕ) (x : Fin n → Bool) : Bool :=
  !atMostOne n x

/-- `atMostK k n x = true` iff at most `k` indices have `x i = true`. -/
theorem atMostK_eq_true_iff {k n : ℕ} {x : Fin n → Bool} :
    atMostK k n x = true ↔ (Finset.univ.filter fun i : Fin n => x i = true).card ≤ k := by
  simp [atMostK]

/-- `atMostOne n x = true` iff no two distinct indices are both `true`. -/
theorem atMostOne_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    atMostOne n x = true ↔ ∀ i j : Fin n, x i = true → x j = true → i = j := by
  rw [atMostOne, atMostK_eq_true_iff, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h a ha b hb => h a b ha hb⟩

/-- `atMostTwo n x = true` iff no three pairwise distinct indices are all `true`. -/
theorem atMostTwo_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    atMostTwo n x = true ↔
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬(x i = true ∧ x j = true ∧ x k = true) := by
  rw [atMostTwo, atMostK_eq_true_iff, ← not_lt, Finset.two_lt_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i j k hij hik hjk ⟨hi, hj, hk⟩
    exact h ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
  · rintro h ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
    exact h i j k hij hik hjk ⟨hi, hj, hk⟩

/-- `exactlyOne n x = true` iff there exists a unique index `i` with `x i = true`. -/
theorem exactlyOne_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    exactlyOne n x = true ↔
      (∃ i : Fin n, x i = true) ∧ ∀ i j : Fin n, x i = true → x j = true → i = j := by
  rw [exactlyOne, decide_eq_true_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : ∀ j : Fin n, x j = true ↔ j = i := by
      intro j
      have := Finset.ext_iff.mp hi j
      simpa using this
    exact ⟨⟨i, (hmem i).mpr rfl⟩, fun a b ha hb => by rw [(hmem a).mp ha, (hmem b).mp hb]⟩
  · rintro ⟨⟨i, hi⟩, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => huniq j i hj hi, fun hji => hji ▸ hi⟩

/-- `atMostOneIndicator n x = true` iff at most one `xᵢ` is `true` and every `xᵢ = true` implies
`z = true`. -/
theorem atMostOneIndicator_eq_true_iff {n : ℕ} {x : Fin n ⊕ Unit → Bool} :
    atMostOneIndicator n x = true ↔
      (∀ i j : Fin n, x (Sum.inl i) = true → x (Sum.inl j) = true → i = j) ∧
      (∀ i : Fin n, x (Sum.inl i) = true → x (Sum.inr ()) = true) := by
  simp [atMostOneIndicator, atMostOne_eq_true_iff]

/-- `threshold2 n x = true` iff at least two distinct indices have `x i = true`. -/
theorem threshold2_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    threshold2 n x = true ↔ ∃ i j : Fin n, i ≠ j ∧ x i = true ∧ x j = true := by
  rw [threshold2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, atMostOne_eq_true_iff]
  push Not
  exact ⟨fun ⟨i, j, hi, hj, hij⟩ => ⟨i, j, hij, hi, hj⟩,
    fun ⟨i, j, hij, hi, hj⟩ => ⟨i, j, hi, hj, hij⟩⟩

/-- `atMostK k n` holds on the all-false assignment. -/
theorem atMostK_const_false (k n : ℕ) : atMostK k n (fun _ => false) = true := by
  simp [atMostK]

/-- `atMostOne n` holds on any indicator assignment setting at most one coordinate `a` to `true`. -/
theorem atMostOne_single {n : ℕ} (a : Fin n) :
    atMostOne n (fun i => decide (i = a)) = true := by
  rw [atMostOne_eq_true_iff]
  intro i j hi hj
  simp only [decide_eq_true_eq] at hi hj
  exact hi.trans hj.symm

/-! ### CNF and ClauseSet Encodings (`main.tex:261-267`) -/

/-- The partial assignment fixing every input variable `Sum.inl x` according to `τ` and leaving all
auxiliary variables `Sum.inr y` unassigned. -/
def inputPartialAssign {X Y : Type*} (τ : X → Bool) : X ⊕ Y → Option Bool
  | Sum.inl x => some (τ x)
  | Sum.inr _ => none

/-- A CNF formula `φ` over input variables `X` and auxiliary variables `Y` *encodes* a Boolean
function `f : (X → Bool) → Bool` if for every input assignment `τ`, `f τ = true` iff the restricted
formula `φ|_τ` is satisfiable (`main.tex:261-267`). -/
def Encodes {X Y : Type*} (f : (X → Bool) → Bool) (φ : CNF (X ⊕ Y)) : Prop :=
  ∀ τ : X → Bool, f τ = true ↔ (φ.restrictBy (inputPartialAssign τ)).Satisfiable

/-- Semantic extension characterization of `Encodes`: `φ` encodes `f` iff `f τ = true` exactly when
`τ` extends to a satisfying assignment `Sum.elim τ σ` of `φ`. -/
theorem encodes_iff {X Y : Type*} {f : (X → Bool) → Bool} {φ : CNF (X ⊕ Y)} :
    Encodes f φ ↔ ∀ τ : X → Bool, f τ = true ↔ ∃ σ : Y → Bool, φ.eval (Sum.elim τ σ) = true := by
  refine forall_congr' fun τ => iff_congr Iff.rfl ?_
  rw [CNF.satisfiable_restrictBy_iff]
  constructor
  · rintro ⟨α, hα, heval⟩
    refine ⟨α ∘ Sum.inr, ?_⟩
    have heq : Sum.elim τ (α ∘ Sum.inr) = α := by
      funext v
      cases v with
      | inl x => exact (hα (Sum.inl x) (τ x) rfl).symm
      | inr y => rfl
    rwa [heq]
  · rintro ⟨σ, heval⟩
    refine ⟨Sum.elim τ σ, ?_, heval⟩
    intro v b hv
    cases v with
    | inl x =>
      simp only [inputPartialAssign, Option.some.injEq] at hv
      simpa using hv
    | inr y => simp [inputPartialAssign] at hv

/-- A clause set `φ` over `X ⊕ Y` encodes `f : (X → Bool) → Bool` if `f τ = true` iff `τ` extends
to a satisfying assignment of `φ` (`main.tex:261-267`). -/
def ClauseSetEncodes {X Y : Type*} (f : (X → Bool) → Bool) (φ : ClauseSet (X ⊕ Y)) : Prop :=
  ∀ τ : X → Bool, f τ = true ↔ ∃ σ : Y → Bool, φ.Sat (Sum.elim τ σ)

/-- Characterization of `ClauseSetEncodes`. -/
theorem clauseSetEncodes_iff {X Y : Type*} {f : (X → Bool) → Bool} {φ : ClauseSet (X ⊕ Y)} :
    ClauseSetEncodes f φ ↔
      ∀ τ : X → Bool, f τ = true ↔ ∃ σ : Y → Bool, φ.Sat (Sum.elim τ σ) :=
  Iff.rfl

/-- A `CNF` formula encodes `f` iff its associated `ClauseSet` encodes `f`. -/
theorem encodes_iff_toClauseSet {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {f : (X → Bool) → Bool} {φ : CNF (X ⊕ Y)} :
    Encodes f φ ↔ ClauseSetEncodes f φ.toClauseSet := by
  rw [encodes_iff, ClauseSetEncodes]
  exact forall_congr' fun τ => iff_congr Iff.rfl <|
    exists_congr fun σ => (CNF.sat_toClauseSet_iff φ (Sum.elim τ σ)).symm

/-- Any `CNF` formula has at least as many clauses as its underlying `ClauseSet`. -/
theorem card_toClauseSet_le_length {V : Type*} [DecidableEq V] (φ : CNF V) :
    φ.toClauseSet.card ≤ φ.length := by
  calc
    φ.toClauseSet.card = (φ.map List.toFinset).toFinset.card := rfl
    _ ≤ (φ.map List.toFinset).length := List.toFinset_card_le _
    _ = φ.length := List.length_map _

/-- Prepend a gating literal `g` to every clause of `φ`, encoding `g ∨ φ`. -/
def gatedCNF {V : Type*} (g : Literal V) (φ : CNF V) : CNF V :=
  φ.map (g :: ·)

/-- Gating a formula does not change its clause count. -/
@[simp] theorem length_gatedCNF {V : Type*} (g : Literal V) (φ : CNF V) :
    (gatedCNF g φ).length = φ.length :=
  List.length_map _

/-- Evaluation semantics of `gatedCNF g φ`: it holds iff `g` holds or `φ` holds. -/
theorem eval_gatedCNF_eq_true_iff {V : Type*} (σ : V → Bool) (g : Literal V) (φ : CNF V) :
    (gatedCNF g φ).eval σ = true ↔ Literal.eval σ g = true ∨ φ.eval σ = true := by
  rw [gatedCNF, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [Clause.eval_cons, Bool.or_eq_true]
  by_cases hg : Literal.eval σ g = true
  · simp [hg]
  · simp [hg]

/-- Relabel the input and auxiliary variables of an encoding separately along `eX` and `eY`. -/
@[expose] def relabelEnc {X₁ X₂ Y₁ Y₂ : Type*} (eX : X₁ → X₂) (eY : Y₁ → Y₂)
    (φ : CNF (X₁ ⊕ Y₁)) : CNF (X₂ ⊕ Y₂) :=
  φ.relabel (Sum.map eX eY)

/-- Relabeling preserves clause count. -/
@[simp] theorem length_relabelEnc {X₁ X₂ Y₁ Y₂ : Type*} (eX : X₁ → X₂) (eY : Y₁ → Y₂)
    (φ : CNF (X₁ ⊕ Y₁)) : (relabelEnc eX eY φ).length = φ.length :=
  List.length_map _

/-- Relabeling inputs and auxiliary variables along bijections preserves `Encodes`. -/
theorem encodes_relabelEnc {X₁ X₂ Y₁ Y₂ : Type*} (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    {f : (X₁ → Bool) → Bool} {φ : CNF (X₁ ⊕ Y₁)} (hφ : Encodes f φ) :
    Encodes (fun τ => f (τ ∘ eX)) (relabelEnc eX eY φ) := by
  rw [encodes_iff] at hφ ⊢
  intro τ
  rw [hφ (τ ∘ eX)]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ eY.symm, ?_⟩
    rw [relabelEnc, CNF.eval_relabel]
    have hcomp : Sum.elim τ (σ ∘ eY.symm) ∘ Sum.map eX eY = Sum.elim (τ ∘ eX) σ := by
      funext v
      cases v <;> simp
    rwa [hcomp]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ eY, ?_⟩
    rw [relabelEnc, CNF.eval_relabel] at hσ
    have hcomp : Sum.elim τ σ ∘ Sum.map eX eY = Sum.elim (τ ∘ eX) (σ ∘ eY) := by
      funext v
      cases v <;> simp
    rwa [hcomp] at hσ

/-! ### Unit Propagation and Propagation Completeness (`main.tex:271-277`) -/

/-- Inductive closure of literals derivable from a CNF formula `φ` by unit propagation (`φ ⊢₁ ℓ`).
A literal `ℓ` is forced whenever some clause `c ∈ φ` contains `ℓ` and every literal `m ∈ c`
distinct from `ℓ` already has its negation forced. -/
inductive UnitForced {V : Type*} (φ : CNF V) : Literal V → Prop where
  | of_clause {c : Clause V} {l : Literal V} (hc : c ∈ φ) (hl : l ∈ c)
      (hothers : ∀ m ∈ c, m ≠ l → UnitForced φ m.negate) : UnitForced φ l

/-- Unit propagation derives a contradiction (`φ ⊢₁ ⊥`) when some clause `c ∈ φ` has every literal
falsified by `UnitForced φ`. -/
def UnitRefutes {V : Type*} (φ : CNF V) : Prop :=
  ∃ c ∈ φ, ∀ m ∈ c, UnitForced φ m.negate

/-- Every literal forced by unit propagation holds in every satisfying assignment of `φ`. -/
theorem eval_of_unitForced {V : Type*} {φ : CNF V} {l : Literal V} (h : UnitForced φ l)
    {σ : V → Bool} (hσ : φ.eval σ = true) : σ l.1 = l.2 := by
  induction h with
  | @of_clause c l hc hl hothers ih =>
    have hc' := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
    obtain ⟨m, hm, hσm⟩ := (Clause.eval_eq_true_iff σ c).mp hc'
    by_cases hml : m = l
    · exact hml ▸ hσm
    · have hneg := ih m hm hml
      cases m with
      | mk v b =>
        simp only [Std.Sat.Literal.negate] at hneg
        cases b <;> simp_all

/-- If unit propagation refutes `φ`, then `φ` is unsatisfiable. -/
theorem not_satisfiable_of_unitRefutes {V : Type*} {φ : CNF V} (h : UnitRefutes φ) :
    ¬φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨c, hc, hall⟩ := h
  obtain ⟨m, hm, hσm⟩ := (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)
  have hneg := eval_of_unitForced (hall m hm) hσ
  cases m with
  | mk v b =>
    simp only [Std.Sat.Literal.negate] at hneg
    cases b <;> simp_all

/-- Monotonicity of `UnitForced` under clause-set inclusion. -/
theorem UnitForced.mono {V : Type*} {φ ψ : CNF V} (hsub : ∀ c ∈ φ, c ∈ ψ) {l : Literal V}
    (h : UnitForced φ l) : UnitForced ψ l := by
  induction h with
  | of_clause hc hl _ ih => exact UnitForced.of_clause (hsub _ hc) hl ih

/-- Monotonicity of `UnitRefutes` under clause-set inclusion. -/
theorem UnitRefutes.mono {V : Type*} {φ ψ : CNF V} (hsub : ∀ c ∈ φ, c ∈ ψ)
    (h : UnitRefutes φ) : UnitRefutes ψ :=
  let ⟨c, hc, hall⟩ := h
  ⟨c, hsub _ hc, fun m hm => (hall m hm).mono hsub⟩

/-- A unit clause `[l] ∈ φ` immediately forces `l`. -/
theorem unitForced_of_mem_unit {V : Type*} {φ : CNF V} {l : Literal V} (hl : [l] ∈ φ) :
    UnitForced φ l :=
  UnitForced.of_clause hl List.mem_cons_self fun m hm hne => by
    simp only [List.mem_singleton] at hm
    exact absurd hm hne

/-- From a binary clause `[l₁.negate, l₂] ∈ φ` and `UnitForced φ l₁`, derive `UnitForced φ l₂`. -/
theorem unitForced_of_binary {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V}
    (hc : [l₁.negate, l₂] ∈ φ) (h₁ : UnitForced φ l₁) : UnitForced φ l₂ :=
  UnitForced.of_clause hc (List.mem_cons_of_mem _ List.mem_cons_self) fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simpa using h₁
    · exact absurd rfl hne

/-- From a binary clause `[l₁, l₂] ∈ φ` and `UnitForced φ l₂.negate`, derive `UnitForced φ l₁`. -/
theorem unitForced_of_binary_left {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V}
    (hc : [l₁, l₂] ∈ φ) (h₂ : UnitForced φ l₂.negate) : UnitForced φ l₁ :=
  UnitForced.of_clause hc List.mem_cons_self fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact absurd rfl hne
    · exact h₂

/-- From a ternary clause `[l₁.negate, l₂.negate, l₃] ∈ φ` and forced `l₁`, `l₂`, derive `l₃`. -/
theorem unitForced_of_ternary {V : Type*} {φ : CNF V} {l₁ l₂ l₃ : Literal V}
    (hc : [l₁.negate, l₂.negate, l₃] ∈ φ) (h₁ : UnitForced φ l₁) (h₂ : UnitForced φ l₂) :
    UnitForced φ l₃ :=
  UnitForced.of_clause hc (by simp) fun m hm hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simpa using h₁
    · simpa using h₂
    · exact absurd rfl hne

/-- Deriving complementary literals `l` and `l.negate` yields `UnitRefutes φ`. -/
theorem unitRefutes_of_comp {V : Type*} {φ : CNF V} {l : Literal V}
    (h₁ : UnitForced φ l) (h₂ : UnitForced φ l.negate) : UnitRefutes φ := by
  cases h₁ with
  | @of_clause c _ hc hl hothers =>
    refine ⟨c, hc, fun m hm => ?_⟩
    by_cases hml : m = l
    · exact hml ▸ h₂
    · exact hothers m hm hml

/-- If `φ` forces `l` after adding `[l₀]` and `l₀` is already forced by `φ`, then `φ` forces `l`. -/
theorem unitForced_cut {V : Type*} {φ : CNF V} {l₀ l : Literal V}
    (h₀ : UnitForced φ l₀) (h : UnitForced (φ ++ [[l₀]]) l) : UnitForced φ l := by
  induction h with
  | @of_clause c l hc hl _ ih =>
    rcases List.mem_append.mp hc with hcφ | hcu
    · exact UnitForced.of_clause hcφ hl ih
    · simp only [List.mem_singleton] at hcu
      subst hcu
      simp only [List.mem_singleton] at hl
      exact hl ▸ h₀

/-- Cut rule for `UnitRefutes`: adding an already forced unit clause does not create new
refutations. -/
theorem unitRefutes_cut {V : Type*} {φ : CNF V} {l₀ : Literal V}
    (h₀ : UnitForced φ l₀) (h : UnitRefutes (φ ++ [[l₀]])) : UnitRefutes φ := by
  obtain ⟨c, hc, hall⟩ := h
  rcases List.mem_append.mp hc with hcφ | hcu
  · exact ⟨c, hcφ, fun m hm => unitForced_cut h₀ (hall m hm)⟩
  · simp only [List.mem_singleton] at hcu
    subst hcu
    exact unitRefutes_of_comp h₀ (unitForced_cut h₀ (hall l₀ List.mem_cons_self))

/-- Lifting unit forcing along a variable relabeling map `f : V → W`. -/
theorem UnitForced.relabel {V W : Type*} {φ : CNF V} (f : V → W) {l : Literal V}
    (h : UnitForced φ l) : UnitForced (φ.relabel f) (Prod.map f id l) := by
  induction h with
  | @of_clause c l hc hl _ ih =>
    refine UnitForced.of_clause (List.mem_map_of_mem hc) (List.mem_map_of_mem hl) fun m hm hne => ?_
    obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    have hm₀ne : m₀ ≠ l := fun heq => hne (heq ▸ rfl)
    have hneg : Std.Sat.Literal.negate (Prod.map f id m₀) =
        Prod.map f id (Std.Sat.Literal.negate m₀) := by
      cases m₀; rfl
    rw [hneg]
    exact ih m₀ hm₀ hm₀ne

/-- Lifting unit refutation along a variable relabeling map `f : V → W`. -/
theorem UnitRefutes.relabel {V W : Type*} {φ : CNF V} (f : V → W) (h : UnitRefutes φ) :
    UnitRefutes (φ.relabel f) := by
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c.relabel f, List.mem_map_of_mem hc, fun m hm => ?_⟩
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  have hneg : Std.Sat.Literal.negate (Prod.map f id m₀) =
      Prod.map f id (Std.Sat.Literal.negate m₀) := by
    cases m₀; rfl
  rw [hneg]
  exact (hall m₀ hm₀).relabel f

/-! ### Equivalence with `Cslib.Logic.PL.CNF.unitPropagate` -/

private theorem mem_unitForced_of_mem_restrict {V : Type*} [DecidableEq V]
    {φ : CNF V} {u l : Literal V} (hu : UnitForced φ u) (hl : UnitForced (φ.restrict u.1 u.2) l) :
    UnitForced φ l := by
  induction hl with
  | @of_clause c' l hc' hl' _ ih =>
    obtain ⟨c, hc, -, rfl⟩ := CNF.mem_restrict.mp hc'
    have hl_in_c : l ∈ c := (List.mem_filter.mp hl').1
    refine UnitForced.of_clause hc hl_in_c fun m hm hne => ?_
    by_cases hmu : m = (u.1, !u.2)
    · subst hmu
      simpa [Std.Sat.Literal.negate] using hu
    · exact ih m (List.mem_filter.mpr ⟨hm, decide_eq_true hmu⟩) hne

private theorem unitRefutes_of_restrict {V : Type*} [DecidableEq V]
    {φ : CNF V} {u : Literal V} (hu : UnitForced φ u) (hr : UnitRefutes (φ.restrict u.1 u.2)) :
    UnitRefutes φ := by
  obtain ⟨c', hc', hall⟩ := hr
  obtain ⟨c, hc, -, rfl⟩ := CNF.mem_restrict.mp hc'
  refine ⟨c, hc, fun m hm => ?_⟩
  by_cases hmu : m = (u.1, !u.2)
  · subst hmu
    simpa [Std.Sat.Literal.negate] using hu
  · exact mem_unitForced_of_mem_restrict hu
      (hall m (List.mem_filter.mpr ⟨hm, decide_eq_true hmu⟩))

private theorem unitForced_of_mem_unitTrail {V : Type*} [DecidableEq V]
    (φ : CNF V) {l : Literal V} (hl : l ∈ φ.unitTrail) : UnitForced φ l := by
  induction φ using CNF.unitPropagate_ind with
  | base φ h =>
    have : φ.unitTrail = [] := by
      unfold CNF.unitTrail CNF.unitPropagateWithTrail
      cases hn : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, h]
    simp [this] at hl
  | step φ u h ih =>
    have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some h)
    have htrail : φ.unitTrail = u :: (φ.restrict u.1 u.2).unitTrail := by
      have hlen : (φ.restrict u.1 u.2).length < φ.length :=
        CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some h) List.mem_cons_self
      unfold CNF.unitTrail CNF.unitPropagateWithTrail
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk]
      simp only [CNF.unitPropagateWithTrailAux, h]
      congr 1
      have haux : ∀ m₁ m₂ (ψ : CNF V), ψ.length ≤ m₁ → ψ.length ≤ m₂ →
          CNF.unitPropagateWithTrailAux m₁ ψ = CNF.unitPropagateWithTrailAux m₂ ψ := by
        intro m₁
        induction m₁ with
        | zero =>
          intro m₂ ψ h₁ _
          obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h₁)
          cases m₂ <;> rfl
        | succ a iha =>
          intro m₂ ψ h₁ h₂
          cases h₂ψ : ψ.findUnit? with
          | none =>
            cases m₂ <;> simp [CNF.unitPropagateWithTrailAux, h₂ψ]
          | some w =>
            have hψpos : 0 < ψ.length :=
              List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some h₂ψ)
            obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
            have hltw : (ψ.restrict w.1 w.2).length < ψ.length :=
              CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some h₂ψ) List.mem_cons_self
            simp only [CNF.unitPropagateWithTrailAux, h₂ψ]
            rw [iha b (ψ.restrict w.1 w.2) (by omega) (by omega)]
      exact congrArg Prod.fst (haux k (φ.restrict u.1 u.2).length _ (by omega) le_rfl)
    rw [htrail, List.mem_cons] at hl
    have hu : UnitForced φ u := unitForced_of_mem_unit (CNF.mem_of_findUnit?_eq_some h)
    rcases hl with rfl | hl'
    · exact hu
    · exact mem_unitForced_of_mem_restrict hu (ih hl')

private theorem unitRefutes_of_nil_mem_unitPropagate {V : Type*} [DecidableEq V]
    (φ : CNF V) (h : [] ∈ φ.unitPropagate) : UnitRefutes φ := by
  rw [CNF.unitPropagate_eq_restrictList] at h
  have htrack : ∀ (assign : List (Literal V)) (ψ : CNF V) (c' : Clause V),
      c' ∈ ψ.restrictList assign →
      ∃ c ∈ ψ, (∀ l ∈ c, l ∈ c' ∨ Std.Sat.Literal.negate l ∈ assign) := by
    intro assign
    induction assign with
    | nil =>
      intro ψ c' hc'
      exact ⟨c', hc', fun l hl => Or.inl hl⟩
    | cons u us ih =>
      intro ψ c' hc'
      rw [CNF.restrictList_cons] at hc'
      obtain ⟨c₁, hc₁, hsub₁⟩ := ih (ψ.restrict u.1 u.2) c' hc'
      obtain ⟨c, hc, -, rfl⟩ := CNF.mem_restrict.mp hc₁
      refine ⟨c, hc, fun l hl => ?_⟩
      by_cases hlu : l = (u.1, !u.2)
      · right
        subst hlu
        have hneg : Std.Sat.Literal.negate (u.1, !u.2) = u := by
          cases u; simp [Std.Sat.Literal.negate]
        rw [hneg]
        exact List.mem_cons_self
      · rcases hsub₁ l (List.mem_filter.mpr ⟨hl, decide_eq_true hlu⟩) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
  obtain ⟨c, hc, hcov⟩ := htrack φ.unitTrail φ [] h
  refine ⟨c, hc, fun m hm => ?_⟩
  rcases hcov m hm with hnil | htr
  · simp at hnil
  · exact unitForced_of_mem_unitTrail φ htr

private theorem mem_restrictList_of_mem {V : Type*} [DecidableEq V]
    (assign : List (Literal V)) (ψ : CNF V) {c : Clause V} (hc : c ∈ ψ)
    (hno : ∀ l ∈ c, l ∉ assign) :
    c.filter (fun l => decide (Std.Sat.Literal.negate l ∉ assign)) ∈ ψ.restrictList assign := by
  induction assign generalizing ψ c with
  | nil => simpa using hc
  | cons u us ih =>
    rw [CNF.restrictList_cons]
    have hu : (u.1, u.2) ∉ c := fun hmem => hno u hmem List.mem_cons_self
    have hc' : c.filter (· ≠ (u.1, !u.2)) ∈ ψ.restrict u.1 u.2 :=
      CNF.mem_restrict.mpr ⟨c, hc, hu, rfl⟩
    have hno' : ∀ l ∈ c.filter (· ≠ (u.1, !u.2)), l ∉ us := fun l hl hmem =>
      hno l (List.mem_filter.mp hl).1 (List.mem_cons_of_mem _ hmem)
    have hrec := ih (ψ.restrict u.1 u.2) hc' hno'
    have hfilt :
        (c.filter (· ≠ (u.1, !u.2))).filter (fun l => decide (Std.Sat.Literal.negate l ∉ us)) =
        c.filter (fun l => decide (Std.Sat.Literal.negate l ∉ u :: us)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, not_or]
      have heq : l ≠ (u.1, !u.2) ↔ Std.Sat.Literal.negate l ≠ u := by
        cases l with | mk v b => cases u with | mk w d =>
          simp only [Std.Sat.Literal.negate, ne_eq, Prod.mk.injEq]
          cases b <;> cases d <;> simp
      rw [heq, and_comm]
    rwa [hfilt] at hrec

/-- Order-independent inductive unit propagation (`UnitForced` / `UnitRefutes`) is equivalent to
the constructive `Cslib.Logic.PL.CNF.unitPropagate` on deduplicated clauses. -/
theorem unitForced_or_unitRefutes_iff_unitPropagate {V : Type*} [DecidableEq V]
    (φ : CNF V) (l : Literal V) :
    (UnitForced φ l ∨ UnitRefutes φ) ↔
      l ∈ CNF.unitTrail (φ.map CNF.Sparsification.dedup) ∨
      [] ∈ CNF.unitPropagate (φ.map CNF.Sparsification.dedup) := by
  set ψ : CNF V := φ.map CNF.Sparsification.dedup
  have hto_dedup : ∀ {m : Literal V}, UnitForced φ m → UnitForced ψ m := by
    intro m hm
    induction hm with
    | @of_clause c m hc hl _ ih =>
      exact UnitForced.of_clause (List.mem_map_of_mem hc)
        (CNF.Sparsification.mem_dedup.mpr hl)
        fun r hr hne => ih r (CNF.Sparsification.mem_dedup.mp hr) hne
  have hfrom_dedup : ∀ {m : Literal V}, UnitForced ψ m → UnitForced φ m := by
    intro m hm
    induction hm with
    | @of_clause c' m hc' hl' _ ih =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact UnitForced.of_clause hc (CNF.Sparsification.mem_dedup.mp hl')
        fun r hr hne => ih r (CNF.Sparsification.mem_dedup.mpr hr) hne
  constructor
  · intro h
    by_cases hnil : [] ∈ ψ.unitPropagate
    · exact Or.inr hnil
    · left
      have hnd := CNF.unitTrail_nodup_vars ψ
      have hno_comp : ∀ m : Literal V, m ∈ ψ.unitTrail → m.negate ∉ ψ.unitTrail := by
        intro m hm1 hm2
        have hidx : ∀ (T : List (Literal V)), (T.map Prod.fst).Nodup →
            ∀ m : Literal V, m ∈ T → m.negate ∉ T := by
          intro T hT m hm1 hm2
          induction T with
          | nil => simp at hm1
          | cons a as ih =>
            rw [List.map_cons, List.nodup_cons] at hT
            rcases List.mem_cons.mp hm1 with rfl | hm1' <;>
              rcases List.mem_cons.mp hm2 with h2 | hm2'
            · cases m with | mk v b => cases b <;> simp [Std.Sat.Literal.negate] at h2
            · exact hT.1 (List.mem_map.mpr ⟨m.negate, hm2', by cases m; rfl⟩)
            · exact hT.1 (List.mem_map.mpr ⟨m, hm1',
                by have hfst := congrArg Prod.fst h2; cases m; exact hfst⟩)
            · exact ih hT.2 hm1' hm2'
        exact hidx ψ.unitTrail hnd m hm1 hm2
      have hforced_in_trail : ∀ {m : Literal V}, UnitForced ψ m → m ∈ ψ.unitTrail := by
        intro m hm
        induction hm with
        | @of_clause c m hc hl _ ih =>
          by_cases hmT : m ∈ ψ.unitTrail
          · exact hmT
          · have hno : ∀ r ∈ c, r ∉ ψ.unitTrail := by
              intro r hr hrT
              by_cases hrm : r = m
              · exact hmT (hrm ▸ hrT)
              · exact hno_comp r hrT (ih r hr hrm)
            have hmem := mem_restrictList_of_mem ψ.unitTrail ψ hc hno
            rw [← CNF.unitPropagate_eq_restrictList] at hmem
            have hndc : c.Nodup := by
              obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
              exact CNF.Sparsification.nodup_dedup c₀
            have hsub_m : ∀ r ∈ c.filter (fun r => decide (r.negate ∉ ψ.unitTrail)), r = m := by
              intro r hr
              obtain ⟨hrc, hnr⟩ := List.mem_filter.mp hr
              rw [decide_eq_true_eq] at hnr
              by_contra hne
              exact hnr (ih r hrc hne)
            have hm_in : m ∈ c.filter (fun r => decide (Std.Sat.Literal.negate r ∉ ψ.unitTrail)) :=
              List.mem_filter.mpr ⟨hl, decide_eq_true fun hneg => by
                have hfilt_nil :
                    c.filter (fun r => decide (Std.Sat.Literal.negate r ∉ ψ.unitTrail)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro r hrc
                  by_cases hrm : r = m
                  · simp [hrm, hneg]
                  · simp [ih r hrc hrm]
                rw [hfilt_nil] at hmem
                exact hnil hmem⟩
            have hfilt_len : (c.filter
                (fun r => decide (Std.Sat.Literal.negate r ∉ ψ.unitTrail))).length = 1 := by
              have hndf := hndc.filter (fun r => decide (Std.Sat.Literal.negate r ∉ ψ.unitTrail))
              cases hlist : c.filter (fun r => decide (Std.Sat.Literal.negate r ∉ ψ.unitTrail)) with
              | nil =>
                rw [hlist] at hm_in
                exact absurd hm_in List.not_mem_nil
              | cons a as =>
                cases as with
                | nil => rfl
                | cons b bs =>
                  rw [hlist] at hndf hsub_m
                  have ha : a = m := hsub_m a List.mem_cons_self
                  have hb : b = m := hsub_m b (List.mem_cons_of_mem _ List.mem_cons_self)
                  rw [ha, hb, List.nodup_cons] at hndf
                  exact absurd List.mem_cons_self hndf.1
            exact absurd hfilt_len (CNF.length_ne_one_of_mem_unitPropagate hmem)
      rcases h with hl | href
      · exact hforced_in_trail (hto_dedup hl)
      · obtain ⟨c, hc, hall⟩ := href
        have hno : ∀ r ∈ CNF.Sparsification.dedup c, r ∉ ψ.unitTrail := fun r hr hrT =>
          hno_comp r hrT
            (hforced_in_trail (hto_dedup (hall r (CNF.Sparsification.mem_dedup.mp hr))))
        have hmem := mem_restrictList_of_mem ψ.unitTrail ψ (List.mem_map_of_mem hc) hno
        rw [← CNF.unitPropagate_eq_restrictList] at hmem
        have hfilt_nil : (CNF.Sparsification.dedup c).filter
            (fun r => decide (r.negate ∉ ψ.unitTrail)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          simp [hforced_in_trail (hto_dedup (hall r (CNF.Sparsification.mem_dedup.mp hr)))]
        rw [hfilt_nil] at hmem
        exact absurd hmem hnil
  · rintro (hl | hnil)
    · exact Or.inl (hfrom_dedup (unitForced_of_mem_unitTrail ψ hl))
    · right
      obtain ⟨c', hc', hall⟩ := unitRefutes_of_nil_mem_unitPropagate ψ hnil
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ⟨c, hc, fun m hm => hfrom_dedup (hall m (CNF.Sparsification.mem_dedup.mpr hm))⟩

/-- Embed an input literal `(x, b)` into the combined variable space `X ⊕ Y`. -/
@[expose] def inlLit {X Y : Type*} (l : Literal X) : Literal (X ⊕ Y) := (Sum.inl l.1, l.2)

/-- Add a list of input literals as unit clauses to a CNF formula over `X ⊕ Y`. -/
@[expose] def addAssumptions {X Y : Type*} (φ : CNF (X ⊕ Y)) (L : List (Literal X)) :
    CNF (X ⊕ Y) :=
  φ ++ L.map fun m => [inlLit m]

/-- A CNF encoding `φ` of `f : (X → Bool) → Bool` over input variables `X` and auxiliary variables
`Y` is *propagation complete* (`main.tex:271-277`) if whenever `φ ∧ ⋀_{m ∈ L} m ⊨ ℓ` for input
literals `L` and `ℓ`, either `φ ∧ L ⊢₁ ℓ` or `φ ∧ L ⊢₁ ⊥`. -/
@[expose] def IsPropagationComplete {X Y : Type*} (f : (X → Bool) → Bool)
    (φ : CNF (X ⊕ Y)) : Prop :=
  Encodes f φ ∧
  ∀ (L : List (Literal X)) (ℓ : Literal X),
    (∀ σ : X ⊕ Y → Bool, φ.eval σ = true → (∀ m ∈ L, σ (Sum.inl m.1) = m.2) →
      σ (Sum.inl ℓ.1) = ℓ.2) →
    UnitForced (addAssumptions φ L) (inlLit ℓ) ∨ UnitRefutes (addAssumptions φ L)

/-- Every literal in `L` is immediately forced in `addAssumptions φ L`. -/
theorem unitForced_addAssumptions_mem {X Y : Type*} (φ : CNF (X ⊕ Y)) {L : List (Literal X)}
    {m : Literal X} (hm : m ∈ L) : UnitForced (addAssumptions φ L) (inlLit m) :=
  unitForced_of_mem_unit (List.mem_append_right _ (List.mem_map_of_mem hm))

/-- If `L` contains complementary literals `m` and `m.negate`, then `addAssumptions φ L` is
unit-refutable. -/
theorem unitRefutes_addAssumptions_of_comp {X Y : Type*} (φ : CNF (X ⊕ Y)) {L : List (Literal X)}
    {m : Literal X} (hm1 : m ∈ L) (hm2 : m.negate ∈ L) :
    UnitRefutes (addAssumptions φ L) := by
  have h1 := unitForced_addAssumptions_mem φ hm1
  have h2 := unitForced_addAssumptions_mem φ hm2
  have heq : inlLit (Y := Y) m.negate = (inlLit (Y := Y) m).negate := by cases m; rfl
  exact unitRefutes_of_comp h1 (heq ▸ h2)

/-- An encoding `φ` of `atMostOne n` is propagation complete iff setting any input `xᵢ` to `true`
derives `¬xⱼ` by unit propagation for every `j ≠ i` (`main.tex:279, 363`). -/
theorem isPropagationComplete_atMostOne_iff {n : ℕ} {Y : Type*} {φ : CNF (Fin n ⊕ Y)}
    (henc : Encodes (atMostOne n) φ) :
    IsPropagationComplete (atMostOne n) φ ↔
      ∀ i j : Fin n, i ≠ j →
        UnitForced (addAssumptions φ [(i, true)]) (inlLit (j, false)) := by
  constructor
  · intro hpc i j hij
    have hent : ∀ σ : Fin n ⊕ Y → Bool, φ.eval σ = true →
        (∀ m ∈ ([(i, true)] : List (Literal (Fin n))), σ (Sum.inl m.1) = m.2) →
        σ (Sum.inl j) = false := by
      intro σ hσ hm
      have hi : σ (Sum.inl i) = true := hm (i, true) List.mem_cons_self
      have hamo : atMostOne n (σ ∘ Sum.inl) = true := by
        refine (encodes_iff.mp henc (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, ?_⟩
        simpa [Sum.elim_comp_inl_inr] using hσ
      cases hj : σ (Sum.inl j)
      · rfl
      · exact absurd ((atMostOne_eq_true_iff.mp hamo) i j hi hj) hij
    rcases hpc.2 [(i, true)] (j, false) hent with hfor | href
    · exact hfor
    · exfalso
      obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (fun k => decide (k = i))).mp (atMostOne_single i)
      refine not_satisfiable_of_unitRefutes href ⟨Sum.elim (fun k => decide (k = i)) σ, ?_⟩
      simp [addAssumptions, hσ, inlLit]
  · intro hprop
    refine ⟨henc, fun L ℓ hent => ?_⟩
    by_cases hcomp : ∃ m ∈ L, m.negate ∈ L
    · obtain ⟨m, hm1, hm2⟩ := hcomp
      exact Or.inr (unitRefutes_addAssumptions_of_comp φ hm1 hm2)
    · by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ (i, true) ∈ L ∧ (j, true) ∈ L
      · obtain ⟨i, j, hij, hi, hj⟩ := htwo
        have hsub : ∀ c ∈ addAssumptions φ [(i, true)], c ∈ addAssumptions φ L := by
          intro c hc
          rcases List.mem_append.mp hc with hφ | hu
          · exact List.mem_append_left _ hφ
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hu
            subst hu
            exact List.mem_append_right _ (List.mem_map_of_mem hi)
        have hnegj : UnitForced (addAssumptions φ L) (inlLit (j, false)) :=
          (hprop i j hij).mono hsub
        have hposj : UnitForced (addAssumptions φ L) (inlLit (j, true)) :=
          unitForced_addAssumptions_mem φ hj
        exact Or.inr (unitRefutes_of_comp hposj hnegj)
      · by_cases hone : ∃ i : Fin n, (i, true) ∈ L
        · obtain ⟨i, hi⟩ := hone
          have hzero_other : ∀ m ∈ L, (fun k => decide (k = i)) m.1 = m.2 := by
            rintro ⟨k, b⟩ hm
            cases b with
            | true =>
              by_cases hki : k = i
              · simp [hki]
              · exact absurd ⟨i, k, Ne.symm hki, hi, hm⟩ htwo
            | false =>
              by_cases hki : k = i
              · subst hki
                exact absurd ⟨(k, true), hi, hm⟩ hcomp
              · simp [hki]
          obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (fun k => decide (k = i))).mp (atMostOne_single i)
          have hℓ := hent (Sum.elim (fun k => decide (k = i)) σ) hσ hzero_other
          cases ℓ with
          | mk j b =>
            cases b with
            | true =>
              have hji : j = i := by simpa using hℓ
              subst hji
              exact Or.inl (unitForced_addAssumptions_mem φ hi)
            | false =>
              have hji : j ≠ i := by simpa using hℓ
              have hsub : ∀ c ∈ addAssumptions φ [(i, true)], c ∈ addAssumptions φ L := by
                intro c hc
                rcases List.mem_append.mp hc with hφ | hu
                · exact List.mem_append_left _ hφ
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hu
                  subst hu
                  exact List.mem_append_right _ (List.mem_map_of_mem hi)
              exact Or.inl ((hprop i j (Ne.symm hji)).mono hsub)
        · -- No positive literal in `L`: all-false satisfies `φ ∧ L`, and every single `x_j = true`
          -- with `(j, false) ∉ L` also satisfies `φ ∧ L`.
          have hall_neg : ∀ m ∈ L, m.2 = false := by
            rintro ⟨k, b⟩ hm
            cases b with
            | false => rfl
            | true => exact absurd ⟨k, hm⟩ hone
          cases ℓ with
          | mk j b =>
            cases b with
            | true =>
              obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (fun _ => false)).mp (atMostK_const_false 1 n)
              have hcontra := hent (Sum.elim (fun _ => false) σ) hσ fun m hm =>
                (hall_neg m hm).symm
              simp at hcontra
            | false =>
              by_cases hj : (j, false) ∈ L
              · exact Or.inl (unitForced_addAssumptions_mem φ hj)
              · exfalso
                obtain ⟨σ, hσ⟩ :=
                  (encodes_iff.mp henc (fun k => decide (k = j))).mp (atMostOne_single j)
                have hsatL : ∀ m ∈ L, (fun k => decide (k = j)) m.1 = m.2 := by
                  rintro ⟨k, b⟩ hm
                  have hb := hall_neg (k, b) hm
                  subst hb
                  by_cases hkj : k = j
                  · subst hkj; exact absurd hm hj
                  · simp [hkj]
                have hcontra := hent (Sum.elim (fun k => decide (k = j)) σ) hσ hsatL
                simp at hcontra

/-- Characterization of propagation completeness for `atMostOneIndicator n` (`AtMostOne'(x; z)`):
an encoding is propagation complete iff (1) `xᵢ ⊢₁ ¬xⱼ` for `i ≠ j`, (2) `xᵢ ⊢₁ z` for all `i`,
and (3) `¬z ⊢₁ ¬xᵢ` for all `i`. -/
theorem isPropagationComplete_atMostOneIndicator_iff {n : ℕ} {Y : Type*}
    {φ : CNF ((Fin n ⊕ Unit) ⊕ Y)} (henc : Encodes (atMostOneIndicator n) φ) :
    IsPropagationComplete (atMostOneIndicator n) φ ↔
      (∀ i j : Fin n, i ≠ j →
        UnitForced (addAssumptions φ [(Sum.inl i, true)]) (inlLit (Sum.inl j, false))) ∧
      (∀ i : Fin n,
        UnitForced (addAssumptions φ [(Sum.inl i, true)]) (inlLit (Sum.inr (), true))) ∧
      (∀ i : Fin n,
        UnitForced (addAssumptions φ [(Sum.inr (), false)]) (inlLit (Sum.inl i, false))) := by
  let singleTrue (i : Fin n) : Fin n ⊕ Unit → Bool
    | Sum.inl k => decide (k = i)
    | Sum.inr () => true
  let allFalse (z : Bool) : Fin n ⊕ Unit → Bool
    | Sum.inl _ => false
    | Sum.inr () => z
  have hsingle_ok : ∀ i, atMostOneIndicator n (singleTrue i) = true := fun i => by
    rw [atMostOneIndicator_eq_true_iff]
    refine ⟨fun a b ha hb => ?_, fun _ _ => rfl⟩
    simp only [singleTrue, decide_eq_true_eq] at ha hb
    exact ha.trans hb.symm
  have hall_ok : ∀ z, atMostOneIndicator n (allFalse z) = true := fun z => by
    rw [atMostOneIndicator_eq_true_iff]
    simp [allFalse]
  constructor
  · intro hpc
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
    · have hent : ∀ σ : (Fin n ⊕ Unit) ⊕ Y → Bool, φ.eval σ = true →
          (∀ m ∈ ([(Sum.inl i, true)] : List (Literal (Fin n ⊕ Unit))), σ (Sum.inl m.1) = m.2) →
          σ (Sum.inl (Sum.inl j)) = false := by
        intro σ hσ hm
        have hi : σ (Sum.inl (Sum.inl i)) = true := hm _ List.mem_cons_self
        have hok : atMostOneIndicator n (σ ∘ Sum.inl) = true :=
          (encodes_iff.mp henc (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa using hσ⟩
        cases hj : σ (Sum.inl (Sum.inl j))
        · rfl
        · exact absurd ((atMostOneIndicator_eq_true_iff.mp hok).1 i j hi hj) hij
      rcases hpc.2 [(Sum.inl i, true)] (Sum.inl j, false) hent with hfor | href
      · exact hfor
      · exfalso
        obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (singleTrue i)).mp (hsingle_ok i)
        refine not_satisfiable_of_unitRefutes href ⟨Sum.elim (singleTrue i) σ, ?_⟩
        simp [addAssumptions, hσ, inlLit, singleTrue]
    · have hent : ∀ σ : (Fin n ⊕ Unit) ⊕ Y → Bool, φ.eval σ = true →
          (∀ m ∈ ([(Sum.inl i, true)] : List (Literal (Fin n ⊕ Unit))), σ (Sum.inl m.1) = m.2) →
          σ (Sum.inl (Sum.inr ())) = true := by
        intro σ hσ hm
        have hi : σ (Sum.inl (Sum.inl i)) = true := hm _ List.mem_cons_self
        have hok : atMostOneIndicator n (σ ∘ Sum.inl) = true :=
          (encodes_iff.mp henc (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa using hσ⟩
        exact (atMostOneIndicator_eq_true_iff.mp hok).2 i hi
      rcases hpc.2 [(Sum.inl i, true)] (Sum.inr (), true) hent with hfor | href
      · exact hfor
      · exfalso
        obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (singleTrue i)).mp (hsingle_ok i)
        refine not_satisfiable_of_unitRefutes href ⟨Sum.elim (singleTrue i) σ, ?_⟩
        simp [addAssumptions, hσ, inlLit, singleTrue]
    · have hent : ∀ σ : (Fin n ⊕ Unit) ⊕ Y → Bool, φ.eval σ = true →
          (∀ m ∈ ([(Sum.inr (), false)] : List (Literal (Fin n ⊕ Unit))), σ (Sum.inl m.1) = m.2) →
          σ (Sum.inl (Sum.inl i)) = false := by
        intro σ hσ hm
        have hz : σ (Sum.inl (Sum.inr ())) = false := hm _ List.mem_cons_self
        have hok : atMostOneIndicator n (σ ∘ Sum.inl) = true :=
          (encodes_iff.mp henc (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa using hσ⟩
        cases hi : σ (Sum.inl (Sum.inl i))
        · rfl
        · have := (atMostOneIndicator_eq_true_iff.mp hok).2 i hi
          simp_all
      rcases hpc.2 [(Sum.inr (), false)] (Sum.inl i, false) hent with hfor | href
      · exact hfor
      · exfalso
        obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (allFalse false)).mp (hall_ok false)
        refine not_satisfiable_of_unitRefutes href ⟨Sum.elim (allFalse false) σ, ?_⟩
        simp [addAssumptions, hσ, inlLit, allFalse]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨henc, fun L ℓ hent => ?_⟩
    have hsub1 : ∀ {m : Literal (Fin n ⊕ Unit)}, m ∈ L →
        ∀ c ∈ addAssumptions φ [m], c ∈ addAssumptions φ L := fun hm c hc => by
      rcases List.mem_append.mp hc with hφ | hu
      · exact List.mem_append_left _ hφ
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hu
        subst hu
        exact List.mem_append_right _ (List.mem_map_of_mem hm)
    by_cases hcomp : ∃ m ∈ L, m.negate ∈ L
    · obtain ⟨m, hm1, hm2⟩ := hcomp
      exact Or.inr (unitRefutes_addAssumptions_of_comp φ hm1 hm2)
    · by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ (Sum.inl i, true) ∈ L ∧ (Sum.inl j, true) ∈ L
      · obtain ⟨i, j, hij, hi, hj⟩ := htwo
        exact Or.inr (unitRefutes_of_comp (unitForced_addAssumptions_mem φ hj)
          ((h1 i j hij).mono (hsub1 hi)))
      · by_cases hone : ∃ i : Fin n, (Sum.inl i, true) ∈ L
        · obtain ⟨i, hi⟩ := hone
          by_cases hzf : (Sum.inr (), false) ∈ L
          · exact Or.inr (unitRefutes_of_comp ((h2 i).mono (hsub1 hi))
              (unitForced_addAssumptions_mem φ hzf))
          · have hsatL : ∀ m ∈ L, singleTrue i m.1 = m.2 := by
              rintro ⟨v, b⟩ hm
              cases v with
              | inl k =>
                cases b with
                | true =>
                  by_cases hki : k = i
                  · simp [singleTrue, hki]
                  · exact absurd ⟨i, k, Ne.symm hki, hi, hm⟩ htwo
                | false =>
                  by_cases hki : k = i
                  · subst hki; exact absurd ⟨(Sum.inl k, true), hi, hm⟩ hcomp
                  · simp [singleTrue, hki]
              | inr u =>
                cases u
                cases b with
                | true => rfl
                | false => exact absurd hm hzf
            obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (singleTrue i)).mp (hsingle_ok i)
            have hℓ := hent (Sum.elim (singleTrue i) σ) hσ hsatL
            rcases ℓ with ⟨v, b⟩
            cases v with
            | inl j =>
              cases b with
              | true =>
                have hji : j = i := by simpa [singleTrue] using hℓ
                subst hji
                exact Or.inl (unitForced_addAssumptions_mem φ hi)
              | false =>
                have hji : j ≠ i := by simpa [singleTrue] using hℓ
                exact Or.inl ((h1 i j (Ne.symm hji)).mono (hsub1 hi))
            | inr u =>
              cases u
              cases b with
              | true => exact Or.inl ((h2 i).mono (hsub1 hi))
              | false => simp [singleTrue] at hℓ
        · -- No positive `xᵢ` in `L`.
          have hno_pos : ∀ (i : Fin n), (Sum.inl i, true) ∉ L := fun i hi => hone ⟨i, hi⟩
          by_cases hzf : (Sum.inr (), false) ∈ L
          · -- `¬z ∈ L`: `allFalse false` satisfies `φ ∧ L`.
            have hsatL : ∀ m ∈ L, allFalse false m.1 = m.2 := by
              rintro ⟨v, b⟩ hm
              cases v with
              | inl k =>
                cases b with
                | true => exact absurd hm (hno_pos k)
                | false => rfl
              | inr u =>
                cases u
                cases b with
                | false => rfl
                | true => exact absurd ⟨(Sum.inr (), true), hm, hzf⟩ hcomp
            obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (allFalse false)).mp (hall_ok false)
            have hℓ := hent (Sum.elim (allFalse false) σ) hσ hsatL
            rcases ℓ with ⟨v, b⟩
            cases v with
            | inl j =>
              cases b with
              | true => simp [allFalse] at hℓ
              | false => exact Or.inl ((h3 j).mono (hsub1 hzf))
            | inr u =>
              cases u
              cases b with
              | true => simp [allFalse] at hℓ
              | false => exact Or.inl (unitForced_addAssumptions_mem φ hzf)
          · -- Neither positive `xᵢ` nor `¬z` in `L`.
            have hsat_true : ∀ m ∈ L, allFalse true m.1 = m.2 := by
              rintro ⟨v, b⟩ hm
              cases v with
              | inl k =>
                cases b with
                | true => exact absurd hm (hno_pos k)
                | false => rfl
              | inr u =>
                cases u
                cases b with
                | true => rfl
                | false => exact absurd hm hzf
            obtain ⟨σt, hσt⟩ := (encodes_iff.mp henc (allFalse true)).mp (hall_ok true)
            have hℓt := hent (Sum.elim (allFalse true) σt) hσt hsat_true
            rcases ℓ with ⟨v, b⟩
            cases v with
            | inl j =>
              cases b with
              | true => simp [allFalse] at hℓt
              | false =>
                by_cases hjf : (Sum.inl j, false) ∈ L
                · exact Or.inl (unitForced_addAssumptions_mem φ hjf)
                · exfalso
                  obtain ⟨σj, hσj⟩ := (encodes_iff.mp henc (singleTrue j)).mp (hsingle_ok j)
                  have hsat_j : ∀ m ∈ L, singleTrue j m.1 = m.2 := by
                    rintro ⟨w, d⟩ hm
                    cases w with
                    | inl k =>
                      cases d with
                      | true => exact absurd hm (hno_pos k)
                      | false =>
                        by_cases hkj : k = j
                        · subst hkj; exact absurd hm hjf
                        · simp [singleTrue, hkj]
                    | inr u =>
                      cases u
                      cases d with
                      | true => rfl
                      | false => exact absurd hm hzf
                  have hcontra := hent (Sum.elim (singleTrue j) σj) hσj hsat_j
                  simp [singleTrue] at hcontra
            | inr u =>
              cases u
              cases b with
              | false => simp [allFalse] at hℓt
              | true =>
                by_cases hzt : (Sum.inr (), true) ∈ L
                · exact Or.inl (unitForced_addAssumptions_mem φ hzt)
                · exfalso
                  obtain ⟨σf, hσf⟩ := (encodes_iff.mp henc (allFalse false)).mp (hall_ok false)
                  have hsat_f : ∀ m ∈ L, allFalse false m.1 = m.2 := by
                    rintro ⟨w, d⟩ hm
                    cases w with
                    | inl k =>
                      cases d with
                      | true => exact absurd hm (hno_pos k)
                      | false => rfl
                    | inr u' =>
                      cases u'
                      cases d with
                      | true => exact absurd hm hzt
                      | false => rfl
                  have hcontra := hent (Sum.elim (allFalse false) σf) hσf hsat_f
                  simp [allFalse] at hcontra

/-- Characterization of propagation completeness for `atMostTwo n`: an encoding is propagation
complete iff for all pairwise distinct `i, j, k`, setting `xᵢ` and `xⱼ` to `true` derives `¬xₖ` by
unit propagation. -/
theorem isPropagationComplete_atMostTwo_iff {n : ℕ} {Y : Type*} {φ : CNF (Fin n ⊕ Y)}
    (henc : Encodes (atMostTwo n) φ) :
    IsPropagationComplete (atMostTwo n) φ ↔
      ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        UnitForced (addAssumptions φ [(i, true), (j, true)]) (inlLit (k, false)) := by
  let pairTrue (a b : Fin n) : Fin n → Bool := fun x => decide (x = a ∨ x = b)
  have hpair_ok : ∀ a b : Fin n, atMostTwo n (pairTrue a b) = true := fun a b => by
    rw [atMostTwo_eq_true_iff]
    intro i j k hij hik hjk ⟨hi, hj, hk⟩
    simp only [pairTrue, decide_eq_true_eq] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> tauto
  constructor
  · intro hpc i j k hij hik hjk
    have hent : ∀ σ : Fin n ⊕ Y → Bool, φ.eval σ = true →
        (∀ m ∈ ([(i, true), (j, true)] : List (Literal (Fin n))), σ (Sum.inl m.1) = m.2) →
        σ (Sum.inl k) = false := by
      intro σ hσ hm
      have hi : σ (Sum.inl i) = true := hm (i, true) List.mem_cons_self
      have hj : σ (Sum.inl j) = true := hm (j, true) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hok : atMostTwo n (σ ∘ Sum.inl) = true :=
        (encodes_iff.mp henc (σ ∘ Sum.inl)).mpr ⟨σ ∘ Sum.inr, by simpa using hσ⟩
      cases hk : σ (Sum.inl k)
      · rfl
      · exact absurd ⟨hi, hj, hk⟩ ((atMostTwo_eq_true_iff.mp hok) i j k hij hik hjk)
    rcases hpc.2 [(i, true), (j, true)] (k, false) hent with hfor | href
    · exact hfor
    · exfalso
      obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (pairTrue i j)).mp (hpair_ok i j)
      refine not_satisfiable_of_unitRefutes href ⟨Sum.elim (pairTrue i j) σ, ?_⟩
      simp only [addAssumptions, CNF.eval_append, Bool.and_eq_true, hσ, true_and]
      simp [inlLit, pairTrue]
  · intro hprop
    refine ⟨henc, fun L ℓ hent => ?_⟩
    have hsub2 : ∀ {a b : Fin n}, (a, true) ∈ L → (b, true) ∈ L →
        ∀ c ∈ addAssumptions φ [(a, true), (b, true)], c ∈ addAssumptions φ L := by
      intro a b ha hb c hc
      rcases List.mem_append.mp hc with hφ | hu
      · exact List.mem_append_left _ hφ
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact List.mem_append_right _ (List.mem_map_of_mem ha)
        · exact List.mem_append_right _ (List.mem_map_of_mem hb)
    by_cases hcomp : ∃ m ∈ L, m.negate ∈ L
    · obtain ⟨m, hm1, hm2⟩ := hcomp
      exact Or.inr (unitRefutes_addAssumptions_of_comp φ hm1 hm2)
    · by_cases hthree : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (i, true) ∈ L ∧ (j, true) ∈ L ∧ (k, true) ∈ L
      · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := hthree
        exact Or.inr (unitRefutes_of_comp (unitForced_addAssumptions_mem φ hk)
          ((hprop i j k hij hik hjk).mono (hsub2 hi hj)))
      · by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ (i, true) ∈ L ∧ (j, true) ∈ L
        · obtain ⟨i, j, hij, hi, hj⟩ := htwo
          have hsatL : ∀ m ∈ L, pairTrue i j m.1 = m.2 := by
            rintro ⟨r, b⟩ hm
            cases b with
            | true =>
              by_cases hri : r = i
              · simp [pairTrue, hri]
              · by_cases hrj : r = j
                · simp [pairTrue, hrj]
                · exact absurd ⟨i, j, r, hij, Ne.symm hri, Ne.symm hrj, hi, hj, hm⟩ hthree
            | false =>
              by_cases hri : r = i
              · subst hri; exact absurd ⟨(r, true), hi, hm⟩ hcomp
              · by_cases hrj : r = j
                · subst hrj; exact absurd ⟨(r, true), hj, hm⟩ hcomp
                · simp [pairTrue, hri, hrj]
          obtain ⟨σ, hσ⟩ := (encodes_iff.mp henc (pairTrue i j)).mp (hpair_ok i j)
          have hℓ := hent (Sum.elim (pairTrue i j) σ) hσ hsatL
          rcases ℓ with ⟨k, b⟩
          cases b with
          | true =>
            have hki : k = i ∨ k = j := by simpa [pairTrue] using hℓ
            rcases hki with rfl | rfl
            · exact Or.inl (unitForced_addAssumptions_mem φ hi)
            · exact Or.inl (unitForced_addAssumptions_mem φ hj)
          | false =>
            have hne : k ≠ i ∧ k ≠ j := by simpa [pairTrue] using hℓ
            exact Or.inl ((hprop i j k hij (Ne.symm hne.1) (Ne.symm hne.2)).mono (hsub2 hi hj))
        · -- At most one positive literal in `L`.
          by_cases hone : ∃ i : Fin n, (i, true) ∈ L
          · obtain ⟨i, hi⟩ := hone
            have huniq_pos : ∀ r : Fin n, (r, true) ∈ L → r = i := fun r hr => by
              by_contra hri
              exact htwo ⟨i, r, Ne.symm hri, hi, hr⟩
            have hsat_i : ∀ m ∈ L, pairTrue i i m.1 = m.2 := by
              rintro ⟨r, b⟩ hm
              cases b with
              | true => simp [pairTrue, huniq_pos r hm]
              | false =>
                by_cases hri : r = i
                · subst hri; exact absurd ⟨(r, true), hi, hm⟩ hcomp
                · simp [pairTrue, hri]
            obtain ⟨σi, hσi⟩ := (encodes_iff.mp henc (pairTrue i i)).mp (hpair_ok i i)
            have hℓ := hent (Sum.elim (pairTrue i i) σi) hσi hsat_i
            rcases ℓ with ⟨k, b⟩
            cases b with
            | true =>
              have hki : k = i := by simpa [pairTrue] using hℓ
              subst hki
              exact Or.inl (unitForced_addAssumptions_mem φ hi)
            | false =>
              by_cases hkf : (k, false) ∈ L
              · exact Or.inl (unitForced_addAssumptions_mem φ hkf)
              · exfalso
                have hki : k ≠ i := by simpa [pairTrue] using hℓ
                obtain ⟨σik, hσik⟩ := (encodes_iff.mp henc (pairTrue i k)).mp (hpair_ok i k)
                have hsat_ik : ∀ m ∈ L, pairTrue i k m.1 = m.2 := by
                  rintro ⟨r, d⟩ hm
                  cases d with
                  | true => simp [pairTrue, huniq_pos r hm]
                  | false =>
                    by_cases hri : r = i
                    · subst hri; exact absurd ⟨(r, true), hi, hm⟩ hcomp
                    · by_cases hrk : r = k
                      · subst hrk; exact absurd hm hkf
                      · simp [pairTrue, hri, hrk]
                have hcontra := hent (Sum.elim (pairTrue i k) σik) hσik hsat_ik
                simp [pairTrue] at hcontra
          · -- Zero positive literals in `L`.
            have hall_neg : ∀ m ∈ L, m.2 = false := by
              rintro ⟨r, b⟩ hm
              cases b with
              | false => rfl
              | true => exact absurd ⟨r, hm⟩ hone
            rcases ℓ with ⟨k, b⟩
            cases b with
            | true =>
              obtain ⟨σ0, hσ0⟩ :=
                (encodes_iff.mp henc (fun _ => false)).mp (atMostK_const_false 2 n)
              have hcontra := hent (Sum.elim (fun _ => false) σ0) hσ0 fun m hm =>
                (hall_neg m hm).symm
              simp at hcontra
            | false =>
              by_cases hkf : (k, false) ∈ L
              · exact Or.inl (unitForced_addAssumptions_mem φ hkf)
              · exfalso
                obtain ⟨σk, hσk⟩ := (encodes_iff.mp henc (pairTrue k k)).mp (hpair_ok k k)
                have hsat_k : ∀ m ∈ L, pairTrue k k m.1 = m.2 := by
                  rintro ⟨r, d⟩ hm
                  have hd := hall_neg (r, d) hm
                  subst hd
                  by_cases hrk : r = k
                  · subst hrk; exact absurd hm hkf
                  · simp [pairTrue, hrk]
                have hcontra := hent (Sum.elim (pairTrue k k) σk) hσk hsat_k
                simp [pairTrue] at hcontra

end Papers.arxiv_2603_28954
