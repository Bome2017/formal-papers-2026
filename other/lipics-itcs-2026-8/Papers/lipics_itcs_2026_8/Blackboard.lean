module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev and Nikita Gaevoy,
   "Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds",
   lipics-itcs-2026-8, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Multiset.Fold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blackboard Proof Systems, Reversibility, Copy Rule, and Catalysts

This module formalizes Section 2 of the source paper: term systems and `T`-clauses (multisets of
terms), inference rules, stability under weakening (Definition 7), soundness (Definition 8),
blackboard derivations with length, size, and width measures (Definition 9), blackboard proof
systems (Definition 11), strong soundness (Definition 12), reversible rule sets (Definition 13),
the Copy rule (Definition 14, Remark 15), weakenings and efficient weakening (Definition 16),
derivations with terminals (Definition 17), and catalytic proof systems with and without terminals
(Definitions 18 and 20, Remark 19).

## Main definitions

* `Papers.lipics_itcs_2026_8.TermSystem`, `Papers.lipics_itcs_2026_8.TClause`:
  abstract term collections with Boolean semantics, size, and width, and `T`-clauses as multisets.
* `Papers.lipics_itcs_2026_8.Derivation`: blackboard inference-based derivations (Definition 9),
  together with `Derivation.length`, `Derivation.stepSize`, `Derivation.size`, `Derivation.width`,
  `Derivation.append`, `Derivation.addFrame`, `Derivation.reverse`, `Derivation.weakenClause`, and
  `Derivation.nsmul`.
* `Papers.lipics_itcs_2026_8.StableUnderWeakening`, `Papers.lipics_itcs_2026_8.IsSoundRule`,
  `Papers.lipics_itcs_2026_8.IsStronglySoundRule`, `Papers.lipics_itcs_2026_8.IsReversible`.
* `Papers.lipics_itcs_2026_8.withCopy`, `Papers.lipics_itcs_2026_8.IsWeakening`,
  `Papers.lipics_itcs_2026_8.AdmitsEfficientWeakening`.
* `Papers.lipics_itcs_2026_8.Refutation`, `Papers.lipics_itcs_2026_8.TermRefutation`,
  `Papers.lipics_itcs_2026_8.CatRefutation`, `Papers.lipics_itcs_2026_8.CatTermRefutation`.

## Main results

* `Papers.lipics_itcs_2026_8.IsStronglySoundRule.isSound`: strong soundness implies soundness.
* `Papers.lipics_itcs_2026_8.copyRule_isSound` and
  `Papers.lipics_itcs_2026_8.copyRule_not_isStronglySound`: Remark 15.
* `Papers.lipics_itcs_2026_8.Refutation.unsatisfiable` and
  `Papers.lipics_itcs_2026_8.CatRefutation.unsatisfiable`: soundness of blackboard and catalytic
  proof systems (Remark 19).
* `Papers.lipics_itcs_2026_8.IsWeakening.trans` and
  `Papers.lipics_itcs_2026_8.IsWeakening.weaken_add`: closure properties of weakenings.
-/

public section

namespace Papers.lipics_itcs_2026_8

/-! ### Terms and `T`-clauses -/

/-- A collection of terms over variables `V`, with Boolean evaluation, encoding size, and width. -/
structure TermSystem (V : Type*) (T : Type*) where
  /-- Boolean function denoted by a term. -/
  eval : (V → Bool) → T → Bool
  /-- Encoding length of a term. -/
  size : T → ℕ
  /-- Width measure of a term. -/
  width : T → ℕ

/-- A `T`-clause is a multiset of terms, interpreted as their disjunction; `0` is the empty clause
`⊥`. -/
abbrev TClause (T : Type*) := Multiset T

/-- A formula is a set (or multiset/list coerced to a set) of `T`-clauses. -/
abbrev Formula (T : Type*) := Set (TClause T)

section Clauses

variable {V T : Type*} (ts : TermSystem V T)

/-- A `T`-clause is satisfied by `σ` when at least one of its terms evaluates to `true`. -/
def clauseEval (σ : V → Bool) (C : TClause T) : Prop :=
  ∃ t ∈ C, ts.eval σ t = true

/-- The empty clause `⊥` is never satisfied. -/
@[simp] theorem clauseEval_zero (σ : V → Bool) : ¬ clauseEval ts σ 0 := by
  simp [clauseEval]

/-- A singleton clause `{t}` holds iff `t` evaluates to `true`. -/
@[simp] theorem clauseEval_singleton (σ : V → Bool) (t : T) :
    clauseEval ts σ {t} ↔ ts.eval σ t = true := by
  simp [clauseEval]

/-- Disjoining two clauses corresponds to logical disjunction. -/
@[simp] theorem clauseEval_add (σ : V → Bool) (A B : TClause T) :
    clauseEval ts σ (A + B) ↔ clauseEval ts σ A ∨ clauseEval ts σ B := by
  simp only [clauseEval, Multiset.mem_add]
  exact ⟨fun ⟨t, ht, he⟩ => ht.elim (fun h => .inl ⟨t, h, he⟩) (fun h => .inr ⟨t, h, he⟩),
    fun h => h.elim (fun ⟨t, ht, he⟩ => ⟨t, .inl ht, he⟩) (fun ⟨t, ht, he⟩ => ⟨t, .inr ht, he⟩)⟩

/-- A formula `φ` is satisfied by `σ` when all its clauses are satisfied. -/
def FormulaSatisfied (φ : Formula T) (σ : V → Bool) : Prop :=
  ∀ C ∈ φ, clauseEval ts σ C

/-- A formula `φ` is satisfiable when some truth assignment satisfies all its clauses. -/
def FormulaSatisfiable (φ : Formula T) : Prop :=
  ∃ σ : V → Bool, FormulaSatisfied ts φ σ

theorem clauseEval_iff (σ : V → Bool) (C : TClause T) :
    clauseEval ts σ C ↔ ∃ t ∈ C, ts.eval σ t = true := by rfl

theorem formulaSatisfied_iff (φ : Formula T) (σ : V → Bool) :
    FormulaSatisfied ts φ σ ↔ ∀ C ∈ φ, clauseEval ts σ C := by rfl

theorem formulaSatisfiable_iff (φ : Formula T) :
    FormulaSatisfiable ts φ ↔ ∃ σ : V → Bool, ∀ C ∈ φ, clauseEval ts σ C := by rfl

/-- The number of falsified clauses in a multiset `M` under truth assignment `σ`, counted with
multiplicity. -/
noncomputable def falsifiedCount (σ : V → Bool) (M : Multiset (TClause T)) : ℕ := by
  classical exact (M.filter fun C => ¬ clauseEval ts σ C).card

@[simp] theorem falsifiedCount_zero (σ : V → Bool) : falsifiedCount ts σ 0 = 0 := by
  classical simp [falsifiedCount]

theorem falsifiedCount_singleton_of_eval {σ : V → Bool} {C : TClause T} (h : clauseEval ts σ C) :
    falsifiedCount ts σ {C} = 0 := by
  classical simp [falsifiedCount, Multiset.filter_singleton, h]

theorem falsifiedCount_singleton_of_not_eval {σ : V → Bool} {C : TClause T}
    (h : ¬ clauseEval ts σ C) : falsifiedCount ts σ {C} = 1 := by
  classical simp [falsifiedCount, Multiset.filter_singleton, h]

@[simp] theorem falsifiedCount_singleton_zero (σ : V → Bool) :
    falsifiedCount ts σ ({0} : Multiset (TClause T)) = 1 :=
  falsifiedCount_singleton_of_not_eval ts (clauseEval_zero ts σ)

@[simp] theorem falsifiedCount_add (σ : V → Bool) (M N : Multiset (TClause T)) :
    falsifiedCount ts σ (M + N) = falsifiedCount ts σ M + falsifiedCount ts σ N := by
  classical
  simp [falsifiedCount, Multiset.filter_add]

@[simp] theorem falsifiedCount_nsmul (σ : V → Bool) (k : ℕ) (M : Multiset (TClause T)) :
    falsifiedCount ts σ (k • M) = k * falsifiedCount ts σ M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, falsifiedCount_add, ih, Nat.succ_mul]

theorem falsifiedCount_eq_zero_iff (σ : V → Bool) (M : Multiset (TClause T)) :
    falsifiedCount ts σ M = 0 ↔ ∀ C ∈ M, clauseEval ts σ C := by
  classical
  simp [falsifiedCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]

theorem falsifiedCount_le_of_le (σ : V → Bool) {M N : Multiset (TClause T)} (h : M ≤ N) :
    falsifiedCount ts σ M ≤ falsifiedCount ts σ N := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [falsifiedCount_add]
  exact Nat.le_add_right _ _

/-- Encoding size of a clause: `1` (for the clause delimiter / empty-clause symbol) plus the sum of
the sizes of its terms. -/
def clauseSize (C : TClause T) : ℕ :=
  1 + (C.map ts.size).sum

theorem clauseSize_eq (C : TClause T) : clauseSize ts C = 1 + (C.map ts.size).sum := by rfl

theorem one_le_clauseSize (C : TClause T) : 1 ≤ clauseSize ts C :=
  Nat.le_add_right 1 _

@[simp] theorem clauseSize_zero : clauseSize ts 0 = 1 := by
  simp [clauseSize]

theorem clauseSize_add (A B : TClause T) :
    clauseSize ts (A + B) + 1 = clauseSize ts A + clauseSize ts B := by
  simp only [clauseSize, Multiset.map_add, Multiset.sum_add]
  omega

theorem clauseSize_add_le (A B : TClause T) :
    clauseSize ts (A + B) ≤ clauseSize ts A + clauseSize ts B := by
  have := clauseSize_add ts A B
  omega

/-- Width of a clause: the sum of the widths of its terms. -/
def clauseWidth (C : TClause T) : ℕ :=
  (C.map ts.width).sum

theorem clauseWidth_eq (C : TClause T) : clauseWidth ts C = (C.map ts.width).sum := by rfl

@[simp] theorem clauseWidth_zero : clauseWidth ts 0 = 0 := by
  simp [clauseWidth]

@[simp] theorem clauseWidth_singleton (t : T) : clauseWidth ts {t} = ts.width t := by
  simp [clauseWidth]

@[simp] theorem clauseWidth_add (A B : TClause T) :
    clauseWidth ts (A + B) = clauseWidth ts A + clauseWidth ts B := by
  simp [clauseWidth]

/-- Total encoding size of a multiset of clauses. -/
def multisetSize (M : Multiset (TClause T)) : ℕ :=
  (M.map (clauseSize ts)).sum

@[simp] theorem multisetSize_zero : multisetSize ts 0 = 0 := by
  simp [multisetSize]

@[simp] theorem multisetSize_singleton (C : TClause T) :
    multisetSize ts {C} = clauseSize ts C := by
  simp [multisetSize]

@[simp] theorem multisetSize_add (M N : Multiset (TClause T)) :
    multisetSize ts (M + N) = multisetSize ts M + multisetSize ts N := by
  simp [multisetSize]

@[simp] theorem multisetSize_nsmul (k : ℕ) (M : Multiset (TClause T)) :
    multisetSize ts (k • M) = k * multisetSize ts M := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, multisetSize_add, ih, Nat.succ_mul]

theorem card_le_multisetSize (M : Multiset (TClause T)) : M.card ≤ multisetSize ts M := by
  induction M using Multiset.induction with
  | empty => simp
  | cons C M ih =>
    rw [Multiset.card_cons, ← Multiset.singleton_add, multisetSize_add, multisetSize_singleton]
    have := one_le_clauseSize ts C
    omega

theorem clauseSize_le_multisetSize {M : Multiset (TClause T)} {C : TClause T} (h : C ∈ M) :
    clauseSize ts C ≤ multisetSize ts M := by
  obtain ⟨K, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [← Multiset.singleton_add, multisetSize_add, multisetSize_singleton]
  exact Nat.le_add_right _ _

theorem multisetSize_le_of_le {M N : Multiset (TClause T)} (h : M ≤ N) :
    multisetSize ts M ≤ multisetSize ts N := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [multisetSize_add]
  exact Nat.le_add_right _ _

theorem multisetSize_map_add_le (M : Multiset (TClause T)) (A : TClause T) :
    multisetSize ts (M.map (· + A)) ≤ multisetSize ts M + M.card * clauseSize ts A := by
  induction M using Multiset.induction with
  | empty => simp
  | cons C M ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton,
      multisetSize_add, multisetSize_singleton, multisetSize_add, multisetSize_singleton,
      Multiset.card_add, Multiset.card_singleton, add_mul, one_mul]
    have hCA := clauseSize_add_le ts C A
    omega

/-- Maximum width among clauses in a multiset (with `0` for the empty multiset). -/
def multisetWidth (M : Multiset (TClause T)) : ℕ :=
  (M.map (clauseWidth ts)).fold max 0

@[simp] theorem multisetWidth_zero : multisetWidth ts 0 = 0 := by
  simp [multisetWidth]

@[simp] theorem multisetWidth_singleton (C : TClause T) :
    multisetWidth ts {C} = clauseWidth ts C := by
  simp [multisetWidth, Multiset.fold_singleton]

@[simp] theorem multisetWidth_add (M N : Multiset (TClause T)) :
    multisetWidth ts (M + N) = max (multisetWidth ts M) (multisetWidth ts N) := by
  induction M using Multiset.induction with
  | empty => simp [multisetWidth]
  | cons C M ih =>
    simp only [multisetWidth, Multiset.cons_add, Multiset.map_cons, Multiset.fold_cons_left] at ih ⊢
    rw [ih, max_assoc]

@[simp] theorem multisetWidth_nsmul_le (k : ℕ) (M : Multiset (TClause T)) :
    multisetWidth ts (k • M) ≤ multisetWidth ts M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, multisetWidth_add]
    exact max_le ih le_rfl

theorem multisetWidth_le_iff {M : Multiset (TClause T)} {w : ℕ} :
    multisetWidth ts M ≤ w ↔ ∀ C ∈ M, clauseWidth ts C ≤ w := by
  induction M using Multiset.induction with
  | empty => simp
  | cons C M ih =>
    rw [← Multiset.singleton_add, multisetWidth_add, multisetWidth_singleton, max_le_iff, ih]
    constructor
    · rintro ⟨hC, hM⟩ D hD
      rcases Multiset.mem_add.mp hD with hD | hD
      · rw [Multiset.mem_singleton.mp hD]; exact hC
      · exact hM D hD
    · intro h
      exact ⟨h C (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self C))),
        fun D hD => h D (Multiset.mem_add.mpr (.inr hD))⟩

theorem clauseWidth_le_multisetWidth {M : Multiset (TClause T)} {C : TClause T} (h : C ∈ M) :
    clauseWidth ts C ≤ multisetWidth ts M :=
  (multisetWidth_le_iff ts).mp le_rfl C h

theorem multisetWidth_le_of_le {M N : Multiset (TClause T)} (h : M ≤ N) :
    multisetWidth ts M ≤ multisetWidth ts N :=
  (multisetWidth_le_iff ts).mpr fun _ hC =>
    clauseWidth_le_multisetWidth ts (Multiset.mem_of_le h hC)

theorem multisetWidth_map_add_le (M : Multiset (TClause T)) (A : TClause T) :
    multisetWidth ts (M.map (· + A)) ≤ multisetWidth ts M + clauseWidth ts A := by
  rw [multisetWidth_le_iff]
  intro _ hC
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hC
  rw [clauseWidth_add]
  exact Nat.add_le_add_right (clauseWidth_le_multisetWidth ts hD) _

end Clauses

/-! ### Inference rules -/

/-- An inference rule `(F, G)` replaces premise multiset `F` with conclusion multiset `G`. -/
abbrev Rule (T : Type*) := Multiset (TClause T) × Multiset (TClause T)

/-- A collection of inference rules. -/
abbrev RuleSet (T : Type*) := Set (Rule T)

section Rules

variable {V T : Type*}

/-- Stability under weakening (Definition 7): every rule remains in `R` after disjoining any term
`t` to all premises and conclusions. -/
def StableUnderWeakening (R : RuleSet T) : Prop :=
  ∀ F G, (F, G) ∈ R → ∀ t : T, (F.map (· + {t}), G.map (· + {t})) ∈ R

theorem stableUnderWeakening_iff {R : RuleSet T} :
    StableUnderWeakening R ↔
      ∀ F G, (F, G) ∈ R → ∀ t : T, (F.map (· + {t}), G.map (· + {t})) ∈ R := by rfl

/-- Stability under weakening extends from single terms to arbitrary clauses `A`. -/
theorem StableUnderWeakening.weakenClause {R : RuleSet T} (hR : StableUnderWeakening R)
    {F G : Multiset (TClause T)} (hr : (F, G) ∈ R) (A : TClause T) :
    (F.map (· + A), G.map (· + A)) ∈ R := by
  induction A using Multiset.induction with
  | empty => simpa using hr
  | cons t A ih =>
    have h := hR _ _ ih t
    have hmap : ∀ M : Multiset (TClause T),
        (M.map (· + A)).map (· + {t}) = M.map (· + (t ::ₘ A)) := fun M => by
      rw [Multiset.map_map]
      congr 1
      funext C
      simp only [Function.comp_apply, add_assoc]
      rw [add_comm A {t}, Multiset.singleton_add]
    rwa [hmap F, hmap G] at h

/-- Soundness of an inference rule (Definition 8). -/
def IsSoundRule (ts : TermSystem V T) (r : Rule T) : Prop :=
  ∀ σ : V → Bool, (∀ C ∈ r.1, clauseEval ts σ C) → (∀ C ∈ r.2, clauseEval ts σ C)

theorem isSoundRule_iff {ts : TermSystem V T} {r : Rule T} :
    IsSoundRule ts r ↔
      ∀ σ : V → Bool, (∀ C ∈ r.1, clauseEval ts σ C) → (∀ C ∈ r.2, clauseEval ts σ C) := by rfl

/-- Strong soundness of an inference rule (Definition 12): for every truth assignment, the number of
falsified premises equals the number of falsified conclusions. -/
def IsStronglySoundRule (ts : TermSystem V T) (r : Rule T) : Prop :=
  ∀ σ : V → Bool, falsifiedCount ts σ r.1 = falsifiedCount ts σ r.2

theorem isStronglySoundRule_iff {ts : TermSystem V T} {r : Rule T} :
    IsStronglySoundRule ts r ↔
      ∀ σ : V → Bool, falsifiedCount ts σ r.1 = falsifiedCount ts σ r.2 := by rfl

theorem IsStronglySoundRule.eq {ts : TermSystem V T} {r : Rule T}
    (h : IsStronglySoundRule ts r) (σ : V → Bool) :
    falsifiedCount ts σ r.1 = falsifiedCount ts σ r.2 :=
  h σ

/-- Every strongly sound rule is sound. -/
theorem IsStronglySoundRule.isSound {ts : TermSystem V T} {r : Rule T}
    (h : IsStronglySoundRule ts r) : IsSoundRule ts r := by
  intro σ h1
  rw [← falsifiedCount_eq_zero_iff ts] at h1 ⊢
  rw [← h σ, h1]

/-- A rule set is **reversible** (Definition 13) when every rule is strongly sound and its reverse
also belongs to the rule set. -/
def IsReversible (ts : TermSystem V T) (R : RuleSet T) : Prop :=
  (∀ r ∈ R, IsStronglySoundRule ts r) ∧ (∀ F G, (F, G) ∈ R → (G, F) ∈ R)

theorem isReversible_iff {ts : TermSystem V T} {R : RuleSet T} :
    IsReversible ts R ↔
      (∀ r ∈ R, IsStronglySoundRule ts r) ∧ (∀ F G, (F, G) ∈ R → (G, F) ∈ R) := by rfl

/-- Every rule in a reversible rule set is sound. -/
theorem IsReversible.sound {ts : TermSystem V T} {R : RuleSet T} (hR : IsReversible ts R)
    {r : Rule T} (hr : r ∈ R) : IsSoundRule ts r :=
  (hR.1 r hr).isSound

/-- Every rule in a reversible rule set is strongly sound. -/
theorem IsReversible.stronglySound_rule {ts : TermSystem V T} {R : RuleSet T}
    (hR : IsReversible ts R) {r : Rule T} (hr : r ∈ R) : IsStronglySoundRule ts r :=
  hR.1 r hr

/-- Every rule in a reversible rule set has its reverse in the rule set. -/
theorem IsReversible.symm {ts : TermSystem V T} {R : RuleSet T} (hR : IsReversible ts R)
    {F G : Multiset (TClause T)} (hr : (F, G) ∈ R) : (G, F) ∈ R :=
  hR.2 F G hr

/-- The Copy rule (Definition 14): `{C} ⊢ {C, C}`. -/
def copyRule (C : TClause T) : Rule T :=
  ({C}, {C, C})

/-- Adjoining the Copy rule to a rule set `R`. -/
def withCopy (R : RuleSet T) : RuleSet T :=
  R ∪ { r | ∃ C : TClause T, r = copyRule C }

theorem subset_withCopy (R : RuleSet T) : R ⊆ withCopy R :=
  Set.subset_union_left

theorem copyRule_mem_withCopy (R : RuleSet T) (C : TClause T) :
    copyRule C ∈ withCopy R :=
  Set.mem_union_right _ ⟨C, rfl⟩

theorem mem_withCopy_iff {R : RuleSet T} {r : Rule T} :
    r ∈ withCopy R ↔ r ∈ R ∨ ∃ C : TClause T, r = copyRule C := by rfl

@[simp] theorem copyRule_fst (C : TClause T) : (copyRule C).1 = {C} := by rfl

@[simp] theorem copyRule_snd (C : TClause T) : (copyRule C).2 = {C, C} := by rfl

/-- Remark 15 (part 1): the Copy rule is sound. -/
theorem copyRule_isSound (ts : TermSystem V T) (C : TClause T) :
    IsSoundRule ts (copyRule C) := by
  intro σ h D hD
  have hC : clauseEval ts σ C := h C (Multiset.mem_singleton_self C)
  have hEq : D = C := by
    change D ∈ (C ::ₘ {C} : Multiset (TClause T)) at hD
    rcases Multiset.mem_cons.mp hD with rfl | hD
    · rfl
    · exact Multiset.mem_singleton.mp hD
  exact hEq ▸ hC

/-- Remark 15 (part 2): the Copy rule on the empty clause `⊥` is not strongly sound. -/
theorem copyRule_not_isStronglySound (ts : TermSystem V T) :
    ¬ IsStronglySoundRule ts (copyRule (0 : TClause T)) := by
  intro h
  have h0 := h (fun _ => false)
  have h1 : falsifiedCount ts (fun _ => false) ({0} : Multiset (TClause T)) = 1 :=
    falsifiedCount_singleton_zero ts _
  have h2 : falsifiedCount ts (fun _ => false) ({0, 0} : Multiset (TClause T)) = 2 := by
    rw [show ({0, 0} : Multiset (TClause T)) = {0} + {0} from rfl, falsifiedCount_add,
      falsifiedCount_singleton_zero]
  simp only [copyRule] at h0
  omega

/-- Adjoining the Copy rule preserves soundness of a rule set. -/
theorem withCopy_sound {ts : TermSystem V T} {R : RuleSet T}
    (hR : ∀ r ∈ R, IsSoundRule ts r) : ∀ r ∈ withCopy R, IsSoundRule ts r := by
  rintro r (hr | ⟨C, rfl⟩)
  · exact hR r hr
  · exact copyRule_isSound ts C

end Rules

/-! ### Blackboard derivations -/

/-- A **blackboard inference-based derivation** (Definition 9) from initial multiset `L` to goal
multiset `H` using rules from `R`. Each step splits the current board as `F + K` for a rule
`(F, G) ∈ R` and transitions to `G + K`. -/
inductive Derivation {T : Type*} (R : RuleSet T) :
    Multiset (TClause T) → Multiset (TClause T) → Type _
  /-- Zero-step derivation from `L` to `L`. -/
  | refl (L : Multiset (TClause T)) : Derivation R L L
  /-- One rule application replacing `F` by `G` inside `F + K`, followed by a derivation from
  `G + K` to `H`. -/
  | step {L H : Multiset (TClause T)} (F G K : Multiset (TClause T))
      (hr : (F, G) ∈ R) (hL : L = F + K) (rest : Derivation R (G + K) H) :
      Derivation R L H

namespace Derivation

variable {V T : Type*} {R R' : RuleSet T}

/-- Number of inference steps in a derivation. -/
def length : ∀ {L H : Multiset (TClause T)}, Derivation R L H → ℕ
  | _, _, .refl _ => 0
  | _, _, .step _ _ _ _ _ rest => 1 + rest.length

/-- Sum of sizes of all applied rules' premises and conclusions (plus `1` per step). -/
def stepSize (ts : TermSystem V T) : ∀ {L H : Multiset (TClause T)}, Derivation R L H → ℕ
  | _, _, .refl _ => 0
  | _, _, .step F G _ _ _ rest => 1 + multisetSize ts F + multisetSize ts G + rest.stepSize ts

/-- Total encoding size of a derivation: initial board size plus all step sizes. -/
def size (ts : TermSystem V T) {L H : Multiset (TClause T)} (d : Derivation R L H) : ℕ :=
  multisetSize ts L + d.stepSize ts

/-- Width of a derivation: maximum width of any clause appearing in any intermediate state. -/
def width (ts : TermSystem V T) : ∀ {L H : Multiset (TClause T)}, Derivation R L H → ℕ
  | L, _, .refl _ => multisetWidth ts L
  | L, _, .step _ _ _ _ _ rest => max (multisetWidth ts L) (rest.width ts)

@[simp] theorem length_refl (L : Multiset (TClause T)) : (Derivation.refl (R := R) L).length = 0 :=
  by simp [length]

@[simp] theorem length_step {L H : Multiset (TClause T)} (F G K : Multiset (TClause T))
    (hr : (F, G) ∈ R) (hL : L = F + K) (rest : Derivation R (G + K) H) :
    (Derivation.step F G K hr hL rest).length = 1 + rest.length := by rfl

@[simp] theorem stepSize_refl (ts : TermSystem V T) (L : Multiset (TClause T)) :
    (Derivation.refl (R := R) L).stepSize ts = 0 := by simp [stepSize]

@[simp] theorem stepSize_step (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (F G K : Multiset (TClause T)) (hr : (F, G) ∈ R) (hL : L = F + K)
    (rest : Derivation R (G + K) H) :
    (Derivation.step F G K hr hL rest).stepSize ts =
      1 + multisetSize ts F + multisetSize ts G + rest.stepSize ts := by rfl

theorem size_eq (ts : TermSystem V T) {L H : Multiset (TClause T)} (d : Derivation R L H) :
    d.size ts = multisetSize ts L + d.stepSize ts := by rfl

theorem stepSize_le_size (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : d.stepSize ts ≤ d.size ts :=
  Nat.le_add_left _ _

@[simp] theorem size_refl (ts : TermSystem V T) (L : Multiset (TClause T)) :
    (Derivation.refl (R := R) L).size ts = multisetSize ts L := by
  simp [size]

@[simp] theorem width_refl (ts : TermSystem V T) (L : Multiset (TClause T)) :
    (Derivation.refl (R := R) L).width ts = multisetWidth ts L := by simp [width]

@[simp] theorem width_step (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (F G K : Multiset (TClause T)) (hr : (F, G) ∈ R) (hL : L = F + K)
    (rest : Derivation R (G + K) H) :
    (Derivation.step F G K hr hL rest).width ts =
      max (multisetWidth ts L) (rest.width ts) := by rfl

theorem width_single (ts : TermSystem V T) (F G K : Multiset (TClause T))
    (hr : (F, G) ∈ R) :
    (Derivation.step F G K hr rfl (.refl (G + K))).width ts =
      max (multisetWidth ts (F + K)) (multisetWidth ts (G + K)) := by rfl

theorem length_le_stepSize (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : d.length ≤ d.stepSize ts := by
  induction d with
  | refl _ => simp
  | step F G K _ _ rest ih =>
    simp only [length, stepSize]
    omega

theorem length_le_size (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : d.length ≤ d.size ts :=
  (d.length_le_stepSize ts).trans (Nat.le_add_left _ _)

theorem multisetSize_init_le_size (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : multisetSize ts L ≤ d.size ts :=
  Nat.le_add_right _ _

theorem multisetSize_final_le_size (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : multisetSize ts H ≤ d.size ts := by
  induction d with
  | refl L => simp
  | step F G K _ hL rest ih =>
    simp only [size, stepSize] at ih ⊢
    rw [hL, multisetSize_add]
    rw [multisetSize_add] at ih
    omega

theorem multisetWidth_init_le_width (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : multisetWidth ts L ≤ d.width ts := by
  cases d with
  | refl _ => exact le_rfl
  | step _ _ _ _ _ _ => exact le_max_left _ _

theorem multisetWidth_final_le_width (ts : TermSystem V T) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : multisetWidth ts H ≤ d.width ts := by
  induction d with
  | refl _ => exact le_rfl
  | step _ _ _ _ _ rest ih => exact ih.trans (le_max_right _ _)

/-- Soundness of derivations: if every rule is sound and `σ` satisfies `L`, then `σ` satisfies
`H`. -/
theorem sound {ts : TermSystem V T} (hR : ∀ r ∈ R, IsSoundRule ts r)
    {L H : Multiset (TClause T)} (d : Derivation R L H) {σ : V → Bool}
    (hL : ∀ C ∈ L, clauseEval ts σ C) : ∀ C ∈ H, clauseEval ts σ C := by
  induction d with
  | refl _ => exact hL
  | step F G K hr hEq rest ih =>
    apply ih
    intro C hC
    rcases Multiset.mem_add.mp hC with hG | hK
    · exact hR (F, G) hr σ (fun D hD => hL D (hEq ▸ Multiset.mem_add.mpr (.inl hD))) C hG
    · exact hL C (hEq ▸ Multiset.mem_add.mpr (.inr hK))

/-- Strong soundness of derivations: if every rule is strongly sound, the number of falsified
clauses is invariant across the derivation. -/
theorem stronglySound {ts : TermSystem V T} (hR : ∀ r ∈ R, IsStronglySoundRule ts r)
    {L H : Multiset (TClause T)} (d : Derivation R L H) (σ : V → Bool) :
    falsifiedCount ts σ L = falsifiedCount ts σ H := by
  induction d with
  | refl _ => rfl
  | step F G K hr hEq rest ih =>
    rw [hEq, falsifiedCount_add, hR (F, G) hr σ, ← falsifiedCount_add, ih]

/-- Lift a derivation along a rule-set inclusion `R ⊆ R'`. -/
def mono (h : R ⊆ R') : ∀ {L H : Multiset (TClause T)}, Derivation R L H → Derivation R' L H
  | _, _, .refl L => .refl L
  | _, _, .step F G K hr hL rest => .step F G K (h hr) hL (rest.mono h)

@[simp] theorem stepSize_mono (ts : TermSystem V T) (h : R ⊆ R') {L H : Multiset (TClause T)}
    (d : Derivation R L H) : (d.mono h).stepSize ts = d.stepSize ts := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp [mono, stepSize, ih]

@[simp] theorem size_mono (ts : TermSystem V T) (h : R ⊆ R') {L H : Multiset (TClause T)}
    (d : Derivation R L H) : (d.mono h).size ts = d.size ts := by
  simp [size]

@[simp] theorem width_mono (ts : TermSystem V T) (h : R ⊆ R') {L H : Multiset (TClause T)}
    (d : Derivation R L H) : (d.mono h).width ts = d.width ts := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp [mono, width, ih]

/-- Single-step derivation applying a rule `(F, G) ∈ R` with spectator multiset `K`. -/
def single (F G K : Multiset (TClause T)) (hr : (F, G) ∈ R) :
    Derivation R (F + K) (G + K) :=
  .step F G K hr rfl (.refl (G + K))

@[simp] theorem stepSize_single (ts : TermSystem V T) (F G K : Multiset (TClause T))
    (hr : (F, G) ∈ R) :
    (single F G K hr).stepSize ts = 1 + multisetSize ts F + multisetSize ts G := by
  simp [single, stepSize]

/-- Concatenate two derivations `L ⊢ M` and `M ⊢ H`. -/
def append : ∀ {L M H : Multiset (TClause T)},
    Derivation R L M → Derivation R M H → Derivation R L H
  | _, _, _, .refl _, d₂ => d₂
  | _, _, _, .step F G K hr hL rest, d₂ => .step F G K hr hL (rest.append d₂)

@[simp] theorem length_append {L M H : Multiset (TClause T)}
    (d₁ : Derivation R L M) (d₂ : Derivation R M H) :
    (d₁.append d₂).length = d₁.length + d₂.length := by
  induction d₁ with
  | refl _ => simp [append]
  | step _ _ _ _ _ _ ih => simp [append, length, ih, add_assoc]

@[simp] theorem stepSize_append (ts : TermSystem V T) {L M H : Multiset (TClause T)}
    (d₁ : Derivation R L M) (d₂ : Derivation R M H) :
    (d₁.append d₂).stepSize ts = d₁.stepSize ts + d₂.stepSize ts := by
  induction d₁ with
  | refl _ => simp [append]
  | step _ _ _ _ _ _ ih => simp [append, stepSize, ih, add_assoc]

theorem size_append_le (ts : TermSystem V T) {L M H : Multiset (TClause T)}
    (d₁ : Derivation R L M) (d₂ : Derivation R M H) :
    (d₁.append d₂).size ts ≤ d₁.size ts + d₂.stepSize ts := by
  simp only [size, stepSize_append]
  omega

@[simp] theorem width_append (ts : TermSystem V T) {L M H : Multiset (TClause T)}
    (d₁ : Derivation R L M) (d₂ : Derivation R M H) :
    (d₁.append d₂).width ts = max (d₁.width ts) (d₂.width ts) := by
  induction d₁ with
  | refl L =>
    simp [append, max_eq_right (d₂.multisetWidth_init_le_width ts)]
  | step _ _ _ _ _ _ ih =>
    simp [append, width, ih, max_assoc]

/-- Transport endpoints of a derivation along equalities. -/
def cast {L L' H H' : Multiset (TClause T)} (hL : L = L') (hH : H = H')
    (d : Derivation R L H) : Derivation R L' H' :=
  hL ▸ hH ▸ d

@[simp] theorem stepSize_cast (ts : TermSystem V T) {L L' H H' : Multiset (TClause T)}
    (hL : L = L') (hH : H = H') (d : Derivation R L H) :
    (d.cast hL hH).stepSize ts = d.stepSize ts := by
  subst hL; subst hH; rfl

@[simp] theorem size_cast (ts : TermSystem V T) {L L' H H' : Multiset (TClause T)}
    (hL : L = L') (hH : H = H') (d : Derivation R L H) :
    (d.cast hL hH).size ts = d.size ts := by
  subst hL; subst hH; rfl

@[simp] theorem width_cast (ts : TermSystem V T) {L L' H H' : Multiset (TClause T)}
    (hL : L = L') (hH : H = H') (d : Derivation R L H) :
    (d.cast hL hH).width ts = d.width ts := by
  subst hL; subst hH; rfl

/-- Add spectator clauses `N` to every blackboard state of a derivation. -/
def addFrame (N : Multiset (TClause T)) :
    ∀ {L H : Multiset (TClause T)}, Derivation R L H → Derivation R (L + N) (H + N)
  | _, _, .refl L => .refl (L + N)
  | _, _, .step F G K hr hL rest =>
    .step F G (K + N) hr (by rw [hL, add_assoc])
      ((rest.addFrame N).cast (by ac_rfl) rfl)

@[simp] theorem stepSize_addFrame (ts : TermSystem V T) (N : Multiset (TClause T))
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.addFrame N).stepSize ts = d.stepSize ts := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp [addFrame, stepSize, ih]

theorem size_addFrame (ts : TermSystem V T) (N : Multiset (TClause T))
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.addFrame N).size ts = d.size ts + multisetSize ts N := by
  simp only [size, multisetSize_add, stepSize_addFrame]
  omega

@[simp] theorem width_addFrame (ts : TermSystem V T) (N : Multiset (TClause T))
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.addFrame N).width ts = max (d.width ts) (multisetWidth ts N) := by
  induction d with
  | refl L => simp [addFrame]
  | step _ _ _ _ _ _ ih =>
    simp only [addFrame, width, width_cast, ih, multisetWidth_add]
    omega

/-- Combine two derivations acting on disjoint parts of the blackboard (`L₁ + L₂ ⊢ H₁ + H₂`). -/
def parallel {L₁ H₁ L₂ H₂ : Multiset (TClause T)}
    (d₁ : Derivation R L₁ H₁) (d₂ : Derivation R L₂ H₂) :
    Derivation R (L₁ + L₂) (H₁ + H₂) :=
  (d₁.addFrame L₂).append (((d₂.addFrame H₁).cast (add_comm _ _) (add_comm _ _)))

theorem stepSize_parallel (ts : TermSystem V T) {L₁ H₁ L₂ H₂ : Multiset (TClause T)}
    (d₁ : Derivation R L₁ H₁) (d₂ : Derivation R L₂ H₂) :
    (d₁.parallel d₂).stepSize ts = d₁.stepSize ts + d₂.stepSize ts := by
  simp [parallel]

theorem width_parallel (ts : TermSystem V T) {L₁ H₁ L₂ H₂ : Multiset (TClause T)}
    (d₁ : Derivation R L₁ H₁) (d₂ : Derivation R L₂ H₂) :
    (d₁.parallel d₂).width ts = max (d₁.width ts) (d₂.width ts) := by
  have hL₂ : multisetWidth ts L₂ ≤ d₂.width ts := d₂.multisetWidth_init_le_width ts
  have hH₁ : multisetWidth ts H₁ ≤ d₁.width ts := d₁.multisetWidth_final_le_width ts
  simp only [parallel, width_append, width_addFrame, width_cast]
  omega

/-- Repeat a derivation `k` times in parallel: `k • L ⊢ k • H`. -/
def nsmul : (k : ℕ) → ∀ {L H : Multiset (TClause T)},
    Derivation R L H → Derivation R (k • L) (k • H)
  | 0, _, _, _ => .refl 0
  | k + 1, L, H, d =>
    ((d.nsmul k).parallel d).cast (succ_nsmul L k).symm (succ_nsmul H k).symm

theorem stepSize_nsmul (ts : TermSystem V T) (k : ℕ) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : (d.nsmul k).stepSize ts = k * d.stepSize ts := by
  induction k with
  | zero => simp [nsmul, stepSize]
  | succ k ih =>
    simp [nsmul, stepSize_parallel, ih, Nat.succ_mul]

theorem width_nsmul_le (ts : TermSystem V T) (k : ℕ) {L H : Multiset (TClause T)}
    (d : Derivation R L H) : (d.nsmul k).width ts ≤ d.width ts := by
  induction k with
  | zero => simp [nsmul, width]
  | succ k ih =>
    simp [nsmul, width_parallel, ih]

/-- Reverse a derivation in a rule set closed under reversal. -/
def reverse (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R) :
    ∀ {L H : Multiset (TClause T)}, Derivation R L H → Derivation R H L
  | _, _, .refl L => .refl L
  | _, _, .step F G K hr hL rest =>
    (rest.reverse hrev).append ((single G F K (hrev F G hr)).cast rfl hL.symm)

@[simp] theorem stepSize_reverse (ts : TermSystem V T)
    (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R)
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.reverse hrev).stepSize ts = d.stepSize ts := by
  induction d with
  | refl _ => rfl
  | step F G K _ _ _ ih =>
    simp only [reverse, stepSize_append, stepSize_cast, stepSize_single, ih, stepSize]
    omega

theorem size_reverse_le (ts : TermSystem V T)
    (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R)
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.reverse hrev).size ts ≤ 2 * d.size ts := by
  have hH := d.multisetSize_final_le_size ts
  simp only [size, stepSize_reverse] at hH ⊢
  omega

@[simp] theorem width_reverse (ts : TermSystem V T)
    (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R)
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.reverse hrev).width ts = d.width ts := by
  induction d with
  | refl _ => rfl
  | step F G K hr hL rest ih =>
    have hGK : multisetWidth ts (G + K) ≤ rest.width ts := rest.multisetWidth_init_le_width ts
    simp only [reverse, width_append, width_cast, ih, single, width]
    rw [← hL]
    omega

/-- Weaken every clause in every state of a derivation by disjoining `A`, assuming `R` is stable
under weakening (Definition 7). -/
def weakenClause (hstab : StableUnderWeakening R) (A : TClause T) :
    ∀ {L H : Multiset (TClause T)},
      Derivation R L H → Derivation R (L.map (· + A)) (H.map (· + A))
  | _, _, .refl L => .refl (L.map (· + A))
  | _, _, .step F G K hr hL rest =>
    .step (F.map (· + A)) (G.map (· + A)) (K.map (· + A))
      (hstab.weakenClause hr A)
      (by rw [hL, Multiset.map_add])
      ((rest.weakenClause hstab A).cast (by rw [Multiset.map_add]) rfl)

theorem stepSize_weakenClause_le (ts : TermSystem V T) (hstab : StableUnderWeakening R)
    (A : TClause T) {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.weakenClause hstab A).stepSize ts ≤ d.stepSize ts * (1 + clauseSize ts A) := by
  induction d with
  | refl _ => simp [weakenClause]
  | step F G K _ _ rest ih =>
    simp only [weakenClause, stepSize, stepSize_cast]
    have hF := multisetSize_map_add_le ts F A
    have hG := multisetSize_map_add_le ts G A
    have hFc := card_le_multisetSize ts F
    have hGc := card_le_multisetSize ts G
    have hFmul : F.card * clauseSize ts A ≤ multisetSize ts F * clauseSize ts A :=
      Nat.mul_le_mul_right _ hFc
    have hGmul : G.card * clauseSize ts A ≤ multisetSize ts G * clauseSize ts A :=
      Nat.mul_le_mul_right _ hGc
    nlinarith

theorem size_weakenClause_le (ts : TermSystem V T) (hstab : StableUnderWeakening R)
    (A : TClause T) {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.weakenClause hstab A).size ts ≤ d.size ts * (1 + clauseSize ts A) := by
  have hL := multisetSize_map_add_le ts L A
  have hLc := card_le_multisetSize ts L
  have hLmul : L.card * clauseSize ts A ≤ multisetSize ts L * clauseSize ts A :=
    Nat.mul_le_mul_right _ hLc
  have hs := d.stepSize_weakenClause_le ts hstab A
  simp only [size]
  nlinarith

theorem width_weakenClause_le (ts : TermSystem V T) (hstab : StableUnderWeakening R)
    (A : TClause T) {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (d.weakenClause hstab A).width ts ≤ d.width ts + clauseWidth ts A := by
  induction d with
  | refl L =>
    exact multisetWidth_map_add_le ts L A
  | @step L' _ F G K _ _ rest ih =>
    simp only [weakenClause, width, width_cast]
    have hL := multisetWidth_map_add_le ts L' A
    exact max_le (hL.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (ih.trans (Nat.add_le_add_right (le_max_right _ _) _))

end Derivation

/-! ### Weakenings and efficient weakening (Definition 16) -/

section Weakening

variable {V T : Type*}

/-- Clause `B` is a **weakening** of clause `A` in `R` (Definition 16) when there is a derivation
in `R` starting from `{A}` that obtains a multiset containing `B`. -/
def IsWeakening (R : RuleSet T) (A B : TClause T) : Prop :=
  ∃ H : Multiset (TClause T), Nonempty (Derivation R {A} H) ∧ B ∈ H

theorem isWeakening_iff {R : RuleSet T} {A B : TClause T} :
    IsWeakening R A B ↔ ∃ H : Multiset (TClause T), Nonempty (Derivation R {A} H) ∧ B ∈ H := by rfl

/-- Every clause is a weakening of itself. -/
theorem IsWeakening.refl (R : RuleSet T) (A : TClause T) : IsWeakening R A A :=
  ⟨{A}, ⟨.refl {A}⟩, Multiset.mem_singleton_self A⟩

/-- The weakening relation is transitive. -/
theorem IsWeakening.trans {R : RuleSet T} {A B C : TClause T}
    (hAB : IsWeakening R A B) (hBC : IsWeakening R B C) : IsWeakening R A C := by
  obtain ⟨H₁, ⟨d₁⟩, hB⟩ := hAB
  obtain ⟨H₂, ⟨d₂⟩, hC⟩ := hBC
  obtain ⟨K, rfl⟩ := Multiset.exists_cons_of_mem hB
  refine ⟨H₂ + K, ⟨d₁.append ((d₂.addFrame K).cast (by rw [Multiset.singleton_add]) rfl)⟩,
    Multiset.mem_add.mpr (.inl hC)⟩

/-- If every rule in `R` is sound and `B` is a weakening of `A`, then `A` semantically implies
`B`. -/
theorem IsWeakening.sound {ts : TermSystem V T} {R : RuleSet T}
    (hR : ∀ r ∈ R, IsSoundRule ts r) {A B : TClause T} (h : IsWeakening R A B)
    {σ : V → Bool} (hA : clauseEval ts σ A) : clauseEval ts σ B := by
  obtain ⟨H, ⟨d⟩, hB⟩ := h
  exact d.sound hR (fun C hC => by rw [Multiset.mem_singleton.mp hC]; exact hA) B hB

/-- A clause `B` is a weakening of some clause in a formula `φ`. -/
def IsWeakeningOfFormula (R : RuleSet T) (φ : Formula T) (B : TClause T) : Prop :=
  ∃ C ∈ φ, IsWeakening R C B

theorem isWeakeningOfFormula_iff {R : RuleSet T} {φ : Formula T} {B : TClause T} :
    IsWeakeningOfFormula R φ B ↔ ∃ C ∈ φ, IsWeakening R C B := by rfl

/-- A rule set `R` **admits efficient weakening** (Definition 16) when it is stable under weakening
and for any two clauses `C` and `D`, there is a derivation from `{C}` to a multiset containing
`C + D` of size bounded by a fixed polynomial in `|C| + |D|` and width at most `width (C + D)`. -/
structure AdmitsEfficientWeakening (ts : TermSystem V T) (R : RuleSet T) where
  /-- `R` is stable under weakening (Definition 7). -/
  stable : StableUnderWeakening R
  /-- Polynomial bounding the size of weakening derivations. -/
  poly : Polynomial ℕ
  /-- Every clause `C` can be weakened to a multiset containing `C + D` with polynomial size and
  width at most `width (C + D)`. -/
  weaken : ∀ C D : TClause T,
    ∃ (H : Multiset (TClause T)) (d : Derivation R {C} H),
      C + D ∈ H ∧
      d.size ts ≤ poly.eval (clauseSize ts C + clauseSize ts D) ∧
      d.width ts ≤ clauseWidth ts (C + D)

/-- In a rule set admitting efficient weakening, `C + D` is always a weakening of `C`. -/
theorem AdmitsEfficientWeakening.isWeakening_add {ts : TermSystem V T} {R : RuleSet T}
    (hW : AdmitsEfficientWeakening ts R) (C D : TClause T) :
    IsWeakening R C (C + D) := by
  obtain ⟨H, d, hCD, -, -⟩ := hW.weaken C D
  exact ⟨H, ⟨d⟩, hCD⟩

/-- In a rule set admitting efficient weakening, disjoining any clause `A` preserves being a
weakening of a formula `φ`. -/
theorem AdmitsEfficientWeakening.isWeakeningOfFormula_add {ts : TermSystem V T} {R : RuleSet T}
    (hW : AdmitsEfficientWeakening ts R) {φ : Formula T} {B : TClause T}
    (hB : IsWeakeningOfFormula R φ B) (A : TClause T) :
    IsWeakeningOfFormula R φ (B + A) := by
  obtain ⟨C, hC, hCB⟩ := hB
  exact ⟨C, hC, hCB.trans (hW.isWeakening_add B A)⟩

end Weakening

/-! ### Refutations: standard, with terminals, and catalytic (Definitions 11, 17, 18, 20) -/

section Refutations

variable {V T : Type*}

/-- A blackboard refutation of a formula `φ` in rule set `R` (Definition 11): a derivation from a
multiset `init` of clauses of `φ` to a multiset `final` containing `⊥`. -/
structure Refutation (R : RuleSet T) (φ : Formula T) where
  /-- Initial multiset of clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Final multiset of clauses. -/
  final : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- The empty clause `⊥` appears in the final state. -/
  bot_mem : (0 : TClause T) ∈ final
  /-- Underlying blackboard derivation. -/
  deriv : Derivation R init final

/-- Size of a blackboard refutation. -/
def Refutation.size (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a blackboard refutation. -/
def Refutation.width (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : ℕ :=
  π.deriv.width ts

/-- Soundness of blackboard refutations: any formula refutable in a sound rule set is
unsatisfiable. -/
theorem Refutation.unsatisfiable {ts : TermSystem V T} {R : RuleSet T}
    (hR : ∀ r ∈ R, IsSoundRule ts r) {φ : Formula T} (π : Refutation R φ) :
    ¬ FormulaSatisfiable ts φ := by
  rintro ⟨σ, hσ⟩
  have hbot : clauseEval ts σ 0 :=
    π.deriv.sound hR (fun C hC => hσ C (π.init_mem C hC)) 0 π.bot_mem
  exact clauseEval_zero ts σ hbot

/-- A blackboard refutation with terminals (Definition 17): the final state decomposes as
`{⊥} + terminals`, where every clause in `terminals` is a weakening of a clause of `φ`. -/
structure TermRefutation (R : RuleSet T) (φ : Formula T) where
  /-- Initial multiset of clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Terminal clauses in the final state besides the single copy of `⊥`. -/
  terminals : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Every terminal clause is a weakening of a clause of `φ`. -/
  terminals_weak : ∀ C ∈ terminals, IsWeakeningOfFormula R φ C
  /-- Underlying derivation from `init` to `{⊥} + terminals`. -/
  deriv : Derivation R init ({0} + terminals)

/-- Size of a refutation with terminals. -/
def TermRefutation.size (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a refutation with terminals. -/
def TermRefutation.width (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) : ℕ :=
  π.deriv.width ts

/-- Forget the terminal constraint of a `TermRefutation` to obtain a plain `Refutation`. -/
def TermRefutation.toRefutation {R : RuleSet T} {φ : Formula T} (π : TermRefutation R φ) :
    Refutation R φ where
  init := π.init
  final := {0} + π.terminals
  init_mem := π.init_mem
  bot_mem := Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self 0))
  deriv := π.deriv

/-- A catalytic refutation of `φ` in rule set `R` (Definition 18): starts from `catalyst + init`
and ends in `final` with `catalyst + {⊥} ≤ final`. -/
structure CatRefutation (R : RuleSet T) (φ : Formula T) where
  /-- Multiset of arbitrary catalytic clauses. -/
  catalyst : Multiset (TClause T)
  /-- Initial multiset of clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Extra leftover clauses in the final state besides `catalyst + {⊥}`. -/
  extra : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Underlying derivation from `catalyst + init` to `catalyst + {⊥} + extra`. -/
  deriv : Derivation R (catalyst + init) (catalyst + {0} + extra)

/-- Size of a catalytic refutation. -/
def CatRefutation.size (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatRefutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a catalytic refutation. -/
def CatRefutation.width (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatRefutation R φ) : ℕ :=
  π.deriv.width ts

/-- Remark 19: catalytic refutations over a strongly sound rule set are sound. -/
theorem CatRefutation.unsatisfiable {ts : TermSystem V T} {R : RuleSet T}
    (hR : ∀ r ∈ R, IsStronglySoundRule ts r) {φ : Formula T} (π : CatRefutation R φ) :
    ¬ FormulaSatisfiable ts φ := by
  rintro ⟨σ, hσ⟩
  have hinv := π.deriv.stronglySound hR σ
  have hinit : falsifiedCount ts σ π.init = 0 :=
    (falsifiedCount_eq_zero_iff ts σ π.init).mpr fun C hC => hσ C (π.init_mem C hC)
  simp only [falsifiedCount_add, hinit, add_zero, falsifiedCount_singleton_zero] at hinv
  omega

/-- Every plain refutation is a catalytic refutation with empty catalyst. -/
noncomputable def Refutation.toCatRefutation {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : CatRefutation R φ := by
  classical
  let extra := π.final.erase 0
  have hfinal : {0} + extra = π.final := by
    rw [Multiset.singleton_add, Multiset.cons_erase π.bot_mem]
  exact
    { catalyst := 0
      init := π.init
      extra := extra
      init_mem := π.init_mem
      deriv := π.deriv.cast (by simp) (by simpa using hfinal.symm) }

theorem Refutation.size_toCatRefutation (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : π.toCatRefutation.size ts = π.size ts := by
  simp [toCatRefutation, CatRefutation.size, Refutation.size]

theorem Refutation.width_toCatRefutation (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : π.toCatRefutation.width ts = π.width ts := by
  simp [toCatRefutation, CatRefutation.width, Refutation.width]

/-- A catalytic refutation with terminals (Definition 20): ends in `catalyst + {⊥} + terminals`,
where every clause in `terminals` is a weakening of a clause of `φ`. -/
structure CatTermRefutation (R : RuleSet T) (φ : Formula T) where
  /-- Multiset of arbitrary catalytic clauses. -/
  catalyst : Multiset (TClause T)
  /-- Initial multiset of clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Terminal clauses besides `catalyst + {⊥}`. -/
  terminals : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Every terminal clause is a weakening of a clause of `φ`. -/
  terminals_weak : ∀ C ∈ terminals, IsWeakeningOfFormula R φ C
  /-- Underlying derivation from `catalyst + init` to `catalyst + {⊥} + terminals`. -/
  deriv : Derivation R (catalyst + init) (catalyst + {0} + terminals)

/-- Size of a catalytic refutation with terminals. -/
def CatTermRefutation.size (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a catalytic refutation with terminals. -/
def CatTermRefutation.width (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) : ℕ :=
  π.deriv.width ts

/-- Forget the terminal constraint of a `CatTermRefutation`. -/
def CatTermRefutation.toCatRefutation {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) : CatRefutation R φ where
  catalyst := π.catalyst
  init := π.init
  extra := π.terminals
  init_mem := π.init_mem
  deriv := π.deriv

/-- Every `TermRefutation` is a `CatTermRefutation` with empty catalyst. -/
def TermRefutation.toCatTermRefutation {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) : CatTermRefutation R φ where
  catalyst := 0
  init := π.init
  terminals := π.terminals
  init_mem := π.init_mem
  terminals_weak := π.terminals_weak
  deriv := π.deriv.cast (by simp) (by simp)

theorem TermRefutation.size_toCatTermRefutation (ts : TermSystem V T) {R : RuleSet T}
    {φ : Formula T} (π : TermRefutation R φ) : π.toCatTermRefutation.size ts = π.size ts := by
  dsimp only [toCatTermRefutation, CatTermRefutation.size, TermRefutation.size]
  exact Derivation.size_cast ts _ _ π.deriv

theorem TermRefutation.width_toCatTermRefutation (ts : TermSystem V T) {R : RuleSet T}
    {φ : Formula T} (π : TermRefutation R φ) : π.toCatTermRefutation.width ts = π.width ts := by
  dsimp only [toCatTermRefutation, CatTermRefutation.width, TermRefutation.width]
  exact Derivation.width_cast ts _ _ π.deriv

theorem Refutation.size_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : π.size ts = π.deriv.size ts := by rfl

theorem Refutation.width_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : Refutation R φ) : π.width ts = π.deriv.width ts := by rfl

theorem TermRefutation.size_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) : π.size ts = π.deriv.size ts := by rfl

theorem TermRefutation.width_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : TermRefutation R φ) : π.width ts = π.deriv.width ts := by rfl

theorem CatRefutation.size_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatRefutation R φ) : π.size ts = π.deriv.size ts := by rfl

theorem CatRefutation.width_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatRefutation R φ) : π.width ts = π.deriv.width ts := by rfl

theorem CatTermRefutation.size_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) : π.size ts = π.deriv.size ts := by rfl

theorem CatTermRefutation.width_eq (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) : π.width ts = π.deriv.width ts := by rfl

theorem Derivation.width_single_eq (ts : TermSystem V T) {R : RuleSet T}
    (F G K : Multiset (TClause T)) (hr : (F, G) ∈ R) :
    (Derivation.single F G K hr).width ts =
      max (multisetWidth ts (F + K)) (multisetWidth ts (G + K)) := by rfl

end Refutations

end Papers.lipics_itcs_2026_8
