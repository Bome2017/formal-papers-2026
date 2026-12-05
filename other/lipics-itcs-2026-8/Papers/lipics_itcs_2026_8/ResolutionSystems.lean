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

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.ParitySystem
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Papers.lipics_itcs_2026_8.IntersectionTheorem
public import Papers.lipics_itcs_2026_8.WeightedSystems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolution and Resolution over Parities Intersection Theorems (Sections 4.1–4.2)

This module formalizes Sections 2.2, 4.1, and 4.2 of the source paper:

* **Reversible Resolution (`RevRes`)**, **Resolution (`Res`)**, **Unary Weighted Resolution
  (`u-wRes`)**, and their terminal variants **`RevResT`** and **`u-wResT`**, built directly on
  `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`, and `Cslib.Logic.PL.CNF`.
* **Remark 6**: contracting duplicate literals (`x ∨ x ∨ A ⊢ x ∨ A`) in `RevRes`.
* **Theorem 24** (`theorem24_revRes_intersection`): `RevRes` is polynomially equivalent to
  `Res ⋏ u-wRes` with `poly(S)` size and `O(w)` width.
* **Theorem 25** (`theorem25_revResT_intersection`): `RevResT` is polynomially equivalent to
  `Res ⋏ u-wResT` with `poly(S)` size and `O(w)` width.
* **Reversible Resolution over Parities (`RevRes(⊕)`)**, **`Res(⊕)`**, **`u-wRes(⊕)`**, and their
  terminal variants, built on `Cslib.Logic.PL.ParityEquation`.
* **Theorem 26** (`theorem26_revResParity_intersection`, `theorem26_revResTParity_intersection`):
  `RevRes(⊕)` is polynomially equivalent to `Res(⊕) ⋏ u-wRes(⊕)` (and likewise with terminals).
* **Explicit polynomial-size catalytic and `u-wRes(⊕)` refutations of `PHP_{n}^{n+1}`**
  (`Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`), yielding **Corollary 27** (and Corollary 2)
  unconditionally under standard Lean axioms.

## Main results

* `Papers.lipics_itcs_2026_8.revResRules_isReversible`,
  `Papers.lipics_itcs_2026_8.revResRules_admitsEfficientWeakening`
* `Papers.lipics_itcs_2026_8.remark6_contract_dup_literal`
* `Papers.lipics_itcs_2026_8.theorem24_revRes_intersection`,
  `Papers.lipics_itcs_2026_8.theorem25_revResT_intersection`
* `Papers.lipics_itcs_2026_8.theorem26_revResParity_intersection`,
  `Papers.lipics_itcs_2026_8.theorem26_revResTParity_intersection`
* `Papers.lipics_itcs_2026_8.catRevRes_pigeonhole_polySize`,
  `Papers.lipics_itcs_2026_8.corollary27_php_resParity_to_revResParity`,
  `Papers.lipics_itcs_2026_8.corollary27_php_revResParity_to_resParity`
-/

public section

namespace Papers.lipics_itcs_2026_8

open Cslib.Logic.PL

/-! ### Section 4.1: Reversible Resolution (`RevRes`), `Res`, `u-wRes`, and `RevResT` -/

section RevRes

variable {V : Type*}

/-- The term system of propositional literals `Cslib.Logic.PL.Literal V`, with unit size and
unit width. -/
def literalTermSystem (V : Type*) : TermSystem V (Literal V) where
  eval := Literal.eval
  size := fun _ => 1
  width := fun _ => 1

/-- Convert a list-based `Cslib.Logic.PL.CNF V` to a `Formula (Literal V)` of multiset clauses. -/
def cnfToFormula (φ : CNF V) : Formula (Literal V) :=
  { C | ∃ c ∈ φ, C = (c : Multiset (Literal V)) }

theorem mem_cnfToFormula_iff (φ : CNF V) (C : TClause (Literal V)) :
    C ∈ cnfToFormula φ ↔ ∃ c ∈ φ, C = (c : Multiset (Literal V)) := Iff.rfl

theorem clauseEval_coe_iff (σ : V → Bool) (c : Clause V) :
    clauseEval (literalTermSystem V) σ (c : Multiset (Literal V)) ↔ c.eval σ = true := by
  rw [clauseEval_iff]
  simp only [literalTermSystem, Clause.eval_eq_true_iff, Multiset.mem_coe, Literal.eval_eq_true_iff]

/-- A CNF formula is satisfiable in `Cslib.Logic.PL.CNF` iff its multiset translation is
satisfiable in `literalTermSystem`. -/
theorem formulaSatisfiable_cnfToFormula_iff (φ : CNF V) :
    FormulaSatisfiable (literalTermSystem V) (cnfToFormula φ) ↔ φ.Satisfiable := by
  rw [formulaSatisfiable_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
    exact (clauseEval_coe_iff σ c).mp (hσ _ ⟨c, hc, rfl⟩)
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hC
    exact (clauseEval_coe_iff σ c).mpr ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)

@[simp] theorem clauseSize_literal (C : TClause (Literal V)) :
    clauseSize (literalTermSystem V) C = 1 + C.card := by
  rw [clauseSize_eq]
  simp [literalTermSystem]

@[simp] theorem clauseWidth_literal (C : TClause (Literal V)) :
    clauseWidth (literalTermSystem V) C = C.card := by
  rw [clauseWidth_eq]
  simp [literalTermSystem]

/-- The inference rules of **Reversible Resolution (`RevRes`)** (Section 2.2):
Reversible Weakening, Reversible Cut, Excluded Middle (closed under weakening), and Reversed
Excluded Middle. -/
inductive RevResRule (V : Type*) : Rule (Literal V) → Prop
  /-- `{C} ⊢ {C ∨ v, C ∨ ¬v}`. -/
  | weaken (C : TClause (Literal V)) (v : V) :
      RevResRule V ({C}, {C + {(v, true)}, C + {(v, false)}})
  /-- `{C ∨ v, C ∨ ¬v} ⊢ {C}`. -/
  | cut (C : TClause (Literal V)) (v : V) :
      RevResRule V ({C + {(v, true)}, C + {(v, false)}}, {C})
  /-- `∅ ⊢ {C ∨ v ∨ ¬v}`. -/
  | em (C : TClause (Literal V)) (v : V) :
      RevResRule V (0, {C + {(v, true), (v, false)}})
  /-- `{C ∨ v ∨ ¬v} ⊢ ∅`. -/
  | revEm (C : TClause (Literal V)) (v : V) :
      RevResRule V ({C + {(v, true), (v, false)}}, 0)

/-- The rule set of `RevRes`. -/
def revResRules (V : Type*) : RuleSet (Literal V) :=
  { r | RevResRule V r }

theorem mem_revResRules_iff (r : Rule (Literal V)) :
    r ∈ revResRules V ↔ RevResRule V r := Iff.rfl

/-- The rule set of `Res = RevRes + Copy`. -/
def resRules (V : Type*) : RuleSet (Literal V) :=
  withCopy (revResRules V)

theorem mem_resRules_iff (r : Rule (Literal V)) :
    r ∈ resRules V ↔ r ∈ withCopy (revResRules V) := Iff.rfl

private theorem weaken_literal_falsifiedCount_eq (C : TClause (Literal V)) (v : V)
    (σ : V → Bool) :
    falsifiedCount (literalTermSystem V) σ ({C} : Multiset (TClause (Literal V))) =
    falsifiedCount (literalTermSystem V) σ ({C + {(v, true)}, C + {(v, false)}} :
      Multiset (TClause (Literal V))) := by
  rw [show ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
    {C + {(v, true)}} + {C + {(v, false)}} from rfl, falsifiedCount_add]
  by_cases hC : clauseEval (literalTermSystem V) σ C
  · rw [falsifiedCount_singleton_of_eval _ hC,
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC))]
  · rw [falsifiedCount_singleton_of_not_eval _ hC]
    cases hv : σ v
    · have h1 : ¬ clauseEval (literalTermSystem V) σ (C + {(v, true)}) := by
        rw [clauseEval_add, clauseEval_singleton]
        rintro (h | h)
        · exact hC h
        · simp [literalTermSystem, hv] at h
      have h2 : clauseEval (literalTermSystem V) σ (C + {(v, false)}) := by
        rw [clauseEval_add, clauseEval_singleton]
        exact .inr (by simp [literalTermSystem, hv])
      rw [falsifiedCount_singleton_of_not_eval _ h1, falsifiedCount_singleton_of_eval _ h2]
    · have h1 : clauseEval (literalTermSystem V) σ (C + {(v, true)}) := by
        rw [clauseEval_add, clauseEval_singleton]
        exact .inr (by simp [literalTermSystem, hv])
      have h2 : ¬ clauseEval (literalTermSystem V) σ (C + {(v, false)}) := by
        rw [clauseEval_add, clauseEval_singleton]
        rintro (h | h)
        · exact hC h
        · simp [literalTermSystem, hv] at h
      rw [falsifiedCount_singleton_of_eval _ h1, falsifiedCount_singleton_of_not_eval _ h2]

/-- Every rule of `RevRes` is strongly sound. -/
theorem revResRules_stronglySound :
    ∀ r ∈ revResRules V, IsStronglySoundRule (literalTermSystem V) r := by
  intro r hr
  rw [isStronglySoundRule_iff]
  intro σ
  rcases hr with ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩
  · exact weaken_literal_falsifiedCount_eq C v σ
  · exact (weaken_literal_falsifiedCount_eq C v σ).symm
  · have htaut : clauseEval (literalTermSystem V) σ (C + {(v, true), (v, false)}) := by
      rw [clauseEval_iff]
      cases hv : σ v
      · exact ⟨(v, false), Multiset.mem_add.mpr (.inr (by simp)), by simp [literalTermSystem, hv]⟩
      · exact ⟨(v, true), Multiset.mem_add.mpr (.inr (by simp)), by simp [literalTermSystem, hv]⟩
    rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ htaut]
  · have htaut : clauseEval (literalTermSystem V) σ (C + {(v, true), (v, false)}) := by
      rw [clauseEval_iff]
      cases hv : σ v
      · exact ⟨(v, false), Multiset.mem_add.mpr (.inr (by simp)), by simp [literalTermSystem, hv]⟩
      · exact ⟨(v, true), Multiset.mem_add.mpr (.inr (by simp)), by simp [literalTermSystem, hv]⟩
    rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ htaut]

/-- `RevRes` is reversible (Definition 13). -/
theorem revResRules_isReversible (V : Type*) :
    IsReversible (literalTermSystem V) (revResRules V) := by
  rw [isReversible_iff]
  refine ⟨revResRules_stronglySound, ?_⟩
  intro F G hr
  rcases hr with ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩
  · exact RevResRule.cut C v
  · exact RevResRule.weaken C v
  · exact RevResRule.revEm C v
  · exact RevResRule.em C v

private theorem map_pair {α β : Type*} (f : α → β) (a b : α) :
    ({a, b} : Multiset α).map f = {f a, f b} := rfl

/-- `RevRes` is stable under weakening (Definition 7). -/
theorem revResRules_stableUnderWeakening (V : Type*) :
    StableUnderWeakening (revResRules V) := by
  rw [stableUnderWeakening_iff]
  intro F G hr l
  have hmem : ∀ r, RevResRule V r → r ∈ revResRules V := fun _ h => h
  rcases hr with ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩
  · simp only [map_pair, Multiset.map_singleton]
    rw [add_right_comm C {(v, true)} {l}, add_right_comm C {(v, false)} {l}]
    exact hmem _ (RevResRule.weaken (C + {l}) v)
  · simp only [map_pair, Multiset.map_singleton]
    rw [add_right_comm C {(v, true)} {l}, add_right_comm C {(v, false)} {l}]
    exact hmem _ (RevResRule.cut (C + {l}) v)
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm C ({(v, true), (v, false)} : TClause (Literal V)) {l}]
    exact hmem _ (RevResRule.em (C + {l}) v)
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm C ({(v, true), (v, false)} : TClause (Literal V)) {l}]
    exact hmem _ (RevResRule.revEm (C + {l}) v)

/-- Explicit weakening derivation in `RevRes`: from `{C}`, derive a multiset `{C + D} + rem` in
`D.card` steps of Reversible Weakening, with `rem.card = D.card` and width `≤ (C + D).card`. -/
theorem revResWeaken (C D : TClause (Literal V)) :
    ∃ (rem : Multiset (TClause (Literal V)))
      (d : Derivation (revResRules V) {C} ({C + D} + rem)),
      rem.card = D.card ∧
      d.stepSize (literalTermSystem V) ≤ 4 * D.card * (1 + C.card + D.card) ∧
      d.width (literalTermSystem V) ≤ (C + D).card := by
  induction D using Multiset.induction generalizing C with
  | empty =>
    refine ⟨0, (Derivation.refl {C}).cast rfl (by simp), by simp,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le], ?_⟩
    simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_singleton,
      clauseWidth_literal, add_zero, le_refl]
  | cons l D ih =>
    obtain ⟨v, b⟩ := l
    have hstep1 : ∃ step1 : Derivation (revResRules V) {C} ({C + {(v, b)}} + {C + {(v, !b)}}),
        step1.stepSize (literalTermSystem V) ≤ 4 * (1 + C.card + (D.card + 1)) ∧
        step1.width (literalTermSystem V) ≤ (C + ((v, b) ::ₘ D)).card := by
      have hwk : ({C}, {C + {(v, true)}, C + {(v, false)}}) ∈ revResRules V :=
        RevResRule.weaken C v
      have hpair_sz : multisetSize (literalTermSystem V)
          ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          (1 + (C.card + 1)) + (1 + (C.card + 1)) := by
        rw [show ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          {C + {(v, true)}} + {C + {(v, false)}} from rfl, multisetSize_add,
          multisetSize_singleton, multisetSize_singleton, clauseSize_literal,
          clauseSize_literal, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
          Multiset.card_singleton]
      have hpair_w : multisetWidth (literalTermSystem V)
          ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          C.card + 1 := by
        rw [show ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          {C + {(v, true)}} + {C + {(v, false)}} from rfl, multisetWidth_add,
          multisetWidth_singleton, multisetWidth_singleton, clauseWidth_literal,
          clauseWidth_literal, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
          Multiset.card_singleton, max_self]
      cases b
      · refine ⟨(Derivation.single _ _ 0 hwk).cast (add_zero _)
          (by rw [add_zero]; exact add_comm {C + {(v, true)}} {C + {(v, false)}}), ?_, ?_⟩
        · simp only [Derivation.stepSize_cast, Derivation.stepSize_single, multisetSize_singleton,
            clauseSize_literal, hpair_sz]; omega
        · simp only [Derivation.width_cast, Derivation.width_single_eq, add_zero,
            multisetWidth_singleton, clauseWidth_literal, hpair_w, Multiset.card_add,
            Multiset.card_cons]; omega
      · refine ⟨(Derivation.single _ _ 0 hwk).cast (add_zero _) (by rw [add_zero]; rfl), ?_, ?_⟩
        · simp only [Derivation.stepSize_cast, Derivation.stepSize_single, multisetSize_singleton,
            clauseSize_literal, hpair_sz]; omega
        · simp only [Derivation.width_cast, Derivation.width_single_eq, add_zero,
            multisetWidth_singleton, clauseWidth_literal, hpair_w, Multiset.card_add,
            Multiset.card_cons]; omega
    obtain ⟨step1, hs1, hw1⟩ := hstep1
    obtain ⟨rem', d_rest, hcard', hstep', hwid'⟩ := ih (C + {(v, b)})
    let d_all : Derivation (revResRules V) {C}
        ({C + ((v, b) ::ₘ D)} + ({C + {(v, !b)}} + rem')) :=
      step1.append ((d_rest.addFrame {C + {(v, !b)}}).cast rfl (by
        have hEq : C + {(v, b)} + D = C + ((v, b) ::ₘ D) := by
          rw [add_assoc, Multiset.singleton_add]
        rw [hEq]; ac_rfl))
    refine ⟨{C + {(v, !b)}} + rem', d_all, by simp [hcard'], ?_, ?_⟩
    · have hs2 : d_rest.stepSize (literalTermSystem V) ≤
          4 * D.card * (1 + C.card + (D.card + 1)) := by
        have hcardC : (C + {(v, b)}).card = C.card + 1 := by simp
        rw [hcardC] at hstep'
        have : 1 + (C.card + 1) + D.card = 1 + C.card + (D.card + 1) := by omega
        rwa [this] at hstep'
      have htot : d_all.stepSize (literalTermSystem V) =
          step1.stepSize (literalTermSystem V) + d_rest.stepSize (literalTermSystem V) := by
        simp only [d_all, Derivation.stepSize_append, Derivation.stepSize_cast,
          Derivation.stepSize_addFrame]
      rw [htot, Multiset.card_cons]
      nlinarith
    · have hw2 : d_rest.width (literalTermSystem V) ≤ (C + ((v, b) ::ₘ D)).card := by
        have hEq : (C + {(v, b)} + D).card = (C + ((v, b) ::ₘ D)).card := by
          simp; omega
        omega
      simp only [d_all, Derivation.width_append, Derivation.width_cast, Derivation.width_addFrame,
        multisetWidth_singleton, clauseWidth_literal, Multiset.card_add, Multiset.card_cons,
        Multiset.card_singleton] at hw1 hw2 ⊢
      omega

/-- `RevRes` admits efficient weakening (Definition 16) with quadratic polynomial
`4 * X ^ 2 + X`. -/
noncomputable def revResRules_admitsEfficientWeakening (V : Type*) :
    AdmitsEfficientWeakening (literalTermSystem V) (revResRules V) where
  stable := revResRules_stableUnderWeakening V
  poly := 4 * Polynomial.X ^ 2 + Polynomial.X
  weaken C D := by
    obtain ⟨rem, d, -, hstep, hwid⟩ := revResWeaken C D
    refine ⟨{C + D} + rem, d, Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)), ?_, ?_⟩
    · rw [d.size_eq]
      simp only [multisetSize_singleton, clauseSize_literal,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      nlinarith
    · simpa [clauseWidth_literal] using hwid

/-- **Remark 6**: contracting a duplicate literal (`x ∨ x ∨ A ⊢ x ∨ A`) in `RevRes` via Excluded
Middle and Reversible Cut. -/
theorem remark6_contract_dup_literal (A : TClause (Literal V)) (v : V) :
    Nonempty (Derivation (revResRules V) {A + {(v, true), (v, true)}} {A + {(v, true)}}) := by
  let d_em : Derivation (revResRules V) {A + {(v, true), (v, true)}}
      ({A + {(v, true)} + {(v, true)}, A + {(v, true)} + {(v, false)}}) :=
    (Derivation.single 0 {A + {(v, true), (v, false)}} {A + {(v, true), (v, true)}}
      (RevResRule.em A v)).cast (by simp) (by
        have h1 : A + {(v, true)} + {(v, true)} = A + {(v, true), (v, true)} := by
          rw [add_assoc]; rfl
        have h2 : A + {(v, true)} + {(v, false)} = A + {(v, true), (v, false)} := by
          rw [add_assoc]; rfl
        rw [h1, h2]
        exact add_comm {A + {(v, true), (v, false)}} {A + {(v, true), (v, true)}})
  let d_cut : Derivation (revResRules V)
      ({A + {(v, true)} + {(v, true)}, A + {(v, true)} + {(v, false)}}) {A + {(v, true)}} :=
    (Derivation.single _ _ 0 (RevResRule.cut (A + {(v, true)}) v)).cast (by simp) (by simp)
  exact ⟨d_em.append d_cut⟩

/-- **Theorem 24** (`Res ⋏ u-wRes` simulates `RevRes` and `RevRes` simulates `Res ⋏ u-wRes`):
For any formula `φ`:
1. If `φ` has a `Res` refutation and a `u-wRes` refutation of size at most `S` and width at most
   `w`, then `φ` has a `RevRes` refutation of size `poly(S)` and width at most `2 * w`.
2. Conversely, any `RevRes` refutation of size `S` and width `w` yields both a `Res` refutation of
   size `S`, width `w` and a `u-wRes` refutation of size at most `7 * S`, width at most `w`. -/
theorem theorem24_revRes_intersection {φ : Formula (Literal V)} {S w : ℕ} :
    (∀ (π_res : Refutation (resRules V) φ) (π_uw : WeightedRefutation (revResRules V) φ),
      π_res.size (literalTermSystem V) ≤ S → π_uw.size (literalTermSystem V) ≤ S →
      π_res.width (literalTermSystem V) ≤ w → π_uw.width (literalTermSystem V) ≤ w →
      ∃ π_rev : Refutation (revResRules V) φ,
        π_rev.size (literalTermSystem V) ≤
          (intersectionPoly (revResRules_admitsEfficientWeakening V).poly).eval (2 * S) ∧
        π_rev.width (literalTermSystem V) ≤ 2 * w) ∧
    (∀ π_rev : Refutation (revResRules V) φ,
      ∃ (π_res : Refutation (resRules V) φ) (π_uw : WeightedRefutation (revResRules V) φ),
        π_res.size (literalTermSystem V) = π_rev.size (literalTermSystem V) ∧
        π_res.width (literalTermSystem V) = π_rev.width (literalTermSystem V) ∧
        π_uw.size (literalTermSystem V) ≤ 7 * π_rev.size (literalTermSystem V) ∧
        π_uw.width (literalTermSystem V) ≤ π_rev.width (literalTermSystem V)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat (ts := literalTermSystem V)
        (fun _ _ => (revResRules_isReversible V).symm) π_uw
    exact theorem21_intersection (revResRules_isReversible V)
      (revResRules_admitsEfficientWeakening V) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revP_to_inter (ts := literalTermSystem V) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted (ts := literalTermSystem V) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

/-- **Theorem 25** (`Res ⋏ u-wResT` is polynomially equivalent to `RevResT` with `poly(S)` size
and `O(w)` width). -/
theorem theorem25_revResT_intersection {φ : Formula (Literal V)} {S w : ℕ} :
    (∀ (π_res : Refutation (resRules V) φ) (π_uw : WeightedTermRefutation (revResRules V) φ),
      π_res.size (literalTermSystem V) ≤ S → π_uw.size (literalTermSystem V) ≤ S →
      π_res.width (literalTermSystem V) ≤ w → π_uw.width (literalTermSystem V) ≤ w →
      ∃ π_rev : TermRefutation (revResRules V) φ,
        π_rev.size (literalTermSystem V) ≤
          (intersectionTermPoly (revResRules_admitsEfficientWeakening V).poly).eval (2 * S) ∧
        π_rev.width (literalTermSystem V) ≤ 2 * w) ∧
    (∀ π_rev : TermRefutation (revResRules V) φ,
      ∃ (π_res : Refutation (resRules V) φ) (π_uw : WeightedTermRefutation (revResRules V) φ),
        π_res.size (literalTermSystem V) = π_rev.size (literalTermSystem V) ∧
        π_res.width (literalTermSystem V) = π_rev.width (literalTermSystem V) ∧
        π_uw.size (literalTermSystem V) ≤ 7 * π_rev.size (literalTermSystem V) ∧
        π_uw.width (literalTermSystem V) ≤ π_rev.width (literalTermSystem V)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat_terminals (ts := literalTermSystem V)
        (fun _ _ => (revResRules_isReversible V).symm) π_uw
    exact theorem21_intersection_terminals (revResRules_isReversible V)
      (revResRules_admitsEfficientWeakening V) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revPT_to_inter (ts := literalTermSystem V) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted_terminals (ts := literalTermSystem V) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

end RevRes

/-! ### Section 4.2: Resolution over Parities (`RevRes(⊕)`, `Res(⊕)`, `u-wRes(⊕)`) -/

section RevResParity

variable {V : Type*}

/-- The term system of linear equations over `𝔽₂` (`Cslib.Logic.PL.ParityEquation V`).
The width of each linear equation is `1` (so clause width is the number of linear equations), and
its encoding size is `1 + vars.card`. -/
def parityTermSystem (V : Type*) : TermSystem V (ParityEquation V) where
  eval σ e := Cslib.parityOn e.vars σ == e.rhs
  size e := 1 + e.vars.card
  width _ := 1

@[simp] theorem clauseWidth_parity (C : TClause (ParityEquation V)) :
    clauseWidth (parityTermSystem V) C = C.card := by
  rw [clauseWidth_eq]
  simp [parityTermSystem]

/-- The inference rules of **Reversible Resolution over Parities (`RevRes(⊕)`)** (Section 4.2):
Excluded Middle, Reversible Weakening, Reversible Cut, and Reversible Equivalence (replacing a
clause by any semantically equivalent disjunction of linear equations, i.e., whose negation defines
the same affine subspace over `𝔽₂`). -/
inductive RevResParityRule (V : Type*) : Rule (ParityEquation V) → Prop
  /-- `∅ ⊢ {A ∨ (ℓ = 0) ∨ (ℓ = 1)}`. -/
  | em (A : TClause (ParityEquation V)) (S : Finset V) :
      RevResParityRule V (0, {A + {⟨S, false⟩, ⟨S, true⟩}})
  /-- `{A ∨ (ℓ = 0) ∨ (ℓ = 1)} ⊢ ∅`. -/
  | revEm (A : TClause (ParityEquation V)) (S : Finset V) :
      RevResParityRule V ({A + {⟨S, false⟩, ⟨S, true⟩}}, 0)
  /-- `{A} ⊢ {A ∨ (ℓ = 1), A ∨ (ℓ = 0)}`. -/
  | weaken (A : TClause (ParityEquation V)) (S : Finset V) :
      RevResParityRule V ({A}, {A + {⟨S, true⟩}, A + {⟨S, false⟩}})
  /-- `{A ∨ (ℓ = 1), A ∨ (ℓ = 0)} ⊢ {A}`. -/
  | cut (A : TClause (ParityEquation V)) (S : Finset V) :
      RevResParityRule V ({A + {⟨S, true⟩}, A + {⟨S, false⟩}}, {A})
  /-- `{A} ⊢ {B}` whenever `¬A` and `¬B` define the same affine subspace over `𝔽₂`. -/
  | equiv (A B : TClause (ParityEquation V))
      (heq : ∀ σ, clauseEval (parityTermSystem V) σ A ↔ clauseEval (parityTermSystem V) σ B) :
      RevResParityRule V ({A}, {B})

/-- The rule set of `RevRes(⊕)`. -/
def revResParityRules (V : Type*) : RuleSet (ParityEquation V) :=
  { r | RevResParityRule V r }

/-- The rule set of `Res(⊕) = RevRes(⊕) + Copy`. -/
def resParityRules (V : Type*) : RuleSet (ParityEquation V) :=
  withCopy (revResParityRules V)

private theorem parity_taut_eval (σ : V → Bool) (A : TClause (ParityEquation V)) (S : Finset V) :
    clauseEval (parityTermSystem V) σ (A + {⟨S, false⟩, ⟨S, true⟩}) := by
  rw [clauseEval_iff]
  cases hp : Cslib.parityOn S σ
  · exact ⟨⟨S, false⟩, Multiset.mem_add.mpr (.inr (by simp)), by simp [parityTermSystem, hp]⟩
  · exact ⟨⟨S, true⟩, Multiset.mem_add.mpr (.inr (by simp)), by simp [parityTermSystem, hp]⟩

private theorem weaken_parity_falsifiedCount_eq (σ : V → Bool)
    (A : TClause (ParityEquation V)) (S : Finset V) :
    falsifiedCount (parityTermSystem V) σ ({A} : Multiset (TClause (ParityEquation V))) =
    falsifiedCount (parityTermSystem V) σ
      ({A + {⟨S, true⟩}, A + {⟨S, false⟩}} : Multiset (TClause (ParityEquation V))) := by
  rw [show ({A + {⟨S, true⟩}, A + {⟨S, false⟩}} : Multiset (TClause (ParityEquation V))) =
    {A + {⟨S, true⟩}} + {A + {⟨S, false⟩}} from rfl, falsifiedCount_add]
  by_cases hA : clauseEval (parityTermSystem V) σ A
  · rw [falsifiedCount_singleton_of_eval _ hA,
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hA)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hA))]
  · rw [falsifiedCount_singleton_of_not_eval _ hA]
    cases hp : Cslib.parityOn S σ
    · have h1 : ¬ clauseEval (parityTermSystem V) σ (A + {⟨S, true⟩}) := by
        rw [clauseEval_add, clauseEval_singleton]
        rintro (h | h)
        · exact hA h
        · simp [parityTermSystem, hp] at h
      have h2 : clauseEval (parityTermSystem V) σ (A + {⟨S, false⟩}) := by
        rw [clauseEval_add, clauseEval_singleton]
        exact .inr (by simp [parityTermSystem, hp])
      rw [falsifiedCount_singleton_of_not_eval _ h1, falsifiedCount_singleton_of_eval _ h2]
    · have h1 : clauseEval (parityTermSystem V) σ (A + {⟨S, true⟩}) := by
        rw [clauseEval_add, clauseEval_singleton]
        exact .inr (by simp [parityTermSystem, hp])
      have h2 : ¬ clauseEval (parityTermSystem V) σ (A + {⟨S, false⟩}) := by
        rw [clauseEval_add, clauseEval_singleton]
        rintro (h | h)
        · exact hA h
        · simp [parityTermSystem, hp] at h
      rw [falsifiedCount_singleton_of_eval _ h1, falsifiedCount_singleton_of_not_eval _ h2]

/-- Every rule of `RevRes(⊕)` is strongly sound. -/
theorem revResParityRules_stronglySound :
    ∀ r ∈ revResParityRules V, IsStronglySoundRule (parityTermSystem V) r := by
  intro r hr
  rw [isStronglySoundRule_iff]
  intro σ
  rcases hr with ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, B, heq⟩
  · rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ (parity_taut_eval σ A S)]
  · rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ (parity_taut_eval σ A S)]
  · exact weaken_parity_falsifiedCount_eq σ A S
  · exact (weaken_parity_falsifiedCount_eq σ A S).symm
  · by_cases hA : clauseEval (parityTermSystem V) σ A
    · rw [falsifiedCount_singleton_of_eval _ hA,
        falsifiedCount_singleton_of_eval _ ((heq σ).mp hA)]
    · rw [falsifiedCount_singleton_of_not_eval _ hA,
        falsifiedCount_singleton_of_not_eval _ (fun hB => hA ((heq σ).mpr hB))]

/-- `RevRes(⊕)` is reversible (Definition 13). -/
theorem revResParityRules_isReversible (V : Type*) :
    IsReversible (parityTermSystem V) (revResParityRules V) := by
  rw [isReversible_iff]
  refine ⟨revResParityRules_stronglySound, ?_⟩
  intro F G hr
  rcases hr with ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, B, heq⟩
  · exact RevResParityRule.revEm A S
  · exact RevResParityRule.em A S
  · exact RevResParityRule.cut A S
  · exact RevResParityRule.weaken A S
  · exact RevResParityRule.equiv B A (fun σ => (heq σ).symm)

/-- `RevRes(⊕)` is stable under weakening (Definition 7). -/
theorem revResParityRules_stableUnderWeakening (V : Type*) :
    StableUnderWeakening (revResParityRules V) := by
  rw [stableUnderWeakening_iff]
  intro F G hr e
  have hmem : ∀ r, RevResParityRule V r → r ∈ revResParityRules V := fun _ h => h
  rcases hr with ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, S⟩ | ⟨A, B, heq⟩
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm A ({{ vars := S, rhs := false }, { vars := S, rhs := true }} :
      TClause (ParityEquation V)) {e}]
    exact hmem _ (RevResParityRule.em (A + {e}) S)
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm A ({{ vars := S, rhs := false }, { vars := S, rhs := true }} :
      TClause (ParityEquation V)) {e}]
    exact hmem _ (RevResParityRule.revEm (A + {e}) S)
  · simp only [map_pair, Multiset.map_singleton]
    rw [add_right_comm A ({⟨S, true⟩} : TClause (ParityEquation V)) {e},
      add_right_comm A ({⟨S, false⟩} : TClause (ParityEquation V)) {e}]
    exact hmem _ (RevResParityRule.weaken (A + {e}) S)
  · simp only [map_pair, Multiset.map_singleton]
    rw [add_right_comm A ({⟨S, true⟩} : TClause (ParityEquation V)) {e},
      add_right_comm A ({⟨S, false⟩} : TClause (ParityEquation V)) {e}]
    exact hmem _ (RevResParityRule.cut (A + {e}) S)
  · simp only [Multiset.map_singleton]
    exact RevResParityRule.equiv (A + {e}) (B + {e}) fun σ => by simp only [clauseEval_add, heq σ]

/-- Explicit weakening derivation in `RevRes(⊕)`. -/
private theorem revResParityWeaken (C D : TClause (ParityEquation V)) :
    ∃ (rem : Multiset (TClause (ParityEquation V)))
      (d : Derivation (revResParityRules V) {C} ({C + D} + rem)),
      d.stepSize (parityTermSystem V) ≤
        4 * D.card * (clauseSize (parityTermSystem V) C + clauseSize (parityTermSystem V) D) ∧
      d.width (parityTermSystem V) ≤ (C + D).card := by
  induction D using Multiset.induction generalizing C with
  | empty =>
    refine ⟨0, (Derivation.refl {C}).cast rfl (by simp),
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le], ?_⟩
    simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_singleton,
      clauseWidth_parity, add_zero, le_refl]
  | cons e D ih =>
    obtain ⟨S, b⟩ := e
    have hsz_neg : clauseSize (parityTermSystem V) (C + {⟨S, false⟩}) =
        clauseSize (parityTermSystem V) C + (1 + S.card) := by
      rw [clauseSize_eq, clauseSize_eq]; simp [parityTermSystem]; omega
    have hsz_pos : clauseSize (parityTermSystem V) (C + {⟨S, true⟩}) =
        clauseSize (parityTermSystem V) C + (1 + S.card) := by
      rw [clauseSize_eq, clauseSize_eq]; simp [parityTermSystem]; omega
    have hsz_eD : clauseSize (parityTermSystem V) (⟨S, b⟩ ::ₘ D) =
        (1 + S.card) + clauseSize (parityTermSystem V) D := by
      rw [clauseSize_eq, clauseSize_eq]; simp [parityTermSystem]; omega
    have hsz_Ce : clauseSize (parityTermSystem V) (C + {⟨S, b⟩}) =
        clauseSize (parityTermSystem V) C + (1 + S.card) := by
      rw [clauseSize_eq, clauseSize_eq]; simp [parityTermSystem]; omega
    have hC1 : 1 ≤ clauseSize (parityTermSystem V) C := one_le_clauseSize _ C
    have hD1 : 1 ≤ clauseSize (parityTermSystem V) D := one_le_clauseSize _ D
    have hstep1 : ∃ step1 : Derivation (revResParityRules V) {C}
        ({C + {⟨S, b⟩}} + {C + {⟨S, !b⟩}}),
        step1.stepSize (parityTermSystem V) ≤
          4 * (clauseSize (parityTermSystem V) C +
            clauseSize (parityTermSystem V) (⟨S, b⟩ ::ₘ D)) ∧
        step1.width (parityTermSystem V) ≤ (C + (⟨S, b⟩ ::ₘ D)).card := by
      have hwk : ({C}, {C + {⟨S, true⟩}, C + {⟨S, false⟩}}) ∈ revResParityRules V :=
        RevResParityRule.weaken C S
      have hpair_sz : multisetSize (parityTermSystem V)
          ({C + {⟨S, true⟩}, C + {⟨S, false⟩}} : Multiset (TClause (ParityEquation V))) =
          clauseSize (parityTermSystem V) (C + {⟨S, true⟩}) +
          clauseSize (parityTermSystem V) (C + {⟨S, false⟩}) := by
        rw [show ({C + {⟨S, true⟩}, C + {⟨S, false⟩}} :
          Multiset (TClause (ParityEquation V))) =
          {C + {⟨S, true⟩}} + {C + {⟨S, false⟩}} from rfl, multisetSize_add,
          multisetSize_singleton, multisetSize_singleton]
      have hpair_wd : multisetWidth (parityTermSystem V)
          ({C + {⟨S, true⟩}, C + {⟨S, false⟩}} : Multiset (TClause (ParityEquation V))) =
          C.card + 1 := by
        rw [show ({C + {⟨S, true⟩}, C + {⟨S, false⟩}} :
          Multiset (TClause (ParityEquation V))) =
          {C + {⟨S, true⟩}} + {C + {⟨S, false⟩}} from rfl, multisetWidth_add,
          multisetWidth_singleton, multisetWidth_singleton, clauseWidth_parity,
          clauseWidth_parity, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
          Multiset.card_singleton, max_self]
      cases b
      · refine ⟨(Derivation.single _ _ 0 hwk).cast (add_zero _)
          (by
            rw [add_zero]
            exact add_comm ({C + {⟨S, true⟩}} : Multiset (TClause (ParityEquation V)))
              ({C + {⟨S, false⟩}} : Multiset (TClause (ParityEquation V)))), ?_, ?_⟩
        · simp only [Derivation.stepSize_cast, Derivation.stepSize_single, multisetSize_singleton]
          rw [hpair_sz, hsz_pos, hsz_neg, hsz_eD]; omega
        · simp only [Derivation.width_cast, Derivation.width_single_eq, add_zero,
            multisetWidth_singleton, clauseWidth_parity]
          rw [hpair_wd, Multiset.card_add, Multiset.card_cons]; omega
      · refine ⟨(Derivation.single _ _ 0 hwk).cast (add_zero _) (by rw [add_zero]; rfl), ?_, ?_⟩
        · simp only [Derivation.stepSize_cast, Derivation.stepSize_single, multisetSize_singleton]
          rw [hpair_sz, hsz_pos, hsz_neg, hsz_eD]; omega
        · simp only [Derivation.width_cast, Derivation.width_single_eq, add_zero,
            multisetWidth_singleton, clauseWidth_parity]
          rw [hpair_wd, Multiset.card_add, Multiset.card_cons]; omega
    obtain ⟨step1, hs1, hw1⟩ := hstep1
    obtain ⟨rem', d_rest, hstep', hwid'⟩ := ih (C + {⟨S, b⟩})
    let d_all : Derivation (revResParityRules V) {C}
        ({C + (⟨S, b⟩ ::ₘ D)} + ({C + {⟨S, !b⟩}} + rem')) :=
      step1.append ((d_rest.addFrame {C + {⟨S, !b⟩}}).cast rfl (by
        have hEq : C + {⟨S, b⟩} + D = C + (⟨S, b⟩ ::ₘ D) := by
          rw [add_assoc, Multiset.singleton_add]
        rw [hEq]
        ac_rfl))
    refine ⟨{C + {⟨S, !b⟩}} + rem', d_all, ?_, ?_⟩
    · have hs2 : d_rest.stepSize (parityTermSystem V) ≤
          4 * D.card * (clauseSize (parityTermSystem V) C +
            clauseSize (parityTermSystem V) (⟨S, b⟩ ::ₘ D)) := by
        rw [hsz_Ce] at hstep'
        rw [hsz_eD]
        have : clauseSize (parityTermSystem V) C + (1 + S.card) +
            clauseSize (parityTermSystem V) D =
            clauseSize (parityTermSystem V) C + ((1 + S.card) +
            clauseSize (parityTermSystem V) D) := by omega
        rwa [this] at hstep'
      have htot : d_all.stepSize (parityTermSystem V) =
          step1.stepSize (parityTermSystem V) + d_rest.stepSize (parityTermSystem V) := by
        simp only [d_all, Derivation.stepSize_append, Derivation.stepSize_cast,
          Derivation.stepSize_addFrame]
      rw [htot, Multiset.card_cons]
      nlinarith
    · have hw2 : d_rest.width (parityTermSystem V) ≤ (C + (⟨S, b⟩ ::ₘ D)).card := by
        have hEq : (C + {⟨S, b⟩} + D).card = (C + (⟨S, b⟩ ::ₘ D)).card := by
          simp; omega
        omega
      simp only [d_all, Derivation.width_append, Derivation.width_cast, Derivation.width_addFrame,
        multisetWidth_singleton, clauseWidth_parity, Multiset.card_add, Multiset.card_cons,
        Multiset.card_singleton] at hw1 hw2 ⊢
      omega

/-- `RevRes(⊕)` admits efficient weakening (Definition 16). -/
noncomputable def revResParityRules_admitsEfficientWeakening (V : Type*) :
    AdmitsEfficientWeakening (parityTermSystem V) (revResParityRules V) where
  stable := revResParityRules_stableUnderWeakening V
  poly := 4 * Polynomial.X ^ 2 + Polynomial.X
  weaken C D := by
    obtain ⟨rem, d, hstep, hwid⟩ := revResParityWeaken C D
    have hDcard : D.card ≤ clauseSize (parityTermSystem V) D := by
      have h1 : ∀ e : ParityEquation V, 1 ≤ (parityTermSystem V).size e := fun e => by
        simp [parityTermSystem]
      have hsum : ∀ M : Multiset (ParityEquation V),
          M.card ≤ (M.map (parityTermSystem V).size).sum := by
        intro M
        induction M using Multiset.induction with
        | empty => simp
        | cons e M ih =>
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have he := h1 e
          omega
      have := hsum D
      rw [clauseSize_eq]
      omega
    refine ⟨{C + D} + rem, d, Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)), ?_, ?_⟩
    · rw [d.size_eq]
      simp only [multisetSize_singleton, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      nlinarith
    · simpa [clauseWidth_parity] using hwid

/-- **Theorem 26 (without terminals)**: `Res(⊕) ⋏ u-wRes(⊕)` is polynomially equivalent to
`RevRes(⊕)`. -/
theorem theorem26_revResParity_intersection {φ : Formula (ParityEquation V)} {S w : ℕ} :
    (∀ (π_res : Refutation (resParityRules V) φ)
        (π_uw : WeightedRefutation (revResParityRules V) φ),
      π_res.size (parityTermSystem V) ≤ S → π_uw.size (parityTermSystem V) ≤ S →
      π_res.width (parityTermSystem V) ≤ w → π_uw.width (parityTermSystem V) ≤ w →
      ∃ π_rev : Refutation (revResParityRules V) φ,
        π_rev.size (parityTermSystem V) ≤
          (intersectionPoly (revResParityRules_admitsEfficientWeakening V).poly).eval (2 * S) ∧
        π_rev.width (parityTermSystem V) ≤ 2 * w) ∧
    (∀ π_rev : Refutation (revResParityRules V) φ,
      ∃ (π_res : Refutation (resParityRules V) φ)
        (π_uw : WeightedRefutation (revResParityRules V) φ),
        π_res.size (parityTermSystem V) = π_rev.size (parityTermSystem V) ∧
        π_res.width (parityTermSystem V) = π_rev.width (parityTermSystem V) ∧
        π_uw.size (parityTermSystem V) ≤ 7 * π_rev.size (parityTermSystem V) ∧
        π_uw.width (parityTermSystem V) ≤ π_rev.width (parityTermSystem V)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat (ts := parityTermSystem V)
        (fun _ _ => (revResParityRules_isReversible V).symm) π_uw
    exact theorem21_intersection (revResParityRules_isReversible V)
      (revResParityRules_admitsEfficientWeakening V) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revP_to_inter (ts := parityTermSystem V) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted (ts := parityTermSystem V) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

/-- **Theorem 26 (with terminals)**: `Res(⊕) ⋏ u-wResT(⊕)` is polynomially equivalent to
`RevResT(⊕)`. -/
theorem theorem26_revResTParity_intersection {φ : Formula (ParityEquation V)} {S w : ℕ} :
    (∀ (π_res : Refutation (resParityRules V) φ)
        (π_uw : WeightedTermRefutation (revResParityRules V) φ),
      π_res.size (parityTermSystem V) ≤ S → π_uw.size (parityTermSystem V) ≤ S →
      π_res.width (parityTermSystem V) ≤ w → π_uw.width (parityTermSystem V) ≤ w →
      ∃ π_rev : TermRefutation (revResParityRules V) φ,
        π_rev.size (parityTermSystem V) ≤
          (intersectionTermPoly (revResParityRules_admitsEfficientWeakening V).poly).eval (2 * S) ∧
        π_rev.width (parityTermSystem V) ≤ 2 * w) ∧
    (∀ π_rev : TermRefutation (revResParityRules V) φ,
      ∃ (π_res : Refutation (resParityRules V) φ)
        (π_uw : WeightedTermRefutation (revResParityRules V) φ),
        π_res.size (parityTermSystem V) = π_rev.size (parityTermSystem V) ∧
        π_res.width (parityTermSystem V) = π_rev.width (parityTermSystem V) ∧
        π_uw.size (parityTermSystem V) ≤ 7 * π_rev.size (parityTermSystem V) ∧
        π_uw.width (parityTermSystem V) ≤ π_rev.width (parityTermSystem V)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat_terminals (ts := parityTermSystem V)
        (fun _ _ => (revResParityRules_isReversible V).symm) π_uw
    exact theorem21_intersection_terminals (revResParityRules_isReversible V)
      (revResParityRules_admitsEfficientWeakening V) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revPT_to_inter (ts := parityTermSystem V) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted_terminals (ts := parityTermSystem V) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

/-! ### Embedding `RevRes` into `RevRes(⊕)` and Polynomial-Size `CatRevRes` Refutation of `PHP` -/

/-- Embed a propositional literal `(v, b)` as the singleton parity equation `x_v = b`. -/
def literalToParity (l : Literal V) : ParityEquation V :=
  ⟨{l.1}, l.2⟩

/-- Embed a literal clause into a parity clause. -/
def literalClauseToParity (C : TClause (Literal V)) : TClause (ParityEquation V) :=
  C.map literalToParity

/-- Embed a literal CNF formula into a parity formula. -/
def cnfToParityFormula (φ : CNF V) : Formula (ParityEquation V) :=
  { C | ∃ c ∈ φ, C = literalClauseToParity (c : Multiset (Literal V)) }

theorem clauseSize_literalClauseToParity (C : TClause (Literal V)) :
    clauseSize (parityTermSystem V) (literalClauseToParity C) ≤
      2 * clauseSize (literalTermSystem V) C := by
  induction C using Multiset.induction with
  | empty =>
    rw [clauseSize_eq, clauseSize_eq]
    simp [literalClauseToParity]
  | cons l C ih =>
    rw [clauseSize_eq] at ih ⊢
    simp only [literalClauseToParity, Multiset.map_cons, parityTermSystem, literalToParity,
      Finset.card_singleton, Multiset.sum_cons, clauseSize_literal, Multiset.card_cons] at ih ⊢
    omega

theorem multisetSize_map_literalClauseToParity (M : Multiset (TClause (Literal V))) :
    multisetSize (parityTermSystem V) (M.map literalClauseToParity) ≤
      2 * multisetSize (literalTermSystem V) M := by
  induction M using Multiset.induction with
  | empty => simp
  | cons C M ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, multisetSize_add,
      multisetSize_singleton, multisetSize_add, multisetSize_singleton]
    have hC := clauseSize_literalClauseToParity C
    omega

/-- Lift any `RevRes` derivation into `RevRes(⊕)` with at most a factor-2 size increase. -/
def liftRevResToParity :
    ∀ {L H : Multiset (TClause (Literal V))},
      Derivation (revResRules V) L H →
      Derivation (revResParityRules V) (L.map literalClauseToParity) (H.map literalClauseToParity)
  | _, _, .refl L => .refl (L.map literalClauseToParity)
  | _, _, .step F G K hr hL rest => by
    have hmem : ∀ r, RevResParityRule V r → r ∈ revResParityRules V := fun _ h => h
    have hmap_rule : (F.map literalClauseToParity, G.map literalClauseToParity) ∈
        revResParityRules V := by
      rcases hr with ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩ | ⟨C, v⟩
      · simpa only [map_pair, Multiset.map_singleton, Multiset.map_zero,
          literalClauseToParity, literalToParity, Multiset.map_add] using
          hmem _ (RevResParityRule.weaken (literalClauseToParity C) {v})
      · simpa only [map_pair, Multiset.map_singleton, Multiset.map_zero,
          literalClauseToParity, literalToParity, Multiset.map_add] using
          hmem _ (RevResParityRule.cut (literalClauseToParity C) {v})
      · have hp : ({(v, true), (v, false)} : TClause (Literal V)).map literalToParity =
            {⟨{v}, false⟩, ⟨{v}, true⟩} := by
          rw [map_pair, literalToParity, literalToParity, Multiset.pair_comm]
        simpa only [Multiset.map_singleton, Multiset.map_zero, literalClauseToParity,
          Multiset.map_add, hp] using hmem _ (RevResParityRule.em (literalClauseToParity C) {v})
      · have hp : ({(v, true), (v, false)} : TClause (Literal V)).map literalToParity =
            {⟨{v}, false⟩, ⟨{v}, true⟩} := by
          rw [map_pair, literalToParity, literalToParity, Multiset.pair_comm]
        simpa only [Multiset.map_singleton, Multiset.map_zero, literalClauseToParity,
          Multiset.map_add, hp] using
          hmem _ (RevResParityRule.revEm (literalClauseToParity C) {v})
    exact .step (F.map literalClauseToParity) (G.map literalClauseToParity)
      (K.map literalClauseToParity) hmap_rule
      (by rw [hL, Multiset.map_add])
      ((liftRevResToParity rest).cast (by rw [Multiset.map_add]) rfl)

theorem size_liftRevResToParity_le {L H : Multiset (TClause (Literal V))}
    (d : Derivation (revResRules V) L H) :
    (liftRevResToParity d).size (parityTermSystem V) ≤ 2 * d.size (literalTermSystem V) := by
  have hstep : (liftRevResToParity d).stepSize (parityTermSystem V) ≤
      2 * d.stepSize (literalTermSystem V) := by
    induction d with
    | refl _ => simp [liftRevResToParity]
    | step F G K _ _ _ ih =>
      simp only [liftRevResToParity, Derivation.stepSize_step, Derivation.stepSize_cast]
      have hF := multisetSize_map_literalClauseToParity F
      have hG := multisetSize_map_literalClauseToParity G
      omega
  have hL := multisetSize_map_literalClauseToParity L
  rw [(liftRevResToParity d).size_eq, d.size_eq]
  omega

/-- Disjunction of positive literals over a list of variables. -/
private def posClause (vs : List V) : TClause (Literal V) :=
  (vs.map fun v => (v, true) : Multiset (Literal V))

/-- Multiset of singleton negative clauses `{¬v}` for `v ∈ vs`. -/
private def negSingletons (vs : List V) : Multiset (TClause (Literal V)) :=
  (vs.map fun v => ({(v, false)} : TClause (Literal V)) : Multiset (TClause (Literal V)))

/-- The chain of clauses `(C ∨ v₀ ∨ ... ∨ v_{k-1} ∨ ¬v_k)` produced by iteratively splitting `C`
on the variables in `vs`. -/
private def chainTerms (C : TClause (Literal V)) : List V → Multiset (TClause (Literal V))
  | [] => 0
  | v :: vs => {C + {(v, false)}} + chainTerms (C + {(v, true)}) vs

/-- Iteratively split `{C}` along the variables in `vs` using `vs.length` Reversible Weakening
steps, producing `{C + posClause vs} + chainTerms C vs`. -/
private theorem splitChain (C : TClause (Literal V)) (vs : List V) :
    ∃ d : Derivation (revResRules V) {C} ({C + posClause vs} + chainTerms C vs),
      d.stepSize (literalTermSystem V) ≤ 4 * vs.length * (1 + C.card + vs.length) := by
  induction vs generalizing C with
  | nil =>
    exact ⟨(Derivation.refl {C}).cast rfl (by simp [posClause, chainTerms]),
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le]⟩
  | cons v vs ih =>
    have hwk : ({C}, {C + {(v, true)}, C + {(v, false)}}) ∈ revResRules V := RevResRule.weaken C v
    let step1 : Derivation (revResRules V) {C} ({C + {(v, true)}} + {C + {(v, false)}}) :=
      (Derivation.single _ _ 0 hwk).cast (add_zero _) (by rw [add_zero]; rfl)
    obtain ⟨d_rest, hstep_r⟩ := ih (C + {(v, true)})
    have hpos : C + {(v, true)} + posClause vs = C + posClause (v :: vs) := by
      simp only [posClause, List.map_cons, ← Multiset.coe_singleton, add_assoc]; rfl
    let d_all : Derivation (revResRules V) {C}
        ({C + posClause (v :: vs)} + chainTerms C (v :: vs)) :=
      step1.append ((d_rest.addFrame {C + {(v, false)}}).cast rfl
        (by rw [hpos, chainTerms]; ac_rfl))
    refine ⟨d_all, ?_⟩
    have hs1 : step1.stepSize (literalTermSystem V) ≤ 4 * (1 + C.card + (vs.length + 1)) := by
      simp only [step1, Derivation.stepSize_cast, Derivation.stepSize_single,
        multisetSize_singleton, clauseSize_literal]
      have hpair : multisetSize (literalTermSystem V)
          ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          (1 + (C.card + 1)) + (1 + (C.card + 1)) := by
        rw [show ({C + {(v, true)}, C + {(v, false)}} : Multiset (TClause (Literal V))) =
          {C + {(v, true)}} + {C + {(v, false)}} from rfl, multisetSize_add,
          multisetSize_singleton, multisetSize_singleton, clauseSize_literal, clauseSize_literal,
          Multiset.card_add, Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton]
      rw [hpair]; omega
    have hcardC : (C + {(v, true)}).card = C.card + 1 := by simp
    rw [hcardC] at hstep_r
    have hs2 : d_rest.stepSize (literalTermSystem V) ≤
        4 * vs.length * (1 + C.card + (vs.length + 1)) := by
      have : 1 + (C.card + 1) + vs.length = 1 + C.card + (vs.length + 1) := by omega
      rwa [this] at hstep_r
    have htot : d_all.stepSize (literalTermSystem V) =
        step1.stepSize (literalTermSystem V) + d_rest.stepSize (literalTermSystem V) := by
      simp only [d_all, Derivation.stepSize_append, Derivation.stepSize_cast,
        Derivation.stepSize_addFrame]
    rw [htot, List.length_cons]; nlinarith

/-- Weaken a base multiset `{(v, false) + base}` for each `v ∈ vs` into `chainTerms (C + base) vs`
plus leftover clauses, using `revResWeaken`. -/
private theorem weakenToChain (base : TClause (Literal V)) (C : TClause (Literal V)) (vs : List V) :
    ∃ (rem : Multiset (TClause (Literal V)))
      (d : Derivation (revResRules V)
        ((vs.map fun v => base + {(v, false)}) : Multiset (TClause (Literal V)))
        (chainTerms (C + base) vs + rem)),
      d.stepSize (literalTermSystem V) ≤
        4 * vs.length * (C.card + vs.length) * (1 + base.card + C.card + vs.length + 1) := by
  induction vs generalizing C with
  | nil =>
    have hL : (0 : Multiset (TClause (Literal V))) =
        ((([] : List V).map fun v => base + {(v, false)}) : Multiset (TClause (Literal V))) := rfl
    have hnil : (0 : Multiset (TClause (Literal V))) = chainTerms (C + base) [] + 0 := by
      simp [chainTerms]
    exact ⟨0, (Derivation.refl 0).cast hL hnil,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le]⟩
  | cons v vs ih =>
    obtain ⟨rem₁, d₁, -, hstep₁, -⟩ := revResWeaken (base + {(v, false)}) C
    obtain ⟨rem₂, d₂, hstep₂⟩ := ih (C + {(v, true)})
    have hCeq : base + {(v, false)} + C = C + base + {(v, false)} := by ac_rfl
    have hCeq2 : C + {(v, true)} + base = C + base + {(v, true)} := by ac_rfl
    let d₁' : Derivation (revResRules V) {base + {(v, false)}} ({C + base + {(v, false)}} + rem₁) :=
      d₁.cast rfl (by rw [hCeq])
    have hL : {base + {(v, false)}} +
        ((vs.map fun w => base + {(w, false)}) : Multiset (TClause (Literal V))) =
        (((v :: vs).map fun w => base + {(w, false)}) : Multiset (TClause (Literal V))) := by
      simp only [List.map_cons, Multiset.singleton_add]; rfl
    have hH : ({C + base + {(v, false)}} + rem₁) + (chainTerms (C + {(v, true)} + base) vs + rem₂) =
        chainTerms (C + base) (v :: vs) + (rem₁ + rem₂) := by
      rw [chainTerms, ← hCeq2]; ac_rfl
    let d_all : Derivation (revResRules V)
        (((v :: vs).map fun w => base + {(w, false)}) : Multiset (TClause (Literal V)))
        (chainTerms (C + base) (v :: vs) + (rem₁ + rem₂)) :=
      (d₁'.parallel d₂).cast hL hH
    refine ⟨rem₁ + rem₂, d_all, ?_⟩
    have hcard_b : (base + {(v, false)}).card = base.card + 1 := by simp
    have hcard_C : (C + {(v, true)}).card = C.card + 1 := by simp
    rw [hcard_b] at hstep₁; rw [hcard_C] at hstep₂
    have hs1 : d₁'.stepSize (literalTermSystem V) ≤
        4 * (C.card + (vs.length + 1)) * (1 + base.card + C.card + (vs.length + 1) + 1) := by
      simp only [d₁', Derivation.stepSize_cast]; nlinarith
    have hs2 : d₂.stepSize (literalTermSystem V) ≤
        4 * vs.length * (C.card + (vs.length + 1)) *
          (1 + base.card + C.card + (vs.length + 1) + 1) := by
      have h1 : C.card + 1 + vs.length = C.card + (vs.length + 1) := by omega
      have h2 : 1 + base.card + (C.card + 1) + vs.length + 1 =
          1 + base.card + C.card + (vs.length + 1) + 1 := by omega
      rwa [h1, h2] at hstep₂
    have htot : d_all.stepSize (literalTermSystem V) =
        d₁'.stepSize (literalTermSystem V) + d₂.stepSize (literalTermSystem V) := by
      simp only [d_all, Derivation.stepSize_cast, Derivation.stepSize_parallel]
    rw [htot, List.length_cons]; nlinarith

/-- Part 1 of the `PHP` refutation (one pigeon `i`): from `{pigeonClause n i} + negSingletons vs_i`,
derive `{⊥} + rem` in `RevRes` in `O(n^3)` step size. -/
private theorem phpPigeonStep (n : ℕ) (i : Fin (n + 1)) :
    ∃ (rem : Multiset (TClause (Literal (Fin (n + 1) × Fin n))))
      (d : Derivation (revResRules (Fin (n + 1) × Fin n))
        ({(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))} +
          negSingletons ((List.finRange n).map fun j => (i, j)))
        ({0} + rem)),
      d.stepSize (literalTermSystem (Fin (n + 1) × Fin n)) ≤ 8 * (n + 1) ^ 3 := by
  let vs := (List.finRange n).map fun j : Fin n => (i, j)
  have hvs_len : vs.length = n := by simp [vs]
  have hpig_eq : posClause vs =
      (CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n))) := by
    simp [posClause, vs, CNF.pigeonClause, List.map_map, Function.comp_def]
  obtain ⟨rem, d_w, hstep_w⟩ := weakenToChain (V := Fin (n + 1) × Fin n) 0 0 vs
  obtain ⟨d_sp, hstep_sp⟩ := splitChain (V := Fin (n + 1) × Fin n) 0 vs
  have hneg_eq : (vs.map fun v => (0 : TClause (Literal (Fin (n + 1) × Fin n))) + {(v, false)}) =
      vs.map fun v => ({(v, false)} : TClause (Literal (Fin (n + 1) × Fin n))) := by simp
  let d₁ : Derivation (revResRules (Fin (n + 1) × Fin n))
      ({(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))} + negSingletons vs)
      (({0 + posClause vs} + chainTerms 0 vs) + rem) :=
    (d_w.addFrame {(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))}).cast
      (by rw [hneg_eq, negSingletons]; ac_rfl)
      (by simp only [zero_add, hpig_eq]; ac_rfl)
  let d₂ : Derivation (revResRules (Fin (n + 1) × Fin n))
      (({0 + posClause vs} + chainTerms 0 vs) + rem) ({0} + rem) :=
    (d_sp.reverse (fun _ _ => (revResRules_isReversible _).symm)).addFrame rem
  refine ⟨rem, d₁.append d₂, ?_⟩
  have htot : (d₁.append d₂).stepSize (literalTermSystem _) =
      d_w.stepSize (literalTermSystem _) + d_sp.stepSize (literalTermSystem _) := by
    simp only [d₁, d₂, Derivation.stepSize_append, Derivation.stepSize_cast,
      Derivation.stepSize_addFrame, Derivation.stepSize_reverse]
  rw [htot]
  simp only [Multiset.card_zero, zero_add, hvs_len] at hstep_w hstep_sp
  nlinarith

/-- Prefix of pigeons `< i` in hole `j`. -/
private def prevPigeons (n : ℕ) (j : Fin n) (i : Fin (n + 1)) : List (Fin (n + 1) × Fin n) :=
  ((List.finRange (n + 1)).filter (· < i)).map fun k => (k, j)

/-- Hole clauses `¬p_{k,j} ∨ ¬p_{i,j}` for `k < i` in hole `j`. -/
private def holeClausesBefore (n : ℕ) (j : Fin n) (i : Fin (n + 1)) :
    Multiset (TClause (Literal (Fin (n + 1) × Fin n))) :=
  (((List.finRange (n + 1)).filter (· < i)).map fun k =>
    (CNF.holeClause k i j : Multiset (Literal (Fin (n + 1) × Fin n))) :
      Multiset (TClause (Literal (Fin (n + 1) × Fin n))))

/-- One pigeon-hole reversal: from `{C + {((i, j), false)}} + holeClausesBefore n j i`
(where `C = posClause (prevPigeons n j i)`), derive `{((i, j), false)} + rem` in `O(n^3)` step
size. -/
private theorem phpHolePigeonStep (n : ℕ) (j : Fin n) (i : Fin (n + 1)) :
    ∃ (rem : Multiset (TClause (Literal (Fin (n + 1) × Fin n))))
      (d : Derivation (revResRules (Fin (n + 1) × Fin n))
        ({posClause (prevPigeons n j i) + {((i, j), false)}} + holeClausesBefore n j i)
        ({{((i, j), false)}} + rem)),
      d.stepSize (literalTermSystem (Fin (n + 1) × Fin n)) ≤ 8 * (n + 3) ^ 3 := by
  let prev := prevPigeons n j i
  have hprev_len : prev.length ≤ n + 1 := by
    simp only [prev, prevPigeons, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨rem, d_w, hstep_w⟩ := weakenToChain (V := Fin (n + 1) × Fin n) {((i, j), false)} 0 prev
  obtain ⟨d_sp, hstep_sp⟩ := splitChain (V := Fin (n + 1) × Fin n) {((i, j), false)} prev
  have hholes_eq :
      ((prev.map fun v => ({((i, j), false)} : TClause (Literal (Fin (n + 1) × Fin n))) +
        {(v, false)}) : Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) =
      holeClausesBefore n j i := by
    simp only [prev, prevPigeons, holeClausesBefore, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [CNF.holeClause]
    rw [← Multiset.coe_singleton, ← Multiset.coe_singleton, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])
  let d₁ : Derivation (revResRules (Fin (n + 1) × Fin n))
      ({posClause prev + {((i, j), false)}} + holeClausesBefore n j i)
      (({{((i, j), false)} + posClause prev} + chainTerms {((i, j), false)} prev) + rem) :=
    (d_w.addFrame {posClause prev + {((i, j), false)}}).cast
      (by rw [hholes_eq]; ac_rfl)
      (by rw [zero_add, add_comm (posClause prev) {((i, j), false)}]; ac_rfl)
  let d₂ : Derivation (revResRules (Fin (n + 1) × Fin n))
      (({{((i, j), false)} + posClause prev} + chainTerms {((i, j), false)} prev) + rem)
      ({{((i, j), false)}} + rem) :=
    (d_sp.reverse (fun _ _ => (revResRules_isReversible _).symm)).addFrame rem
  refine ⟨rem, d₁.append d₂, ?_⟩
  have htot : (d₁.append d₂).stepSize (literalTermSystem _) =
      d_w.stepSize (literalTermSystem _) + d_sp.stepSize (literalTermSystem _) := by
    simp only [d₁, d₂, Derivation.stepSize_append, Derivation.stepSize_cast,
      Derivation.stepSize_addFrame, Derivation.stepSize_reverse]
  rw [htot]
  simp only [Multiset.card_zero, Multiset.card_singleton, zero_add] at hstep_w hstep_sp
  have h2 : prev.length * prev.length ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hprev_len hprev_len
  have h3 : prev.length * prev.length * (prev.length + 3) ≤ (n + 1) * (n + 1) * (n + 4) :=
    Nat.mul_le_mul h2 (by omega)
  nlinarith

/-- List equality relating `chainTerms` on `Fin (n + 1)` to `prevPigeons`. -/
private theorem chainTerms_finRange_eq (n : ℕ) (j : Fin n) :
    ∀ (l₁ l₂ : List (Fin (n + 1))),
      l₁ ++ l₂ = List.finRange (n + 1) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, a < b) →
      l₁.Nodup → l₂.Nodup →
      chainTerms (posClause (l₁.map fun k => (k, j))) (l₂.map fun k => (k, j)) =
        (l₂.map fun i => posClause (prevPigeons n j i) + {((i, j), false)} :
          Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) := by
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil => intro _ _ _ _; simp [chainTerms]
  | cons i l₂ ih =>
    intro happ hord hnd1 hnd2
    have hprev_eq : (List.finRange (n + 1)).filter (· < i) = l₁ := by
      rw [← happ, List.filter_append]
      have h1 : l₁.filter (· < i) = l₁ :=
        List.filter_eq_self.mpr fun a ha => decide_eq_true (hord a ha i List.mem_cons_self)
      have h2 : (i :: l₂).filter (· < i) = [] := by
        refine List.filter_eq_nil_iff.mpr fun b hb => ?_
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · have hpair : (List.finRange (n + 1)).Pairwise (· < ·) := List.pairwise_lt_finRange (n + 1)
          rw [← happ, List.pairwise_append] at hpair
          exact le_of_lt ((List.pairwise_cons.mp hpair.2.1).1 b hb')
      rw [h1, h2, List.append_nil]
    have hpos_cons : posClause (l₁.map fun k => (k, j)) + {((i, j), true)} =
        posClause ((l₁ ++ [i]).map fun k => (k, j)) := by
      simp only [posClause, List.map_append, List.map_singleton, ← Multiset.coe_singleton,
        ← Multiset.coe_add]
    have ih_app := ih (l₁ ++ [i]) (by simpa [List.append_assoc] using happ)
      (fun a ha b hb => by
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hord a ha1 b (List.mem_cons_of_mem i hb)
        · rw [List.mem_singleton.mp ha2]
          have hpair : (List.finRange (n + 1)).Pairwise (· < ·) := List.pairwise_lt_finRange (n + 1)
          rw [← happ, List.pairwise_append] at hpair
          exact (List.pairwise_cons.mp hpair.2.1).1 b hb)
      (by
        rw [List.nodup_append]
        exact ⟨hnd1, List.nodup_singleton i, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]
          exact ne_of_lt (hord a ha i List.mem_cons_self)⟩)
      (List.nodup_cons.mp hnd2).2
    rw [List.map_cons, chainTerms, hpos_cons, ih_app, List.map_cons]
    simp only [prevPigeons, hprev_eq]
    rfl

/-- Combine derivations over a list of indices in parallel. -/
private theorem parallelList {α : Type*} {R : RuleSet (Literal V)}
    (L H : α → Multiset (TClause (Literal V)))
    (B : ℕ)
    (f : ∀ a : α, ∃ (rem : Multiset (TClause (Literal V)))
      (d : Derivation R (L a) (H a + rem)), d.stepSize (literalTermSystem V) ≤ B)
    (xs : List α) :
    ∃ (rem : Multiset (TClause (Literal V)))
      (d : Derivation R ((xs.map L).sum) ((xs.map H).sum + rem)),
      d.stepSize (literalTermSystem V) ≤ xs.length * B := by
  induction xs with
  | nil =>
    have hL : (0 : Multiset (TClause (Literal V))) = (List.map L []).sum := by simp
    have hH : (0 : Multiset (TClause (Literal V))) = (List.map H []).sum + 0 := by simp
    exact ⟨0, (Derivation.refl 0).cast hL hH,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le]⟩
  | cons a xs ih =>
    obtain ⟨rem₁, d₁, h₁⟩ := f a
    obtain ⟨rem₂, d₂, h₂⟩ := ih
    have hL : L a + (xs.map L).sum = ((a :: xs).map L).sum := by simp
    have hH : (H a + rem₁) + ((xs.map H).sum + rem₂) =
        ((a :: xs).map H).sum + (rem₁ + rem₂) := by
      simp only [List.map_cons, List.sum_cons]; ac_rfl
    let d_all : Derivation R (((a :: xs).map L).sum) (((a :: xs).map H).sum + (rem₁ + rem₂)) :=
      (d₁.parallel d₂).cast hL hH
    refine ⟨rem₁ + rem₂, d_all, ?_⟩
    have htot : d_all.stepSize (literalTermSystem V) =
        d₁.stepSize (literalTermSystem V) + d₂.stepSize (literalTermSystem V) := by
      simp only [d_all, Derivation.stepSize_cast, Derivation.stepSize_parallel]
    rw [htot, List.length_cons, Nat.succ_mul]
    omega

/-- Part 2 of the `PHP` refutation (one hole `j`): from `{⊥} + holeClauses_j`, derive
`negSingletons (pigeons in hole j) + rem` in `O(n^4)` step size. -/
private theorem phpHoleStep (n : ℕ) (j : Fin n) :
    ∃ (rem : Multiset (TClause (Literal (Fin (n + 1) × Fin n))))
      (d : Derivation (revResRules (Fin (n + 1) × Fin n))
        ({0} + ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum)
        (negSingletons ((List.finRange (n + 1)).map fun i => (i, j)) + rem)),
      d.stepSize (literalTermSystem (Fin (n + 1) × Fin n)) ≤ 12 * (n + 3) ^ 4 := by
  let hs := (List.finRange (n + 1)).map fun i : Fin (n + 1) => (i, j)
  obtain ⟨d_sp, hstep_sp⟩ := splitChain (V := Fin (n + 1) × Fin n) 0 hs
  have hchain : chainTerms (0 : TClause (Literal (Fin (n + 1) × Fin n))) hs =
      ((List.finRange (n + 1)).map fun i =>
        ({posClause (prevPigeons n j i) + {((i, j), false)}} :
          Multiset (TClause (Literal (Fin (n + 1) × Fin n))))).sum := by
    have h0 := chainTerms_finRange_eq n j [] (List.finRange (n + 1)) rfl (by simp)
      List.nodup_nil (List.nodup_finRange (n + 1))
    simp only [List.map_nil, posClause, Multiset.coe_nil] at h0
    change chainTerms 0 hs = _
    rw [show hs = (List.finRange (n + 1)).map (fun k => (k, j)) from rfl, h0]
    clear h0
    induction (List.finRange (n + 1)) with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; rfl
  obtain ⟨rem₂, d_par, hstep_par⟩ := parallelList
    (L := fun i : Fin (n + 1) =>
      {posClause (prevPigeons n j i) + {((i, j), false)}} + holeClausesBefore n j i)
    (H := fun i : Fin (n + 1) => ({{((i, j), false)}} : Multiset (TClause (Literal _))))
    (8 * (n + 3) ^ 3) (fun i => phpHolePigeonStep n j i) (List.finRange (n + 1))
  have hsum_add :
      ((List.finRange (n + 1)).map fun i =>
        ({posClause (prevPigeons n j i) + {((i, j), false)}} : Multiset (TClause (Literal _))) +
          holeClausesBefore n j i).sum =
      ((List.finRange (n + 1)).map fun i =>
        ({posClause (prevPigeons n j i) + {((i, j), false)}} : Multiset (TClause (Literal _)))).sum
        + ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum := by
    induction (List.finRange (n + 1)) with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl
  have hneg_sum :
      ((List.finRange (n + 1)).map fun i =>
        ({{((i, j), false)}} : Multiset (TClause (Literal (Fin (n + 1) × Fin n))))).sum =
      negSingletons hs := by
    simp only [hs, negSingletons, List.map_map, Function.comp_def]
    induction (List.finRange (n + 1)) with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  let d₁ : Derivation (revResRules (Fin (n + 1) × Fin n))
      ({0} + ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum)
      (((List.finRange (n + 1)).map fun i =>
          {posClause (prevPigeons n j i) + {((i, j), false)}} + holeClausesBefore n j i).sum +
        {posClause hs}) :=
    (d_sp.addFrame ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum).cast rfl (by
      rw [zero_add, hchain, hsum_add]; ac_rfl)
  let d₂ : Derivation (revResRules (Fin (n + 1) × Fin n))
      (((List.finRange (n + 1)).map fun i =>
          {posClause (prevPigeons n j i) + {((i, j), false)}} + holeClausesBefore n j i).sum +
        {posClause hs})
      (negSingletons hs + ({posClause hs} + rem₂)) :=
    (d_par.addFrame {posClause hs}).cast rfl (by rw [hneg_sum]; ac_rfl)
  refine ⟨{posClause hs} + rem₂, d₁.append d₂, ?_⟩
  have htot : (d₁.append d₂).stepSize (literalTermSystem _) =
      d_sp.stepSize (literalTermSystem _) + d_par.stepSize (literalTermSystem _) := by
    simp only [d₁, d₂, Derivation.stepSize_append, Derivation.stepSize_cast,
      Derivation.stepSize_addFrame]
  rw [htot]
  have hlen : hs.length = n + 1 := by simp [hs]
  have hfinlen : (List.finRange (n + 1)).length = n + 1 := List.length_finRange
  simp only [Multiset.card_zero, hlen] at hstep_sp
  rw [hfinlen] at hstep_par
  nlinarith

/-- Swap double sum of `negSingletons` over pigeons and holes. -/
private theorem sum_negSingletons_swap (n : ℕ) :
    ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
      negSingletons ((List.finRange n).map fun j : Fin n => (i, j))).sum =
    ((List.finRange n).map fun j : Fin n =>
      negSingletons ((List.finRange (n + 1)).map fun i : Fin (n + 1) => (i, j))).sum := by
  have hL : ∀ (l₁ : List (Fin (n + 1))) (l₂ : List (Fin n)),
      (l₁.map fun i => negSingletons (l₂.map fun j => (i, j))).sum =
      (l₂.map fun j => negSingletons (l₁.map fun i => (i, j))).sum := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂
      induction l₂ with
      | nil => simp
      | cons j l₂ _ => simp [negSingletons]
    | cons i l₁ ih =>
      intro l₂
      simp only [List.map_cons, List.sum_cons, ih l₂]
      clear ih
      induction l₂ with
      | nil => simp [negSingletons]
      | cons j l₂ ih2 =>
        simp only [List.map_cons, List.sum_cons, negSingletons, List.map_map,
          Function.comp_def] at ih2 ⊢
        have h1 : (((({((i, j), false)} : TClause (Literal (Fin (n + 1) × Fin n))) ::
            l₂.map fun j' => ({((i, j'), false)} : TClause (Literal (Fin (n + 1) × Fin n)))) :
            List (TClause (Literal (Fin (n + 1) × Fin n)))) :
            Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) =
          {{((i, j), false)}} + ((l₂.map fun j' =>
            ({((i, j'), false)} : TClause (Literal (Fin (n + 1) × Fin n)))) :
            Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) := rfl
        have h2 : (((({((i, j), false)} : TClause (Literal (Fin (n + 1) × Fin n))) ::
            l₁.map fun i' => ({((i', j), false)} : TClause (Literal (Fin (n + 1) × Fin n)))) :
            List (TClause (Literal (Fin (n + 1) × Fin n)))) :
            Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) =
          {{((i, j), false)}} + ((l₁.map fun i' =>
            ({((i', j), false)} : TClause (Literal (Fin (n + 1) × Fin n)))) :
            Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) := rfl
        rw [h1, h2, ← ih2]
        ac_rfl
  exact hL (List.finRange (n + 1)) (List.finRange n)

/-- **Polynomial-size `CatRevRes` refutation of the Pigeonhole Principle `PHP_{n}^{n+1}`**:
Using catalyst `n • {⊥}`, `PHP_{n}^{n+1}` (`Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`) has an
explicit catalytic `RevRes` refutation of size at most `30 * (n + 3) ^ 5`. -/
theorem catRevRes_pigeonhole_polySize (n : ℕ) :
    ∃ π : CatRefutation (revResRules (Fin (n + 1) × Fin n))
      (cnfToFormula (CNF.pigeonhole (n + 1) n)),
      π.size (literalTermSystem (Fin (n + 1) × Fin n)) ≤ 30 * (n + 3) ^ 5 := by
  let pigInit := ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
    ({(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))} :
      Multiset (TClause (Literal (Fin (n + 1) × Fin n))))).sum
  let holeInit := ((List.finRange n).map fun j : Fin n =>
    ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum).sum
  let negAll := ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
    negSingletons ((List.finRange n).map fun j : Fin n => (i, j))).sum
  obtain ⟨remP, d_pigs, hstep_pigs⟩ := parallelList
    (L := fun i : Fin (n + 1) =>
      {(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))} +
      negSingletons ((List.finRange n).map fun j => (i, j)))
    (H := fun _ : Fin (n + 1) => ({0} : Multiset (TClause (Literal (Fin (n + 1) × Fin n)))))
    (8 * (n + 1) ^ 3) (fun i => phpPigeonStep n i) (List.finRange (n + 1))
  obtain ⟨remH, d_holes, hstep_holes⟩ := parallelList
    (L := fun j : Fin n =>
      ({0} : Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) +
      ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum)
    (H := fun j : Fin n => negSingletons ((List.finRange (n + 1)).map fun i => (i, j)))
    (12 * (n + 3) ^ 4) (fun j => phpHoleStep n j) (List.finRange n)
  have hsum_split : ∀ {α : Type} (l : List α)
      (f g : α → Multiset (TClause (Literal (Fin (n + 1) × Fin n)))),
      (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl
  have hsum_const : ∀ {α : Type} (l : List α)
      (M : Multiset (TClause (Literal (Fin (n + 1) × Fin n)))),
      (l.map fun _ => M).sum = l.length • M := by
    intro α l M; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, succ_nsmul]; ac_rfl
  have hpig_L :
      ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
        ({(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))} : Multiset _) +
        negSingletons ((List.finRange n).map fun j => (i, j))).sum = pigInit + negAll :=
    hsum_split (List.finRange (n + 1))
      (fun i => {(CNF.pigeonClause n i : Multiset (Literal (Fin (n + 1) × Fin n)))})
      (fun i => negSingletons ((List.finRange n).map fun j => (i, j)))
  have hpig_H :
      ((List.finRange (n + 1)).map fun _ : Fin (n + 1) =>
        ({0} : Multiset (TClause (Literal (Fin (n + 1) × Fin n))))).sum =
      n • {0} + {0} := by
    rw [hsum_const, List.length_finRange, succ_nsmul]
  have hhole_L :
      ((List.finRange n).map fun j : Fin n =>
        ({0} : Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) +
        ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum).sum =
      n • {0} + holeInit := by
    rw [hsum_split, hsum_const, List.length_finRange]
  have hhole_H :
      ((List.finRange n).map fun j : Fin n =>
        negSingletons ((List.finRange (n + 1)).map fun i => (i, j))).sum = negAll :=
    (sum_negSingletons_swap n).symm
  let phaseH : Derivation (revResRules (Fin (n + 1) × Fin n))
      (n • {0} + (pigInit + holeInit)) (pigInit + negAll + remH) :=
    (d_holes.addFrame pigInit).cast (by rw [hhole_L]; ac_rfl) (by rw [hhole_H]; ac_rfl)
  let phaseP : Derivation (revResRules (Fin (n + 1) × Fin n))
      (pigInit + negAll + remH) (n • {0} + {0} + (remP + remH)) :=
    (d_pigs.addFrame remH).cast (by rw [hpig_L]) (by rw [hpig_H]; ac_rfl)
  let d_all := phaseH.append phaseP
  have hinit_mem : ∀ C ∈ pigInit + holeInit, C ∈ cnfToFormula (CNF.pigeonhole (n + 1) n) := by
    intro C hC
    have hmem_sum : ∀ {α : Type} (l : List α)
        (f : α → Multiset (TClause (Literal (Fin (n + 1) × Fin n)))),
        C ∈ (l.map f).sum → ∃ a ∈ l, C ∈ f a := by
      intro α l f; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
        rintro (h1 | h2)
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨b, hb, hC'⟩ := ih h2; exact ⟨b, List.mem_cons_of_mem a hb, hC'⟩
    rcases Multiset.mem_add.mp hC with hP | hH
    · dsimp only [pigInit] at hP
      obtain ⟨i, _, hCi⟩ := hmem_sum _ _ hP
      rw [Multiset.mem_singleton.mp hCi]
      exact ⟨CNF.pigeonClause n i, CNF.mem_pigeonhole.mpr (.inl ⟨i, rfl⟩), rfl⟩
    · dsimp only [holeInit] at hH
      obtain ⟨j, _, hCj⟩ := hmem_sum _ _ hH
      obtain ⟨i, _, hCij⟩ := hmem_sum _ _ hCj
      simp only [holeClausesBefore, Multiset.mem_coe, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hCij
      obtain ⟨k, hki, rfl⟩ := hCij
      exact ⟨CNF.holeClause k i j, CNF.mem_pigeonhole.mpr (.inr ⟨k, i, j, hki, rfl⟩), rfl⟩
  refine ⟨{ catalyst := n • {0}
            init := pigInit + holeInit
            extra := remP + remH
            init_mem := hinit_mem
            deriv := d_all }, ?_⟩
  -- Bound initial size + step sizes
  have hsum_size : ∀ {α : Type} (l : List α)
      (f : α → Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) (B : ℕ),
      (∀ a ∈ l, multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) (f a) ≤ B) →
      multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) (l.map f).sum ≤ l.length * B := by
    intro α l f B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, multisetSize_add, List.length_cons, Nat.succ_mul]
      have ha := hB a List.mem_cons_self
      have hl := ih fun b hb => hB b (List.mem_cons_of_mem a hb)
      omega
  have hpig_sz : multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) pigInit ≤
      (n + 1) * (1 + n) := by
    have h1 := hsum_size (List.finRange (n + 1))
      (fun i : Fin (n + 1) =>
        ({(CNF.pigeonClause n i : TClause (Literal (Fin (n + 1) × Fin n)))} : Multiset _))
      (1 + n) (fun i _ => by
        rw [multisetSize_singleton, clauseSize_literal, Multiset.coe_card, CNF.length_pigeonClause])
    simpa only [pigInit, List.length_finRange] using h1
  have hhole_before_sz : ∀ (j : Fin n) (i : Fin (n + 1)),
      multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) (holeClausesBefore n j i) ≤
        3 * (n + 1) := by
    intro j i
    have hlen : ((List.finRange (n + 1)).filter (· < i)).length ≤ n + 1 :=
      (List.length_filter_le _ _).trans (by simp)
    have hcard : ∀ l : List (Fin (n + 1)),
        multisetSize (literalTermSystem (Fin (n + 1) × Fin n))
          (↑(l.map fun k => (CNF.holeClause k i j : TClause (Literal (Fin (n + 1) × Fin n)))) :
            Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) = 3 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih =>
        have hcons :
            (↑((CNF.holeClause k i j : TClause (Literal (Fin (n + 1) × Fin n))) ::
              l.map fun k' => (CNF.holeClause k' i j : TClause (Literal (Fin (n + 1) × Fin n)))) :
              Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) =
            {(CNF.holeClause k i j : TClause (Literal (Fin (n + 1) × Fin n)))} +
            (↑(l.map fun k' => (CNF.holeClause k' i j : TClause (Literal (Fin (n + 1) × Fin n)))) :
              Multiset (TClause (Literal (Fin (n + 1) × Fin n)))) := rfl
        rw [List.map_cons, hcons, multisetSize_add, multisetSize_singleton, ih,
          clauseSize_literal, Multiset.coe_card, CNF.length_holeClause, List.length_cons]
        omega
    rw [holeClausesBefore, hcard]
    omega
  have hhole_sz : multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) holeInit ≤
      n * ((n + 1) * (3 * (n + 1))) := by
    have hinner : ∀ j : Fin n,
        multisetSize (literalTermSystem (Fin (n + 1) × Fin n))
          (((List.finRange (n + 1)).map (holeClausesBefore n j)).sum) ≤
          (n + 1) * (3 * (n + 1)) := fun j => by
      have h1 := hsum_size (List.finRange (n + 1)) (holeClausesBefore n j) (3 * (n + 1))
        (fun i _ => hhole_before_sz j i)
      simpa only [List.length_finRange] using h1
    have h2 := hsum_size (List.finRange n)
      (fun j : Fin n => ((List.finRange (n + 1)).map (holeClausesBefore n j)).sum)
      ((n + 1) * (3 * (n + 1))) (fun j _ => hinner j)
    simpa only [holeInit, List.length_finRange] using h2
  have hcat_sz : multisetSize (literalTermSystem (Fin (n + 1) × Fin n)) (n • {0}) = n := by
    simp
  have hstep_all : d_all.stepSize (literalTermSystem _) =
      d_holes.stepSize (literalTermSystem _) + d_pigs.stepSize (literalTermSystem _) := by
    simp only [d_all, phaseH, phaseP, Derivation.stepSize_append, Derivation.stepSize_cast,
      Derivation.stepSize_addFrame]
  rw [CatRefutation.size_eq, d_all.size_eq]
  simp only [multisetSize_add, hcat_sz, hstep_all]
  rw [List.length_finRange] at hstep_pigs hstep_holes
  nlinarith

/-- **Polynomial-size `u-wRes(⊕)` refutation of `PHP_{n}^{n+1}`**:
Lifting the explicit `CatRevRes` refutation into `RevRes(⊕)` and applying Lemma 34 yields an
explicit `u-wRes(⊕)` refutation of `PHP_{n}^{n+1}` of size at most `420 * (n + 3) ^ 5`. -/
theorem uwResParity_pigeonhole_polySize (n : ℕ) :
    ∃ π : WeightedRefutation (revResParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n)),
      π.size (parityTermSystem (Fin (n + 1) × Fin n)) ≤ 420 * (n + 3) ^ 5 := by
  obtain ⟨π_cat, hsz⟩ := catRevRes_pigeonhole_polySize n
  let π_par : CatRefutation (revResParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n)) :=
    { catalyst := π_cat.catalyst.map literalClauseToParity
      init := π_cat.init.map literalClauseToParity
      extra := π_cat.extra.map literalClauseToParity
      init_mem := fun C hC => by
        obtain ⟨C₀, hC₀, rfl⟩ := Multiset.mem_map.mp hC
        obtain ⟨c, hc, rfl⟩ := π_cat.init_mem C₀ hC₀
        exact ⟨c, hc, rfl⟩
      deriv := (liftRevResToParity π_cat.deriv).cast
        (by rw [Multiset.map_add])
        (by simp [Multiset.map_add, literalClauseToParity]) }
  have hpar_sz : π_par.size (parityTermSystem _) ≤ 60 * (n + 3) ^ 5 := by
    have h1 := size_liftRevResToParity_le π_cat.deriv
    have h2 : π_par.size (parityTermSystem _) =
        (liftRevResToParity π_cat.deriv).size (parityTermSystem _) := by
      simp only [π_par, CatRefutation.size_eq, Derivation.size_cast]
    rw [h2]
    rw [CatRefutation.size_eq] at hsz
    exact h1.trans (by omega)
  obtain ⟨π_uw, huw_sz, -⟩ := lemma34_cat_to_weighted (ts := parityTermSystem _) π_par
  exact ⟨π_uw, huw_sz.trans (by omega)⟩

/-- **Corollary 27 (and Corollary 2 — intended direction `Res(⊕) → RevRes(⊕)`)**:
If `PHP_{n}^{n+1}` has a `Res(⊕)` refutation of size at most `S`, then `PHP_{n}^{n+1}` has a
`RevRes(⊕)` refutation of size polynomial in `S` and `n` (specifically bounded by
`(intersectionPoly p).eval (2 * max S (420 * (n + 3) ^ 5))`). Consequently, superpolynomial lower
bounds for `PHP_{n}^{n+1}` in `RevRes(⊕)` imply superpolynomial lower bounds in `Res(⊕)`. -/
theorem corollary27_php_resParity_to_revResParity {n S : ℕ}
    (π_res : Refutation (resParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n)))
    (hS : π_res.size (parityTermSystem (Fin (n + 1) × Fin n)) ≤ S) :
    ∃ π_rev : Refutation (revResParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n)),
      π_rev.size (parityTermSystem (Fin (n + 1) × Fin n)) ≤
        (intersectionPoly
          (revResParityRules_admitsEfficientWeakening (Fin (n + 1) × Fin n)).poly).eval
            (2 * max S (420 * (n + 3) ^ 5)) := by
  obtain ⟨π_uw, huw_sz⟩ := uwResParity_pigeonhole_polySize n
  let M := max S (420 * (n + 3) ^ 5)
  let W := max (π_res.width (parityTermSystem _)) (π_uw.width (parityTermSystem _))
  obtain ⟨π_rev, hrev_sz, -⟩ :=
    (theorem26_revResParity_intersection (S := M) (w := W)).1 π_res π_uw
      (hS.trans (le_max_left _ _)) (huw_sz.trans (le_max_right _ _))
      (le_max_left _ _) (le_max_right _ _)
  exact ⟨π_rev, hrev_sz⟩

/-- **Corollary 27 (literal converse direction `RevRes(⊕) → Res(⊕)`)**:
Any `RevRes(⊕)` refutation of `PHP_{n}^{n+1}` of size `S` is directly a `Res(⊕)` refutation of
exact size `S`. -/
theorem corollary27_php_revResParity_to_resParity {n : ℕ}
    (π_rev : Refutation (revResParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n))) :
    ∃ π_res : Refutation (resParityRules (Fin (n + 1) × Fin n))
      (cnfToParityFormula (CNF.pigeonhole (n + 1) n)),
      π_res.size (parityTermSystem (Fin (n + 1) × Fin n)) =
        π_rev.size (parityTermSystem (Fin (n + 1) × Fin n)) := by
  obtain ⟨π_res, _, hs, -, -, -⟩ :=
    (theorem26_revResParity_intersection (S := 0) (w := 0)).2 π_rev
  exact ⟨π_res, hs⟩

end RevResParity

end Papers.lipics_itcs_2026_8
