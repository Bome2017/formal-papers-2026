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

public import Papers.lipics_itcs_2026_8.ResolutionSystems
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Blackboard Proof Systems and Section 5.2–5.3 Intersection Theorems

This module formalizes the modular blackboard proof systems `RevResT_{R_q}`, `RevResT_{R_q^-}`,
and `RevResT_{R_2^Copy}` from Section 5 of the source paper, proves their soundness modulo `q`
(resp. modulo `2`), proves both intersection theorems:

* **Section 5.2**: `RevResT_{R_q^-} ≡ RevResT_{R_q} ⋏ RevRes` (for every `q ≥ 2`), with explicit
  polynomial size `O(q · S^3)` and width `≤ w`.
* **Section 5.3**: `RevResT_{R_2^Copy} ≡ RevResT_{R_2} ⋏ Res`, with explicit polynomial size
  `O(S^2)` and width `≤ w`.

and provides a concrete non-vacuity witness on the unsatisfiable pigeonhole formula `PHP_1^2`.

## Main definitions

* `Papers.lipics_itcs_2026_8.rqRules`, `rqMinusRules`, `r2CopyRules`: rule sets `R_q`, `R_q^-`,
  and `R_2^Copy`.
* `Papers.lipics_itcs_2026_8.ModQTermRefutation`: blackboard refutation with terminals ending in
  `c • {⊥} + terminals` with `1 ≤ c < q`.

## Main results

* `Papers.lipics_itcs_2026_8.ModQTermRefutation.not_satisfiable_rq`: soundness of
  `RevResT_{R_q}` (and hence `RevResT_{R_q^-}`).
* `Papers.lipics_itcs_2026_8.ModQTermRefutation.not_satisfiable_r2Copy`: soundness of
  `RevResT_{R_2^Copy}`.
* `Papers.lipics_itcs_2026_8.section5_rqMinus_intersection`: p-equivalence of
  `RevResT_{R_q^-}` and `RevResT_{R_q} ⋏ RevRes`.
* `Papers.lipics_itcs_2026_8.section5_r2Copy_intersection`: p-equivalence of
  `RevResT_{R_2^Copy}` and `RevResT_{R_2} ⋏ Res`.
* `Papers.lipics_itcs_2026_8.nonvacuity_otherIntersections_php`: concrete witnesses on `PHP_1^2`.
-/

public section

namespace Papers.lipics_itcs_2026_8

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Rule sets `R_q`, `R_q^-`, and `R_2^Copy` (Section 5) -/

/-- The inference rules `R_q = RevRes ∪ {F_q-Elim, F_q-Intro}` (Section 5). -/
inductive RqRule (V : Type*) (q : ℕ) : Rule (Literal V) → Prop
  /-- Any rule of `RevRes`. -/
  | base (r : Rule (Literal V)) (hr : r ∈ revResRules V) : RqRule V q r
  /-- `F_q-Elim`: remove `q` copies of any clause `C`. -/
  | fqElim (C : TClause (Literal V)) : RqRule V q (q • {C}, 0)
  /-- `F_q-Intro`: introduce `q` copies of any clause `C`. -/
  | fqIntro (C : TClause (Literal V)) : RqRule V q (0, q • {C})

/-- The inference rules `R_q^- = RevRes ∪ {F_q-Elim}` (Section 5). -/
inductive RqMinusRule (V : Type*) (q : ℕ) : Rule (Literal V) → Prop
  /-- Any rule of `RevRes`. -/
  | base (r : Rule (Literal V)) (hr : r ∈ revResRules V) : RqMinusRule V q r
  /-- `F_q-Elim`: remove `q` copies of any clause `C`. -/
  | fqElim (C : TClause (Literal V)) : RqMinusRule V q (q • {C}, 0)

/-- The inference rules `R_2^Copy = RevRes ∪ {F_2-Elim, F_2-Copy}` (Section 5). -/
inductive R2CopyRule (V : Type*) : Rule (Literal V) → Prop
  /-- Any rule of `RevRes`. -/
  | base (r : Rule (Literal V)) (hr : r ∈ revResRules V) : R2CopyRule V r
  /-- `F_2-Elim`: remove `2` copies of any clause `C`. -/
  | f2Elim (C : TClause (Literal V)) : R2CopyRule V (2 • {C}, 0)
  /-- `F_2-Copy`: replace `1` copy of `C` with `3` copies of `C`. -/
  | f2Copy (C : TClause (Literal V)) : R2CopyRule V ({C}, 3 • {C})

/-- Rule set `R_q`. -/
def rqRules (V : Type*) (q : ℕ) : RuleSet (Literal V) := { r | RqRule V q r }

/-- Rule set `R_q^-`. -/
def rqMinusRules (V : Type*) (q : ℕ) : RuleSet (Literal V) := { r | RqMinusRule V q r }

/-- Rule set `R_2^Copy`. -/
def r2CopyRules (V : Type*) : RuleSet (Literal V) := { r | R2CopyRule V r }

theorem revResRules_subset_rqMinusRules (V : Type*) (q : ℕ) :
    revResRules V ⊆ rqMinusRules V q :=
  fun r hr => RqMinusRule.base r hr

theorem rqMinusRules_subset_rqRules (V : Type*) (q : ℕ) :
    rqMinusRules V q ⊆ rqRules V q := by
  intro r hr
  rcases hr with ⟨r, hr⟩ | ⟨C⟩
  · exact RqRule.base r hr
  · exact RqRule.fqElim C

theorem revResRules_subset_r2CopyRules (V : Type*) :
    revResRules V ⊆ r2CopyRules V :=
  fun r hr => R2CopyRule.base r hr

/-! ### Modular blackboard refutations with terminals and soundness -/

/-- A modular blackboard refutation with terminals (`RevResT_R` modulo `q`): starts from a multiset
of clauses from `φ` and derives `c • {⊥} + terminals`, where `1 ≤ c < q` and every clause in
`terminals` is a `RevRes`-weakening of a clause in `φ`. For `q = 2`, `1 ≤ c < 2` forces `c = 1`. -/
structure ModQTermRefutation (R : RuleSet (Literal V)) (q : ℕ) (φ : Formula (Literal V)) where
  /-- Initial multiset of clauses from `φ`. -/
  init : Multiset (TClause (Literal V))
  /-- Multiplicity `c` of `⊥` in the final state (`1 ≤ c < q`). -/
  c : ℕ
  /-- Lower bound `1 ≤ c`. -/
  hc_pos : 1 ≤ c
  /-- Upper bound `c < q`. -/
  hc_lt : c < q
  /-- Terminal clauses (`RevRes`-weakenings of clauses in `φ`). -/
  terminals : Multiset (TClause (Literal V))
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Every terminal clause is a `RevRes`-weakening of some clause in `φ`. -/
  terminals_weak : ∀ C ∈ terminals, IsWeakeningOfFormula (revResRules V) φ C
  /-- The underlying derivation. -/
  deriv : Derivation R init (c • {0} + terminals)

/-- Size of a `ModQTermRefutation`. -/
def ModQTermRefutation.size {R : RuleSet (Literal V)} {q : ℕ} {φ : Formula (Literal V)}
    (π : ModQTermRefutation R q φ) : ℕ :=
  π.deriv.size (literalTermSystem V)

/-- Width of a `ModQTermRefutation`. -/
def ModQTermRefutation.width {R : RuleSet (Literal V)} {q : ℕ} {φ : Formula (Literal V)}
    (π : ModQTermRefutation R q φ) : ℕ :=
  π.deriv.width (literalTermSystem V)

theorem ModQTermRefutation.size_eq {R : RuleSet (Literal V)} {q : ℕ} {φ : Formula (Literal V)}
    (π : ModQTermRefutation R q φ) : π.size = π.deriv.size (literalTermSystem V) := by rfl

theorem ModQTermRefutation.width_eq {R : RuleSet (Literal V)} {q : ℕ} {φ : Formula (Literal V)}
    (π : ModQTermRefutation R q φ) : π.width = π.deriv.width (literalTermSystem V) := by rfl

private theorem falsifiedCount_modEq_of_derivation {R : RuleSet (Literal V)} {q : ℕ}
    (hmod : ∀ r ∈ R, ∀ σ,
      falsifiedCount (literalTermSystem V) σ r.1 ≡
      falsifiedCount (literalTermSystem V) σ r.2 [MOD q])
    {L H : Multiset (TClause (Literal V))} (d : Derivation R L H) (σ : V → Bool) :
    falsifiedCount (literalTermSystem V) σ L ≡
    falsifiedCount (literalTermSystem V) σ H [MOD q] := by
  induction d with
  | refl _ => rfl
  | step F G K hr hL rest ih =>
    rw [hL]
    have hstep := (hmod (F, G) hr σ).add_right (falsifiedCount (literalTermSystem V) σ K)
    dsimp only at hstep
    rw [← falsifiedCount_add, ← falsifiedCount_add] at hstep
    exact hstep.trans ih

private theorem falsifiedCount_eq_zero_of_all_eval (σ : V → Bool)
    (M : Multiset (TClause (Literal V)))
    (hM : ∀ C ∈ M, clauseEval (literalTermSystem V) σ C) :
    falsifiedCount (literalTermSystem V) σ M = 0 := by
  induction M using Multiset.induction with
  | empty => exact falsifiedCount_zero _ _
  | cons C M ih =>
    rw [← Multiset.singleton_add, falsifiedCount_add,
      falsifiedCount_singleton_of_eval _ (hM C (Multiset.mem_cons_self C M)), zero_add]
    exact ih fun D hD => hM D (Multiset.mem_cons_of_mem hD)

private theorem clauseEval_of_revResWeakening {φ : Formula (Literal V)} {σ : V → Bool}
    (hσ : FormulaSatisfied (literalTermSystem V) φ σ) {C : TClause (Literal V)}
    (hw : IsWeakeningOfFormula (revResRules V) φ C) :
    clauseEval (literalTermSystem V) σ C := by
  rw [isWeakeningOfFormula_iff] at hw
  obtain ⟨A, hA, hwk⟩ := hw
  rw [formulaSatisfied_iff] at hσ
  exact hwk.sound (fun r hr => (revResRules_stronglySound r hr).isSound) (hσ A hA)

/-- Soundness of `RevResT_R` modulo `q` whenever every rule in `R` preserves the count of
falsified clauses modulo `q`. -/
theorem ModQTermRefutation.not_satisfiable_of_modEq {R : RuleSet (Literal V)} {q : ℕ}
    {φ : Formula (Literal V)}
    (hmod : ∀ r ∈ R, ∀ σ,
      falsifiedCount (literalTermSystem V) σ r.1 ≡
      falsifiedCount (literalTermSystem V) σ r.2 [MOD q])
    (π : ModQTermRefutation R q φ) :
    ¬ FormulaSatisfiable (literalTermSystem V) φ := by
  intro hsat
  rw [formulaSatisfiable_iff] at hsat
  obtain ⟨σ, hσ⟩ := hsat
  have hsat' : FormulaSatisfied (literalTermSystem V) φ σ := (formulaSatisfied_iff ..).mpr hσ
  have hinit : falsifiedCount (literalTermSystem V) σ π.init = 0 :=
    falsifiedCount_eq_zero_of_all_eval σ π.init fun C hC => hσ C (π.init_mem C hC)
  have hterm : falsifiedCount (literalTermSystem V) σ π.terminals = 0 :=
    falsifiedCount_eq_zero_of_all_eval σ π.terminals fun C hC =>
      clauseEval_of_revResWeakening hsat' (π.terminals_weak C hC)
  have hbot : falsifiedCount (literalTermSystem V) σ ({0} : Multiset (TClause (Literal V))) = 1 :=
    falsifiedCount_singleton_of_not_eval _ (by simp [clauseEval_zero])
  have hmod_deriv := falsifiedCount_modEq_of_derivation hmod π.deriv σ
  rw [hinit, falsifiedCount_add, falsifiedCount_nsmul, hbot, mul_one, hterm, add_zero] at hmod_deriv
  have hdiv : q ∣ π.c := (Nat.modEq_zero_iff_dvd).mp hmod_deriv.symm
  have hge : q ≤ π.c := Nat.le_of_dvd (by have := π.hc_pos; omega) hdiv
  have := π.hc_lt
  omega

/-- Every rule in `R_q` preserves the falsified-clause count modulo `q`. -/
theorem rqRules_falsifiedCount_modEq (q : ℕ) :
    ∀ r ∈ rqRules V q, ∀ σ,
      falsifiedCount (literalTermSystem V) σ r.1 ≡
      falsifiedCount (literalTermSystem V) σ r.2 [MOD q] := by
  intro r hr σ
  rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
  · rw [(revResRules_stronglySound r hr).eq σ]
  · rw [falsifiedCount_nsmul, falsifiedCount_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q _)
  · rw [falsifiedCount_nsmul, falsifiedCount_zero]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q _)).symm

/-- Every rule in `R_2^Copy` preserves the falsified-clause count modulo `2`. -/
theorem r2CopyRules_falsifiedCount_modEq :
    ∀ r ∈ r2CopyRules V, ∀ σ,
      falsifiedCount (literalTermSystem V) σ r.1 ≡
      falsifiedCount (literalTermSystem V) σ r.2 [MOD 2] := by
  intro r hr σ
  rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
  · rw [(revResRules_stronglySound r hr).eq σ]
  · rw [falsifiedCount_nsmul, falsifiedCount_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _)
  · rw [falsifiedCount_nsmul]
    change falsifiedCount (literalTermSystem V) σ {C} % 2 =
      (3 * falsifiedCount (literalTermSystem V) σ {C}) % 2
    omega

/-- Soundness of `RevResT_{R_q}` (and hence `RevResT_{R_q^-}`). -/
theorem ModQTermRefutation.not_satisfiable_rq {q : ℕ} {φ : Formula (Literal V)}
    (π : ModQTermRefutation (rqRules V q) q φ) :
    ¬ FormulaSatisfiable (literalTermSystem V) φ :=
  π.not_satisfiable_of_modEq (rqRules_falsifiedCount_modEq q)

/-- Soundness of `RevResT_{R_2^Copy}`. -/
theorem ModQTermRefutation.not_satisfiable_r2Copy {φ : Formula (Literal V)}
    (π : ModQTermRefutation (r2CopyRules V) 2 φ) :
    ¬ FormulaSatisfiable (literalTermSystem V) φ :=
  π.not_satisfiable_of_modEq r2CopyRules_falsifiedCount_modEq

/-! ### Reusable `q • M` elimination and weakening gadgets -/

/-- Eliminate `q • M` cleanly in any rule set containing `F_q-Elim` (`(q • {C}, 0) ∈ R`). -/
private theorem elimNsmul {R : RuleSet (Literal V)} {q : ℕ}
    (helim : ∀ C : TClause (Literal V), (q • {C}, (0 : Multiset (TClause (Literal V)))) ∈ R)
    (M : Multiset (TClause (Literal V))) :
    ∃ d : Derivation R (q • M) 0,
      d.stepSize (literalTermSystem V) ≤ (q + 1) * multisetSize (literalTermSystem V) M ∧
      d.width (literalTermSystem V) ≤ multisetWidth (literalTermSystem V) M := by
  induction M using Multiset.induction with
  | empty =>
    refine ⟨(Derivation.refl 0).cast (by simp) rfl,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le],
      by simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_zero, le_refl]⟩
  | cons C M ih =>
    obtain ⟨d_rest, hs_rest, hw_rest⟩ := ih
    let s1 : Derivation R (q • {C} + q • M) (q • M) :=
      (Derivation.single (q • {C}) 0 (q • M) (helim C)).cast rfl (zero_add _)
    have hL : q • {C} + q • M = q • (C ::ₘ M) := by
      rw [← smul_add, Multiset.singleton_add]
    let d_all : Derivation R (q • (C ::ₘ M)) 0 := (s1.append d_rest).cast hL rfl
    refine ⟨d_all, ?_, ?_⟩
    · simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
        Derivation.stepSize_single, multisetSize_zero, add_zero, multisetSize_nsmul,
        multisetSize_singleton]
      rw [← Multiset.singleton_add, multisetSize_add, multisetSize_singleton]
      have hC_pos : 1 ≤ clauseSize (literalTermSystem V) C := by
        rw [clauseSize_literal]; omega
      nlinarith
    · simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
        Derivation.width_single_eq, zero_add, multisetWidth_add]
      have h1 : multisetWidth (literalTermSystem V) (q • {C}) ≤
          clauseWidth (literalTermSystem V) C := by
        simpa [multisetWidth_singleton] using multisetWidth_nsmul_le (literalTermSystem V) q {C}
      have h2 : multisetWidth (literalTermSystem V) (q • M) ≤
          multisetWidth (literalTermSystem V) M :=
        multisetWidth_nsmul_le (literalTermSystem V) q M
      rw [← Multiset.singleton_add, multisetWidth_add, multisetWidth_singleton]
      omega

/-- Derive `q • {C}` from `q • {0}` in any rule set containing `revResRules V` and `F_q-Elim`,
for `q ≥ 1`. -/
private theorem botToClauseNsmul {R : RuleSet (Literal V)} {q : ℕ} (hq : 1 ≤ q)
    (hrev : revResRules V ⊆ R)
    (helim : ∀ D : TClause (Literal V), (q • {D}, (0 : Multiset (TClause (Literal V)))) ∈ R)
    (C : TClause (Literal V)) :
    ∃ d : Derivation R (q • {0}) (q • {C}),
      d.stepSize (literalTermSystem V) ≤ 8 * q * (1 + C.card) ^ 2 ∧
      d.width (literalTermSystem V) ≤ C.card := by
  obtain ⟨rem, d_wk, hrem_card, hstep_wk, hwid_wk⟩ := revResWeaken (0 : TClause (Literal V)) C
  have hwid_rem : multisetWidth (literalTermSystem V) rem ≤ C.card := by
    have h1 := d_wk.multisetWidth_final_le_width (literalTermSystem V)
    rw [multisetWidth_add] at h1
    simp only [zero_add] at hwid_wk
    omega
  have hsz_rem : multisetSize (literalTermSystem V) rem ≤ C.card * (1 + C.card) := by
    have hle : ∀ D ∈ rem, clauseSize (literalTermSystem V) D ≤ 1 + C.card := fun D hD => by
      have hdw : clauseWidth (literalTermSystem V) D ≤ multisetWidth (literalTermSystem V) rem :=
        clauseWidth_le_multisetWidth (literalTermSystem V) hD
      rw [clauseSize_literal]
      rw [clauseWidth_literal] at hdw
      omega
    have hbd : ∀ M : Multiset (TClause (Literal V)),
        (∀ D ∈ M, clauseSize (literalTermSystem V) D ≤ 1 + C.card) →
        multisetSize (literalTermSystem V) M ≤ M.card * (1 + C.card) := by
      intro M
      induction M using Multiset.induction with
      | empty => intro _; simp
      | cons D M ih =>
        intro hM
        rw [← Multiset.singleton_add, multisetSize_add, multisetSize_singleton,
          Multiset.card_add, Multiset.card_singleton]
        have hD := hM D (Multiset.mem_cons_self D M)
        have hM' := ih fun E hE => hM E (Multiset.mem_cons_of_mem hE)
        nlinarith
    have h1 := hbd rem hle
    rw [hrem_card] at h1
    exact h1
  let d_rep : Derivation R (q • {0}) (q • {C} + q • rem) :=
    ((d_wk.mono hrev).nsmul q).cast rfl (by rw [zero_add, smul_add])
  obtain ⟨d_el, hs_el, hw_el⟩ := elimNsmul helim rem
  let d_all : Derivation R (q • {0}) (q • {C}) :=
    d_rep.append ((d_el.addFrame (q • {C})).cast (add_comm _ _) (zero_add _))
  refine ⟨d_all, ?_, ?_⟩
  · have htot : d_all.stepSize (literalTermSystem V) =
        q * d_wk.stepSize (literalTermSystem V) + d_el.stepSize (literalTermSystem V) := by
      simp only [d_all, d_rep, Derivation.stepSize_append, Derivation.stepSize_cast,
        Derivation.stepSize_nsmul, Derivation.stepSize_mono, Derivation.stepSize_addFrame]
    rw [htot]
    simp only [Multiset.card_zero, add_zero] at hstep_wk
    have hmul1 : q * d_wk.stepSize (literalTermSystem V) ≤ q * (4 * C.card * (1 + C.card)) :=
      Nat.mul_le_mul_left q hstep_wk
    have hmul2 : (q + 1) * multisetSize (literalTermSystem V) rem ≤
        (q + 1) * (C.card * (1 + C.card)) :=
      Nat.mul_le_mul_left (q + 1) hsz_rem
    have hq2 : q + 1 ≤ 2 * q := by omega
    have hmul3 : (q + 1) * (C.card * (1 + C.card)) ≤ 2 * q * (C.card * (1 + C.card)) :=
      Nat.mul_le_mul_right _ hq2
    nlinarith
  · have hwid_rep : d_rep.width (literalTermSystem V) ≤ C.card := by
      simp only [d_rep, Derivation.width_cast]
      have h1 := Derivation.width_nsmul_le (literalTermSystem V) q (d_wk.mono hrev)
      rw [Derivation.width_mono] at h1
      simp only [zero_add] at hwid_wk
      omega
    have hwid_qC : multisetWidth (literalTermSystem V) (q • {C}) ≤ C.card := by
      simpa [multisetWidth_singleton, clauseWidth_literal] using
        multisetWidth_nsmul_le (literalTermSystem V) q {C}
    simp only [d_all, Derivation.width_append, Derivation.width_cast, Derivation.width_addFrame]
    omega

/-! ### Section 5.2: `RevResT_{R_q^-} ≡ RevResT_{R_q} ⋏ RevRes` -/

/-- Simulate an `R_q` derivation in `R_q^-` given a budget of `q • {0}` copies (one per
`F_q-Intro` step) for `q ≥ 1`, with explicit quadratic step-size bound and width preserved. -/
private theorem simRqInRqMinus_pos {q : ℕ} (hq : 1 ≤ q) {L H : Multiset (TClause (Literal V))}
    (d : Derivation (rqRules V q) L H) :
    ∃ (m : ℕ) (d' : Derivation (rqMinusRules V q) (m • (q • {0}) + L) H),
      m ≤ d.length ∧
      d'.stepSize (literalTermSystem V) ≤
        d.stepSize (literalTermSystem V) + 8 * q * d.stepSize (literalTermSystem V) ^ 2 ∧
      d'.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 =>
    refine ⟨0, (Derivation.refl L0).cast (by simp) rfl, by simp,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le],
      by simp only [Derivation.width_cast, Derivation.width_refl, le_refl]⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨m, d_rest, hm, hs_rest, hw_rest⟩ := ih
    simp only [Derivation.length_step, Derivation.stepSize_step, Derivation.width_step]
    have hzero_w : multisetWidth (literalTermSystem V) (m • (q • ({0} : Multiset _))) = 0 := by
      have h1 := multisetWidth_nsmul_le (literalTermSystem V) m
        (q • ({0} : Multiset (TClause (Literal V))))
      have h2 := multisetWidth_nsmul_le (literalTermSystem V) q
        ({0} : Multiset (TClause (Literal V)))
      simp only [multisetWidth_singleton, clauseWidth_literal, Multiset.card_zero] at h2
      omega
    rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
    · have hr' : (F, G) ∈ rqMinusRules V q := RqMinusRule.base (F, G) hr
      let s1 : Derivation (rqMinusRules V q) (m • (q • {0}) + (F + K)) (m • (q • {0}) + (G + K)) :=
        (Derivation.single F G (m • (q • {0}) + K) hr').cast (by ac_rfl) (by ac_rfl)
      let d_all : Derivation (rqMinusRules V q) (m • (q • {0}) + L0) H0 :=
        (s1.append d_rest).cast (by rw [hL]) rfl
      refine ⟨m, d_all, by omega, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            1 + multisetSize (literalTermSystem V) F + multisetSize (literalTermSystem V) G +
            d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_single]
        rw [htot]
        have hsq : rest.stepSize (literalTermSystem V) ^ 2 ≤
            (1 + multisetSize (literalTermSystem V) F + multisetSize (literalTermSystem V) G +
              rest.stepSize (literalTermSystem V)) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h8 := Nat.mul_le_mul_left (8 * q) hsq
        omega
      · have hrest_w : multisetWidth (literalTermSystem V) (G + K) ≤
            rest.width (literalTermSystem V) :=
          rest.multisetWidth_init_le_width (literalTermSystem V)
        rw [multisetWidth_add] at hrest_w
        simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, multisetWidth_add, hzero_w, hL] at hw_rest ⊢
        omega
    · have hr' : (q • {C}, (0 : Multiset (TClause (Literal V)))) ∈ rqMinusRules V q :=
        RqMinusRule.fqElim C
      let s1 : Derivation (rqMinusRules V q)
          (m • (q • {0}) + (q • {C} + K)) (m • (q • {0}) + (0 + K)) :=
        (Derivation.single (q • {C}) 0 (m • (q • {0}) + K) hr').cast (by ac_rfl) (by ac_rfl)
      let d_all : Derivation (rqMinusRules V q) (m • (q • {0}) + L0) H0 :=
        (s1.append d_rest).cast (by rw [hL]) rfl
      refine ⟨m, d_all, by omega, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            1 + multisetSize (literalTermSystem V) (q • {C}) + 0 +
            d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_single, multisetSize_zero]
        rw [htot, multisetSize_zero]
        have hsq : rest.stepSize (literalTermSystem V) ^ 2 ≤
            (1 + multisetSize (literalTermSystem V) (q • {C}) + 0 +
              rest.stepSize (literalTermSystem V)) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h8 := Nat.mul_le_mul_left (8 * q) hsq
        omega
      · simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, multisetWidth_add, hzero_w, zero_add, hL] at hw_rest ⊢
        omega
    · obtain ⟨d_intro, hs_intro, hw_intro⟩ :=
        botToClauseNsmul hq (revResRules_subset_rqMinusRules V q) (fun D => RqMinusRule.fqElim D) C
      let s1 : Derivation (rqMinusRules V q)
          ((m + 1) • (q • {0}) + (0 + K)) (m • (q • {0}) + (q • {C} + K)) :=
        (d_intro.addFrame (m • (q • {0}) + K)).cast
          (by rw [succ_nsmul, zero_add]; ac_rfl) (by ac_rfl)
      let d_all : Derivation (rqMinusRules V q) ((m + 1) • (q • {0}) + L0) H0 :=
        (s1.append d_rest).cast (by rw [hL]) rfl
      refine ⟨m + 1, d_all, by omega, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            d_intro.stepSize (literalTermSystem V) + d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_addFrame]
        rw [htot, multisetSize_zero, add_zero]
        have hqC : multisetSize (literalTermSystem V) (q • {C}) = q * (1 + C.card) := by
          rw [multisetSize_nsmul, multisetSize_singleton, clauseSize_literal]
        have hC_le : 1 + C.card ≤ multisetSize (literalTermSystem V) (q • {C}) := by
          rw [hqC]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hsq : (1 + C.card) ^ 2 ≤ (multisetSize (literalTermSystem V) (q • {C})) ^ 2 :=
          Nat.pow_le_pow_left hC_le 2
        have h8 : 8 * q * (1 + C.card) ^ 2 ≤
            8 * q * (multisetSize (literalTermSystem V) (q • {C})) ^ 2 :=
          Nat.mul_le_mul_left _ hsq
        nlinarith
      · have hmem : C ∈ q • {C} + K :=
          Multiset.mem_add.mpr
            (.inl (Multiset.mem_nsmul.mpr ⟨by omega, Multiset.mem_singleton_self C⟩))
        have hCw : C.card ≤ multisetWidth (literalTermSystem V) (q • {C} + K) := by
          simpa [clauseWidth_literal] using
            clauseWidth_le_multisetWidth (literalTermSystem V) hmem
        have hrest_w : multisetWidth (literalTermSystem V) (q • {C} + K) ≤
            rest.width (literalTermSystem V) :=
          rest.multisetWidth_init_le_width (literalTermSystem V)
        simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
          Derivation.width_addFrame, multisetWidth_add, hzero_w, zero_add, hL] at hw_rest ⊢
        omega

/-- Drop `F_q-Elim` applications from an `R_q^-` derivation by accumulating eliminated clauses into
garbage, producing a `RevRes` derivation of no larger size and width. -/
private theorem dropFqElimToRevRes {q : ℕ} {L H : Multiset (TClause (Literal V))}
    (d : Derivation (rqMinusRules V q) L H) :
    ∃ (garb : Multiset (TClause (Literal V))) (d' : Derivation (revResRules V) L (H + garb)),
      d'.stepSize (literalTermSystem V) ≤ d.stepSize (literalTermSystem V) ∧
      d'.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 =>
    exact ⟨0, (Derivation.refl L0).cast rfl (add_zero _).symm,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, le_refl],
      by simp only [Derivation.width_cast, Derivation.width_refl, le_refl]⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨garb, d_rest, hs_rest, hw_rest⟩ := ih
    simp only [Derivation.stepSize_step, Derivation.width_step]
    rcases hr with ⟨r, hr⟩ | ⟨C⟩
    · refine ⟨garb, .step F G K hr hL d_rest, ?_, ?_⟩
      · simp only [Derivation.stepSize_step]; omega
      · simp only [Derivation.width_step]; omega
    · let d_all : Derivation (revResRules V) L0 (H0 + (q • {C} + garb)) :=
        (d_rest.addFrame (q • {C})).cast (by rw [hL, zero_add]; ac_rfl) (by ac_rfl)
      refine ⟨q • {C} + garb, d_all, ?_, ?_⟩
      · simp only [d_all, Derivation.stepSize_cast, Derivation.stepSize_addFrame]
        omega
      · simp only [d_all, Derivation.width_cast, Derivation.width_addFrame, hL, multisetWidth_add]
        omega

/-- **Section 5.2 Intersection Theorem**: for every `q ≥ 2`, `RevResT_{R_q^-}` is p-equivalent to
`RevResT_{R_q} ⋏ RevRes` (with explicit `O(q · S^3)` size and `≤ w` width). -/
theorem section5_rqMinus_intersection {q : ℕ} (hq : 2 ≤ q) {φ : Formula (Literal V)} {S w : ℕ} :
    (∀ (π_q : ModQTermRefutation (rqRules V q) q φ) (π_rev : Refutation (revResRules V) φ),
      π_q.size ≤ S → π_rev.size (literalTermSystem V) ≤ S →
      π_q.width ≤ w → π_rev.width (literalTermSystem V) ≤ w →
      ∃ π_m : ModQTermRefutation (rqMinusRules V q) q φ,
        π_m.size ≤ 15 * q * (S + 1) ^ 3 ∧ π_m.width ≤ w) ∧
    (∀ π_m : ModQTermRefutation (rqMinusRules V q) q φ,
      ∃ (π_q : ModQTermRefutation (rqRules V q) q φ) (π_rev : Refutation (revResRules V) φ),
        π_q.size = π_m.size ∧ π_q.width = π_m.width ∧
        π_rev.size (literalTermSystem V) ≤ π_m.size ∧
        π_rev.width (literalTermSystem V) ≤ π_m.width) := by
  constructor
  · intro π_q π_rev hSq hSr hwq hwr
    obtain ⟨G, hG⟩ := Multiset.exists_cons_of_mem π_rev.bot_mem
    have hfinal : π_rev.final = {0} + G := by rw [hG, Multiset.singleton_add]
    obtain ⟨m, d_sim, hm_len, hs_sim, hw_sim⟩ := simRqInRqMinus_pos (by omega) π_q.deriv
    have hlen_le_S : π_q.deriv.length ≤ S := by
      have h1 := π_q.deriv.length_le_size (literalTermSystem V)
      rw [ModQTermRefutation.size_eq] at hSq
      omega
    -- Step 1: replicate `π_rev` `(m * q)` times in `R_q^-`
    let d_rev_rep : Derivation (rqMinusRules V q)
        ((m * q) • π_rev.init) (m • (q • {0}) + q • (m • G)) :=
      ((π_rev.deriv.mono (revResRules_subset_rqMinusRules V q)).nsmul (m * q)).cast rfl (by
        rw [hfinal, smul_add, mul_smul, mul_comm m q, mul_smul])
    -- Step 2: eliminate `q • (m • G)` using `F_q-Elim`
    obtain ⟨d_el, hs_el, hw_el⟩ := elimNsmul (R := rqMinusRules V q) (fun C => RqMinusRule.fqElim C)
      (m • G)
    let d_prep : Derivation (rqMinusRules V q)
        ((m * q) • π_rev.init + π_q.init) (m • (q • {0}) + π_q.init) :=
      (d_rev_rep.addFrame π_q.init).append
        ((d_el.addFrame (m • (q • {0}) + π_q.init)).cast (by ac_rfl) (by rw [zero_add]))
    let d_all : Derivation (rqMinusRules V q)
        ((m * q) • π_rev.init + π_q.init) (π_q.c • {0} + π_q.terminals) :=
      d_prep.append d_sim
    refine ⟨{ init := (m * q) • π_rev.init + π_q.init
              c := π_q.c
              hc_pos := π_q.hc_pos
              hc_lt := π_q.hc_lt
              terminals := π_q.terminals
              init_mem := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · exact π_rev.init_mem C (Multiset.mem_nsmul.mp h1).2
                · exact π_q.init_mem C h2
              terminals_weak := π_q.terminals_weak
              deriv := d_all }, ?_, ?_⟩
    · -- Size bound `≤ 15 * q * (S + 1) ^ 3`
      rw [ModQTermRefutation.size_eq, Derivation.size_eq]
      have htot_step : d_all.stepSize (literalTermSystem V) =
          (m * q) * π_rev.deriv.stepSize (literalTermSystem V) +
          d_el.stepSize (literalTermSystem V) +
          d_sim.stepSize (literalTermSystem V) := by
        simp only [d_all, d_prep, d_rev_rep, Derivation.stepSize_append, Derivation.stepSize_cast,
          Derivation.stepSize_addFrame, Derivation.stepSize_nsmul, Derivation.stepSize_mono]
      rw [htot_step, multisetSize_add, multisetSize_nsmul]
      have hG_le : multisetSize (literalTermSystem V) G ≤ S := by
        have h1 : multisetSize (literalTermSystem V) π_rev.final ≤
            π_rev.deriv.size (literalTermSystem V) :=
          Derivation.multisetSize_final_le_size (literalTermSystem V) π_rev.deriv
        have h2 : multisetSize (literalTermSystem V) ({0} + G) =
            multisetSize (literalTermSystem V) π_rev.final := congrArg _ hfinal.symm
        rw [multisetSize_add] at h2
        rw [Refutation.size_eq] at hSr
        omega
      have hrev_init : multisetSize (literalTermSystem V) π_rev.init ≤ S := by
        have := Derivation.multisetSize_init_le_size (literalTermSystem V) π_rev.deriv
        rw [Refutation.size_eq] at hSr; omega
      have hrev_step : π_rev.deriv.stepSize (literalTermSystem V) ≤ S := by
        have := Derivation.stepSize_le_size (literalTermSystem V) π_rev.deriv
        rw [Refutation.size_eq] at hSr; omega
      have hq_init : multisetSize (literalTermSystem V) π_q.init ≤ S := by
        have := Derivation.multisetSize_init_le_size (literalTermSystem V) π_q.deriv
        rw [ModQTermRefutation.size_eq] at hSq; omega
      have hq_step : π_q.deriv.stepSize (literalTermSystem V) ≤ S := by
        have := Derivation.stepSize_le_size (literalTermSystem V) π_q.deriv
        rw [ModQTermRefutation.size_eq] at hSq; omega
      have hmS : m ≤ S := hm_len.trans hlen_le_S
      have hmq_rev_init : m * q * multisetSize (literalTermSystem V) π_rev.init ≤ q * S ^ 2 := by
        have h1 : m * multisetSize (literalTermSystem V) π_rev.init ≤ S * S :=
          Nat.mul_le_mul hmS hrev_init
        calc m * q * multisetSize (literalTermSystem V) π_rev.init
            = q * (m * multisetSize (literalTermSystem V) π_rev.init) := by ring
          _ ≤ q * (S * S) := Nat.mul_le_mul_left q h1
          _ = q * S ^ 2 := by ring
      have hmq_rev_step : m * q * π_rev.deriv.stepSize (literalTermSystem V) ≤ q * S ^ 2 := by
        have h1 : m * π_rev.deriv.stepSize (literalTermSystem V) ≤ S * S :=
          Nat.mul_le_mul hmS hrev_step
        calc m * q * π_rev.deriv.stepSize (literalTermSystem V)
            = q * (m * π_rev.deriv.stepSize (literalTermSystem V)) := by ring
          _ ≤ q * (S * S) := Nat.mul_le_mul_left q h1
          _ = q * S ^ 2 := by ring
      have hel_bd : d_el.stepSize (literalTermSystem V) ≤ 2 * (q * S ^ 2) := by
        rw [multisetSize_nsmul] at hs_el
        have h1 : m * multisetSize (literalTermSystem V) G ≤ S * S :=
          Nat.mul_le_mul hmS hG_le
        have hq2 : q + 1 ≤ 2 * q := by omega
        calc d_el.stepSize (literalTermSystem V)
            ≤ (q + 1) * (m * multisetSize (literalTermSystem V) G) := hs_el
          _ ≤ (2 * q) * (S * S) := Nat.mul_le_mul hq2 h1
          _ = 2 * (q * S ^ 2) := by ring
      have hsim_bd : d_sim.stepSize (literalTermSystem V) ≤ S + 8 * (q * S ^ 2) := by
        have hsq : π_q.deriv.stepSize (literalTermSystem V) ^ 2 ≤ S ^ 2 :=
          Nat.pow_le_pow_left hq_step 2
        have h8 : 8 * q * π_q.deriv.stepSize (literalTermSystem V) ^ 2 ≤ 8 * (q * S ^ 2) := by
          calc 8 * q * π_q.deriv.stepSize (literalTermSystem V) ^ 2
              ≤ 8 * q * S ^ 2 := Nat.mul_le_mul_left (8 * q) hsq
            _ = 8 * (q * S ^ 2) := by ring
        omega
      have hS_le : S ≤ q * (S + 1) ^ 3 := by
        have h1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 (S + 1) (by omega)
        calc S ≤ 1 * (S + 1) := by omega
          _ ≤ q * (S + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = q * (S + 1) * 1 := by ring
          _ ≤ q * (S + 1) * (S + 1) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = q * (S + 1) ^ 3 := by ring
      have hqS2_le : q * S ^ 2 ≤ q * (S + 1) ^ 3 := by
        have h1 : S ^ 2 ≤ (S + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := by
          calc (S + 1) ^ 2 = (S + 1) ^ 2 * 1 := by ring
            _ ≤ (S + 1) ^ 2 * (S + 1) := Nat.mul_le_mul_left _ (by omega)
            _ = (S + 1) ^ 3 := by ring
        exact Nat.mul_le_mul_left q (h1.trans h2)
      have h15 : 15 * q * (S + 1) ^ 3 = 15 * (q * (S + 1) ^ 3) := by ring
      rw [h15]
      omega
    · -- Width bound `≤ w`
      rw [ModQTermRefutation.width_eq]
      have hzero_w : multisetWidth (literalTermSystem V) (m • (q • ({0} : Multiset _))) = 0 := by
        have h1 := multisetWidth_nsmul_le (literalTermSystem V) m
          (q • ({0} : Multiset (TClause (Literal V))))
        have h2 := multisetWidth_nsmul_le (literalTermSystem V) q
          ({0} : Multiset (TClause (Literal V)))
        simp only [multisetWidth_singleton, clauseWidth_literal, Multiset.card_zero] at h2
        omega
      have hw_q_init : multisetWidth (literalTermSystem V) π_q.init ≤ w :=
        (π_q.deriv.multisetWidth_init_le_width (literalTermSystem V)).trans
          (by rwa [ModQTermRefutation.width_eq] at hwq)
      have hw_rev_rep : d_rev_rep.width (literalTermSystem V) ≤ w := by
        simp only [d_rev_rep, Derivation.width_cast]
        have h1 := Derivation.width_nsmul_le (literalTermSystem V) (m * q)
          (π_rev.deriv.mono (revResRules_subset_rqMinusRules V q))
        rw [Derivation.width_mono] at h1
        rw [Refutation.width_eq] at hwr
        omega
      have hw_G : multisetWidth (literalTermSystem V) (m • G) ≤ w := by
        have h1 := multisetWidth_nsmul_le (literalTermSystem V) m G
        have h2 := π_rev.deriv.multisetWidth_final_le_width (literalTermSystem V)
        have h3 : multisetWidth (literalTermSystem V) ({0} + G) =
            multisetWidth (literalTermSystem V) π_rev.final := congrArg _ hfinal.symm
        rw [multisetWidth_add] at h3
        rw [Refutation.width_eq] at hwr
        omega
      rw [ModQTermRefutation.width_eq] at hwq
      simp only [d_all, d_prep, Derivation.width_append, Derivation.width_cast,
        Derivation.width_addFrame, multisetWidth_add, hzero_w]
      omega
  · intro π_m
    obtain ⟨garb, d_rev, hs_rev, hw_rev⟩ := dropFqElimToRevRes π_m.deriv
    have hbot_mem : (0 : TClause (Literal V)) ∈ π_m.c • {0} + π_m.terminals + garb :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inl (Multiset.mem_nsmul.mpr ⟨by have := π_m.hc_pos; omega,
          Multiset.mem_singleton_self 0⟩))))
    refine ⟨{ init := π_m.init
              c := π_m.c
              hc_pos := π_m.hc_pos
              hc_lt := π_m.hc_lt
              terminals := π_m.terminals
              init_mem := π_m.init_mem
              terminals_weak := π_m.terminals_weak
              deriv := π_m.deriv.mono (rqMinusRules_subset_rqRules V q) },
            { init := π_m.init
              final := π_m.c • {0} + π_m.terminals + garb
              init_mem := π_m.init_mem
              bot_mem := hbot_mem
              deriv := d_rev },
      by simp [ModQTermRefutation.size_eq, Derivation.size_mono],
      by simp [ModQTermRefutation.width_eq, Derivation.width_mono],
      by
        rw [Refutation.size_eq, ModQTermRefutation.size_eq, Derivation.size_eq, Derivation.size_eq]
        dsimp only
        omega,
      by
        rw [Refutation.width_eq, ModQTermRefutation.width_eq]
        exact hw_rev⟩

/-! ### Section 5.3: `RevResT_{R_2^Copy} ≡ RevResT_{R_2} ⋏ Res` -/

/-- Simulate a `Res = RevRes + Copy` derivation in `R_2^Copy` AND simultaneously produce its exact
reverse derivation in `R_2^Copy` (using `F_2-Elim` with frame `{C}` to undo `F_2-Copy`). -/
private theorem simResInR2CopyWithReverse {L H : Multiset (TClause (Literal V))}
    (d : Derivation (resRules V) L H) :
    ∃ (garb : Multiset (TClause (Literal V)))
      (d_fwd : Derivation (r2CopyRules V) L (H + garb))
      (d_rev : Derivation (r2CopyRules V) (H + garb) L),
      d_fwd.stepSize (literalTermSystem V) ≤ 2 * d.stepSize (literalTermSystem V) ∧
      d_rev.stepSize (literalTermSystem V) ≤ 2 * d.stepSize (literalTermSystem V) ∧
      d_fwd.width (literalTermSystem V) ≤ d.width (literalTermSystem V) ∧
      d_rev.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 =>
    refine ⟨0, (Derivation.refl L0).cast rfl (add_zero L0).symm,
      (Derivation.refl L0).cast (add_zero L0).symm rfl,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le],
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le],
      by simp only [Derivation.width_cast, Derivation.width_refl, le_refl],
      by simp only [Derivation.width_cast, Derivation.width_refl, le_refl]⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨garb, df_rest, dr_rest, hsf, hsr, hwf, hwr⟩ := ih
    simp only [Derivation.stepSize_step, Derivation.width_step]
    rw [mem_resRules_iff, mem_withCopy_iff] at hr
    rcases hr with hr_rev | ⟨C, hpair⟩
    · -- `RevRes` rule: reversible directly
      have hf_rule : (F, G) ∈ r2CopyRules V := R2CopyRule.base (F, G) hr_rev
      have hr_rule : (G, F) ∈ r2CopyRules V :=
        R2CopyRule.base (G, F) ((revResRules_isReversible V).symm hr_rev)
      let sf : Derivation (r2CopyRules V) (F + K) (G + K) := Derivation.single F G K hf_rule
      let sr : Derivation (r2CopyRules V) (G + K) (F + K) := Derivation.single G F K hr_rule
      let df : Derivation (r2CopyRules V) L0 (H0 + garb) := (sf.append df_rest).cast hL.symm rfl
      let dr : Derivation (r2CopyRules V) (H0 + garb) L0 := (dr_rest.append sr).cast rfl hL.symm
      have hrest_w : multisetWidth (literalTermSystem V) (G + K) ≤
          rest.width (literalTermSystem V) :=
        rest.multisetWidth_init_le_width (literalTermSystem V)
      refine ⟨garb, df, dr, ?_, ?_, ?_, ?_⟩
      · simp only [df, sf, Derivation.stepSize_cast, Derivation.stepSize_append,
          Derivation.stepSize_single]; omega
      · simp only [dr, sr, Derivation.stepSize_cast, Derivation.stepSize_append,
          Derivation.stepSize_single]; omega
      · simp only [df, sf, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, hL]; omega
      · simp only [dr, sr, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, hL]; omega
    · -- `Copy` rule `({C}, {C, C})`: replace by `F_2-Copy` (`{C} → 3 • {C}`) leaving `{C}` in
      -- garbage, and reverse via `F_2-Elim` with frame `{C}`!
      have hF : F = {C} := by simpa using congrArg Prod.fst hpair
      have hG : G = {C, C} := by simpa using congrArg Prod.snd hpair
      subst hF; subst hG
      have hf_rule : ({C}, 3 • ({C} : Multiset (TClause (Literal V)))) ∈ r2CopyRules V :=
        R2CopyRule.f2Copy C
      have hr_rule : (2 • ({C} : Multiset (TClause (Literal V))), 0) ∈ r2CopyRules V :=
        R2CopyRule.f2Elim C
      have h3 : (3 • ({C} : Multiset (TClause (Literal V)))) = {C, C} + {C} := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul]
        rfl
      have h3' : (2 • ({C} : Multiset (TClause (Literal V)))) + {C} = {C, C} + {C} := by
        rw [two_nsmul]; rfl
      let sf : Derivation (r2CopyRules V) ({C} + K) (({C, C} + K) + {C}) :=
        (Derivation.single {C} (3 • {C}) K hf_rule).cast rfl (by rw [h3]; ac_rfl)
      let sr : Derivation (r2CopyRules V) (({C, C} + K) + {C}) ({C} + K) :=
        (Derivation.single (2 • {C}) 0 ({C} + K) hr_rule).cast
          (by rw [← add_assoc, h3']; ac_rfl) (by rw [zero_add])
      let df : Derivation (r2CopyRules V) L0 (H0 + ({C} + garb)) :=
        (sf.append ((df_rest.addFrame {C}).cast rfl (by ac_rfl))).cast hL.symm rfl
      let dr : Derivation (r2CopyRules V) (H0 + ({C} + garb)) L0 :=
        (((dr_rest.addFrame {C}).cast (by ac_rfl) rfl).append sr).cast rfl hL.symm
      have hsz_pair : multisetSize (literalTermSystem V)
          ({C, C} : Multiset (TClause (Literal V))) = 2 * clauseSize (literalTermSystem V) C := by
        rw [show ({C, C} : Multiset (TClause (Literal V))) = {C} + {C} from rfl,
          multisetSize_add, multisetSize_singleton]
        ring
      have hwid_pair : multisetWidth (literalTermSystem V)
          ({C, C} : Multiset (TClause (Literal V))) = clauseWidth (literalTermSystem V) C := by
        rw [show ({C, C} : Multiset (TClause (Literal V))) = {C} + {C} from rfl,
          multisetWidth_add, multisetWidth_singleton, max_self]
      have hwid_3 : multisetWidth (literalTermSystem V) (3 • ({C} : Multiset _)) ≤
          clauseWidth (literalTermSystem V) C := by
        simpa [multisetWidth_singleton] using multisetWidth_nsmul_le (literalTermSystem V) 3 {C}
      have hwid_2 : multisetWidth (literalTermSystem V) (2 • ({C} : Multiset _)) ≤
          clauseWidth (literalTermSystem V) C := by
        simpa [multisetWidth_singleton] using multisetWidth_nsmul_le (literalTermSystem V) 2 {C}
      refine ⟨{C} + garb, df, dr, ?_, ?_, ?_, ?_⟩
      · simp only [df, sf, Derivation.stepSize_cast, Derivation.stepSize_append,
          Derivation.stepSize_single, Derivation.stepSize_addFrame,
          multisetSize_nsmul, multisetSize_singleton, hsz_pair]
        omega
      · simp only [dr, sr, Derivation.stepSize_cast, Derivation.stepSize_append,
          Derivation.stepSize_single, Derivation.stepSize_addFrame,
          multisetSize_nsmul, multisetSize_singleton, multisetSize_zero, hsz_pair]
        omega
      · simp only [df, sf, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, Derivation.width_addFrame, hL,
          multisetWidth_add, multisetWidth_singleton]
        omega
      · simp only [dr, sr, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, Derivation.width_addFrame, hL,
          multisetWidth_add, multisetWidth_singleton, zero_add]
        omega

/-- Simulate an `R_2` derivation inside `R_2^Copy` using a single catalytic `{0}` to emulate
`F_2-Intro`: `{0} →[F_2-Copy] {0} + 2 • {0} →[Rev-Weaken + F_2-Elim] {0} + 2 • {C}`. -/
private theorem simR2InR2Copy {L H : Multiset (TClause (Literal V))}
    (d : Derivation (rqRules V 2) L H) :
    ∃ d' : Derivation (r2CopyRules V) ({0} + L) ({0} + H),
      d'.stepSize (literalTermSystem V) ≤
        d.stepSize (literalTermSystem V) + 22 * d.stepSize (literalTermSystem V) ^ 2 ∧
      d'.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 =>
    exact ⟨Derivation.refl ({0} + L0), by simp, by
      simp only [Derivation.width_refl, multisetWidth_add, multisetWidth_singleton,
        clauseWidth_literal, Multiset.card_zero, zero_max, le_refl]⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨d_rest, hs_rest, hw_rest⟩ := ih
    simp only [Derivation.stepSize_step, Derivation.width_step]
    have h0w : multisetWidth (literalTermSystem V) ({0} : Multiset (TClause (Literal V))) = 0 := by
      simp [multisetWidth_singleton]
    rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
    · have hr' : (F, G) ∈ r2CopyRules V := R2CopyRule.base (F, G) hr
      let s1 : Derivation (r2CopyRules V) ({0} + (F + K)) ({0} + (G + K)) :=
        (Derivation.single F G ({0} + K) hr').cast (by ac_rfl) (by ac_rfl)
      let d_all : Derivation (r2CopyRules V) ({0} + L0) ({0} + H0) :=
        (s1.append d_rest).cast (by rw [hL]) rfl
      refine ⟨d_all, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            1 + multisetSize (literalTermSystem V) F + multisetSize (literalTermSystem V) G +
            d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_single]
        rw [htot]
        have hsq : rest.stepSize (literalTermSystem V) ^ 2 ≤
            (1 + multisetSize (literalTermSystem V) F + multisetSize (literalTermSystem V) G +
              rest.stepSize (literalTermSystem V)) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h22 := Nat.mul_le_mul_left 22 hsq
        omega
      · have hrest_w : multisetWidth (literalTermSystem V) (G + K) ≤
            rest.width (literalTermSystem V) :=
          rest.multisetWidth_init_le_width (literalTermSystem V)
        rw [multisetWidth_add] at hrest_w
        simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, multisetWidth_add, h0w, hL] at hw_rest ⊢
        omega
    · have hr' : (2 • {C}, (0 : Multiset (TClause (Literal V)))) ∈ r2CopyRules V :=
        R2CopyRule.f2Elim C
      let s1 : Derivation (r2CopyRules V) ({0} + (2 • {C} + K)) ({0} + (0 + K)) :=
        (Derivation.single (2 • {C}) 0 ({0} + K) hr').cast (by ac_rfl) (by ac_rfl)
      let d_all : Derivation (r2CopyRules V) ({0} + L0) ({0} + H0) :=
        (s1.append d_rest).cast (by rw [hL]) rfl
      refine ⟨d_all, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            1 + multisetSize (literalTermSystem V) (2 • {C}) + 0 +
            d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s1, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_single, multisetSize_zero]
        rw [htot, multisetSize_zero]
        have hsq : rest.stepSize (literalTermSystem V) ^ 2 ≤
            (1 + multisetSize (literalTermSystem V) (2 • {C}) + 0 +
              rest.stepSize (literalTermSystem V)) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have h22 := Nat.mul_le_mul_left 22 hsq
        omega
      · simp only [d_all, s1, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, multisetWidth_add, h0w, zero_add, hL] at hw_rest ⊢
        omega
    · -- `F_2-Intro` of `2 • {C}` via `{0} →[F_2-Copy] {0} + 2 • {0} → {0} + 2 • {C}`
      have hcopy : ({0}, 3 • ({0} : Multiset (TClause (Literal V)))) ∈ r2CopyRules V :=
        R2CopyRule.f2Copy 0
      obtain ⟨d_b2c, hs_b2c, hw_b2c⟩ :=
        botToClauseNsmul (q := 2) (by omega) (revResRules_subset_r2CopyRules V)
          (fun D => R2CopyRule.f2Elim D) C
      have h30 : 3 • ({0} : Multiset (TClause (Literal V))) = 2 • {0} + {0} := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
      let s_copy : Derivation (r2CopyRules V) ({0} + (0 + K)) (2 • {0} + ({0} + K)) :=
        (Derivation.single {0} (3 • {0}) K hcopy).cast (by rw [zero_add]) (by rw [h30]; ac_rfl)
      let s_wk : Derivation (r2CopyRules V) (2 • {0} + ({0} + K)) ({0} + (2 • {C} + K)) :=
        (d_b2c.addFrame ({0} + K)).cast rfl (by ac_rfl)
      let d_all : Derivation (r2CopyRules V) ({0} + L0) ({0} + H0) :=
        ((s_copy.append s_wk).append d_rest).cast (by rw [hL]) rfl
      refine ⟨d_all, ?_, ?_⟩
      · have htot : d_all.stepSize (literalTermSystem V) =
            5 + d_b2c.stepSize (literalTermSystem V) +
            d_rest.stepSize (literalTermSystem V) := by
          simp only [d_all, s_copy, s_wk, Derivation.stepSize_cast, Derivation.stepSize_append,
            Derivation.stepSize_single, Derivation.stepSize_addFrame, multisetSize_nsmul,
            multisetSize_singleton, clauseSize_literal, Multiset.card_zero]
        rw [htot, multisetSize_zero, add_zero]
        have h2C : multisetSize (literalTermSystem V) (2 • {C}) = 2 * (1 + C.card) := by
          rw [multisetSize_nsmul, multisetSize_singleton, clauseSize_literal]
        have hC_le : 1 + C.card ≤ multisetSize (literalTermSystem V) (2 • {C}) := by omega
        have hsq : (1 + C.card) ^ 2 ≤ (multisetSize (literalTermSystem V) (2 • {C})) ^ 2 :=
          Nat.pow_le_pow_left hC_le 2
        have h1pos : 1 ≤ multisetSize (literalTermSystem V) (2 • {C}) := by omega
        nlinarith
      · have h30w : multisetWidth (literalTermSystem V) (3 • ({0} : Multiset _)) = 0 := by
          have h := multisetWidth_nsmul_le (literalTermSystem V) 3
            ({0} : Multiset (TClause (Literal V)))
          rw [h0w] at h; omega
        have hmem : C ∈ 2 • {C} + K :=
          Multiset.mem_add.mpr
            (.inl (Multiset.mem_nsmul.mpr ⟨by omega, Multiset.mem_singleton_self C⟩))
        have hCw : C.card ≤ multisetWidth (literalTermSystem V) (2 • {C} + K) := by
          simpa [clauseWidth_literal] using
            clauseWidth_le_multisetWidth (literalTermSystem V) hmem
        have hrest_w : multisetWidth (literalTermSystem V) (2 • {C} + K) ≤
            rest.width (literalTermSystem V) :=
          rest.multisetWidth_init_le_width (literalTermSystem V)
        simp only [d_all, s_copy, s_wk, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, Derivation.width_addFrame, multisetWidth_add, h0w, h30w,
          zero_add, hL] at hw_rest ⊢
        omega

/-- Simulate an `R_2^Copy` derivation in `R_2` (each `F_2-Copy` `{C} → 3 • {C}` is simply
`F_2-Intro` `0 → 2 • {C}` with frame `{C}`). -/
private theorem simR2CopyInR2 {L H : Multiset (TClause (Literal V))}
    (d : Derivation (r2CopyRules V) L H) :
    ∃ d' : Derivation (rqRules V 2) L H,
      d'.stepSize (literalTermSystem V) ≤ d.stepSize (literalTermSystem V) ∧
      d'.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 => exact ⟨.refl L0, by simp, by simp⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨d_rest, hs, hw⟩ := ih
    simp only [Derivation.stepSize_step, Derivation.width_step]
    rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
    · have hr' : (F, G) ∈ rqRules V 2 := RqRule.base (F, G) hr
      refine ⟨.step F G K hr' hL d_rest,
        by simp only [Derivation.stepSize_step]; omega,
        by simp only [Derivation.width_step]; omega⟩
    · have hfq : (2 • ({C} : Multiset (TClause (Literal V))), 0) ∈ rqRules V 2 :=
        RqRule.fqElim C
      refine ⟨.step (2 • {C}) 0 K hfq hL d_rest,
        by simp only [Derivation.stepSize_step]; omega,
        by simp only [Derivation.width_step]; omega⟩
    · have h3 : (2 • ({C} : Multiset (TClause (Literal V)))) + ({C} + K) = 3 • {C} + K := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; ac_rfl
      have hfq : (0, 2 • ({C} : Multiset (TClause (Literal V)))) ∈ rqRules V 2 :=
        RqRule.fqIntro C
      let d_all : Derivation (rqRules V 2) L0 H0 :=
        .step 0 (2 • {C}) ({C} + K) hfq (by rw [hL, zero_add])
          (d_rest.cast h3.symm rfl)
      refine ⟨d_all, ?_, ?_⟩
      · simp only [d_all, Derivation.stepSize_step, Derivation.stepSize_cast, multisetSize_zero,
          multisetSize_nsmul, multisetSize_singleton]
        omega
      · simp only [d_all, Derivation.width_step, Derivation.width_cast]
        omega

/-- Simulate an `R_2^Copy` derivation in `Res = RevRes + Copy` (replacing `F_2-Copy` by two `Copy`
steps and dropping `F_2-Elim` into garbage). -/
private theorem simR2CopyInRes {L H : Multiset (TClause (Literal V))}
    (d : Derivation (r2CopyRules V) L H) :
    ∃ (garb : Multiset (TClause (Literal V))) (d' : Derivation (resRules V) L (H + garb)),
      d'.stepSize (literalTermSystem V) ≤ 2 * d.stepSize (literalTermSystem V) ∧
      d'.width (literalTermSystem V) ≤ d.width (literalTermSystem V) := by
  induction d with
  | refl L0 =>
    exact ⟨0, (Derivation.refl L0).cast rfl (add_zero _).symm,
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le],
      by simp only [Derivation.width_cast, Derivation.width_refl, le_refl]⟩
  | @step L0 H0 F G K hr hL rest ih =>
    obtain ⟨garb, d_rest, hs, hw⟩ := ih
    simp only [Derivation.stepSize_step, Derivation.width_step]
    rcases hr with ⟨r, hr⟩ | ⟨C⟩ | ⟨C⟩
    · have hr' : (F, G) ∈ resRules V :=
        (mem_resRules_iff _).mpr ((mem_withCopy_iff ..).mpr (.inl hr))
      refine ⟨garb, .step F G K hr' hL d_rest,
        by simp only [Derivation.stepSize_step]; omega,
        by simp only [Derivation.width_step]; omega⟩
    · let d_all : Derivation (resRules V) L0 (H0 + (2 • {C} + garb)) :=
        (d_rest.addFrame (2 • {C})).cast (by rw [hL, zero_add]; ac_rfl) (by ac_rfl)
      refine ⟨2 • {C} + garb, d_all, ?_, ?_⟩
      · simp only [d_all, Derivation.stepSize_cast, Derivation.stepSize_addFrame]; omega
      · simp only [d_all, Derivation.width_cast, Derivation.width_addFrame, hL,
          multisetWidth_add]; omega
    · have hcp : ({C}, ({C, C} : Multiset (TClause (Literal V)))) ∈ resRules V := by
        rw [mem_resRules_iff]
        have h : copyRule C = ({C}, ({C, C} : Multiset (TClause (Literal V)))) := by
          ext1
          · exact copyRule_fst C
          · exact copyRule_snd C
        rw [← h]
        exact copyRule_mem_withCopy (revResRules V) C
      have h3 : ({C, C} : Multiset (TClause (Literal V))) + ({C} + K) = 3 • {C} + K := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul]
        change ({C} + {C}) + ({C} + K) = ({C} + {C}) + {C} + K; ac_rfl
      let s1 : Derivation (resRules V) ({C} + K) ({C} + ({C} + K)) :=
        (Derivation.single {C} {C, C} K hcp).cast rfl (by
          have hp : ({C, C} : Multiset (TClause (Literal V))) = {C} + {C} := rfl
          rw [hp]; ac_rfl)
      let s2 : Derivation (resRules V) ({C} + ({C} + K)) (3 • {C} + K) :=
        (Derivation.single {C} {C, C} ({C} + K) hcp).cast rfl h3
      let d_all : Derivation (resRules V) L0 (H0 + garb) :=
        ((s1.append s2).append d_rest).cast hL.symm rfl
      have hsz_pair : multisetSize (literalTermSystem V)
          ({C, C} : Multiset (TClause (Literal V))) = 2 * clauseSize (literalTermSystem V) C := by
        rw [show ({C, C} : Multiset (TClause (Literal V))) = {C} + {C} from rfl,
          multisetSize_add, multisetSize_singleton]; ring
      have hwid_pair : multisetWidth (literalTermSystem V)
          ({C, C} : Multiset (TClause (Literal V))) = clauseWidth (literalTermSystem V) C := by
        rw [show ({C, C} : Multiset (TClause (Literal V))) = {C} + {C} from rfl,
          multisetWidth_add, multisetWidth_singleton, max_self]
      refine ⟨garb, d_all, ?_, ?_⟩
      · simp only [d_all, s1, s2, Derivation.stepSize_cast, Derivation.stepSize_append,
          Derivation.stepSize_single, multisetSize_nsmul,
          multisetSize_singleton, hsz_pair]
        omega
      · simp only [d_all, s1, s2, Derivation.width_cast, Derivation.width_append,
          Derivation.width_single_eq, hL, multisetWidth_add,
          multisetWidth_singleton, hwid_pair]
        omega

/-- **Section 5.3 Intersection Theorem**: `RevResT_{R_2^Copy}` is p-equivalent to
`RevResT_{R_2} ⋏ Res` (with explicit `O(S^2)` size and `≤ w` width). -/
theorem section5_r2Copy_intersection {φ : Formula (Literal V)} {S w : ℕ} :
    (∀ (π_2 : ModQTermRefutation (rqRules V 2) 2 φ) (π_res : Refutation (resRules V) φ),
      π_2.size ≤ S → π_res.size (literalTermSystem V) ≤ S →
      π_2.width ≤ w → π_res.width (literalTermSystem V) ≤ w →
      ∃ π_c : ModQTermRefutation (r2CopyRules V) 2 φ,
        π_c.size ≤ 30 * (S + 1) ^ 2 ∧ π_c.width ≤ w) ∧
    (∀ π_c : ModQTermRefutation (r2CopyRules V) 2 φ,
      ∃ (π_2 : ModQTermRefutation (rqRules V 2) 2 φ) (π_res : Refutation (resRules V) φ),
        π_2.size ≤ π_c.size ∧ π_2.width ≤ π_c.width ∧
        π_res.size (literalTermSystem V) ≤ 2 * π_c.size ∧
        π_res.width (literalTermSystem V) ≤ π_c.width) := by
  constructor
  · intro π_2 π_res hS2 hSr hw2 hwr
    have hc1 : π_2.c = 1 := by have := π_2.hc_pos; have := π_2.hc_lt; omega
    obtain ⟨G, hG⟩ := Multiset.exists_cons_of_mem π_res.bot_mem
    have hfinal : π_res.final = {0} + G := by rw [hG, Multiset.singleton_add]
    obtain ⟨garb, d_fwd, d_rev, hsf, hsr, hwf, hwr_f⟩ := simResInR2CopyWithReverse π_res.deriv
    obtain ⟨d_sim, hs_sim, hw_sim⟩ := simR2InR2Copy π_2.deriv
    let p1 : Derivation (r2CopyRules V)
        (π_res.init + π_2.init) (({0} + π_2.init) + (G + garb)) :=
      (d_fwd.addFrame π_2.init).cast rfl (by rw [hfinal]; ac_rfl)
    let p2 : Derivation (r2CopyRules V)
        (({0} + π_2.init) + (G + garb)) ((π_res.final + garb) + ({0} + π_2.terminals)) :=
      (d_sim.addFrame (G + garb)).cast rfl (by rw [hfinal, hc1, one_nsmul]; ac_rfl)
    let p3 : Derivation (r2CopyRules V)
        ((π_res.final + garb) + ({0} + π_2.terminals))
        (1 • {0} + (π_res.init + π_2.terminals)) :=
      (d_rev.addFrame ({0} + π_2.terminals)).cast rfl (by rw [one_nsmul]; ac_rfl)
    let d_all := (p1.append p2).append p3
    refine ⟨{ init := π_res.init + π_2.init
              c := 1
              hc_pos := le_rfl
              hc_lt := by omega
              terminals := π_res.init + π_2.terminals
              init_mem := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · exact π_res.init_mem C h1
                · exact π_2.init_mem C h2
              terminals_weak := fun C hC => by
                rcases Multiset.mem_add.mp hC with h1 | h2
                · rw [isWeakeningOfFormula_iff]
                  exact ⟨C, π_res.init_mem C h1, IsWeakening.refl _ _⟩
                · exact π_2.terminals_weak C h2
              deriv := d_all }, ?_, ?_⟩
    · rw [ModQTermRefutation.size_eq, Derivation.size_eq]
      have htot : d_all.stepSize (literalTermSystem V) =
          d_fwd.stepSize (literalTermSystem V) + d_sim.stepSize (literalTermSystem V) +
          d_rev.stepSize (literalTermSystem V) := by
        simp only [d_all, p1, p2, p3, Derivation.stepSize_append, Derivation.stepSize_cast,
          Derivation.stepSize_addFrame]
      rw [htot, multisetSize_add]
      have hr_init := Derivation.multisetSize_init_le_size (literalTermSystem V) π_res.deriv
      have hr_step := Derivation.stepSize_le_size (literalTermSystem V) π_res.deriv
      have h2_init := Derivation.multisetSize_init_le_size (literalTermSystem V) π_2.deriv
      have h2_step := Derivation.stepSize_le_size (literalTermSystem V) π_2.deriv
      rw [Refutation.size_eq] at hSr
      rw [ModQTermRefutation.size_eq] at hS2
      have hsq : π_2.deriv.stepSize (literalTermSystem V) ^ 2 ≤ S ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · rw [ModQTermRefutation.width_eq]
      rw [Refutation.width_eq] at hwr
      rw [ModQTermRefutation.width_eq] at hw2
      have hw_r_init : multisetWidth (literalTermSystem V) π_res.init ≤ w :=
        (π_res.deriv.multisetWidth_init_le_width (literalTermSystem V)).trans hwr
      have hw_2_init : multisetWidth (literalTermSystem V) π_2.init ≤ w :=
        (π_2.deriv.multisetWidth_init_le_width (literalTermSystem V)).trans hw2
      have hw_2_term : multisetWidth (literalTermSystem V) π_2.terminals ≤ w := by
        have h1 := π_2.deriv.multisetWidth_final_le_width (literalTermSystem V)
        rw [multisetWidth_add] at h1; omega
      have hw_Gg : multisetWidth (literalTermSystem V) (G + garb) ≤ w := by
        have h1 := d_fwd.multisetWidth_final_le_width (literalTermSystem V)
        have h2 : multisetWidth (literalTermSystem V) ({0} + (G + garb)) =
            multisetWidth (literalTermSystem V) (π_res.final + garb) := by
          rw [hfinal, add_assoc]
        rw [multisetWidth_add] at h2
        omega
      rw [multisetWidth_add] at hw_Gg
      have h0w : multisetWidth (literalTermSystem V)
          ({0} : Multiset (TClause (Literal V))) = 0 := by
        simp [multisetWidth_singleton]
      simp only [d_all, p1, p2, p3, Derivation.width_append, Derivation.width_cast,
        Derivation.width_addFrame, multisetWidth_add, h0w]
      omega
  · intro π_c
    obtain ⟨d_2, hs2, hw2⟩ := simR2CopyInR2 π_c.deriv
    obtain ⟨garb, d_res, hsr, hwr⟩ := simR2CopyInRes π_c.deriv
    have hbot_mem : (0 : TClause (Literal V)) ∈ π_c.c • {0} + π_c.terminals + garb :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inl (Multiset.mem_nsmul.mpr ⟨by have := π_c.hc_pos; omega,
          Multiset.mem_singleton_self 0⟩))))
    refine ⟨{ init := π_c.init
              c := π_c.c
              hc_pos := π_c.hc_pos
              hc_lt := π_c.hc_lt
              terminals := π_c.terminals
              init_mem := π_c.init_mem
              terminals_weak := π_c.terminals_weak
              deriv := d_2 },
            { init := π_c.init
              final := π_c.c • {0} + π_c.terminals + garb
              init_mem := π_c.init_mem
              bot_mem := hbot_mem
              deriv := d_res },
      by
        rw [ModQTermRefutation.size_eq, ModQTermRefutation.size_eq,
          Derivation.size_eq, Derivation.size_eq]
        dsimp only; omega,
      by rw [ModQTermRefutation.width_eq, ModQTermRefutation.width_eq]; exact hw2,
      by
        rw [Refutation.size_eq, ModQTermRefutation.size_eq,
          Derivation.size_eq, Derivation.size_eq]
        dsimp only; omega,
      by rw [Refutation.width_eq, ModQTermRefutation.width_eq]; exact hwr⟩

/-! ### Non-vacuity witness on `PHP_1^2` -/

/-- Non-vacuity witness on intended domain `PHP_1^2`: for every `q ≥ 2`, `PHP_1^2` admits a
`RevRes` refutation, a `ModQTermRefutation` in `RevResT_{R_q^-}`, and a `ModQTermRefutation` in
`RevResT_{R_2^Copy}`, instantiating Theorems 24, 26, and Sections 5.2–5.3 on `PHP_1^2`. -/
theorem nonvacuity_otherIntersections_php {q : ℕ} (hq : 2 ≤ q) :
    Nonempty (Refutation (revResRules (Fin 2 × Fin 1)) (cnfToFormula (CNF.pigeonhole 2 1))) ∧
    Nonempty (ModQTermRefutation (rqMinusRules (Fin 2 × Fin 1) q) q
      (cnfToFormula (CNF.pigeonhole 2 1))) ∧
    Nonempty (ModQTermRefutation (r2CopyRules (Fin 2 × Fin 1)) 2
      (cnfToFormula (CNF.pigeonhole 2 1))) := by
  let x : Fin 2 × Fin 1 := (0, 0)
  let y : Fin 2 × Fin 1 := (1, 0)
  let c0 : TClause (Literal (Fin 2 × Fin 1)) := {(x, true)}
  let c1 : TClause (Literal (Fin 2 × Fin 1)) := {(y, true)}
  let ch : TClause (Literal (Fin 2 × Fin 1)) := {(x, false), (y, false)}
  have hc0 : c0 ∈ cnfToFormula (CNF.pigeonhole 2 1) :=
    (mem_cnfToFormula_iff _ _).mpr ⟨CNF.pigeonClause 1 (0 : Fin 2),
      CNF.mem_pigeonhole.mpr (.inl ⟨0, rfl⟩), by
      have : CNF.pigeonClause 1 (0 : Fin 2) = [(x, true)] := by decide
      rw [this]; rfl⟩
  have hc1 : c1 ∈ cnfToFormula (CNF.pigeonhole 2 1) :=
    (mem_cnfToFormula_iff _ _).mpr ⟨CNF.pigeonClause 1 (1 : Fin 2),
      CNF.mem_pigeonhole.mpr (.inl ⟨1, rfl⟩), by
      have : CNF.pigeonClause 1 (1 : Fin 2) = [(y, true)] := by decide
      rw [this]; rfl⟩
  have hch : ch ∈ cnfToFormula (CNF.pigeonhole 2 1) :=
    (mem_cnfToFormula_iff _ _).mpr ⟨CNF.holeClause (0 : Fin 2) (1 : Fin 2) (0 : Fin 1),
      CNF.mem_pigeonhole.mpr (.inr ⟨0, 1, 0, by decide, rfl⟩), rfl⟩
  have hr1 : ({c0}, {c0 + {(y, true)}, c0 + {(y, false)}}) ∈ revResRules (Fin 2 × Fin 1) :=
    (mem_revResRules_iff _).mpr (RevResRule.weaken c0 y)
  have hr2 : ({{(y, false)} + {(x, true)}, {(y, false)} + {(x, false)}}, {{(y, false)}}) ∈
      revResRules (Fin 2 × Fin 1) :=
    (mem_revResRules_iff _).mpr (RevResRule.cut {(y, false)} x)
  have hr3 : ({(0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, true)},
      (0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, false)}},
      ({(0 : TClause (Literal (Fin 2 × Fin 1)))} : Multiset _)) ∈
      revResRules (Fin 2 × Fin 1) :=
    (mem_revResRules_iff _).mpr (RevResRule.cut 0 y)
  let s1 : Derivation (revResRules (Fin 2 × Fin 1)) ({c0} + {c1} + {ch})
      ({c0 + {(y, true)}} + {c0 + {(y, false)}} + {c1} + {ch}) :=
    (Derivation.single _ _ ({c1} + {ch}) hr1).cast (by ac_rfl) (by
      have hp : ({c0 + {(y, true)}, c0 + {(y, false)}} : Multiset _) =
          {c0 + {(y, true)}} + {c0 + {(y, false)}} := rfl
      rw [hp]; ac_rfl)
  let s2 : Derivation (revResRules (Fin 2 × Fin 1))
      ({c0 + {(y, true)}} + {c0 + {(y, false)}} + {c1} + {ch})
      ({{(y, false)}} + {c1} + {c0 + {(y, true)}}) :=
    (Derivation.single _ _ ({c0 + {(y, true)}} + {c1}) hr2).cast
      (by
        have h1 : ({(y, false)} : TClause (Literal (Fin 2 × Fin 1))) + {(x, true)} =
            c0 + {(y, false)} := by simp [c0, add_comm]
        have hch' : (ch : TClause (Literal (Fin 2 × Fin 1))) = {(x, false)} + {(y, false)} := rfl
        have h2 : ({(y, false)} : TClause (Literal (Fin 2 × Fin 1))) + {(x, false)} = ch := by
          rw [hch', add_comm]
        have hp : ({{(y, false)} + {(x, true)}, {(y, false)} + {(x, false)}} :
            Multiset (TClause (Literal (Fin 2 × Fin 1)))) =
            {{(y, false)} + {(x, true)}} + {{(y, false)} + {(x, false)}} := rfl
        rw [hp, h1, h2]; ac_rfl)
      (by ac_rfl)
  let s3 : Derivation (revResRules (Fin 2 × Fin 1))
      ({{(y, false)}} + {c1} + {c0 + {(y, true)}})
      (1 • {(0 : TClause (Literal (Fin 2 × Fin 1)))} + {c0 + {(y, true)}}) :=
    (Derivation.single _ _ {c0 + {(y, true)}} hr3).cast
      (by
        have hp : ({(0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, true)},
            (0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, false)}} : Multiset _) =
            {(0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, true)}} +
            {(0 : TClause (Literal (Fin 2 × Fin 1))) + {(y, false)}} := rfl
        rw [hp, zero_add, zero_add]
        change {c1} + {{(y, false)}} + {c0 + {(y, true)}} = _; ac_rfl)
      (by rw [one_nsmul])
  let d_base := (s1.append s2).append s3
  have hinit : ∀ C ∈ ({c0} + {c1} + {ch} : Multiset _),
      C ∈ cnfToFormula (CNF.pigeonhole 2 1) := by
    intro C hC
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hC
    rcases hC with (rfl | rfl) | rfl
    · exact hc0
    · exact hc1
    · exact hch
  have hterm : ∀ C ∈ ({c0 + {(y, true)}} : Multiset _),
      IsWeakeningOfFormula (revResRules (Fin 2 × Fin 1)) (cnfToFormula (CNF.pigeonhole 2 1)) C := by
    intro C hC
    rw [Multiset.mem_singleton.mp hC, isWeakeningOfFormula_iff]
    exact ⟨c0, hc0, (revResRules_admitsEfficientWeakening _).isWeakening_add c0 {(y, true)}⟩
  exact ⟨⟨{ init := {c0} + {c1} + {ch}
            final := 1 • {(0 : TClause (Literal (Fin 2 × Fin 1)))} + {c0 + {(y, true)}}
            init_mem := hinit
            bot_mem := Multiset.mem_add.mpr (.inl (by simp))
            deriv := d_base }⟩,
         ⟨{ init := {c0} + {c1} + {ch}
            c := 1
            hc_pos := le_rfl
            hc_lt := by omega
            terminals := {c0 + {(y, true)}}
            init_mem := hinit
            terminals_weak := hterm
            deriv := d_base.mono (revResRules_subset_rqMinusRules _ q) }⟩,
         ⟨{ init := {c0} + {c1} + {ch}
            c := 1
            hc_pos := le_rfl
            hc_lt := by omega
            terminals := {c0 + {(y, true)}}
            init_mem := hinit
            terminals_weak := hterm
            deriv := d_base.mono (revResRules_subset_r2CopyRules _) }⟩⟩

end Papers.lipics_itcs_2026_8
