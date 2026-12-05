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

public import CslibFrontier.Logics.Propositional.DNF
public import Papers.lipics_itcs_2026_8.IntersectionTheorem
public import Papers.lipics_itcs_2026_8.WeightedSystems
import Mathlib.Tactic.Linarith

/-!
# `Res(k)` and Bounded-Depth Frege Intersection Theorems (Sections 4.3–4.4)

This module formalizes Sections 4.3 and 4.4 of the source paper:

* **Section 4.3 (`RevRes(k)`, `Res(k)`, `u-wRes(k)` — Theorem 28)**:
  `k`-conjunction terms (`KTerm V k`, built on `Cslib.Logic.PL.Term V`), the strongly sound
  reversible rule set `revResKRules` (with repaired Cut conclusion `C` and strongly sound
  reversible `∧`-Introduction `{C ∨ T₁, C ∨ T₂} ↔ {C ∨ (T₁ ∧ T₂), C ∨ T₁ ∨ T₂}`), proof of
  reversibility and efficient weakening, and **Theorem 28** (`Res(k) ⋏ u-wRes(k) ≡ RevRes(k)` and
  `Res(k) ⋏ u-wResT(k) ≡ RevResT(k)`).
* **Compiling counterexample for Section 4.3 literal `∧-Introduction`**:
  `resK_literal_andIntro_not_stronglySound` and `resK_literal_andIntro_catalytic_refutes_empty`
  show that the literal rule `{C ∨ l₁, ..., C ∨ l_t} ⊢ {C ∨ ∧ l_i}` without residual disjunctions
  is not strongly sound and makes its catalytic system refute the empty satisfiable formula `∅`.
* **Section 4.4 (Bounded-depth Frege fragments — Theorem 29 & reversibilization)**:
  bounded-depth circuits/formulas with a top `∨`-gate (`BoundedDepthFormula`, `DepthFormula`),
  **Theorem 29** (`F^Copy ⋏ CatF ≡ F` and `F^Copy ⋏ CatF^T ≡ F^T`), the strongly sound
  reversibilization transformation for sound 2-premise Frege rules with `O(1)` depth increase and
  linear size overhead, and the compiling counterexample `frege_literal_reversibilization_unsound`
  for the un-negated predicate sign in Section 4.4.

## Main results

* `Papers.lipics_itcs_2026_8.theorem28_revResK_intersection`,
  `Papers.lipics_itcs_2026_8.theorem28_revResTK_intersection`: Theorem 28.
* `Papers.lipics_itcs_2026_8.resK_literal_andIntro_not_stronglySound`,
  `Papers.lipics_itcs_2026_8.resK_literal_andIntro_catalytic_refutes_empty`: counterexamples for
  literal `∧-Introduction` in Section 4.3.
* `Papers.lipics_itcs_2026_8.theorem29_frege_intersection`,
  `Papers.lipics_itcs_2026_8.theorem29_frege_intersection_terminals`: Theorem 29.
* `Papers.lipics_itcs_2026_8.reversibilizeTwoPremise_stronglySound`,
  `Papers.lipics_itcs_2026_8.frege_literal_reversibilization_unsound`: Frege rule
  reversibilization and sign counterexample.
-/

public section

namespace Papers.lipics_itcs_2026_8

open Cslib.Logic.PL

/-! ### Section 4.3: `RevRes(k)`, `Res(k)`, and `u-wRes(k)` -/

section RevResK

/-- A `k`-conjunction term: a conjunction of at most `k` literals (`Cslib.Logic.PL.Term V`). -/
@[ext]
structure KTerm (V : Type*) (k : ℕ) where
  /-- The list of conjunct literals. -/
  lits : Term V
  /-- Length bound `≤ k`. -/
  length_le : lits.length ≤ k

variable {V : Type*} {k : ℕ}

/-- Term system for `k`-conjunctions: evaluation is `Term.eval`, size is `1 + length`, and width is
`length` (the number of literals in the conjunction). -/
def kTermSystem (V : Type*) (k : ℕ) : TermSystem V (KTerm V k) where
  eval σ t := Term.eval σ t.lits
  size t := 1 + t.lits.length
  width t := t.lits.length

/-- Construct a singleton `k`-term from a literal (for `1 ≤ k`). -/
def KTerm.singleton (hk : 1 ≤ k) (l : Literal V) : KTerm V k where
  lits := [l]
  length_le := hk

/-- The complementary clause `⋁_{l ∈ t} ¬l` of a `k`-conjunction `t`, represented as a multiset of
singleton `k`-terms. -/
def KTerm.negClause (hk : 1 ≤ k) (t : KTerm V k) : TClause (KTerm V k) :=
  (t.lits.map fun l => KTerm.singleton hk l.negate : Multiset (KTerm V k))

/-- `t` and `t.negClause hk` are exact Boolean complements under every assignment `σ`. -/
theorem KTerm.clauseEval_negClause_iff (hk : 1 ≤ k) (σ : V → Bool) (t : KTerm V k) :
    clauseEval (kTermSystem V k) σ (t.negClause hk) ↔ (kTermSystem V k).eval σ t = false := by
  rw [clauseEval_iff]
  simp only [KTerm.negClause, Multiset.mem_coe, List.mem_map, kTermSystem]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hfalse⟩
    simp only [KTerm.singleton, Term.eval_cons, Term.eval_nil, Bool.and_true,
      Literal.eval_negate, Bool.not_eq_true'] at hfalse
    rw [Bool.eq_false_iff]
    intro htrue
    have h := (Term.eval_eq_true_iff σ t.lits).mp htrue l hl
    rw [← Literal.eval_eq_true_iff] at h
    rw [h] at hfalse
    cases hfalse
  · intro hfalse
    have hnot : ¬ (Term.eval σ t.lits = true) := by simp [hfalse]
    rw [Term.eval_eq_true_iff] at hnot
    push Not at hnot
    obtain ⟨l, hl, hne⟩ := hnot
    refine ⟨KTerm.singleton hk l.negate, ⟨l, hl, rfl⟩, ?_⟩
    simp only [KTerm.singleton, Term.eval_cons, Term.eval_nil, Bool.and_true,
      Literal.eval_negate, Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro htrue
    exact hne ((Literal.eval_eq_true_iff σ l).mp htrue)

theorem KTerm.clauseWidth_negClause (hk : 1 ≤ k) (t : KTerm V k) :
    clauseWidth (kTermSystem V k) (t.negClause hk) = t.lits.length := by
  rw [clauseWidth_eq]
  simp only [KTerm.negClause, Multiset.map_coe, List.map_map, Function.comp_def, kTermSystem,
    KTerm.singleton, List.length_singleton, Multiset.sum_coe, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one]

theorem KTerm.clauseSize_negClause (hk : 1 ≤ k) (t : KTerm V k) :
    clauseSize (kTermSystem V k) (t.negClause hk) = 1 + 2 * t.lits.length := by
  rw [clauseSize_eq]
  simp only [KTerm.negClause, Multiset.map_coe, List.map_map, Function.comp_def, kTermSystem,
    KTerm.singleton, List.length_singleton, Multiset.sum_coe, List.map_const', List.sum_replicate,
    smul_eq_mul]
  omega

/-- Strongly sound, reversible rules of `RevRes(k)` (Section 4.3, with repaired Cut conclusion `C`
and strongly sound reversible `∧`-Introduction
`{C ∨ T₁, C ∨ T₂} ↔ {C ∨ (T₁ ∧ T₂), C ∨ T₁ ∨ T₂}`). -/
inductive RevResKRule (V : Type*) (k : ℕ) (hk : 1 ≤ k) : Rule (KTerm V k) → Prop
  /-- Reversible Weakening on a `k`-term `t`: `{C} ⊢ {C ∨ t, C ∨ ¬t}`. -/
  | weaken (C : TClause (KTerm V k)) (t : KTerm V k) :
      RevResKRule V k hk ({C}, {C + {t}, C + t.negClause hk})
  /-- Reversible Cut on a `k`-term `t`: `{C ∨ t, C ∨ ¬t} ⊢ {C}`. -/
  | cut (C : TClause (KTerm V k)) (t : KTerm V k) :
      RevResKRule V k hk ({C + {t}, C + t.negClause hk}, {C})
  /-- Excluded Middle: `∅ ⊢ {C ∨ t ∨ ¬t}`. -/
  | em (C : TClause (KTerm V k)) (t : KTerm V k) :
      RevResKRule V k hk (0, {C + {t} + t.negClause hk})
  /-- Reversed Excluded Middle: `{C ∨ t ∨ ¬t} ⊢ ∅`. -/
  | revEm (C : TClause (KTerm V k)) (t : KTerm V k) :
      RevResKRule V k hk ({C + {t} + t.negClause hk}, 0)
  /-- Strongly sound reversible `∧`-Introduction:
  `{C ∨ t₁, C ∨ t₂} ⊢ {C ∨ (t₁ ∧ t₂), C ∨ t₁ ∨ t₂}`. -/
  | andIntro (C : TClause (KTerm V k)) (t₁ t₂ : KTerm V k)
      (hlen : t₁.lits.length + t₂.lits.length ≤ k) :
      RevResKRule V k hk
        ({C + {t₁}, C + {t₂}},
         {C + {⟨t₁.lits ++ t₂.lits, by simpa [List.length_append] using hlen⟩},
          C + {t₁, t₂}})
  /-- Reverse of strongly sound `∧`-Introduction. -/
  | revAndIntro (C : TClause (KTerm V k)) (t₁ t₂ : KTerm V k)
      (hlen : t₁.lits.length + t₂.lits.length ≤ k) :
      RevResKRule V k hk
        ({C + {⟨t₁.lits ++ t₂.lits, by simpa [List.length_append] using hlen⟩},
          C + {t₁, t₂}},
         {C + {t₁}, C + {t₂}})

/-- The rule set of `RevRes(k)`. -/
def revResKRules (V : Type*) (k : ℕ) (hk : 1 ≤ k) : RuleSet (KTerm V k) :=
  { r | RevResKRule V k hk r }

/-- The rule set of `Res(k) = RevRes(k) + Copy`. -/
def resKRules (V : Type*) (k : ℕ) (hk : 1 ≤ k) : RuleSet (KTerm V k) :=
  withCopy (revResKRules V k hk)

private theorem term_eval_append (σ : V → Bool) (t₁ t₂ : Term V) :
    Term.eval σ (t₁ ++ t₂) = (Term.eval σ t₁ && Term.eval σ t₂) := by
  simp [Term.eval, List.all_append]

private theorem andIntro_falsifiedCount_eq (C : TClause (KTerm V k)) (t₁ t₂ : KTerm V k)
    (hlen : t₁.lits.length + t₂.lits.length ≤ k) (σ : V → Bool) :
    falsifiedCount (kTermSystem V k) σ
      ({C + {t₁}, C + {t₂}} : Multiset (TClause (KTerm V k))) =
    falsifiedCount (kTermSystem V k) σ
      ({C + {⟨t₁.lits ++ t₂.lits, by simpa [List.length_append] using hlen⟩},
        C + {t₁, t₂}} : Multiset (TClause (KTerm V k))) := by
  let t₁₂ : KTerm V k := ⟨t₁.lits ++ t₂.lits, by simpa [List.length_append] using hlen⟩
  have h1 : ({C + {t₁}, C + {t₂}} : Multiset (TClause (KTerm V k))) =
      {C + {t₁}} + {C + {t₂}} := rfl
  have h2 : ({C + {t₁₂}, C + {t₁, t₂}} : Multiset (TClause (KTerm V k))) =
      {C + {t₁₂}} + {C + {t₁, t₂}} := rfl
  rw [h1, h2, falsifiedCount_add, falsifiedCount_add]
  by_cases hC : clauseEval (kTermSystem V k) σ C
  · rw [falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC))]
  · have ht₁₂ : (kTermSystem V k).eval σ t₁₂ =
        ((kTermSystem V k).eval σ t₁ && (kTermSystem V k).eval σ t₂) :=
      term_eval_append σ t₁.lits t₂.lits
    have hdisj : clauseEval (kTermSystem V k) σ (C + {t₁, t₂}) ↔
        (kTermSystem V k).eval σ t₁ = true ∨ (kTermSystem V k).eval σ t₂ = true := by
      rw [show ({t₁, t₂} : TClause (KTerm V k)) = {t₁} + {t₂} from rfl,
        clauseEval_add, clauseEval_add, clauseEval_singleton, clauseEval_singleton]
      simp [hC]
    cases h1b : (kTermSystem V k).eval σ t₁ <;> cases h2b : (kTermSystem V k).eval σ t₂
    · have ha : ¬ clauseEval (kTermSystem V k) σ (C + {t₁}) := by
        simp [clauseEval_add, hC, h1b]
      have hb : ¬ clauseEval (kTermSystem V k) σ (C + {t₂}) := by
        simp [clauseEval_add, hC, h2b]
      have hc : ¬ clauseEval (kTermSystem V k) σ (C + {t₁₂}) := by
        simp [clauseEval_add, hC, ht₁₂, h1b, h2b]
      have hd : ¬ clauseEval (kTermSystem V k) σ (C + {t₁, t₂}) := by
        rw [hdisj]; simp [h1b, h2b]
      rw [falsifiedCount_singleton_of_not_eval _ ha, falsifiedCount_singleton_of_not_eval _ hb,
        falsifiedCount_singleton_of_not_eval _ hc, falsifiedCount_singleton_of_not_eval _ hd]
    · have ha : ¬ clauseEval (kTermSystem V k) σ (C + {t₁}) := by
        simp [clauseEval_add, hC, h1b]
      have hb : clauseEval (kTermSystem V k) σ (C + {t₂}) := by
        simp [clauseEval_add, h2b]
      have hc : ¬ clauseEval (kTermSystem V k) σ (C + {t₁₂}) := by
        simp [clauseEval_add, hC, ht₁₂, h1b, h2b]
      have hd : clauseEval (kTermSystem V k) σ (C + {t₁, t₂}) := by
        rw [hdisj]; simp [h2b]
      rw [falsifiedCount_singleton_of_not_eval _ ha, falsifiedCount_singleton_of_eval _ hb,
        falsifiedCount_singleton_of_not_eval _ hc, falsifiedCount_singleton_of_eval _ hd]
    · have ha : clauseEval (kTermSystem V k) σ (C + {t₁}) := by
        simp [clauseEval_add, h1b]
      have hb : ¬ clauseEval (kTermSystem V k) σ (C + {t₂}) := by
        simp [clauseEval_add, hC, h2b]
      have hc : ¬ clauseEval (kTermSystem V k) σ (C + {t₁₂}) := by
        simp [clauseEval_add, hC, ht₁₂, h1b, h2b]
      have hd : clauseEval (kTermSystem V k) σ (C + {t₁, t₂}) := by
        rw [hdisj]; simp [h1b]
      rw [falsifiedCount_singleton_of_eval _ ha, falsifiedCount_singleton_of_not_eval _ hb,
        falsifiedCount_singleton_of_not_eval _ hc, falsifiedCount_singleton_of_eval _ hd]
    · have ha : clauseEval (kTermSystem V k) σ (C + {t₁}) := by
        simp [clauseEval_add, h1b]
      have hb : clauseEval (kTermSystem V k) σ (C + {t₂}) := by
        simp [clauseEval_add, h2b]
      have hc : clauseEval (kTermSystem V k) σ (C + {t₁₂}) := by
        simp [clauseEval_add, ht₁₂, h1b, h2b]
      have hd : clauseEval (kTermSystem V k) σ (C + {t₁, t₂}) := by
        rw [hdisj]; simp [h1b]
      rw [falsifiedCount_singleton_of_eval _ ha, falsifiedCount_singleton_of_eval _ hb,
        falsifiedCount_singleton_of_eval _ hc, falsifiedCount_singleton_of_eval _ hd]

private theorem weaken_kTerm_falsifiedCount_eq (hk : 1 ≤ k) (C : TClause (KTerm V k))
    (t : KTerm V k) (σ : V → Bool) :
    falsifiedCount (kTermSystem V k) σ ({C} : Multiset (TClause (KTerm V k))) =
    falsifiedCount (kTermSystem V k) σ
      ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) := by
  rw [show ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) =
    {C + {t}} + {C + t.negClause hk} from rfl, falsifiedCount_add]
  by_cases hC : clauseEval (kTermSystem V k) σ C
  · rw [falsifiedCount_singleton_of_eval _ hC,
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC)),
      falsifiedCount_singleton_of_eval _ ((clauseEval_add ..).mpr (.inl hC))]
  · rw [falsifiedCount_singleton_of_not_eval _ hC]
    cases ht : (kTermSystem V k).eval σ t
    · have h1 : ¬ clauseEval (kTermSystem V k) σ (C + {t}) := by
        simp [clauseEval_add, hC, ht]
      have h2 : clauseEval (kTermSystem V k) σ (C + t.negClause hk) :=
        (clauseEval_add ..).mpr (.inr ((KTerm.clauseEval_negClause_iff hk σ t).mpr ht))
      rw [falsifiedCount_singleton_of_not_eval _ h1, falsifiedCount_singleton_of_eval _ h2]
    · have h1 : clauseEval (kTermSystem V k) σ (C + {t}) := by
        simp [clauseEval_add, ht]
      have h2 : ¬ clauseEval (kTermSystem V k) σ (C + t.negClause hk) := by
        rw [clauseEval_add, KTerm.clauseEval_negClause_iff hk σ t]
        simp [hC, ht]
      rw [falsifiedCount_singleton_of_eval _ h1, falsifiedCount_singleton_of_not_eval _ h2]

/-- `RevRes(k)` is reversible (Definition 13). -/
theorem revResKRules_isReversible (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    IsReversible (kTermSystem V k) (revResKRules V k hk) := by
  rw [isReversible_iff]
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [isStronglySoundRule_iff]
    intro σ
    rcases hr with ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t₁, t₂, hlen⟩ | ⟨C, t₁, t₂, hlen⟩
    · exact weaken_kTerm_falsifiedCount_eq hk C t σ
    · exact (weaken_kTerm_falsifiedCount_eq hk C t σ).symm
    · have htaut : clauseEval (kTermSystem V k) σ (C + {t} + t.negClause hk) := by
        cases ht : (kTermSystem V k).eval σ t
        · exact (clauseEval_add ..).mpr (.inr ((KTerm.clauseEval_negClause_iff hk σ t).mpr ht))
        · exact (clauseEval_add ..).mpr (.inl ((clauseEval_add ..).mpr (.inr (by simp [ht]))))
      rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ htaut]
    · have htaut : clauseEval (kTermSystem V k) σ (C + {t} + t.negClause hk) := by
        cases ht : (kTermSystem V k).eval σ t
        · exact (clauseEval_add ..).mpr (.inr ((KTerm.clauseEval_negClause_iff hk σ t).mpr ht))
        · exact (clauseEval_add ..).mpr (.inl ((clauseEval_add ..).mpr (.inr (by simp [ht]))))
      rw [falsifiedCount_zero, falsifiedCount_singleton_of_eval _ htaut]
    · exact andIntro_falsifiedCount_eq C t₁ t₂ hlen σ
    · exact (andIntro_falsifiedCount_eq C t₁ t₂ hlen σ).symm
  · intro F G hr
    rcases hr with ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t₁, t₂, hlen⟩ | ⟨C, t₁, t₂, hlen⟩
    · exact RevResKRule.cut C t
    · exact RevResKRule.weaken C t
    · exact RevResKRule.revEm C t
    · exact RevResKRule.em C t
    · exact RevResKRule.revAndIntro C t₁ t₂ hlen
    · exact RevResKRule.andIntro C t₁ t₂ hlen

private theorem multiset_map_pair {α β : Type*} (f : α → β) (a b : α) :
    ({a, b} : Multiset α).map f = {f a, f b} := rfl

/-- `RevRes(k)` is stable under weakening (Definition 7). -/
theorem revResKRules_stableUnderWeakening (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    StableUnderWeakening (revResKRules V k hk) := by
  rw [stableUnderWeakening_iff]
  intro F G hr u
  have hmem : ∀ r, RevResKRule V k hk r → r ∈ revResKRules V k hk := fun _ h => h
  rcases hr with ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t⟩ | ⟨C, t₁, t₂, hlen⟩ | ⟨C, t₁, t₂, hlen⟩
  · simp only [multiset_map_pair, Multiset.map_singleton]
    rw [add_right_comm C {t} {u}, add_right_comm C (t.negClause hk) {u}]
    exact hmem _ (RevResKRule.weaken (C + {u}) t)
  · simp only [multiset_map_pair, Multiset.map_singleton]
    rw [add_right_comm C {t} {u}, add_right_comm C (t.negClause hk) {u}]
    exact hmem _ (RevResKRule.cut (C + {u}) t)
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm (C + {t}) (t.negClause hk) {u}, add_right_comm C {t} {u}]
    exact hmem _ (RevResKRule.em (C + {u}) t)
  · simp only [Multiset.map_singleton, Multiset.map_zero]
    rw [add_right_comm (C + {t}) (t.negClause hk) {u}, add_right_comm C {t} {u}]
    exact hmem _ (RevResKRule.revEm (C + {u}) t)
  · simp only [multiset_map_pair]
    rw [add_right_comm C {t₁} {u}, add_right_comm C {t₂} {u},
      add_right_comm C ({⟨t₁.lits ++ t₂.lits, by simp; omega⟩} : TClause (KTerm V k)) {u},
      add_right_comm C ({t₁, t₂} : TClause (KTerm V k)) {u}]
    exact hmem _ (RevResKRule.andIntro (C + {u}) t₁ t₂ hlen)
  · simp only [multiset_map_pair]
    rw [add_right_comm C {t₁} {u}, add_right_comm C {t₂} {u},
      add_right_comm C ({⟨t₁.lits ++ t₂.lits, by simp; omega⟩} : TClause (KTerm V k)) {u},
      add_right_comm C ({t₁, t₂} : TClause (KTerm V k)) {u}]
    exact hmem _ (RevResKRule.revAndIntro (C + {u}) t₁ t₂ hlen)

/-- Explicit weakening derivation in `RevRes(k)` of polynomial size and width `≤ width (C + D)`. -/
private theorem revResKWeaken (hk : 1 ≤ k) (C D : TClause (KTerm V k)) :
    ∃ (rem : Multiset (TClause (KTerm V k)))
      (d : Derivation (revResKRules V k hk) {C} ({C + D} + rem)),
      d.stepSize (kTermSystem V k) ≤
        6 * D.card * (clauseSize (kTermSystem V k) C + clauseSize (kTermSystem V k) D) ∧
      d.width (kTermSystem V k) ≤ clauseWidth (kTermSystem V k) (C + D) := by
  induction D using Multiset.induction generalizing C with
  | empty =>
    refine ⟨0, (Derivation.refl {C}).cast rfl (by simp),
      by simp only [Derivation.stepSize_cast, Derivation.stepSize_refl, Nat.zero_le], ?_⟩
    simp only [Derivation.width_cast, Derivation.width_refl, multisetWidth_singleton, add_zero,
      le_refl]
  | cons t D ih =>
    have hwk : ({C}, {C + {t}, C + t.negClause hk}) ∈ revResKRules V k hk :=
      RevResKRule.weaken C t
    let step1 : Derivation (revResKRules V k hk) {C} ({C + {t}} + {C + t.negClause hk}) :=
      (Derivation.single _ _ 0 hwk).cast (add_zero _) (by rw [add_zero]; rfl)
    obtain ⟨rem', d_rest, hstep', hwid'⟩ := ih (C + {t})
    let d_all : Derivation (revResKRules V k hk) {C}
        ({C + (t ::ₘ D)} + ({C + t.negClause hk} + rem')) :=
      step1.append ((d_rest.addFrame {C + t.negClause hk}).cast rfl (by
        have hEq : C + {t} + D = C + (t ::ₘ D) := by rw [add_assoc, Multiset.singleton_add]
        rw [hEq]
        ac_rfl))
    refine ⟨{C + t.negClause hk} + rem', d_all, ?_, ?_⟩
    · have hsz_t : clauseSize (kTermSystem V k) {t} = 1 + (1 + t.lits.length) := by
        rw [clauseSize_eq]; simp [kTermSystem]
      have hsz_Ct : clauseSize (kTermSystem V k) (C + {t}) =
          clauseSize (kTermSystem V k) C + (1 + t.lits.length) := by
        have := clauseSize_add (kTermSystem V k) C {t}
        omega
      have hsz_Cneg : clauseSize (kTermSystem V k) (C + t.negClause hk) =
          clauseSize (kTermSystem V k) C + 2 * t.lits.length := by
        have := clauseSize_add (kTermSystem V k) C (t.negClause hk)
        have hneg := KTerm.clauseSize_negClause hk t
        omega
      have hsz_tD : clauseSize (kTermSystem V k) (t ::ₘ D) =
          (1 + t.lits.length) + clauseSize (kTermSystem V k) D := by
        rw [← Multiset.singleton_add]
        have := clauseSize_add (kTermSystem V k) {t} D
        omega
      have hC1 : 1 ≤ clauseSize (kTermSystem V k) C := one_le_clauseSize _ C
      have hD1 : 1 ≤ clauseSize (kTermSystem V k) D := one_le_clauseSize _ D
      have hs1 : step1.stepSize (kTermSystem V k) ≤
          6 * (clauseSize (kTermSystem V k) C + clauseSize (kTermSystem V k) (t ::ₘ D)) := by
        simp only [step1, Derivation.stepSize_cast, Derivation.stepSize_single,
          multisetSize_singleton]
        have hpair : multisetSize (kTermSystem V k)
            ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) =
            clauseSize (kTermSystem V k) (C + {t}) +
            clauseSize (kTermSystem V k) (C + t.negClause hk) := by
          rw [show ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) =
            {C + {t}} + {C + t.negClause hk} from rfl, multisetSize_add,
            multisetSize_singleton, multisetSize_singleton]
        rw [hpair, hsz_Ct, hsz_Cneg, hsz_tD]
        omega
      have hs2 : d_rest.stepSize (kTermSystem V k) ≤
          6 * D.card * (clauseSize (kTermSystem V k) C +
            clauseSize (kTermSystem V k) (t ::ₘ D)) := by
        rw [hsz_Ct] at hstep'
        rw [hsz_tD]
        have : clauseSize (kTermSystem V k) C + (1 + t.lits.length) +
            clauseSize (kTermSystem V k) D =
            clauseSize (kTermSystem V k) C + ((1 + t.lits.length) +
            clauseSize (kTermSystem V k) D) := by omega
        rwa [this] at hstep'
      have htot : d_all.stepSize (kTermSystem V k) =
          step1.stepSize (kTermSystem V k) + d_rest.stepSize (kTermSystem V k) := by
        simp only [d_all, Derivation.stepSize_append, Derivation.stepSize_cast,
          Derivation.stepSize_addFrame]
      rw [htot, Multiset.card_cons]
      nlinarith
    · have hw_t : clauseWidth (kTermSystem V k) {t} = t.lits.length := by
        simp [kTermSystem]
      have hw_neg : clauseWidth (kTermSystem V k) (t.negClause hk) = t.lits.length :=
        KTerm.clauseWidth_negClause hk t
      have hw_tD' : clauseWidth (kTermSystem V k) (t ::ₘ D) =
          t.lits.length + clauseWidth (kTermSystem V k) D := by
        rw [← Multiset.singleton_add, clauseWidth_add, hw_t]
      have hw_tD : clauseWidth (kTermSystem V k) (C + (t ::ₘ D)) =
          clauseWidth (kTermSystem V k) C + t.lits.length + clauseWidth (kTermSystem V k) D := by
        rw [clauseWidth_add, hw_tD']
        omega
      have hw1 : step1.width (kTermSystem V k) ≤
          clauseWidth (kTermSystem V k) (C + (t ::ₘ D)) := by
        simp only [step1, Derivation.width_cast, Derivation.width_single_eq, add_zero,
          multisetWidth_singleton]
        have hpair : multisetWidth (kTermSystem V k)
            ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) =
            clauseWidth (kTermSystem V k) C + t.lits.length := by
          rw [show ({C + {t}, C + t.negClause hk} : Multiset (TClause (KTerm V k))) =
            {C + {t}} + {C + t.negClause hk} from rfl, multisetWidth_add,
            multisetWidth_singleton, multisetWidth_singleton, clauseWidth_add, clauseWidth_add,
            hw_t, hw_neg, max_self]
        rw [hpair, hw_tD]
        omega
      have hw2 : d_rest.width (kTermSystem V k) ≤
          clauseWidth (kTermSystem V k) (C + (t ::ₘ D)) := by
        rw [clauseWidth_add, clauseWidth_add, hw_t] at hwid'
        rw [hw_tD]
        omega
      simp only [d_all, Derivation.width_append, Derivation.width_cast, Derivation.width_addFrame,
        multisetWidth_singleton, clauseWidth_add, hw_neg, hw_tD']
      rw [hw_tD] at hw1 hw2
      omega

/-- `RevRes(k)` admits efficient weakening (Definition 16). -/
noncomputable def revResKRules_admitsEfficientWeakening (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    AdmitsEfficientWeakening (kTermSystem V k) (revResKRules V k hk) where
  stable := revResKRules_stableUnderWeakening V k hk
  poly := 6 * Polynomial.X ^ 2 + Polynomial.X
  weaken C D := by
    obtain ⟨rem, d, hstep, hwid⟩ := revResKWeaken hk C D
    have hDcard : D.card ≤ clauseSize (kTermSystem V k) D := by
      have h1 : ∀ t : KTerm V k, 1 ≤ (kTermSystem V k).size t := fun t => by
        simp [kTermSystem]
      have hsum : ∀ M : Multiset (KTerm V k), M.card ≤ (M.map (kTermSystem V k).size).sum := by
        intro M
        induction M using Multiset.induction with
        | empty => simp
        | cons t M ih =>
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have ht := h1 t
          omega
      have := hsum D
      rw [clauseSize_eq]
      omega
    refine ⟨{C + D} + rem, d, Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _)), ?_, hwid⟩
    rw [d.size_eq, multisetSize_singleton]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith

/-- **Theorem 28 (without terminals)**: `Res(k) ⋏ u-wRes(k)` is polynomially equivalent to
`RevRes(k)` (for every `k ≥ 1`). -/
theorem theorem28_revResK_intersection (hk : 1 ≤ k) {φ : Formula (KTerm V k)} {S w : ℕ} :
    (∀ (π_res : Refutation (resKRules V k hk) φ)
        (π_uw : WeightedRefutation (revResKRules V k hk) φ),
      π_res.size (kTermSystem V k) ≤ S → π_uw.size (kTermSystem V k) ≤ S →
      π_res.width (kTermSystem V k) ≤ w → π_uw.width (kTermSystem V k) ≤ w →
      ∃ π_rev : Refutation (revResKRules V k hk) φ,
        π_rev.size (kTermSystem V k) ≤
          (intersectionPoly (revResKRules_admitsEfficientWeakening V k hk).poly).eval (2 * S) ∧
        π_rev.width (kTermSystem V k) ≤ 2 * w) ∧
    (∀ π_rev : Refutation (revResKRules V k hk) φ,
      ∃ (π_res : Refutation (resKRules V k hk) φ)
        (π_uw : WeightedRefutation (revResKRules V k hk) φ),
        π_res.size (kTermSystem V k) = π_rev.size (kTermSystem V k) ∧
        π_res.width (kTermSystem V k) = π_rev.width (kTermSystem V k) ∧
        π_uw.size (kTermSystem V k) ≤ 7 * π_rev.size (kTermSystem V k) ∧
        π_uw.width (kTermSystem V k) ≤ π_rev.width (kTermSystem V k)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat (ts := kTermSystem V k)
        (fun _ _ => (revResKRules_isReversible V k hk).symm) π_uw
    exact theorem21_intersection (revResKRules_isReversible V k hk)
      (revResKRules_admitsEfficientWeakening V k hk) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revP_to_inter (ts := kTermSystem V k) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted (ts := kTermSystem V k) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

/-- **Theorem 28 (with terminals)**: `Res(k) ⋏ u-wResT(k)` is polynomially equivalent to
`RevResT(k)` (for every `k ≥ 1`). -/
theorem theorem28_revResTK_intersection (hk : 1 ≤ k) {φ : Formula (KTerm V k)} {S w : ℕ} :
    (∀ (π_res : Refutation (resKRules V k hk) φ)
        (π_uw : WeightedTermRefutation (revResKRules V k hk) φ),
      π_res.size (kTermSystem V k) ≤ S → π_uw.size (kTermSystem V k) ≤ S →
      π_res.width (kTermSystem V k) ≤ w → π_uw.width (kTermSystem V k) ≤ w →
      ∃ π_rev : TermRefutation (revResKRules V k hk) φ,
        π_rev.size (kTermSystem V k) ≤
          (intersectionTermPoly (revResKRules_admitsEfficientWeakening V k hk).poly).eval (2 * S) ∧
        π_rev.width (kTermSystem V k) ≤ 2 * w) ∧
    (∀ π_rev : TermRefutation (revResKRules V k hk) φ,
      ∃ (π_res : Refutation (resKRules V k hk) φ)
        (π_uw : WeightedTermRefutation (revResKRules V k hk) φ),
        π_res.size (kTermSystem V k) = π_rev.size (kTermSystem V k) ∧
        π_res.width (kTermSystem V k) = π_rev.width (kTermSystem V k) ∧
        π_uw.size (kTermSystem V k) ≤ 7 * π_rev.size (kTermSystem V k) ∧
        π_uw.width (kTermSystem V k) ≤ π_rev.width (kTermSystem V k)) := by
  constructor
  · intro π_res π_uw hS1 hS2 hw1 hw2
    obtain ⟨π_cat, hcat_sz, hcat_wd⟩ :=
      lemma34_weighted_to_cat_terminals (ts := kTermSystem V k)
        (fun _ _ => (revResKRules_isReversible V k hk).symm) π_uw
    exact theorem21_intersection_terminals (revResKRules_isReversible V k hk)
      (revResKRules_admitsEfficientWeakening V k hk) π_res π_cat
      (hS1.trans (by omega)) (hcat_sz.trans (by omega)) hw1 (hcat_wd.trans hw2)
  · intro π_rev
    obtain ⟨π_res, π_cat, hs1, hw1, hs2, hw2⟩ :=
      theorem21_revPT_to_inter (ts := kTermSystem V k) π_rev
    obtain ⟨π_uw, huw_sz, huw_wd⟩ :=
      lemma34_cat_to_weighted_terminals (ts := kTermSystem V k) π_cat
    exact ⟨π_res, π_uw, hs1, hw1, hs2 ▸ huw_sz, hw2 ▸ huw_wd⟩

/-! #### Counterexamples for the literal `∧-Introduction` rule of Section 4.3 -/

/-- Counterexample (Section 4.3, `paper.md:429`): the literal `∧-Introduction` rule
`{C ∨ l₁, C ∨ l₂} ⊢ {C ∨ (l₁ ∧ l₂)}` (without the extra conclusion clause `C ∨ l₁ ∨ l₂`) is
**not** strongly sound for any `k ≥ 2`: under an assignment falsifying `l₁` and `l₂`, the premise
multiset has 2 falsified clauses while the conclusion has only 1. -/
theorem resK_literal_andIntro_not_stronglySound (hk : 2 ≤ k) (v : V) :
    let hk1 : 1 ≤ k := le_trans (by omega) hk
    let l : KTerm V k := KTerm.singleton hk1 (v, true)
    let conj : KTerm V k := ⟨[(v, true), (v, true)], hk⟩
    ¬ IsStronglySoundRule (kTermSystem V k) ({{l}, {l}}, {{conj}}) := by
  intro hk1 l conj hss
  have h0 := hss.eq (fun _ => false)
  have hfl : ¬ clauseEval (kTermSystem V k) (fun _ => false) {l} := by
    simp [clauseEval_singleton, kTermSystem, l, KTerm.singleton]
  have hfc : ¬ clauseEval (kTermSystem V k) (fun _ => false) {conj} := by
    simp [clauseEval_singleton, kTermSystem, conj]
  have h1 : falsifiedCount (kTermSystem V k) (fun _ => false) ({{l}, {l}} : Multiset _) = 2 := by
    rw [show ({{l}, {l}} : Multiset (TClause (KTerm V k))) = {{l}} + {{l}} from rfl,
      falsifiedCount_add, falsifiedCount_singleton_of_not_eval _ hfl]
  have h2 : falsifiedCount (kTermSystem V k) (fun _ => false) ({{conj}} : Multiset _) = 1 :=
    falsifiedCount_singleton_of_not_eval _ hfc
  rw [h1, h2] at h0
  omega

/-- Stronger counterexample for Section 4.3 (`paper.md:429`): adjoining the literal `∧-Introduction`
rule `{C ∨ l₁, C ∨ l₂} ⊢ {C ∨ (l₁ ∧ l₂)}` and its reverse to `RevRes(k)` makes the catalytic system
**unsound**: it refutes the empty (satisfiable!) formula `∅` using catalyst `{{x}, {¬x}}`. -/
theorem resK_literal_andIntro_catalytic_refutes_empty (hk : 2 ≤ k) (v : V) :
    let hk1 : 1 ≤ k := le_trans (by omega) hk
    let R_lit : RuleSet (KTerm V k) :=
      revResKRules V k hk1 ∪
        { r | ∃ (C : TClause (KTerm V k)) (l₁ l₂ : Literal V),
            r = ({C + {KTerm.singleton hk1 l₁}, C + {KTerm.singleton hk1 l₂}},
                 {C + {⟨[l₁, l₂], hk⟩}}) ∨
            r = ({C + {⟨[l₁, l₂], hk⟩}},
                 {C + {KTerm.singleton hk1 l₁}, C + {KTerm.singleton hk1 l₂}}) }
    FormulaSatisfiable (kTermSystem V k) (∅ : Formula (KTerm V k)) ∧
      Nonempty (CatRefutation R_lit (∅ : Formula (KTerm V k))) := by
  intro hk1 R_lit
  refine ⟨(formulaSatisfiable_iff ..).mpr ⟨fun _ => false, fun _ h => False.elim h⟩, ?_⟩
  -- Helper: in `R_lit`, we can duplicate any singleton literal clause `{l}`: `{{l}} ⊢ {{l}, {l}}`!
  have hdup : ∀ l : Literal V,
      Nonempty (Derivation R_lit {{KTerm.singleton hk1 l}}
        {{KTerm.singleton hk1 l}, {KTerm.singleton hk1 l}}) := by
    intro l
    let sl : KTerm V k := KTerm.singleton hk1 l
    let nl : KTerm V k := KTerm.singleton hk1 l.negate
    let d2 : KTerm V k := ⟨[l, l], hk⟩
    have hneg_sl : sl.negClause hk1 = {nl} := by simp [sl, nl, KTerm.negClause, KTerm.singleton]
    have hneg_d2 : d2.negClause hk1 = {nl, nl} := by
      simp [d2, nl, KTerm.negClause, KTerm.singleton]
      rfl
    have hr1 : ({({sl} : TClause (KTerm V k))},
        {{sl} + {d2}, {sl} + d2.negClause hk1}) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.weaken {sl} d2)
    have hr2 : ({{nl} + {sl} + sl.negClause hk1}, (0 : Multiset (TClause (KTerm V k)))) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.revEm {nl} sl)
    have hr3 : ((0 : Multiset (TClause (KTerm V k))), {0 + {d2} + d2.negClause hk1}) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.em 0 d2)
    have hr4 : ((0 : Multiset (TClause (KTerm V k))), {{d2} + {sl} + sl.negClause hk1}) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.em {d2} sl)
    have hr5 : ({{d2, nl} + {sl}, {d2, nl} + sl.negClause hk1}, {{d2, nl}}) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.cut {d2, nl} sl)
    have hr6 : ({{d2} + {sl}, {d2} + sl.negClause hk1}, {{d2}}) ∈ R_lit :=
      Set.mem_union_left _ (RevResKRule.cut {d2} sl)
    have hr7 : ({{d2}}, {{sl}, {sl}}) ∈ R_lit :=
      Set.mem_union_right _ ⟨0, l, l, Or.inr (by simp [d2, sl])⟩
    let s1 : Derivation R_lit {{sl}} ({{sl} + {d2}} + {{nl} + {sl} + sl.negClause hk1}) :=
      (Derivation.single _ _ 0 hr1).cast (by simp) (by
        rw [add_zero, show ({{sl} + {d2}, {sl} + d2.negClause hk1} : Multiset _) =
          {{sl} + {d2}} + {{sl} + d2.negClause hk1} from rfl, hneg_d2, hneg_sl]
        congr 2
        rw [show ({nl, nl} : TClause (KTerm V k)) = {nl} + {nl} from rfl]
        ac_rfl)
    let s2 : Derivation R_lit ({{sl} + {d2}} + {{nl} + {sl} + sl.negClause hk1}) ({{sl} + {d2}}) :=
      (Derivation.single _ _ {{sl} + {d2}} hr2).cast (by ac_rfl) (by simp)
    let s3 : Derivation R_lit ({{sl} + {d2}})
        ({{sl} + {d2}} + {{d2, nl} + sl.negClause hk1}) :=
      (Derivation.single _ _ {{sl} + {d2}} hr3).cast (by simp) (by
        rw [zero_add, hneg_d2, hneg_sl]
        have hEq : {d2} + ({nl, nl} : TClause (KTerm V k)) = {d2, nl} + {nl} := by
          rw [show ({nl, nl} : TClause (KTerm V k)) = {nl} + {nl} from rfl,
            show ({d2, nl} : TClause (KTerm V k)) = {d2} + {nl} from rfl]
          ac_rfl
        rw [hEq, add_comm])
    let s4 : Derivation R_lit ({{sl} + {d2}} + {{d2, nl} + sl.negClause hk1})
        ({{sl} + {d2}} + ({{d2, nl} + {sl}, {d2, nl} + sl.negClause hk1})) :=
      (Derivation.single _ _ ({{sl} + {d2}} + {{d2, nl} + sl.negClause hk1}) hr4).cast
        (by rw [zero_add]) (by
          rw [hneg_sl]
          have hEq : ({d2} : TClause (KTerm V k)) + {sl} + {nl} = {d2, nl} + {sl} := by
            rw [show ({d2, nl} : TClause (KTerm V k)) = {d2} + {nl} from rfl]
            ac_rfl
          have hpair : ({{d2, nl} + {sl}, {d2, nl} + {nl}} : Multiset (TClause (KTerm V k))) =
              {{d2, nl} + {sl}} + {{d2, nl} + {nl}} := rfl
          rw [hEq, hpair]
          ac_rfl)
    let s5 : Derivation R_lit ({{sl} + {d2}} + ({{d2, nl} + {sl}, {d2, nl} + sl.negClause hk1}))
        ({{d2} + {sl}, {d2} + sl.negClause hk1}) :=
      (Derivation.single _ _ {{sl} + {d2}} hr5).cast (by ac_rfl) (by
        rw [hneg_sl]
        have h1 : ({sl} : TClause (KTerm V k)) + {d2} = {d2} + {sl} := add_comm _ _
        have h2 : ({d2, nl} : TClause (KTerm V k)) = {d2} + {nl} := rfl
        rw [h1, h2,
          show ({{d2} + {sl}, {d2} + {nl}} : Multiset (TClause (KTerm V k))) =
            {{d2} + {sl}} + {{d2} + {nl}} from rfl, add_comm])
    let s6 : Derivation R_lit ({{d2} + {sl}, {d2} + sl.negClause hk1}) {{d2}} :=
      (Derivation.single _ _ 0 hr6).cast (by simp) (by simp)
    let s7 : Derivation R_lit {{d2}} {{sl}, {sl}} :=
      (Derivation.single _ _ 0 hr7).cast (by simp) (by simp)
    exact ⟨(((((s1.append s2).append s3).append s4).append s5).append s6).append s7⟩
  obtain ⟨dp⟩ := hdup (v, true)
  obtain ⟨dn⟩ := hdup (v, false)
  let px : KTerm V k := KTerm.singleton hk1 (v, true)
  let nx : KTerm V k := KTerm.singleton hk1 (v, false)
  have hneg_px : px.negClause hk1 = {nx} := by
    simp [px, nx, KTerm.negClause, KTerm.singleton, Std.Sat.Literal.negate]
  have hcut : ({0 + {px}, 0 + px.negClause hk1}, ({0} : Multiset (TClause (KTerm V k)))) ∈ R_lit :=
    Set.mem_union_left _ (RevResKRule.cut 0 px)
  let d_cat : Derivation R_lit ({{px}, {nx}} + 0) ({{px}, {nx}} + {0} + 0) :=
    ((dp.parallel dn).cast
      (by rw [add_zero]; rfl)
      (by
        change {{px}, {px}} + {{nx}, {nx}} =
          ({0 + {px}, 0 + px.negClause hk1} : Multiset _) + ({{px}, {nx}} : Multiset _)
        rw [zero_add, zero_add, hneg_px]
        have hp2 : ({{px}, {px}} : Multiset (TClause (KTerm V k))) = {{px}} + {{px}} := rfl
        have hn2 : ({{nx}, {nx}} : Multiset (TClause (KTerm V k))) = {{nx}} + {{nx}} := rfl
        have hpn : ({{px}, {nx}} : Multiset (TClause (KTerm V k))) = {{px}} + {{nx}} := rfl
        rw [hp2, hn2, hpn]
        ac_rfl)).append
      ((Derivation.single _ _ ({{px}, {nx}}) hcut).cast rfl (by
        rw [add_zero, add_comm]))
  exact ⟨{ catalyst := {{px}, {nx}}
           init := 0
           extra := 0
           init_mem := fun _ h => False.elim (Multiset.notMem_zero _ h)
           deriv := d_cat }⟩

end RevResK

/-! ### Section 4.4: Fragments of Frege (Bounded-Depth Circuits with Top `∨`-Gate) -/

section BoundedDepthFrege

/-- Unbounded fan-in bounded-depth Boolean formulas (circuits) in negation normal form over
variables `V`. A multiset of `BoundedDepthFormula V` (`TClause`) represents a bounded-depth
formula with a top `∨`-gate. -/
inductive BoundedDepthFormula (V : Type*) : Type _
  /-- Propositional literal `v` or `¬v`. -/
  | lit (l : Literal V) : BoundedDepthFormula V
  /-- Unbounded fan-in conjunction. -/
  | conj (fs : List (BoundedDepthFormula V)) : BoundedDepthFormula V
  /-- Unbounded fan-in disjunction. -/
  | disj (fs : List (BoundedDepthFormula V)) : BoundedDepthFormula V

namespace BoundedDepthFormula

variable {V : Type*}

/-- Boolean evaluation of a bounded-depth formula. -/
def eval (σ : V → Bool) : BoundedDepthFormula V → Bool
  | .lit l => Literal.eval σ l
  | .conj fs => fs.all (eval σ)
  | .disj fs => fs.any (eval σ)

/-- Alternation depth of a bounded-depth formula (literals have depth `0`). -/
def depth : BoundedDepthFormula V → ℕ
  | .lit _ => 0
  | .conj fs => 1 + (fs.map depth).foldr max 0
  | .disj fs => 1 + (fs.map depth).foldr max 0

/-- Formula size (number of nodes). -/
def size : BoundedDepthFormula V → ℕ
  | .lit _ => 1
  | .conj fs => 1 + (fs.map size).sum
  | .disj fs => 1 + (fs.map size).sum

/-- De Morgan negation of a bounded-depth formula, preserving depth and size identically. -/
def neg : BoundedDepthFormula V → BoundedDepthFormula V
  | .lit l => .lit l.negate
  | .conj fs => .disj (fs.map neg)
  | .disj fs => .conj (fs.map neg)

private theorem list_any_map_not {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = !q x) : l.any p = !l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, List.all_cons, h a (List.mem_cons_self ..), Bool.not_and]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_all_map_not {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = !q x) : l.all p = !l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, List.any_cons, h a (List.mem_cons_self ..), Bool.not_or]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

@[simp] theorem eval_neg (σ : V → Bool) : ∀ f : BoundedDepthFormula V, f.neg.eval σ = !f.eval σ
  | .lit l => by simp [neg, eval]
  | .conj fs => by
    simp only [neg, eval, List.any_map]
    exact list_any_map_not fs (eval σ ∘ neg) (eval σ) (fun x _ => eval_neg σ x)
  | .disj fs => by
    simp only [neg, eval, List.all_map]
    exact list_all_map_not fs (eval σ ∘ neg) (eval σ) (fun x _ => eval_neg σ x)

@[simp] theorem depth_neg : ∀ f : BoundedDepthFormula V, f.neg.depth = f.depth
  | .lit _ => by simp [neg, depth]
  | .conj fs => by
    simp only [neg, depth, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => depth_neg x
  | .disj fs => by
    simp only [neg, depth, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => depth_neg x

@[simp] theorem size_neg : ∀ f : BoundedDepthFormula V, f.neg.size = f.size
  | .lit _ => by simp [neg, size]
  | .conj fs => by
    simp only [neg, size, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => size_neg x
  | .disj fs => by
    simp only [neg, size, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => size_neg x

end BoundedDepthFormula

/-- A bounded-depth formula of depth at most `d`. -/
@[ext]
structure DepthFormula (V : Type*) (d : ℕ) where
  /-- Underlying formula. -/
  formula : BoundedDepthFormula V
  /-- Depth bound `≤ d`. -/
  depth_le : formula.depth ≤ d

/-- Term system of depth-`d` formulas (clauses are disjunctions of depth-`d` formulas, i.e.,
bounded-depth circuits with a top `∨`-gate). -/
def fregeTermSystem (V : Type*) (d : ℕ) : TermSystem V (DepthFormula V d) where
  eval σ f := f.formula.eval σ
  size f := f.formula.size
  width _ := 1

/-- **Theorem 29 (without terminals)**: let `F` be a blackboard proof system with a reversible
rule set `R` over depth-`d` circuits with a top `∨`-gate that admits efficient weakening. Then
`F^Copy ⋏ CatF` is polynomially equivalent to `F` (with `poly(S)` size and `O(w)` width). -/
theorem theorem29_frege_intersection {V : Type*} {d : ℕ} {R : RuleSet (DepthFormula V d)}
    (hrev : IsReversible (fregeTermSystem V d) R)
    (hW : AdmitsEfficientWeakening (fregeTermSystem V d) R)
    {φ : Formula (DepthFormula V d)} {S w : ℕ} :
    (∀ (π_copy : Refutation (withCopy R) φ) (π_cat : CatRefutation R φ),
      π_copy.size (fregeTermSystem V d) ≤ S → π_cat.size (fregeTermSystem V d) ≤ S →
      π_copy.width (fregeTermSystem V d) ≤ w → π_cat.width (fregeTermSystem V d) ≤ w →
      ∃ π_rev : Refutation R φ,
        π_rev.size (fregeTermSystem V d) ≤ (intersectionPoly hW.poly).eval S ∧
        π_rev.width (fregeTermSystem V d) ≤ 2 * w) ∧
    (∀ π_rev : Refutation R φ,
      ∃ (π_copy : Refutation (withCopy R) φ) (π_cat : CatRefutation R φ),
        π_copy.size (fregeTermSystem V d) = π_rev.size (fregeTermSystem V d) ∧
        π_copy.width (fregeTermSystem V d) = π_rev.width (fregeTermSystem V d) ∧
        π_cat.size (fregeTermSystem V d) = π_rev.size (fregeTermSystem V d) ∧
        π_cat.width (fregeTermSystem V d) = π_rev.width (fregeTermSystem V d)) :=
  ⟨fun π_copy π_cat hS1 hS2 hw1 hw2 =>
    theorem21_intersection hrev hW π_copy π_cat hS1 hS2 hw1 hw2,
   fun π_rev => theorem21_revP_to_inter π_rev⟩

/-- **Theorem 29 (with terminals)**: `F^Copy ⋏ CatF^T` is polynomially equivalent to `F^T`. -/
theorem theorem29_frege_intersection_terminals {V : Type*} {d : ℕ} {R : RuleSet (DepthFormula V d)}
    (hrev : IsReversible (fregeTermSystem V d) R)
    (hW : AdmitsEfficientWeakening (fregeTermSystem V d) R)
    {φ : Formula (DepthFormula V d)} {S w : ℕ} :
    (∀ (π_copy : Refutation (withCopy R) φ) (π_cat : CatTermRefutation R φ),
      π_copy.size (fregeTermSystem V d) ≤ S → π_cat.size (fregeTermSystem V d) ≤ S →
      π_copy.width (fregeTermSystem V d) ≤ w → π_cat.width (fregeTermSystem V d) ≤ w →
      ∃ π_rev : TermRefutation R φ,
        π_rev.size (fregeTermSystem V d) ≤ (intersectionTermPoly hW.poly).eval S ∧
        π_rev.width (fregeTermSystem V d) ≤ 2 * w) ∧
    (∀ π_rev : TermRefutation R φ,
      ∃ (π_copy : Refutation (withCopy R) φ) (π_cat : CatTermRefutation R φ),
        π_copy.size (fregeTermSystem V d) = π_rev.size (fregeTermSystem V d) ∧
        π_copy.width (fregeTermSystem V d) = π_rev.width (fregeTermSystem V d) ∧
        π_cat.size (fregeTermSystem V d) = π_rev.size (fregeTermSystem V d) ∧
        π_cat.width (fregeTermSystem V d) = π_rev.width (fregeTermSystem V d)) :=
  ⟨fun π_copy π_cat hS1 hS2 hw1 hw2 =>
    theorem21_intersection_terminals hrev hW π_copy π_cat hS1 hS2 hw1 hw2,
   fun π_rev => theorem21_revPT_to_inter π_rev⟩

/-- Reversibilization auxiliary formula `E₁ = {¬C₁ + ¬C₂ - ¬D < 1}` for a sound 2-premise Frege
rule `(C₁, C₂ ⊢ D)` (Section 4.4, with corrected polarity so `E₁` is falsified iff
`¬C₁ + ¬C₂ - ¬D ≥ 1`). -/
def reversibilizeE1 {V : Type*} (C₁ C₂ D : BoundedDepthFormula V) : BoundedDepthFormula V :=
  .disj [.conj [C₁, C₂], .conj [D.neg, C₁], .conj [D.neg, C₂]]

/-- Reversibilization auxiliary formula `E₂ = {¬C₁ + ¬C₂ - ¬D < 2}` for a sound 2-premise Frege
rule `(C₁, C₂ ⊢ D)`. -/
def reversibilizeE2 {V : Type*} (C₁ C₂ D : BoundedDepthFormula V) : BoundedDepthFormula V :=
  .disj [C₁, C₂, D.neg]

/-- **Frege rule reversibilization (Section 4.4)**: for any sound 2-premise rule `C₁, C₂ ⊢ D`,
the transformed rule `{C₁, C₂} ⊢ {D, E₁, E₂}` is strongly sound (preserves the exact count of
falsified formulas under every truth assignment). -/
theorem reversibilizeTwoPremise_stronglySound {V : Type*} (C₁ C₂ D : BoundedDepthFormula V)
    (hsound : ∀ σ : V → Bool, C₁.eval σ = true → C₂.eval σ = true → D.eval σ = true)
    (σ : V → Bool) :
    (if C₁.eval σ then 0 else 1) + (if C₂.eval σ then 0 else 1) =
    (if D.eval σ then 0 else 1) +
      (if (reversibilizeE1 C₁ C₂ D).eval σ then 0 else 1) +
      (if (reversibilizeE2 C₁ C₂ D).eval σ then 0 else 1) := by
  have h := hsound σ
  simp only [reversibilizeE1, reversibilizeE2, BoundedDepthFormula.eval, List.any_cons,
    List.any_nil, List.all_cons, List.all_nil, BoundedDepthFormula.eval_neg]
  cases h1 : C₁.eval σ <;> cases h2 : C₂.eval σ <;> cases hD : D.eval σ <;> simp_all

/-- The reversibilization transformation increases formula depth by at most `2` (constant). -/
theorem reversibilizeTwoPremise_depth_le {V : Type*} (C₁ C₂ D : BoundedDepthFormula V) :
    (reversibilizeE1 C₁ C₂ D).depth ≤ max (max C₁.depth C₂.depth) D.depth + 2 ∧
    (reversibilizeE2 C₁ C₂ D).depth ≤ max (max C₁.depth C₂.depth) D.depth + 1 := by
  simp only [reversibilizeE1, reversibilizeE2, BoundedDepthFormula.depth, List.map_cons,
    List.map_nil, List.foldr_cons, List.foldr_nil, BoundedDepthFormula.depth_neg]
  omega

/-- The reversibilization transformation increases formula size linearly. -/
theorem reversibilizeTwoPremise_size_le {V : Type*} (C₁ C₂ D : BoundedDepthFormula V) :
    (reversibilizeE1 C₁ C₂ D).size + (reversibilizeE2 C₁ C₂ D).size ≤
      3 * (C₁.size + C₂.size + D.size) + 5 := by
  simp only [reversibilizeE1, reversibilizeE2, BoundedDepthFormula.size, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, BoundedDepthFormula.size_neg]
  omega

/-- Counterexample (Section 4.4, `paper.md:459`): if `E₁` literally evaluates to `true` when
`¬C₁ + ¬C₂ - ¬D ≥ 1` (un-negated), then for a sound rule `(C₁, C₂ ⊢ D)` satisfied at `(T, T, T)`,
`E₁` evaluates to `false`, violating soundness (0 falsified premises vs ≥ 1 falsified
conclusion). -/
theorem frege_literal_reversibilization_unsound :
    let evalNeg (b : Bool) : ℤ := if b then 0 else 1
    let E1_literal (c1 c2 d : Bool) : Bool := decide (evalNeg c1 + evalNeg c2 - evalNeg d ≥ 1)
    (∀ c1 c2 d : Bool, (c1 = true → c2 = true → d = true) →
      (c1 = true ∧ c2 = true) → d = true) ∧
    E1_literal true true true = false := by
  refine ⟨fun _ _ _ h ⟨h1, h2⟩ => h h1 h2, rfl⟩

end BoundedDepthFrege

end Papers.lipics_itcs_2026_8
