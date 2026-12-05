module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Crasmaru, "Two-Thread Coverage MCTS
   for SAT and XSAT", arXiv:2607.15834, https://arxiv.org/abs/2607.15834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_15834.ClausesAndFlips

/-!
# Two-Thread Coverage MCTS Driver, Forced-Flip Cascades, and WalkSAT Rollouts

This module formalizes Section 4 and the SAT Competition 2025 numerical stabilization and
zero-playout analysis of Section 5.4 of Marcel Crasmaru, *Two-Thread Coverage MCTS for SAT and
XSAT* (`arXiv:2607.15834`) under standard Lean axioms:

1. **Unit-clause preprocessing**: `Clause.unitLit?`, `preprocessClauses`, `preprocess`, exact
   Hamming contraction toward satisfying assignments, unit-clause satisfaction postconditions, and
   preprocessed two-thread coverage within $\lfloor n / 2 \rfloor$ flips.
2. **Tabu-guarded forced-flip cascades**: `Clause.participatesInUP`, `Clause.unlockedVars`,
   `findForcedFlipVar?` via `Finset.min`, well-founded `propagateCascade`, unconditional linear
   termination without oscillation, tabu monotonicity, and fixed-point postconditions.
3. **Flip-delta $\Delta\mathrm{neg}$ and $O(\deg(x))$ boundary laws**: `clauseDeltaNeg`, `deltaNeg`,
   `Formula.varDegree`, $|\Delta\mathrm{neg}(F, \sigma, x)| \le \deg(x)$, the OR-clause boundary
   trichotomy, and the XOR-clause parity-toggle law ($\pm 1$).
4. **Shared denominator $D(F)$, rollout values, and UCT**: `sharedDenom`, `rolloutValue`,
   un-normalized `minNegSeen` comparison equivalence, per-clause sensitivity stabilization, and
   `uctScore` monotonicity and exploration-bonus nonnegativity.
5. **WalkSAT rollout, two-thread MCTS driver, and hybrid execution**: `RolloutChoice`,
   `runRolloutSteps`, `runRollout`, `reconstructAssign`, `ThreadResult`, `SolverResult`,
   `combineTwoThreads`, SAT soundness and `unknown` invariants, and end-to-end verification on
   `hybridExampleFormula`.

## Main declarations

* `Papers.arxiv_2607_15834.preprocess`,
  `Papers.arxiv_2607_15834.hammingDist_preprocess_add_length`,
  `Papers.arxiv_2607_15834.exists_satisfies_min_hammingDist_preprocess_le_half`.
* `Papers.arxiv_2607_15834.findForcedFlipVar?`, `Papers.arxiv_2607_15834.propagateCascade`,
  `Papers.arxiv_2607_15834.length_propagateCascade_le`,
  `Papers.arxiv_2607_15834.findForcedFlipVar?_propagateCascade_eq_none`.
* `Papers.arxiv_2607_15834.clauseDeltaNeg`, `Papers.arxiv_2607_15834.deltaNeg`,
  `Papers.arxiv_2607_15834.abs_deltaNeg_le_varDegree`,
  `Papers.arxiv_2607_15834.clauseDeltaNeg_orClause_trichotomy`,
  `Papers.arxiv_2607_15834.clauseDeltaNeg_xorClause_eq_ite`.
* `Papers.arxiv_2607_15834.sharedDenom`, `Papers.arxiv_2607_15834.rolloutValue`,
  `Papers.arxiv_2607_15834.rolloutValue_mul_lt_iff`, `Papers.arxiv_2607_15834.uctScore`.
* `Papers.arxiv_2607_15834.runRollout`, `Papers.arxiv_2607_15834.reconstructAssign`,
  `Papers.arxiv_2607_15834.combineTwoThreads`,
  `Papers.arxiv_2607_15834.combineTwoThreads_sat_sound`,
  `Papers.arxiv_2607_15834.combineTwoThreads_unknown_negCount`,
  `Papers.arxiv_2607_15834.hybridExampleFormula`.

## Source correspondence

* `\label{alg:mcts}` (lines 295–300) and `\paragraph{Preprocessing}` (lines 505–512):
  `Clause.unitLit?`, `preprocessClauses`, `preprocess`, `preprocess_fst_eq_applyFlips`,
  `hammingDist_preprocess_add_length`, `hammingDist_preprocess_le`, `nodup_preprocess_snd`,
  `eval_preprocess_eq_true_of_isUnit`, `exists_satisfies_min_hammingDist_preprocess_le_half`.
* `\label{alg:mcts}` (lines 350–357) and `\label{alg:rollout}` (lines 412–424):
  `Clause.participatesInUP`, `Clause.unlockedVars`, `findForcedFlipVar?`, `propagateCascade`,
  `propagateCascade_fst_eq_applyFlips`, `length_propagateCascade_le`, `nodup_propagateCascade`,
  `notMem_tabu_of_mem_propagateCascade`, `subset_tabu_propagateCascade`,
  `findForcedFlipVar?_propagateCascade_eq_none`, `no_forced_clause_after_propagateCascade`.
* `\label{alg:rollout}` (lines 406–409) and `\paragraph{\Delta\mathrm{neg} complexity}` (lines
  513–529): `clauseDeltaNeg`, `deltaNeg`, `Formula.varDegree`, `negCount_flipVar_eq_add_deltaNeg`,
  `deltaNeg_eq_sum_clauseDeltaNeg`, `clauseDeltaNeg_eq_zero_of_notMem_vars`,
  `deltaNeg_eq_sum_filter_mem_vars`, `abs_deltaNeg_le_varDegree`,
  `clauseDeltaNeg_orClause_trichotomy`, `eval_xorClause_flipVar_of_mem_vars`,
  `clauseDeltaNeg_xorClause_eq_ite`, `abs_clauseDeltaNeg_xorClause_eq_one`.
* `\label{alg:mcts}` (lines 301, 359–376), `\label{alg:rollout}` (line 430), lines 465–503, and
  Section 5.4 (lines 638–646): `sharedDenom`, `rolloutValue`, `rolloutValue_nonneg`,
  `rolloutValue_le_one`, `rolloutValue_eq_zero_iff`, `rolloutValue_mul_lt_iff`,
  `rolloutValue_mul_eq_of_lt`, `one_div_sharedDenom_le_left`, `one_div_sharedDenom_le_right`,
  `sat2025_sharedDenom_sensitivity_lt`, `uctScore`, `uctScore_antitone_vBar`, `one_sub_le_uctScore`.
* `\label{alg:rollout}` (lines 393–438) and `\label{alg:mcts}` (lines 294–386): `RolloutChoice`,
  `greedyClauseFlipVar?`, `selectRolloutVar?`, `runRolloutSteps`, `runRollout`,
  `negCount_applyFlips_runRollout_le`, `satisfies_of_runRollout_fst_eq_zero`, `reconstructAssign`,
  `reconstructAssign_eq_applyFlips`, `ThreadResult`, `SolverResult`, `combineTwoThreads`,
  `combineTwoThreads_sat_sound`, `combineTwoThreads_unknown_negCount`, `hybridExampleFormula`,
  `hybridExampleFormula_end_to_end`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15834

/-! ### 1. Unit-clause preprocessing and preprocessed two-thread coverage -/

section Preprocessing

/-- Returns `some l` when `c` is a unit clause `[l]` (either OR or XOR), and `none` otherwise. -/
def Clause.unitLit? {n : ℕ} (c : Clause n) : Option (BooleanFunction.Literal n) :=
  match c.lits with
  | [l] => some l
  | _ => none

/-- Definitional unfolding of `Clause.unitLit?`. -/
lemma Clause.unitLit?_def {n : ℕ} (c : Clause n) :
    c.unitLit? = match c.lits with | [l] => some l | _ => none :=
  rfl

/-- `c.unitLit? = some l` holds if and only if `c.lits = [l]`. -/
@[simp, grind =]
lemma Clause.unitLit?_eq_some_iff {n : ℕ} {c : Clause n} {l : BooleanFunction.Literal n} :
    c.unitLit? = some l ↔ c.lits = [l] := by
  rw [Clause.unitLit?_def]
  rcases h : c.lits with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp

/-- A clause is a unit clause if and only if `c.unitLit?` is `some l` for some literal `l`. -/
lemma Clause.isUnit_iff_exists_unitLit? {n : ℕ} (c : Clause n) :
    c.IsUnit ↔ ∃ l : BooleanFunction.Literal n, c.unitLit? = some l := by
  rw [Clause.isUnit_iff, List.length_eq_one_iff]
  exact exists_congr fun l ↦ Clause.unitLit?_eq_some_iff.symm

/-- When `c.unitLit? = some l`, evaluating `c` under `σ` agrees with `l.eval σ`. -/
lemma Clause.eval_eq_of_unitLit?_eq_some {n : ℕ} {c : Clause n} {l : BooleanFunction.Literal n}
    (hu : c.unitLit? = some l) (σ : Fin n → Bool) :
    c.eval σ = l.eval σ := by
  have hlits := Clause.unitLit?_eq_some_iff.mp hu
  rcases c with ls | ls
  · rw [Clause.lits_orClause] at hlits; subst hlits; exact Clause.eval_orClause_singleton l σ
  · rw [Clause.lits_xorClause] at hlits; subst hlits; exact Clause.eval_xorClause_singleton l σ

/-- Sequential unit-clause preprocessing over a list of clauses: whenever a unit clause `[l]`
currently evaluates to `false`, flip `l.var` and append `l.var` to the recorded flip prefix. -/
def preprocessClauses {n : ℕ} :
    List (Clause n) → (Fin n → Bool) → (Fin n → Bool) × List (Fin n)
  | [], σ => (σ, [])
  | c :: cs, σ =>
    match c.unitLit? with
    | some l =>
      if l.eval σ = false then
        let res := preprocessClauses cs (flipVar σ l.var)
        (res.1, l.var :: res.2)
      else preprocessClauses cs σ
    | none => preprocessClauses cs σ

/-- Definitional unfolding of `preprocessClauses` on `[]`. -/
@[simp, grind =]
lemma preprocessClauses_nil {n : ℕ} (σ : Fin n → Bool) : preprocessClauses [] σ = (σ, []) := rfl

/-- Definitional unfolding of `preprocessClauses` on `c :: cs`. -/
lemma preprocessClauses_cons {n : ℕ} (c : Clause n) (cs : List (Clause n)) (σ : Fin n → Bool) :
    preprocessClauses (c :: cs) σ =
      match c.unitLit? with
      | some l =>
        if l.eval σ = false then
          let res := preprocessClauses cs (flipVar σ l.var); (res.1, l.var :: res.2)
        else preprocessClauses cs σ
      | none => preprocessClauses cs σ := rfl

/-- Preprocesses a formula `F` from `σ`, returning the updated assignment and flip prefix $P$. -/
def preprocess {n : ℕ} (F : Formula n) (σ : Fin n → Bool) : (Fin n → Bool) × List (Fin n) :=
  preprocessClauses F.clauses σ

/-- Definitional unfolding of `preprocess`. -/
lemma preprocess_def {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    preprocess F σ = preprocessClauses F.clauses σ := rfl

private lemma preprocessClauses_fst_eq_applyFlips {n : ℕ} (cs : List (Clause n))
    (σ : Fin n → Bool) :
    (preprocessClauses cs σ).1 = applyFlips σ (preprocessClauses cs σ).2 := by
  induction cs generalizing σ with
  | nil => rfl
  | cons c cs ih =>
    rw [preprocessClauses_cons]
    rcases c.unitLit? with _ | l
    · exact ih σ
    · dsimp only; split_ifs
      · simp only [applyFlips_cons]; exact ih (flipVar σ l.var)
      · exact ih σ

/-- Applying `(preprocess F σ).2` to `σ` yields `(preprocess F σ).1`. -/
theorem preprocess_fst_eq_applyFlips {n : ℕ} (F : Formula n) (σ : Fin n → Bool) :
    (preprocess F σ).1 = applyFlips σ (preprocess F σ).2 :=
  preprocessClauses_fst_eq_applyFlips F.clauses σ

private lemma preprocessClauses_hamming_and_notMem {n : ℕ} (cs : List (Clause n))
    (σ τ : Fin n → Bool) (hτ : ∀ c ∈ cs, c.eval τ = true) :
    hammingDist (preprocessClauses cs σ).1 τ + (preprocessClauses cs σ).2.length =
        hammingDist σ τ ∧
      (∀ x ∈ (preprocessClauses cs σ).2, σ x ≠ τ x) ∧
      (preprocessClauses cs σ).2.Nodup := by
  induction cs generalizing σ with
  | nil => simp
  | cons c cs ih =>
    have hcτ : c.eval τ = true := hτ c List.mem_cons_self
    have hcsτ : ∀ d ∈ cs, d.eval τ = true := fun d hd ↦ hτ d (List.mem_cons_of_mem c hd)
    rw [preprocessClauses_cons]
    rcases hu : c.unitLit? with _ | l
    · exact ih σ hcsτ
    · dsimp only
      split_ifs with hf
      · have hlτ : l.eval τ = true := by rwa [← Clause.eval_eq_of_unitLit?_eq_some hu τ]
        have hne : σ l.var ≠ τ l.var := by
          rw [BooleanFunction.Literal.eval_eq_false_iff] at hf
          rw [BooleanFunction.Literal.eval_eq_true_iff] at hlτ
          rwa [hlτ]
        have hstep := hammingDist_flipVar_of_ne hne
        obtain ⟨hham, hmem, hnodup⟩ := ih (flipVar σ l.var) hcsτ
        have hnotMem : l.var ∉ (preprocessClauses cs (flipVar σ l.var)).2 := by
          intro hin
          have hflip_ne := hmem l.var hin
          rw [flipVar_same] at hflip_ne
          cases hσ : σ l.var <;> cases hτv : τ l.var <;> simp_all
        refine ⟨by simp only [List.length_cons]; omega, ?_, List.nodup_cons.mpr ⟨hnotMem, hnodup⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hne
        · have hx_ne_l : x ≠ l.var := fun heq ↦ hnotMem (heq ▸ hx')
          have hflip_x := hmem x hx'
          rwa [flipVar_of_ne σ hx_ne_l] at hflip_x
      · exact ih σ hcsτ

/-- Exact Hamming-distance contraction of `preprocess`: relative to any satisfying assignment `τ`
of `F`, every flip recorded by `preprocess F σ` repairs a disagreeing coordinate, so the post-
preprocess Hamming distance plus the preprocess flip count equals `hammingDist σ τ`. -/
theorem hammingDist_preprocess_add_length {n : ℕ} {F : Formula n} {τ : Fin n → Bool}
    (hτ : F.Satisfies τ) (σ : Fin n → Bool) :
    hammingDist (preprocess F σ).1 τ + (preprocess F σ).2.length = hammingDist σ τ :=
  (preprocessClauses_hamming_and_notMem F.clauses σ τ ((Formula.satisfies_iff F τ).mp hτ)).1

/-- At every variable `x` flipped during `preprocess F σ`, the initial assignment `σ` disagrees
with every satisfying assignment `τ` of `F`. -/
theorem ne_of_mem_preprocess_snd {n : ℕ} {F : Formula n} {τ : Fin n → Bool}
    (hτ : F.Satisfies τ) {σ : Fin n → Bool} {x : Fin n} (hx : x ∈ (preprocess F σ).2) :
    σ x ≠ τ x :=
  (preprocessClauses_hamming_and_notMem F.clauses σ τ ((Formula.satisfies_iff F τ).mp hτ)).2.1 x hx

/-- Preprocessing never increases the Hamming distance to a satisfying assignment `τ`. -/
theorem hammingDist_preprocess_le {n : ℕ} {F : Formula n} {τ : Fin n → Bool}
    (hτ : F.Satisfies τ) (σ : Fin n → Bool) :
    hammingDist (preprocess F σ).1 τ ≤ hammingDist σ τ := by
  have h := hammingDist_preprocess_add_length hτ σ
  omega

/-- Whenever `F` is satisfiable, the preprocess flip list `(preprocess F σ).2` contains no
duplicate variables. -/
theorem nodup_preprocess_snd {n : ℕ} {F : Formula n} (hsat : F.IsSatisfiable)
    (σ : Fin n → Bool) :
    (preprocess F σ).2.Nodup := by
  rcases hsat with ⟨τ, hτ⟩
  exact (preprocessClauses_hamming_and_notMem F.clauses σ τ ((Formula.satisfies_iff F τ).mp hτ)).2.2

private lemma preprocessClauses_apply_eq_of_eq {n : ℕ} {cs : List (Clause n)}
    {σ τ : Fin n → Bool} (hτ : ∀ d ∈ cs, d.eval τ = true) {i : Fin n} (hi : σ i = τ i) :
    (preprocessClauses cs σ).1 i = τ i := by
  have hnotMem : i ∉ (preprocessClauses cs σ).2 :=
    fun hin ↦ (preprocessClauses_hamming_and_notMem cs σ τ hτ).2.1 i hin hi
  rw [preprocessClauses_fst_eq_applyFlips,
    (applyFlips_apply_eq_iff_even_count σ _ i).mpr (by rw [List.count_eq_zero.mpr hnotMem]; simp),
    hi]

private lemma eval_preprocessClauses_eq_true_of_isUnit {n : ℕ} (cs : List (Clause n))
    (σ τ : Fin n → Bool) (hτ : ∀ d ∈ cs, d.eval τ = true) :
    ∀ c ∈ cs, c.IsUnit → c.eval (preprocessClauses cs σ).1 = true := by
  induction cs generalizing σ with
  | nil => simp
  | cons d cs ih =>
    have hdτ : d.eval τ = true := hτ d List.mem_cons_self
    have hcsτ : ∀ c' ∈ cs, c'.eval τ = true := fun c' hc' ↦ hτ c' (List.mem_cons_of_mem d hc')
    intro c hc hunit
    rw [preprocessClauses_cons]
    rcases List.mem_cons.mp hc with rfl | hmem_cs
    · obtain ⟨l, hu⟩ := (Clause.isUnit_iff_exists_unitLit? c).mp hunit
      rw [hu]; dsimp only
      have hlτ : τ l.var = l.polarity := by
        rw [← BooleanFunction.Literal.eval_eq_true_iff, ← Clause.eval_eq_of_unitLit?_eq_some hu]
        exact hdτ
      split_ifs with hf
      · have hflip_eq : flipVar σ l.var l.var = τ l.var := by
          rw [flipVar_same, hlτ]
          rw [BooleanFunction.Literal.eval_eq_false_iff] at hf
          cases hσ : σ l.var <;> cases hpol : l.polarity <;> simp_all
        rw [Clause.eval_eq_of_unitLit?_eq_some hu, BooleanFunction.Literal.eval_eq_true_iff,
          preprocessClauses_apply_eq_of_eq hcsτ hflip_eq, hlτ]
      · have hσ_eq : σ l.var = τ l.var := by
          rw [hlτ, ← BooleanFunction.Literal.eval_eq_true_iff]
          cases hb : l.eval σ
          · exact (hf hb).elim
          · rfl
        rw [Clause.eval_eq_of_unitLit?_eq_some hu, BooleanFunction.Literal.eval_eq_true_iff,
          preprocessClauses_apply_eq_of_eq hcsτ hσ_eq, hlτ]
    · rcases d.unitLit? with _ | l
      · exact ih σ hcsτ c hmem_cs hunit
      · dsimp only; split_ifs <;> exact ih _ hcsτ c hmem_cs hunit

/-- Unit-clause satisfaction postcondition: if `F` is satisfiable, every unit clause in `F.clauses`
evaluates to `true` after `preprocess F σ`. -/
theorem eval_preprocess_eq_true_of_isUnit {n : ℕ} {F : Formula n} (hsat : F.IsSatisfiable)
    (σ : Fin n → Bool) {c : Clause n} (hc : c ∈ F.clauses) (hu : c.IsUnit) :
    c.eval (preprocess F σ).1 = true := by
  rcases hsat with ⟨τ, hτ⟩
  exact eval_preprocessClauses_eq_true_of_isUnit F.clauses σ τ
    ((Formula.satisfies_iff F τ).mp hτ) c hc hu

/-- Preprocessed antipodal coverage for arbitrary complementary starts `σ` and `complAssign σ`:
if `F` is satisfiable, there exists a satisfying assignment `τ` within Hamming distance `n / 2` of
at least one of `(preprocess F σ).1` or `(preprocess F (complAssign σ)).1`. -/
theorem exists_satisfies_min_hammingDist_preprocess_complAssign_le_half {n : ℕ} {F : Formula n}
    (hsat : F.IsSatisfiable) (σ : Fin n → Bool) :
    ∃ τ : Fin n → Bool, F.Satisfies τ ∧
      min (hammingDist (preprocess F σ).1 τ) (hammingDist (preprocess F (complAssign σ)).1 τ) ≤
        n / 2 := by
  rcases hsat with ⟨τ, hτ⟩
  refine ⟨τ, hτ, ?_⟩
  have hsum := hammingDist_add_hammingDist_complAssign σ τ
  have hle₁ := hammingDist_preprocess_le hτ σ
  have hle₂ := hammingDist_preprocess_le hτ (complAssign σ)
  omega

/-- Preprocessed two-thread coverage for the All-True and All-False threads: if `F` is satisfiable,
there exists a satisfying assignment `τ` within Hamming distance `n / 2` of either
`(preprocess F (allTrueAssign n)).1` or `(preprocess F (allFalseAssign n)).1`. -/
theorem exists_satisfies_min_hammingDist_preprocess_le_half {n : ℕ} {F : Formula n}
    (hsat : F.IsSatisfiable) :
    ∃ τ : Fin n → Bool, F.Satisfies τ ∧
      min (hammingDist (preprocess F (allTrueAssign n)).1 τ)
          (hammingDist (preprocess F (allFalseAssign n)).1 τ) ≤ n / 2 := by
  rw [← complAssign_allTrueAssign]
  exact exists_satisfies_min_hammingDist_preprocess_complAssign_le_half hsat (allTrueAssign n)

end Preprocessing

/-! ### 2. Tabu-guarded forced-flip unit-propagation cascade -/

section PropagationCascade

/-- Determines whether clause `c` participates in the forced-flip unit-propagation cascade under
the `xorUnitPropagation` flag `xorUP`: OR clauses always participate, while XOR clauses participate
precisely when `xorUP = true`. -/
def Clause.participatesInUP {n : ℕ} (xorUP : Bool) (c : Clause n) : Bool :=
  match c with | .orClause _ => true | .xorClause _ => xorUP

/-- Definitional unfolding of `Clause.participatesInUP`. -/
lemma Clause.participatesInUP_def {n : ℕ} (xorUP : Bool) (c : Clause n) :
    c.participatesInUP xorUP = match c with | .orClause _ => true | .xorClause _ => xorUP := rfl

/-- Every OR clause participates in unit propagation regardless of `xorUP`. -/
@[simp, grind =]
lemma Clause.participatesInUP_orClause {n : ℕ} (xorUP : Bool)
    (ls : List (BooleanFunction.Literal n)) :
    (Clause.orClause ls).participatesInUP xorUP = true := rfl

/-- An XOR clause participates in unit propagation iff `xorUP = true`. -/
@[simp, grind =]
lemma Clause.participatesInUP_xorClause {n : ℕ} (xorUP : Bool)
    (ls : List (BooleanFunction.Literal n)) :
    (Clause.xorClause ls).participatesInUP xorUP = xorUP := rfl

/-- Variables of clause `c` that have not yet been flipped in the current cascade tabu set `B`. -/
def Clause.unlockedVars {n : ℕ} (B : Finset (Fin n)) (c : Clause n) : Finset (Fin n) := c.vars \ B

/-- Definitional unfolding of `Clause.unlockedVars`. -/
lemma Clause.unlockedVars_def {n : ℕ} (B : Finset (Fin n)) (c : Clause n) :
    c.unlockedVars B = c.vars \ B := rfl

/-- Membership in `c.unlockedVars B`. -/
@[simp, grind =]
lemma Clause.mem_unlockedVars_iff {n : ℕ} {B : Finset (Fin n)} {c : Clause n} {y : Fin n} :
    y ∈ c.unlockedVars B ↔ y ∈ c.vars ∧ y ∉ B := Finset.mem_sdiff

/-- Computably searches `F.clauses` for the first participating negative clause under `σ` that has
exactly one unlocked variable outside the per-cascade tabu set `B`, returning that variable via
`Finset.min`. -/
def findForcedFlipVar? {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) : Option (Fin n) :=
  match F.clauses.find? (fun c ↦
      c.participatesInUP xorUP && c.isNegative σ && decide ((c.unlockedVars B).card = 1)) with
  | none => none
  | some c => WithTop.recTopCoe none some (c.unlockedVars B).min

/-- Definitional unfolding of `findForcedFlipVar?`. -/
lemma findForcedFlipVar?_def {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    findForcedFlipVar? xorUP F σ B =
      match F.clauses.find? (fun c ↦
          c.participatesInUP xorUP && c.isNegative σ && decide ((c.unlockedVars B).card = 1)) with
      | none => none
      | some c => WithTop.recTopCoe none some (c.unlockedVars B).min := rfl

/-- Whenever `findForcedFlipVar? xorUP F σ B = some y`, there is a participating negative clause
`c ∈ F.clauses` whose unique unlocked variable outside `B` is `y` (so `y ∈ c.vars` and `y ∉ B`). -/
theorem mem_unlockedVars_of_findForcedFlipVar?_eq_some {n : ℕ} {xorUP : Bool} {F : Formula n}
    {σ : Fin n → Bool} {B : Finset (Fin n)} {y : Fin n}
    (h : findForcedFlipVar? xorUP F σ B = some y) :
    ∃ c ∈ F.clauses, c.participatesInUP xorUP = true ∧ c.isNegative σ = true ∧
      c.unlockedVars B = {y} ∧ y ∈ c.vars ∧ y ∉ B := by
  rw [findForcedFlipVar?_def] at h
  rcases hfind : F.clauses.find? (fun c ↦
      c.participatesInUP xorUP && c.isNegative σ &&
        decide ((c.unlockedVars B).card = 1)) with _ | c
  · rw [hfind] at h; cases h
  · rw [hfind] at h; dsimp only at h
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hpred.2
    rw [hz, Finset.min_singleton, WithTop.recTopCoe_coe, Option.some.injEq] at h
    subst h
    have hz_mem : z ∈ c.unlockedVars B := by rw [hz]; exact Finset.mem_singleton_self z
    rcases Clause.mem_unlockedVars_iff.mp hz_mem with ⟨hvars, hnotB⟩
    exact ⟨c, List.mem_of_find?_eq_some hfind, hpred.1.1, hpred.1.2, hz, hvars, hnotB⟩

/-- `findForcedFlipVar? xorUP F σ B = none` holds if and only if no participating negative clause
in `F.clauses` has a unique unlocked variable outside `B`. -/
theorem findForcedFlipVar?_eq_none_iff {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    findForcedFlipVar? xorUP F σ B = none ↔
      ∀ c ∈ F.clauses, c.participatesInUP xorUP = true → c.isNegative σ = true →
        (c.unlockedVars B).card ≠ 1 := by
  rw [findForcedFlipVar?_def]
  rcases hfind : F.clauses.find? (fun c ↦
      c.participatesInUP xorUP && c.isNegative σ &&
        decide ((c.unlockedVars B).card = 1)) with _ | c
  · rw [hfind]; simp only [true_iff]
    intro c hc hpart hneg hcard
    have hall := List.find?_eq_none.mp hfind c hc
    simp [hpart, hneg, hcard] at hall
  · rw [hfind]; dsimp only
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hpred.2
    rw [hz, Finset.min_singleton, WithTop.recTopCoe_coe]
    simp only [reduceCtorEq, false_iff, not_forall]
    exact ⟨c, List.mem_of_find?_eq_some hfind, hpred.1.1, hpred.1.2, not_not.mpr hpred.2⟩

private lemma card_sdiff_insert_add_one {n : ℕ} {B : Finset (Fin n)} {y : Fin n} (hy : y ∉ B) :
    (Finset.univ \ insert y B).card + 1 = (Finset.univ \ B).card := by
  have hy_mem : y ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
  have heq : Finset.univ \ insert y B = (Finset.univ \ B).erase y := by ext x; simp
  rw [heq]
  exact Finset.card_erase_add_one hy_mem

/-- Tabu-guarded forced-flip unit-propagation cascade: starting from `(σ, B)`, repeatedly finds the
first participating negative clause with a unique unlocked variable `y ∉ B`, flips `y`, inserts `y`
into `B`, and accumulates `y` onto the cascade flip trail until no forced variable remains. -/
def propagateCascade {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) : (Fin n → Bool) × List (Fin n) × Finset (Fin n) :=
  match _h : findForcedFlipVar? xorUP F σ B with
  | none => (σ, [], B)
  | some y =>
    let res := propagateCascade xorUP F (flipVar σ y) (insert y B)
    (res.1, y :: res.2.1, res.2.2)
termination_by (Finset.univ \ B).card
decreasing_by
  have hstep := card_sdiff_insert_add_one
    (mem_unlockedVars_of_findForcedFlipVar?_eq_some _h).choose_spec.2.2.2.2.2
  omega

/-- Unfolding equation for `propagateCascade`. -/
lemma propagateCascade_def {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    propagateCascade xorUP F σ B =
      match findForcedFlipVar? xorUP F σ B with
      | none => (σ, [], B)
      | some y =>
        let res := propagateCascade xorUP F (flipVar σ y) (insert y B)
        (res.1, y :: res.2.1, res.2.2) := by
  rw [propagateCascade]
  rcases findForcedFlipVar? xorUP F σ B with _ | y <;> rfl

private lemma propagateCascade_invariants {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) :
    let res := propagateCascade xorUP F σ B
    res.1 = applyFlips σ res.2.1 ∧
      res.2.1.length ≤ (Finset.univ \ B).card ∧
      res.2.1.Nodup ∧
      (∀ z ∈ res.2.1, z ∉ B) ∧
      res.2.2 = B ∪ res.2.1.toFinset ∧
      findForcedFlipVar? xorUP F res.1 res.2.2 = none := by
  induction hk : (Finset.univ \ B).card using Nat.strongRecOn generalizing σ B with
  | ind k ih =>
    dsimp only
    rcases hfind : findForcedFlipVar? xorUP F σ B with _ | y
    · rw [propagateCascade_def, hfind]; simp [hfind]
    · rw [propagateCascade_def, hfind]; dsimp only
      have hy_notB : y ∉ B :=
        (mem_unlockedVars_of_findForcedFlipVar?_eq_some hfind).choose_spec.2.2.2.2.2
      have hcard_eq := card_sdiff_insert_add_one hy_notB
      obtain ⟨hfst, hlen, hnodup, hnotMem, htabu, hnone⟩ :=
        ih (Finset.univ \ insert y B).card (by omega) (flipVar σ y) (insert y B) rfl
      have hy_not_tail : y ∉ (propagateCascade xorUP F (flipVar σ y) (insert y B)).2.1 :=
        fun hin ↦ hnotMem y hin (Finset.mem_insert_self y B)
      refine ⟨by simp [hfst], by simp only [List.length_cons]; omega,
        List.nodup_cons.mpr ⟨hy_not_tail, hnodup⟩, ?_, by rw [htabu]; ext z; simp, hnone⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hztail
      · exact hy_notB
      · exact fun hzB ↦ hnotMem z hztail (Finset.mem_insert_of_mem hzB)

/-- Applying the recorded cascade flip trail `(propagateCascade xorUP F σ B).2.1` to `σ` produces
the post-cascade assignment `(propagateCascade xorUP F σ B).1`. -/
theorem propagateCascade_fst_eq_applyFlips {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) :
    (propagateCascade xorUP F σ B).1 = applyFlips σ (propagateCascade xorUP F σ B).2.1 :=
  (propagateCascade_invariants xorUP F σ B).1

/-- The number of flips performed by `propagateCascade xorUP F σ B` never exceeds the number of
initially unlocked variables `(Finset.univ \ B).card`. -/
theorem length_propagateCascade_le {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    (propagateCascade xorUP F σ B).2.1.length ≤ (Finset.univ \ B).card :=
  (propagateCascade_invariants xorUP F σ B).2.1

/-- Unconditional linear termination bound: `propagateCascade` performs at most `n` flips. -/
theorem length_propagateCascade_le_numVars {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) :
    (propagateCascade xorUP F σ B).2.1.length ≤ n :=
  (length_propagateCascade_le xorUP F σ B).trans
    ((Finset.card_le_univ (Finset.univ \ B)).trans_eq (Fintype.card_fin n))

/-- Non-oscillation property: no variable is flipped more than once during a single
`propagateCascade` batch. -/
theorem nodup_propagateCascade {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    (propagateCascade xorUP F σ B).2.1.Nodup :=
  (propagateCascade_invariants xorUP F σ B).2.2.1

/-- Every variable flipped during `propagateCascade xorUP F σ B` lies outside the initial tabu set
`B`. -/
theorem notMem_tabu_of_mem_propagateCascade {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) :
    ∀ y ∈ (propagateCascade xorUP F σ B).2.1, y ∉ B :=
  (propagateCascade_invariants xorUP F σ B).2.2.2.1

/-- The output tabu set of `propagateCascade` equals `B` union the set of variables flipped in the
cascade. -/
theorem tabu_propagateCascade_eq_union {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    (propagateCascade xorUP F σ B).2.2 =
      B ∪ (propagateCascade xorUP F σ B).2.1.toFinset :=
  (propagateCascade_invariants xorUP F σ B).2.2.2.2.1

/-- The tabu set grows monotonically across `propagateCascade`. -/
theorem subset_tabu_propagateCascade {n : ℕ} (xorUP : Bool) (F : Formula n) (σ : Fin n → Bool)
    (B : Finset (Fin n)) :
    B ⊆ (propagateCascade xorUP F σ B).2.2 := by
  rw [tabu_propagateCascade_eq_union]
  exact Finset.subset_union_left

/-- Fixed-point postcondition of `propagateCascade`: at termination, `findForcedFlipVar?` returns
`none` on the output assignment and output tabu set. -/
theorem findForcedFlipVar?_propagateCascade_eq_none {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) :
    findForcedFlipVar? xorUP F (propagateCascade xorUP F σ B).1
      (propagateCascade xorUP F σ B).2.2 = none :=
  (propagateCascade_invariants xorUP F σ B).2.2.2.2.2

/-- Clause-level fixed-point postcondition: after `propagateCascade`, no participating clause of
`F` that is negative under the output assignment has a unique unlocked variable outside the output
tabu set. -/
theorem no_forced_clause_after_propagateCascade {n : ℕ} (xorUP : Bool) (F : Formula n)
    (σ : Fin n → Bool) (B : Finset (Fin n)) {c : Clause n} (hc : c ∈ F.clauses)
    (hpart : c.participatesInUP xorUP = true)
    (hneg : c.isNegative (propagateCascade xorUP F σ B).1 = true) :
    (c.unlockedVars (propagateCascade xorUP F σ B).2.2).card ≠ 1 :=
  (findForcedFlipVar?_eq_none_iff xorUP F (propagateCascade xorUP F σ B).1
    (propagateCascade xorUP F σ B).2.2).mp
    (findForcedFlipVar?_propagateCascade_eq_none xorUP F σ B) c hc hpart hneg

end PropagationCascade

/-! ### 3. Flip-delta $\Delta\mathrm{neg}$ and $O(\deg(x))$ boundary laws -/

section DeltaNeg

/-- Net change in a single clause's negativity indicator when variable `x` is flipped in `σ`. -/
def clauseDeltaNeg {n : ℕ} (c : Clause n) (σ : Fin n → Bool) (x : Fin n) : ℤ :=
  (if c.isNegative (flipVar σ x) then 1 else 0) - (if c.isNegative σ then 1 else 0)

/-- Definitional unfolding of `clauseDeltaNeg`. -/
lemma clauseDeltaNeg_def {n : ℕ} (c : Clause n) (σ : Fin n → Bool) (x : Fin n) :
    clauseDeltaNeg c σ x =
      (if c.isNegative (flipVar σ x) then 1 else 0) - (if c.isNegative σ then 1 else 0) :=
  rfl

private lemma abs_clauseDeltaNeg_le_one {n : ℕ} (c : Clause n) (σ : Fin n → Bool) (x : Fin n) :
    |clauseDeltaNeg c σ x| ≤ 1 := by
  rw [clauseDeltaNeg_def]
  cases c.isNegative (flipVar σ x) <;> cases c.isNegative σ <;> decide

/-- Net change $\Delta\mathrm{neg}(F, \sigma, x)$ in the negative-clause count of `F` when variable
`x` is flipped in `σ`. -/
def deltaNeg {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) : ℤ :=
  (F.negCount (flipVar σ x) : ℤ) - (F.negCount σ : ℤ)

/-- Definitional unfolding of `deltaNeg`. -/
lemma deltaNeg_def {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) :
    deltaNeg F σ x = (F.negCount (flipVar σ x) : ℤ) - (F.negCount σ : ℤ) :=
  rfl

/-- Number $\deg(x)$ of clauses in `F.clauses` in which variable `x` occurs. -/
def Formula.varDegree {n : ℕ} (F : Formula n) (x : Fin n) : ℕ :=
  F.clauses.countP (fun c ↦ decide (x ∈ c.vars))

/-- Definitional unfolding of `Formula.varDegree`. -/
lemma Formula.varDegree_def {n : ℕ} (F : Formula n) (x : Fin n) :
    F.varDegree x = F.clauses.countP (fun c ↦ decide (x ∈ c.vars)) :=
  rfl

/-- Exact update identity: `(F.negCount (flipVar σ x) : ℤ)` equals
`(F.negCount σ : ℤ) + deltaNeg F σ x`. -/
theorem negCount_flipVar_eq_add_deltaNeg {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) :
    (F.negCount (flipVar σ x) : ℤ) = (F.negCount σ : ℤ) + deltaNeg F σ x := by
  rw [deltaNeg_def]; ring

private lemma int_countP_sub_eq_sum_map {α : Type*} (L : List α) (p q : α → Bool) :
    (L.countP p : ℤ) - (L.countP q : ℤ) =
      (L.map (fun a ↦ (if p a then (1 : ℤ) else 0) - (if q a then 1 else 0))).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons, List.countP_cons, List.map_cons, List.sum_cons, ← ih]
    cases p a <;> cases q a <;> simp <;> ring

/-- Decomposition of `deltaNeg F σ x` as the sum of `clauseDeltaNeg c σ x` across `F.clauses`. -/
theorem deltaNeg_eq_sum_clauseDeltaNeg {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) :
    deltaNeg F σ x = (F.clauses.map (fun c ↦ clauseDeltaNeg c σ x)).sum := by
  rw [deltaNeg_def, Formula.negCount_def, Formula.negCount_def]
  exact int_countP_sub_eq_sum_map F.clauses (fun c ↦ c.isNegative (flipVar σ x))
    (fun c ↦ c.isNegative σ)

/-- Flipping a variable `x ∉ c.vars` produces zero change in `c`'s negativity. -/
theorem clauseDeltaNeg_eq_zero_of_notMem_vars {n : ℕ} {c : Clause n} {x : Fin n}
    (hx : x ∉ c.vars) (σ : Fin n → Bool) :
    clauseDeltaNeg c σ x = 0 := by
  rw [clauseDeltaNeg_def, Clause.isNegative_def, Clause.isNegative_def,
    Clause.eval_flipVar_of_notMem_vars hx σ, sub_self]

private lemma sum_map_eq_sum_map_filter_of_zero {α : Type*} (L : List α) (p : α → Bool)
    (f : α → ℤ) (hzero : ∀ a ∈ L, p a = false → f a = 0) :
    (L.map f).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have has : ∀ b ∈ as, p b = false → f b = 0 :=
      fun b hb hp ↦ hzero b (List.mem_cons_of_mem a hb) hp
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, hzero a List.mem_cons_self hpa, zero_add]
      exact ih has
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih has]

/-- Incident-clause restriction: `deltaNeg F σ x` equals the sum of `clauseDeltaNeg c σ x`
restricted to the `F.varDegree x` clauses in which `x` appears. -/
theorem deltaNeg_eq_sum_filter_mem_vars {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) :
    deltaNeg F σ x =
      ((F.clauses.filter (fun c ↦ decide (x ∈ c.vars))).map
        (fun c ↦ clauseDeltaNeg c σ x)).sum := by
  rw [deltaNeg_eq_sum_clauseDeltaNeg]
  exact sum_map_eq_sum_map_filter_of_zero F.clauses (fun c ↦ decide (x ∈ c.vars))
    (fun c ↦ clauseDeltaNeg c σ x) fun c _ hdec ↦
      clauseDeltaNeg_eq_zero_of_notMem_vars (of_decide_eq_false hdec) σ

private lemma abs_list_sum_map_le_length {α : Type*} (L : List α) (f : α → ℤ)
    (hb : ∀ a ∈ L, |f a| ≤ 1) :
    |(L.map f).sum| ≤ (L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : |f a| ≤ 1 := hb a List.mem_cons_self
    have has : |(as.map f).sum| ≤ (as.length : ℤ) :=
      ih (fun b hb_mem ↦ hb b (List.mem_cons_of_mem a hb_mem))
    exact (abs_add_le (f a) (as.map f).sum).trans (by linarith)

/-- Variable-degree bound on $|\Delta\mathrm{neg}(F, \sigma, x)|$: flipping `x` changes `F.negCount`
by at most `F.varDegree x` in magnitude. -/
theorem abs_deltaNeg_le_varDegree {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (x : Fin n) :
    |deltaNeg F σ x| ≤ (F.varDegree x : ℤ) := by
  rw [deltaNeg_eq_sum_filter_mem_vars, Formula.varDegree_def, List.countP_eq_length_filter]
  apply abs_list_sum_map_le_length
  intro c _
  exact abs_clauseDeltaNeg_le_one c σ x

private lemma orClause_isNegative_eq_decide_falseLitCount {n : ℕ}
    (lits : List (BooleanFunction.Literal n)) (σ : Fin n → Bool) :
    (Clause.orClause lits).isNegative σ =
      decide ((Clause.orClause lits).falseLitCount σ = lits.length) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.isNegative_eq_true_iff, orClause_isNegative_iff_falseLitCount, decide_eq_true_eq]

/-- OR-clause boundary case 1 ("first among all-false"): when `Clause.orClause lits` has distinct
variables, `l ∈ lits`, and all literals are currently false (`falseLitCount = lits.length`),
flipping `l.var` changes the clause negativity by `-1`. -/
theorem clauseDeltaNeg_orClause_of_falseLitCount_eq_length {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {l : BooleanFunction.Literal n}
    (hc : (Clause.orClause lits).HasDistinctVars) (hl : l ∈ lits) {σ : Fin n → Bool}
    (hall : (Clause.orClause lits).falseLitCount σ = lits.length) :
    clauseDeltaNeg (Clause.orClause lits) σ l.var = -1 := by
  have hlf : l.eval σ = false :=
    (orClause_isNegative_iff lits σ).mp
      ((orClause_isNegative_iff_falseLitCount lits σ).mpr hall) l hl
  have hstep := Clause.falseLitCount_flipVar_of_eval_eq_false hc hl hlf
  have hne : (Clause.orClause lits).falseLitCount (flipVar σ l.var) ≠ lits.length := by omega
  rw [clauseDeltaNeg_def, orClause_isNegative_eq_decide_falseLitCount,
    orClause_isNegative_eq_decide_falseLitCount, decide_eq_false hne, decide_eq_true hall]
  decide

/-- OR-clause boundary case 2 ("last surviving true"): when `Clause.orClause lits` has distinct
variables, `l ∈ lits` evaluates to `true`, and every other literal evaluates to `false`
(`falseLitCount + 1 = lits.length`), flipping `l.var` changes the clause negativity by `+1`. -/
theorem clauseDeltaNeg_orClause_of_last_true {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {l : BooleanFunction.Literal n}
    (hc : (Clause.orClause lits).HasDistinctVars) (hl : l ∈ lits) {σ : Fin n → Bool}
    (hlt : l.eval σ = true)
    (hlast : (Clause.orClause lits).falseLitCount σ + 1 = lits.length) :
    clauseDeltaNeg (Clause.orClause lits) σ l.var = 1 := by
  have hstep := Clause.falseLitCount_flipVar_of_eval_eq_true hc hl hlt
  have hne : (Clause.orClause lits).falseLitCount σ ≠ lits.length := by omega
  have hafter : (Clause.orClause lits).falseLitCount (flipVar σ l.var) = lits.length := by omega
  rw [clauseDeltaNeg_def, orClause_isNegative_eq_decide_falseLitCount,
    orClause_isNegative_eq_decide_falseLitCount, decide_eq_true hafter, decide_eq_false hne]
  decide

/-- OR-clause interior case: away from the two boundary states, flipping `l.var` leaves the
negativity of `Clause.orClause lits` unchanged (`clauseDeltaNeg = 0`). -/
theorem clauseDeltaNeg_orClause_eq_zero_of_not_boundary {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {l : BooleanFunction.Literal n}
    (hc : (Clause.orClause lits).HasDistinctVars) (hl : l ∈ lits) {σ : Fin n → Bool}
    (hnot_all : (Clause.orClause lits).falseLitCount σ ≠ lits.length)
    (hnot_last : ¬(l.eval σ = true ∧ (Clause.orClause lits).falseLitCount σ + 1 = lits.length)) :
    clauseDeltaNeg (Clause.orClause lits) σ l.var = 0 := by
  have hle : (Clause.orClause lits).falseLitCount σ ≤ lits.length :=
    (Clause.orClause lits).falseLitCount_le_length σ
  have hafter_ne : (Clause.orClause lits).falseLitCount (flipVar σ l.var) ≠ lits.length := by
    cases hleval : l.eval σ
    · have hstep := Clause.falseLitCount_flipVar_of_eval_eq_false hc hl hleval; omega
    · have hstep := Clause.falseLitCount_flipVar_of_eval_eq_true hc hl hleval
      have hne_last : (Clause.orClause lits).falseLitCount σ + 1 ≠ lits.length :=
        fun heq ↦ hnot_last ⟨hleval, heq⟩
      omega
  rw [clauseDeltaNeg_def, orClause_isNegative_eq_decide_falseLitCount,
    orClause_isNegative_eq_decide_falseLitCount, decide_eq_false hafter_ne,
    decide_eq_false hnot_all]
  decide

/-- Complete $O(1)$ boundary trichotomy for `clauseDeltaNeg` on an OR clause with distinct
variables, determined solely by `falseLitCount` and `l.eval σ`. -/
theorem clauseDeltaNeg_orClause_trichotomy {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {l : BooleanFunction.Literal n}
    (hc : (Clause.orClause lits).HasDistinctVars) (hl : l ∈ lits) (σ : Fin n → Bool) :
    clauseDeltaNeg (Clause.orClause lits) σ l.var =
      if (Clause.orClause lits).falseLitCount σ = lits.length then -1
      else if l.eval σ = true ∧ (Clause.orClause lits).falseLitCount σ + 1 = lits.length then 1
      else 0 := by
  split_ifs with hall hlast
  · exact clauseDeltaNeg_orClause_of_falseLitCount_eq_length hc hl hall
  · exact clauseDeltaNeg_orClause_of_last_true hc hl hlast.1 hlast.2
  · exact clauseDeltaNeg_orClause_eq_zero_of_not_boundary hc hl hall hlast

/-- Parity-toggle law for XOR clauses: when `Clause.xorClause lits` has distinct variables and
`x ∈ (Clause.xorClause lits).vars`, flipping `x` negates the Boolean evaluation of the XOR
clause. -/
theorem eval_xorClause_flipVar_of_mem_vars {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {x : Fin n}
    (hc : (Clause.xorClause lits).HasDistinctVars)
    (hx : x ∈ (Clause.xorClause lits).vars) (σ : Fin n → Bool) :
    (Clause.xorClause lits).eval (flipVar σ x) = !(Clause.xorClause lits).eval σ := by
  obtain ⟨l, hl, rfl⟩ := Clause.mem_vars_iff.mp hx
  have hmod :
      (Clause.xorClause lits).falseLitCount (flipVar σ l.var) % 2 ≠
        (Clause.xorClause lits).falseLitCount σ % 2 := by
    cases hleval : l.eval σ
    · have hstep := Clause.falseLitCount_flipVar_of_eval_eq_false hc hl hleval; omega
    · have hstep := Clause.falseLitCount_flipVar_of_eval_eq_true hc hl hleval; omega
  cases hbefore : (Clause.xorClause lits).eval σ
  · have hpar := (xorClause_isNegative_iff_falseLitCount_mod_two lits σ).mp
      (by rw [Clause.isNegative_prop_def]; exact hbefore)
    have hnot_neg_after : ¬(Clause.xorClause lits).IsNegative (flipVar σ l.var) := by
      rw [xorClause_isNegative_iff_falseLitCount_mod_two]; omega
    exact (Clause.not_isNegative_iff _ _).mp hnot_neg_after
  · have hnot_neg_before : ¬(Clause.xorClause lits).IsNegative σ :=
      (Clause.not_isNegative_iff _ _).mpr hbefore
    rw [xorClause_isNegative_iff_falseLitCount_mod_two] at hnot_neg_before
    have hneg_after : (Clause.xorClause lits).IsNegative (flipVar σ l.var) := by
      rw [xorClause_isNegative_iff_falseLitCount_mod_two]; omega
    rw [Bool.not_true, ← Clause.isNegative_prop_def]
    exact hneg_after

/-- $O(1)$ flip-delta formula for XOR clauses: for any `x ∈ (Clause.xorClause lits).vars` in a
distinct-variable XOR clause, `clauseDeltaNeg` is `-1` when the clause is currently negative and
`+1` otherwise. -/
theorem clauseDeltaNeg_xorClause_eq_ite {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {x : Fin n}
    (hc : (Clause.xorClause lits).HasDistinctVars)
    (hx : x ∈ (Clause.xorClause lits).vars) (σ : Fin n → Bool) :
    clauseDeltaNeg (Clause.xorClause lits) σ x =
      if (Clause.xorClause lits).isNegative σ then -1 else 1 := by
  rw [clauseDeltaNeg_def, Clause.isNegative_def, Clause.isNegative_def,
    eval_xorClause_flipVar_of_mem_vars hc hx σ]
  cases (Clause.xorClause lits).eval σ <;> decide

/-- Flipping any occurring variable in a distinct-variable XOR clause changes its negativity count
by unit magnitude `1`. -/
theorem abs_clauseDeltaNeg_xorClause_eq_one {n : ℕ}
    {lits : List (BooleanFunction.Literal n)} {x : Fin n}
    (hc : (Clause.xorClause lits).HasDistinctVars)
    (hx : x ∈ (Clause.xorClause lits).vars) (σ : Fin n → Bool) :
    |clauseDeltaNeg (Clause.xorClause lits) σ x| = 1 := by
  rw [clauseDeltaNeg_xorClause_eq_ite hc hx σ]
  cases (Clause.xorClause lits).isNegative σ <;> decide

end DeltaNeg

/-! ### 4. Shared denominator $D(F)$, normalized rollout value, and UCT score -/

section ValueAndUCT

/-- Shared value denominator $D(F) = \max(\mathrm{neg}(F, \sigma_N), \mathrm{neg}(F, \sigma_F))$
used across both MCTS threads. -/
def sharedDenom {n : ℕ} (F : Formula n) (σN σF : Fin n → Bool) : ℕ :=
  max (F.negCount σN) (F.negCount σF)

/-- Definitional unfolding of `sharedDenom`. -/
lemma sharedDenom_def {n : ℕ} (F : Formula n) (σN σF : Fin n → Bool) :
    sharedDenom F σN σF = max (F.negCount σN) (F.negCount σF) :=
  rfl

/-- `sharedDenom F σN σF` is zero if and only if both starting assignments have zero negative
clauses. -/
@[simp, grind =]
lemma sharedDenom_eq_zero_iff {n : ℕ} (F : Formula n) (σN σF : Fin n → Bool) :
    sharedDenom F σN σF = 0 ↔ F.negCount σN = 0 ∧ F.negCount σF = 0 := by
  simp [sharedDenom]

/-- Clipped normalized rollout value $v = \min(1, \mathrm{bestNeg} / D(F)) \in [0, 1]$. -/
noncomputable def rolloutValue (bestNeg D : ℕ) : ℝ :=
  min 1 ((bestNeg : ℝ) / (D : ℝ))

/-- Definitional unfolding of `rolloutValue`. -/
lemma rolloutValue_def (bestNeg D : ℕ) :
    rolloutValue bestNeg D = min 1 ((bestNeg : ℝ) / (D : ℝ)) :=
  rfl

/-- For `0 < D`, `rolloutValue bestNeg D` is nonnegative. -/
theorem rolloutValue_nonneg {bestNeg D : ℕ} (hD : 0 < D) :
    0 ≤ rolloutValue bestNeg D := by
  rw [rolloutValue_def]
  exact le_min (by norm_num) (div_nonneg (Nat.cast_nonneg bestNeg) (Nat.cast_pos.mpr hD).le)

/-- `rolloutValue bestNeg D` never exceeds `1`. -/
theorem rolloutValue_le_one (bestNeg D : ℕ) :
    rolloutValue bestNeg D ≤ 1 :=
  min_le_left 1 _

/-- When `bestNeg ≤ D`, clipping is inactive: `rolloutValue bestNeg D = bestNeg / D`. -/
theorem rolloutValue_eq_div_of_le {bestNeg D : ℕ} (hle : bestNeg ≤ D) :
    rolloutValue bestNeg D = (bestNeg : ℝ) / (D : ℝ) := by
  rw [rolloutValue_def, min_eq_right_iff]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hD)]; exact Nat.cast_le.mpr hle

/-- For `0 < D`, `rolloutValue bestNeg D = 0` holds if and only if `bestNeg = 0`. -/
theorem rolloutValue_eq_zero_iff {bestNeg D : ℕ} (hD : 0 < D) :
    rolloutValue bestNeg D = 0 ↔ bestNeg = 0 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  constructor
  · intro hv
    by_contra hne
    have hpos : (0 : ℝ) < (bestNeg : ℝ) / (D : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hD_pos
    have hmin : 0 < rolloutValue bestNeg D := by
      rw [rolloutValue_def, lt_min_iff]; exact ⟨by norm_num, hpos⟩
    linarith
  · rintro rfl; rw [rolloutValue_def]; simp

/-- Un-normalized `minNegSeen` comparison equivalence: when `0 < D` and `minNegSeen ≤ D`,
rescaling `rolloutValue bestNeg D` by `D` compares strictly below `minNegSeen` if and only if
`bestNeg < minNegSeen`. -/
theorem rolloutValue_mul_lt_iff {bestNeg minNegSeen D : ℕ} (hD : 0 < D)
    (hmin : minNegSeen ≤ D) :
    rolloutValue bestNeg D * (D : ℝ) < (minNegSeen : ℝ) ↔ bestNeg < minNegSeen := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  constructor
  · intro hlt
    by_cases hle : bestNeg ≤ D
    · rw [rolloutValue_eq_div_of_le hle, div_mul_cancel₀ _ hD_ne] at hlt
      exact Nat.cast_lt.mp hlt
    · push Not at hle
      have hge1 : (1 : ℝ) ≤ (bestNeg : ℝ) / (D : ℝ) :=
        (one_le_div hD_pos).mpr (Nat.cast_le.mpr hle.le)
      rw [rolloutValue_def, min_eq_left hge1, one_mul] at hlt
      exact absurd hlt (not_lt.mpr (Nat.cast_le.mpr hmin))
  · intro hlt
    rw [rolloutValue_eq_div_of_le (hlt.le.trans hmin), div_mul_cancel₀ _ hD_ne]
    exact Nat.cast_lt.mpr hlt

/-- Whenever `bestNeg < minNegSeen ≤ D` and `0 < D`, `rolloutValue bestNeg D * D` recovers the
exact un-normalized integer count `(bestNeg : ℝ)`. -/
theorem rolloutValue_mul_eq_of_lt {bestNeg minNegSeen D : ℕ} (hD : 0 < D)
    (hmin : minNegSeen ≤ D) (hlt : bestNeg < minNegSeen) :
    rolloutValue bestNeg D * (D : ℝ) = (bestNeg : ℝ) := by
  rw [rolloutValue_eq_div_of_le (hlt.le.trans hmin),
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hD).ne']

/-- Per-clause sensitivity stabilization for the All-True thread: when `0 < F.negCount σN`, a
single-clause decrement under `sharedDenom F σN σF` swings the value by at most
`1 / F.negCount σN`. -/
theorem one_div_sharedDenom_le_left {n : ℕ} {F : Formula n} {σN σF : Fin n → Bool}
    (hN : 0 < F.negCount σN) :
    (1 : ℝ) / (sharedDenom F σN σF : ℝ) ≤ (1 : ℝ) / (F.negCount σN : ℝ) :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr (le_max_left _ _))

/-- Per-clause sensitivity stabilization for the All-False thread: when `0 < F.negCount σF`, a
single-clause decrement under `sharedDenom F σN σF` swings the value by at most
`1 / F.negCount σF`. -/
theorem one_div_sharedDenom_le_right {n : ℕ} {F : Formula n} {σN σF : Fin n → Bool}
    (hF : 0 < F.negCount σF) :
    (1 : ℝ) / (sharedDenom F σN σF : ℝ) ≤ (1 : ℝ) / (F.negCount σF : ℝ) :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr hF) (Nat.cast_le.mpr (le_max_right _ _))

/-- Concrete SAT Competition 2025 scale-stabilization bound (`Break_triple_04_06.xml.cnf`, with
initial negative counts `616` and `80`): the shared denominator `max 616 80 = 616` dampens the
per-clause value swing strictly below `1 / 500` and `1 / 80`. -/
theorem sat2025_sharedDenom_sensitivity_lt :
    (1 : ℝ) / (max 616 80 : ℕ) < (1 : ℝ) / 500 ∧
      (1 : ℝ) / (max 616 80 : ℕ) < (1 : ℝ) / 80 := by
  norm_num

/-- Upper Confidence Bound for Trees (UCT) score
$1 - \bar{v}_c + c_{\mathrm{uct}} \sqrt{\ln N_{\mathrm{parent}} / N_c}$, where smaller average
rollout values $\bar{v}_c \in [0, 1]$ correspond to fewer negative clauses and therefore higher
exploitation reward $1 - \bar{v}_c$. -/
noncomputable def uctScore (vBar cUct : ℝ) (parentVisits childVisits : ℕ) : ℝ :=
  1 - vBar + cUct * Real.sqrt (Real.log (parentVisits : ℝ) / (childVisits : ℝ))

/-- Definitional unfolding of `uctScore`. -/
lemma uctScore_def (vBar cUct : ℝ) (parentVisits childVisits : ℕ) :
    uctScore vBar cUct parentVisits childVisits =
      1 - vBar + cUct * Real.sqrt (Real.log (parentVisits : ℝ) / (childVisits : ℝ)) :=
  rfl

/-- Exploitation monotonicity of `uctScore`: children with lower average normalized negativity
`v₁ ≤ v₂` achieve higher (or equal) UCT score for fixed visit counts. -/
theorem uctScore_antitone_vBar {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) (cUct : ℝ)
    (parentVisits childVisits : ℕ) :
    uctScore v₂ cUct parentVisits childVisits ≤ uctScore v₁ cUct parentVisits childVisits := by
  rw [uctScore_def, uctScore_def]; linarith

/-- Exploration-bonus nonnegativity: when `0 ≤ cUct`, `1 ≤ parentVisits`, and `0 < childVisits`,
`1 - vBar ≤ uctScore vBar cUct parentVisits childVisits`. -/
theorem one_sub_le_uctScore {vBar cUct : ℝ} {parentVisits childVisits : ℕ}
    (hc : 0 ≤ cUct) (hN : 1 ≤ parentVisits) (hn : 0 < childVisits) :
    1 - vBar ≤ uctScore vBar cUct parentVisits childVisits := by
  have hlog : 0 ≤ Real.log (parentVisits : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hdiv : 0 ≤ Real.log (parentVisits : ℝ) / (childVisits : ℝ) :=
    div_nonneg hlog (Nat.cast_pos.mpr hn).le
  have hbon : 0 ≤ cUct * Real.sqrt (Real.log (parentVisits : ℝ) / (childVisits : ℝ)) :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  rw [uctScore_def]; linarith

/-- Strict UCT exploration bonus when `0 < cUct`, `2 ≤ parentVisits`, and `0 < childVisits`. -/
theorem one_sub_lt_uctScore {vBar cUct : ℝ} {parentVisits childVisits : ℕ}
    (hc : 0 < cUct) (hN : 2 ≤ parentVisits) (hn : 0 < childVisits) :
    1 - vBar < uctScore vBar cUct parentVisits childVisits := by
  have hlog : 0 < Real.log (parentVisits : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < parentVisits by omega))
  have hdiv : 0 < Real.log (parentVisits : ℝ) / (childVisits : ℝ) :=
    div_pos hlog (Nat.cast_pos.mpr hn)
  have hbon : 0 < cUct * Real.sqrt (Real.log (parentVisits : ℝ) / (childVisits : ℝ)) :=
    mul_pos hc (Real.sqrt_pos.mpr hdiv)
  rw [uctScore_def]; linarith

end ValueAndUCT

/-! ### 5. WalkSAT-style directed rollout, two-thread MCTS driver, and hybrid execution -/

section RolloutAndDriver

/-- Greedy min-conflicts variable choice $\arg\min_{x \in \mathrm{vars}(C)} \Delta\mathrm{neg}$ on a
clause `c`: scans the deduplicated variable list of `c` and returns a variable minimizing
`deltaNeg F σ x`, or `none` if `c` contains no literals. -/
def greedyClauseFlipVar? {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (c : Clause n) :
    Option (Fin n) :=
  match (c.lits.map BooleanFunction.Literal.var).dedup with
  | [] => none
  | x₀ :: xs =>
    some (xs.foldl (fun best x ↦ if deltaNeg F σ x < deltaNeg F σ best then x else best) x₀)

private lemma foldl_greedy_mem_and_le {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    (xs : List (Fin n)) (x₀ : Fin n) :
    (xs.foldl (fun best x ↦ if deltaNeg F σ x < deltaNeg F σ best then x else best) x₀ ∈
        x₀ :: xs) ∧
      ∀ y ∈ x₀ :: xs,
        deltaNeg F σ
          (xs.foldl (fun best x ↦ if deltaNeg F σ x < deltaNeg F σ best then x else best) x₀) ≤
          deltaNeg F σ y := by
  induction xs generalizing x₀ with
  | nil => simp
  | cons x₁ xs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hall⟩ := ih x₁
      refine ⟨List.mem_cons_of_mem x₀ hmem, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with hy₀ | hy'
      · rw [hy₀]; exact (hall x₁ List.mem_cons_self).trans hlt.le
      · exact hall y hy'
    · push Not at hlt
      obtain ⟨hmem, hall⟩ := ih x₀
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hin
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem x₀ (List.mem_cons_of_mem x₁ hin)
      · rcases List.mem_cons.mp hy with hy₀ | hy₁
        · rw [hy₀]; exact hall x₀ List.mem_cons_self
        · rcases List.mem_cons.mp hy₁ with hy₁_eq | hy_xs
          · rw [hy₁_eq]; exact (hall x₀ List.mem_cons_self).trans hlt
          · exact hall y (List.mem_cons_of_mem x₀ hy_xs)

/-- When `c.vars` is nonempty, `greedyClauseFlipVar? F σ c` returns `some x` with `x ∈ c.vars`
minimizing `deltaNeg F σ` over `c.vars`. -/
theorem exists_greedyClauseFlipVar?_of_vars_nonempty {n : ℕ} (F : Formula n) (σ : Fin n → Bool)
    {c : Clause n} (hne : c.vars.Nonempty) :
    ∃ x ∈ c.vars, greedyClauseFlipVar? F σ c = some x ∧
      ∀ y ∈ c.vars, deltaNeg F σ x ≤ deltaNeg F σ y := by
  rw [greedyClauseFlipVar?]
  rcases hvs : (c.lits.map BooleanFunction.Literal.var).dedup with _ | ⟨x₀, xs⟩
  · exfalso
    rcases hne with ⟨y, hy⟩
    have hmem : y ∈ (c.lits.map BooleanFunction.Literal.var).dedup := by
      rw [List.mem_dedup, List.mem_map]; exact Clause.mem_vars_iff.mp hy
    rw [hvs] at hmem; cases hmem
  · dsimp only
    obtain ⟨hmem, hall⟩ := foldl_greedy_mem_and_le F σ xs x₀
    have hx_vars :
        xs.foldl (fun best z ↦ if deltaNeg F σ z < deltaNeg F σ best then z else best) x₀ ∈
          c.vars := by
      have hin : _ ∈ (c.lits.map BooleanFunction.Literal.var).dedup := hvs ▸ hmem
      rw [List.mem_dedup, List.mem_map] at hin
      exact Clause.mem_vars_iff.mpr hin
    refine ⟨_, hx_vars, rfl, fun y hy ↦ hall y ?_⟩
    rw [← hvs, List.mem_dedup, List.mem_map]
    exact Clause.mem_vars_iff.mp hy

/-- Per-step WalkSAT decision: clause index `clauseIdx`, noise toggle `useNoise`, and noise
variable index `noiseVarIdx`. -/
structure RolloutChoice where
  /-- Index selector into the list of currently-negative clauses. -/
  clauseIdx : ℕ
  /-- `true` for a WalkSAT noise pick, `false` for greedy $\arg\min \Delta\mathrm{neg}$. -/
  useNoise : Bool
  /-- Index selector into the chosen clause's deduplicated variable list on noise steps. -/
  noiseVarIdx : ℕ

/-- Selects the next variable `x` to flip at one step of WalkSAT rollout: picks the
`choice.clauseIdx`-th non-empty negative clause (modulo count), and chooses either the
`choice.noiseVarIdx`-th variable (noise branch) or `greedyClauseFlipVar?` (greedy branch). -/
def selectRolloutVar? {n : ℕ} (F : Formula n) (σ : Fin n → Bool) (choice : RolloutChoice) :
    Option (Fin n) :=
  match F.clauses.filter (fun c ↦ c.isNegative σ && !c.lits.isEmpty) with
  | [] => none
  | c₀ :: cs =>
    let c := (c₀ :: cs).getD (choice.clauseIdx % (cs.length + 1)) c₀
    if choice.useNoise then
      match (c.lits.map BooleanFunction.Literal.var).dedup with
      | [] => none
      | v₀ :: vs => some ((v₀ :: vs).getD (choice.noiseVarIdx % (vs.length + 1)) v₀)
    else
      greedyClauseFlipVar? F σ c

private lemma getD_mem_cons {α : Type*} (a : α) (as : List α) (i : ℕ) :
    (a :: as).getD i a ∈ a :: as := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (a :: as)[i]? with
  | none => exact List.mem_cons_self
  | some _ => exact List.mem_of_getElem? h

/-- Any variable `x` returned by `selectRolloutVar? F σ choice` belongs to `c.vars` for some
currently-negative clause `c ∈ F.clauses`. -/
theorem exists_isNegative_mem_vars_of_selectRolloutVar? {n : ℕ} {F : Formula n}
    {σ : Fin n → Bool} {choice : RolloutChoice} {x : Fin n}
    (hsel : selectRolloutVar? F σ choice = some x) :
    ∃ c ∈ F.clauses, c.isNegative σ = true ∧ x ∈ c.vars := by
  rw [selectRolloutVar?] at hsel
  rcases hneg : F.clauses.filter (fun c ↦ c.isNegative σ && !c.lits.isEmpty) with _ | ⟨c₀, cs⟩
  · rw [hneg] at hsel; cases hsel
  · rw [hneg] at hsel; dsimp only at hsel
    let c := (c₀ :: cs).getD (choice.clauseIdx % (cs.length + 1)) c₀
    have hc_mem_filter : c ∈ F.clauses.filter (fun d ↦ d.isNegative σ && !d.lits.isEmpty) := by
      rw [hneg]; exact getD_mem_cons c₀ cs _
    rcases List.mem_filter.mp hc_mem_filter with ⟨hc_clauses, hc_pred⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc_pred
    split_ifs at hsel with hnoise
    · rcases hvs : (c.lits.map BooleanFunction.Literal.var).dedup with _ | ⟨v₀, vs⟩
      · rw [hvs] at hsel; cases hsel
      · rw [hvs, Option.some.injEq] at hsel; subst hsel
        have hmem_dedup : (v₀ :: vs).getD (choice.noiseVarIdx % (vs.length + 1)) v₀ ∈
            (c.lits.map BooleanFunction.Literal.var).dedup := by
          rw [hvs]; exact getD_mem_cons v₀ vs _
        rw [List.mem_dedup, List.mem_map] at hmem_dedup
        exact ⟨c, hc_clauses, hc_pred.1, Clause.mem_vars_iff.mpr hmem_dedup⟩
    · have hne : c.vars.Nonempty := by
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c.lits hc_pred.2
        exact ⟨l.var, Clause.mem_vars_iff.mpr ⟨l, hl, rfl⟩⟩
      obtain ⟨z, hz_vars, hz_eq, -⟩ := exists_greedyClauseFlipVar?_of_vars_nonempty F σ hne
      change greedyClauseFlipVar? F σ c = some x at hsel
      rw [hz_eq, Option.some.injEq] at hsel; subst hsel
      exact ⟨c, hc_clauses, hc_pred.1, hz_vars⟩

/-- Executes up to `remainingBudget` iterations of the WalkSAT rollout loop, maintaining `(σ,
trail, bestNeg, bestTrail)`. -/
def runRolloutSteps {n : ℕ} (xorUP : Bool) (F : Formula n) (schedule : ℕ → RolloutChoice) :
    ℕ → ℕ → (Fin n → Bool) → List (Fin n) → ℕ → List (Fin n) → ℕ × List (Fin n)
  | 0, _, _, _, bestNeg, bestTrail => (bestNeg, bestTrail)
  | rem + 1, stepIdx, σ, trail, bestNeg, bestTrail =>
    if F.negCount σ = 0 then (bestNeg, bestTrail)
    else
      match selectRolloutVar? F σ (schedule stepIdx) with
      | none => (bestNeg, bestTrail)
      | some x =>
        let casc := propagateCascade xorUP F (flipVar σ x) {x}
        let trail' := trail ++ (x :: casc.2.1)
        let neg' := F.negCount casc.1
        if neg' < bestNeg then
          runRolloutSteps xorUP F schedule rem (stepIdx + 1) casc.1 trail' neg' trail'
        else
          runRolloutSteps xorUP F schedule rem (stepIdx + 1) casc.1 trail' bestNeg bestTrail

private lemma runRolloutSteps_invariant {n : ℕ} (xorUP : Bool) (F : Formula n)
    (schedule : ℕ → RolloutChoice) (rem stepIdx : ℕ) (σ₀ σ : Fin n → Bool)
    (trail : List (Fin n)) (bestNeg : ℕ) (bestTrail : List (Fin n))
    (htrail : σ = applyFlips σ₀ trail)
    (hbest_eq : F.negCount (applyFlips σ₀ bestTrail) = bestNeg) :
    let out := runRolloutSteps xorUP F schedule rem stepIdx σ trail bestNeg bestTrail
    F.negCount (applyFlips σ₀ out.2) = out.1 ∧ out.1 ≤ bestNeg := by
  induction rem generalizing stepIdx σ trail bestNeg bestTrail with
  | zero => exact ⟨hbest_eq, le_rfl⟩
  | succ rem ih =>
    dsimp only [runRolloutSteps]
    split_ifs with hzero
    · exact ⟨hbest_eq, le_rfl⟩
    · rcases hsel : selectRolloutVar? F σ (schedule stepIdx) with _ | x
      · exact ⟨hbest_eq, le_rfl⟩
      · dsimp only
        have hcasc : (propagateCascade xorUP F (flipVar σ x) {x}).1 =
            applyFlips σ₀ (trail ++ (x :: (propagateCascade xorUP F (flipVar σ x) {x}).2.1)) := by
          rw [applyFlips_append, ← htrail, applyFlips_cons, ← propagateCascade_fst_eq_applyFlips]
        split_ifs with hlt
        · obtain ⟨heq, hle⟩ := ih (stepIdx + 1) _ _ _ _ hcasc (by rw [← hcasc])
          exact ⟨heq, hle.trans hlt.le⟩
        · exact ih (stepIdx + 1) _ _ bestNeg bestTrail hcasc hbest_eq

/-- Full WalkSAT-style directed rollout with unit propagation: runs up to
`playoutFlipBudgetMult * n` iterations from `σ`, returning `(rolloutValue bestNeg D, bestTrail)`. -/
noncomputable def runRollout {n : ℕ} (xorUP : Bool) (playoutFlipBudgetMult D : ℕ)
    (F : Formula n) (schedule : ℕ → RolloutChoice) (σ : Fin n → Bool) :
    ℝ × List (Fin n) :=
  let out := runRolloutSteps xorUP F schedule (playoutFlipBudgetMult * n) 0 σ [] (F.negCount σ) []
  (rolloutValue out.1 D, out.2)

/-- Definitional unfolding of `runRollout`. -/
lemma runRollout_def {n : ℕ} (xorUP : Bool) (playoutFlipBudgetMult D : ℕ)
    (F : Formula n) (schedule : ℕ → RolloutChoice) (σ : Fin n → Bool) :
    runRollout xorUP playoutFlipBudgetMult D F schedule σ =
      let out := runRolloutSteps xorUP F schedule (playoutFlipBudgetMult * n) 0
        σ [] (F.negCount σ) []
      (rolloutValue out.1 D, out.2) :=
  rfl

/-- `(runRollout ...).1` equals `rolloutValue` at `applyFlips σ (runRollout ...).2`. -/
theorem runRollout_fst_eq_rolloutValue_negCount {n : ℕ} (xorUP : Bool)
    (playoutFlipBudgetMult D : ℕ) (F : Formula n) (schedule : ℕ → RolloutChoice)
    (σ : Fin n → Bool) :
    (runRollout xorUP playoutFlipBudgetMult D F schedule σ).1 =
      rolloutValue
        (F.negCount (applyFlips σ (runRollout xorUP playoutFlipBudgetMult D F schedule σ).2))
        D := by
  obtain ⟨heq, -⟩ := runRolloutSteps_invariant xorUP F schedule (playoutFlipBudgetMult * n) 0
    σ σ [] (F.negCount σ) [] rfl rfl
  rw [runRollout_def]; dsimp only; rw [heq]

/-- Monotonicity of `bestTrail`: applying `(runRollout ...).2` to `σ` never yields more negative
clauses than `F.negCount σ`. -/
theorem negCount_applyFlips_runRollout_le {n : ℕ} (xorUP : Bool)
    (playoutFlipBudgetMult D : ℕ) (F : Formula n) (schedule : ℕ → RolloutChoice)
    (σ : Fin n → Bool) :
    F.negCount (applyFlips σ (runRollout xorUP playoutFlipBudgetMult D F schedule σ).2) ≤
      F.negCount σ := by
  obtain ⟨heq, hle⟩ := runRolloutSteps_invariant xorUP F schedule (playoutFlipBudgetMult * n) 0
    σ σ [] (F.negCount σ) [] rfl rfl
  rw [runRollout_def]; dsimp only; rwa [heq]

/-- Rollout soundness: for `0 < D`, whenever `runRollout` returns scalar value `0`, applying its
returned `bestTrail` to `σ` satisfies `F`. -/
theorem satisfies_of_runRollout_fst_eq_zero {n : ℕ} {xorUP : Bool}
    {playoutFlipBudgetMult D : ℕ} {F : Formula n} {schedule : ℕ → RolloutChoice}
    {σ : Fin n → Bool} (hD : 0 < D)
    (hv : (runRollout xorUP playoutFlipBudgetMult D F schedule σ).1 = 0) :
    F.Satisfies (applyFlips σ (runRollout xorUP playoutFlipBudgetMult D F schedule σ).2) := by
  rw [runRollout_fst_eq_rolloutValue_negCount, rolloutValue_eq_zero_iff hD] at hv
  exact (satisfies_iff_negCount_eq_zero F _).mpr hv

/-- Parity-fold solution reconstruction $\sigma^{(0)} \oplus \mathrm{fold}(T \sqcup R)$. -/
def reconstructAssign {n : ℕ} (σ₀ : Fin n → Bool) (treeFlips rolloutTrail : List (Fin n)) :
    Fin n → Bool :=
  parityFoldAssign σ₀ (treeFlips ++ rolloutTrail)

/-- Definitional unfolding of `reconstructAssign`. -/
lemma reconstructAssign_def {n : ℕ} (σ₀ : Fin n → Bool) (treeFlips rolloutTrail : List (Fin n)) :
    reconstructAssign σ₀ treeFlips rolloutTrail =
      parityFoldAssign σ₀ (treeFlips ++ rolloutTrail) :=
  rfl

/-- `reconstructAssign σ₀ treeFlips rolloutTrail` equals `applyFlips (applyFlips σ₀ treeFlips)
rolloutTrail`. -/
theorem reconstructAssign_eq_applyFlips {n : ℕ} (σ₀ : Fin n → Bool)
    (treeFlips rolloutTrail : List (Fin n)) :
    reconstructAssign σ₀ treeFlips rolloutTrail =
      applyFlips (applyFlips σ₀ treeFlips) rolloutTrail := by
  rw [reconstructAssign_def, ← applyFlips_eq_parityFoldAssign, applyFlips_append]

/-- Composing `reconstructAssign` on `(preprocess F σ_init).1` folds `(preprocess F σ_init).2 ++
treeFlips ++ rolloutTrail` onto `σ_init`. -/
theorem reconstructAssign_preprocess_eq_parityFoldAssign {n : ℕ} (F : Formula n)
    (σ_init : Fin n → Bool) (treeFlips rolloutTrail : List (Fin n)) :
    reconstructAssign (preprocess F σ_init).1 treeFlips rolloutTrail =
      parityFoldAssign σ_init ((preprocess F σ_init).2 ++ treeFlips ++ rolloutTrail) := by
  rw [reconstructAssign_eq_applyFlips, preprocess_fst_eq_applyFlips, ← applyFlips_append,
    ← applyFlips_append, ← List.append_assoc, applyFlips_eq_parityFoldAssign]

/-- Outcome reported by a single MCTS thread (`MCTS(F, σ₀, tag)`). -/
inductive ThreadResult (n : ℕ) : Type where
  /-- A rollout from `applyFlips σ₀ treeFlips` reached `v = 0` along `rolloutTrail`. -/
  | satFound (treeFlips rolloutTrail : List (Fin n))
  /-- Expansion budget exhausted without SAT; records `minNegSeen` and best flip trails. -/
  | exhausted (minNegSeen : ℕ) (bestTreeFlips bestRolloutTrail : List (Fin n))

/-- Top-level solver result returned by `combineTwoThreads` (`Solve(F)`). -/
inductive SolverResult (n : ℕ) : Type where
  /-- Satisfying assignment found by preprocessing or by one of the two MCTS threads. -/
  | sat (σ : Fin n → Bool)
  /-- Both threads exhausted their budgets; reports `minNegSeen` and best partial assignment. -/
  | unknown (minNegSeen : ℕ) (σBest : Fin n → Bool)

/-- Thread validity invariant maintained by `MCTS(F, σ₀, tag)` under shared denominator `D`. -/
def ThreadResult.Valid {n : ℕ} (F : Formula n) (σ₀ : Fin n → Bool) (D : ℕ) :
    ThreadResult n → Prop
  | .satFound T R =>
    0 < D ∧ ∃ (xorUP : Bool) (mult : ℕ) (sched : ℕ → RolloutChoice),
      (runRollout xorUP mult D F sched (applyFlips σ₀ T)).1 = 0 ∧
        (runRollout xorUP mult D F sched (applyFlips σ₀ T)).2 = R
  | .exhausted m T R =>
    F.negCount (reconstructAssign σ₀ T R) = m ∧ m ≤ F.negCount σ₀

/-- Newly initialized thread root `(F.negCount σ₀, [], [])` satisfies `ThreadResult.Valid`. -/
lemma ThreadResult.valid_root_exhausted {n : ℕ} (F : Formula n) (σ₀ : Fin n → Bool) (D : ℕ) :
    ThreadResult.Valid F σ₀ D (.exhausted (F.negCount σ₀) [] []) := by
  simp [ThreadResult.Valid, reconstructAssign_eq_applyFlips]

/-- Updating an `exhausted` state when `rolloutValue bestNeg D * D < minNegSeen` preserves
`ThreadResult.Valid` whenever `0 < D` and `F.negCount σ₀ ≤ D`. -/
theorem ThreadResult.valid_exhausted_update {n : ℕ} {F : Formula n} {σ₀ : Fin n → Bool}
    {D minNegSeen : ℕ} {T_prev R_prev : List (Fin n)}
    (hprev : ThreadResult.Valid F σ₀ D (.exhausted minNegSeen T_prev R_prev))
    (hD : 0 < D) (hσD : F.negCount σ₀ ≤ D)
    (xorUP : Bool) (mult : ℕ) (sched : ℕ → RolloutChoice) (Tc : List (Fin n))
    (hlt : (runRollout xorUP mult D F sched (applyFlips σ₀ Tc)).1 * (D : ℝ) <
      (minNegSeen : ℝ)) :
    let R := (runRollout xorUP mult D F sched (applyFlips σ₀ Tc)).2
    let bestNeg := F.negCount (applyFlips (applyFlips σ₀ Tc) R)
    ThreadResult.Valid F σ₀ D (.exhausted bestNeg Tc R) ∧ bestNeg < minNegSeen := by
  dsimp only
  rw [runRollout_fst_eq_rolloutValue_negCount] at hlt
  have hlt_nat := (rolloutValue_mul_lt_iff hD (hprev.2.trans hσD)).mp hlt
  exact ⟨⟨by rw [reconstructAssign_eq_applyFlips], hlt_nat.le.trans hprev.2⟩, hlt_nat⟩

/-- Top-level two-thread MCTS driver (`Solve(F)`): preprocesses `allTrueAssign n` and
`allFalseAssign n`, checks 0-playout satisfaction, and combines `resN` and `resF`. -/
def combineTwoThreads {n : ℕ} (F : Formula n) (resN resF : ThreadResult n) :
    SolverResult n :=
  let σN := (preprocess F (allTrueAssign n)).1
  let σF := (preprocess F (allFalseAssign n)).1
  if F.negCount σN = 0 then .sat σN
  else if F.negCount σF = 0 then .sat σF
  else
    match resN, resF with
    | .satFound TN RN, _ => .sat (reconstructAssign σN TN RN)
    | _, .satFound TF RF => .sat (reconstructAssign σF TF RF)
    | .exhausted mN TN RN, .exhausted mF TF RF =>
      if mN ≤ mF then .unknown mN (reconstructAssign σN TN RN)
      else .unknown mF (reconstructAssign σF TF RF)

/-- Definitional unfolding of `combineTwoThreads`. -/
lemma combineTwoThreads_def {n : ℕ} (F : Formula n) (resN resF : ThreadResult n) :
    combineTwoThreads F resN resF =
      let σN := (preprocess F (allTrueAssign n)).1
      let σF := (preprocess F (allFalseAssign n)).1
      if F.negCount σN = 0 then .sat σN
      else if F.negCount σF = 0 then .sat σF
      else
        match resN, resF with
        | .satFound TN RN, _ => .sat (reconstructAssign σN TN RN)
        | _, .satFound TF RF => .sat (reconstructAssign σF TF RF)
        | .exhausted mN TN RN, .exhausted mF TF RF =>
          if mN ≤ mF then .unknown mN (reconstructAssign σN TN RN)
          else .unknown mF (reconstructAssign σF TF RF) :=
  rfl

/-- Top-level soundness of `combineTwoThreads`: whenever `combineTwoThreads F resN resF` returns
`SolverResult.sat τ` from valid thread outcomes under `sharedDenom`, `F.Satisfies τ`. -/
theorem combineTwoThreads_sat_sound {n : ℕ} {F : Formula n} {resN resF : ThreadResult n}
    {τ : Fin n → Bool}
    (hvalidN : ThreadResult.Valid F (preprocess F (allTrueAssign n)).1
      (sharedDenom F (preprocess F (allTrueAssign n)).1 (preprocess F (allFalseAssign n)).1)
      resN)
    (hvalidF : ThreadResult.Valid F (preprocess F (allFalseAssign n)).1
      (sharedDenom F (preprocess F (allTrueAssign n)).1 (preprocess F (allFalseAssign n)).1)
      resF)
    (hsat : combineTwoThreads F resN resF = .sat τ) :
    F.Satisfies τ := by
  rw [combineTwoThreads_def] at hsat; dsimp only at hsat
  set σN := (preprocess F (allTrueAssign n)).1
  set σF := (preprocess F (allFalseAssign n)).1
  split_ifs at hsat with hN0 hF0
  · injection hsat with hτ; subst hτ; exact (satisfies_iff_negCount_eq_zero F σN).mpr hN0
  · injection hsat with hτ; subst hτ; exact (satisfies_iff_negCount_eq_zero F σF).mpr hF0
  · rcases resN with ⟨TN, RN⟩ | ⟨mN, TN, RN⟩
    · dsimp only at hsat; injection hsat with hτ; subst hτ
      rcases hvalidN with ⟨hD, xorUP, mult, sched, hv, hR⟩
      rw [reconstructAssign_eq_applyFlips, ← hR]
      exact satisfies_of_runRollout_fst_eq_zero hD hv
    · rcases resF with ⟨TF, RF⟩ | ⟨mF, TF, RF⟩
      · dsimp only at hsat; injection hsat with hτ; subst hτ
        rcases hvalidF with ⟨hD, xorUP, mult, sched, hv, hR⟩
        rw [reconstructAssign_eq_applyFlips, ← hR]
        exact satisfies_of_runRollout_fst_eq_zero hD hv
      · dsimp only at hsat; split_ifs at hsat

/-- Top-level `unknown` invariant of `combineTwoThreads`: whenever `combineTwoThreads F resN resF`
returns `SolverResult.unknown m σBest` from valid thread outcomes, `F.negCount σBest = m` and `m`
is at most the minimum of both preprocessed starting negative-clause counts. -/
theorem combineTwoThreads_unknown_negCount {n : ℕ} {F : Formula n} {resN resF : ThreadResult n}
    {m : ℕ} {σBest : Fin n → Bool}
    (hvalidN : ThreadResult.Valid F (preprocess F (allTrueAssign n)).1
      (sharedDenom F (preprocess F (allTrueAssign n)).1 (preprocess F (allFalseAssign n)).1)
      resN)
    (hvalidF : ThreadResult.Valid F (preprocess F (allFalseAssign n)).1
      (sharedDenom F (preprocess F (allTrueAssign n)).1 (preprocess F (allFalseAssign n)).1)
      resF)
    (hunk : combineTwoThreads F resN resF = .unknown m σBest) :
    F.negCount σBest = m ∧
      m ≤ min (F.negCount (preprocess F (allTrueAssign n)).1)
              (F.negCount (preprocess F (allFalseAssign n)).1) := by
  rw [combineTwoThreads_def] at hunk; dsimp only at hunk
  set σN := (preprocess F (allTrueAssign n)).1
  set σF := (preprocess F (allFalseAssign n)).1
  split_ifs at hunk with hN0 hF0
  rcases resN with ⟨TN, RN⟩ | ⟨mN, TN, RN⟩
  · simp at hunk
  · rcases resF with ⟨TF, RF⟩ | ⟨mF, TF, RF⟩
    · simp at hunk
    · dsimp only at hunk
      rcases hvalidN with ⟨heqN, hleN⟩
      rcases hvalidF with ⟨heqF, hleF⟩
      split_ifs at hunk with hle
      · injection hunk with hm hσ; subst hm; subst hσ
        exact ⟨heqN, le_min hleN (hle.trans hleF)⟩
      · push Not at hle
        injection hunk with hm hσ; subst hm; subst hσ
        exact ⟨heqF, le_min (hle.le.trans hleN) hleF⟩

/-! #### End-to-end execution on a 4-variable hybrid OR+XOR formula -/

/-- Concrete 4-variable hybrid SAT+XSAT formula combining a unit OR clause $x_1$, multi-literal OR
clauses $\neg x_1 \vee \neg x_2$, $x_2 \vee \neg x_3$, and $x_1 \vee x_3 \vee \neg x_4$, and a
three-literal XOR clause $x_2 \oplus x_3 \oplus \neg x_4$, with unique satisfying assignment
`(true, false, false, false)`. -/
def hybridExampleFormula : Formula 4 where
  clauses :=
    [ .orClause [⟨0, true⟩], .orClause [⟨0, false⟩, ⟨1, false⟩],
      .orClause [⟨1, true⟩, ⟨2, false⟩], .orClause [⟨0, true⟩, ⟨2, true⟩, ⟨3, false⟩],
      .xorClause [⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩] ]

/-- Unique satisfying assignment `(true, false, false, false)` of `hybridExampleFormula`. -/
def hybridExampleSolution : Fin 4 → Bool
  | 0 => true | 1 => false | 2 => false | 3 => false

/-- `hybridExampleFormula` is satisfied by `τ` if and only if `τ = hybridExampleSolution`. -/
theorem hybridExampleFormula_satisfies_iff (τ : Fin 4 → Bool) :
    hybridExampleFormula.Satisfies τ ↔ τ = hybridExampleSolution := by
  constructor
  · intro hsat
    rw [Formula.satisfies_iff] at hsat
    have hc₁ := hsat (.orClause [⟨0, true⟩]) (by simp [hybridExampleFormula])
    have hc₂ := hsat (.orClause [⟨0, false⟩, ⟨1, false⟩]) (by simp [hybridExampleFormula])
    have hc₃ := hsat (.orClause [⟨1, true⟩, ⟨2, false⟩]) (by simp [hybridExampleFormula])
    have hc₅ := hsat (.xorClause [⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩])
      (by simp [hybridExampleFormula])
    simp only [Clause.eval_orClause, List.any_cons, List.any_nil, Bool.or_false,
      BooleanFunction.Literal.eval_mk_true, BooleanFunction.Literal.eval_mk_false] at hc₁ hc₂ hc₃
    simp only [hc₁, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hc₂
    simp only [hc₂, Bool.false_or, Bool.not_eq_true'] at hc₃
    simp only [Clause.eval_xorClause, List.foldr_cons, List.foldr_nil,
      BooleanFunction.Literal.eval_mk_true, BooleanFunction.Literal.eval_mk_false,
      hc₂, hc₃, Bool.false_bne, Bool.bne_false, Bool.not_eq_true'] at hc₅
    ext i; fin_cases i <;> simp [hybridExampleSolution, hc₁, hc₂, hc₃, hc₅]
  · rintro rfl; decide

/-- Deterministic greedy rollout schedule (`clauseIdx = 0`, `useNoise = false`). -/
def greedySchedule : ℕ → RolloutChoice :=
  fun _ ↦ { clauseIdx := 0, useNoise := false, noiseVarIdx := 0 }

/-- End-to-end verification of `preprocess`, `propagateCascade`, `runRollout`, and
`combineTwoThreads` on `hybridExampleFormula`. -/
theorem hybridExampleFormula_end_to_end :
    (preprocess hybridExampleFormula (allFalseAssign 4)).2 = [0] ∧
      (preprocess hybridExampleFormula (allFalseAssign 4)).1 = hybridExampleSolution ∧
      (propagateCascade false hybridExampleFormula
          (flipVar (allTrueAssign 4) 1) {1}).2.1 = [2] ∧
      (propagateCascade true hybridExampleFormula
          (flipVar (allTrueAssign 4) 1) {1}).2.1 = [2, 3] ∧
      (runRollout true 1 2 hybridExampleFormula greedySchedule (allTrueAssign 4)).1 = 0 ∧
      (runRollout true 1 2 hybridExampleFormula greedySchedule (allTrueAssign 4)).2 =
        [1, 2, 3] ∧
      reconstructAssign (preprocess hybridExampleFormula (allTrueAssign 4)).1 [] [1, 2, 3] =
        hybridExampleSolution ∧
      combineTwoThreads hybridExampleFormula
        (.satFound [] [1, 2, 3]) (.exhausted 2 [] []) = .sat hybridExampleSolution ∧
      hybridExampleFormula.Satisfies hybridExampleSolution := by
  have hcasc_false :
      propagateCascade false hybridExampleFormula (flipVar (allTrueAssign 4) 1) {1} =
        (flipVar (flipVar (allTrueAssign 4) 1) 2, [2], insert 2 {1}) := by
    have hf₁ : findForcedFlipVar? false hybridExampleFormula
        (flipVar (allTrueAssign 4) 1) {1} = some 2 := by decide
    have hf₂ : findForcedFlipVar? false hybridExampleFormula
        (flipVar (flipVar (allTrueAssign 4) 1) 2) (insert 2 {1}) = none := by decide
    rw [propagateCascade_def, hf₁]; dsimp only; rw [propagateCascade_def, hf₂]
  have hcasc_true :
      propagateCascade true hybridExampleFormula (flipVar (allTrueAssign 4) 1) {1} =
        (hybridExampleSolution, [2, 3], insert 3 (insert 2 {1})) := by
    have hf₁ : findForcedFlipVar? true hybridExampleFormula
        (flipVar (allTrueAssign 4) 1) {1} = some 2 := by decide
    have hf₂ : findForcedFlipVar? true hybridExampleFormula
        (flipVar (flipVar (allTrueAssign 4) 1) 2) (insert 2 {1}) = some 3 := by decide
    have hf₃ : findForcedFlipVar? true hybridExampleFormula
        (flipVar (flipVar (flipVar (allTrueAssign 4) 1) 2) 3)
        (insert 3 (insert 2 {1})) = none := by decide
    have hsol : flipVar (flipVar (flipVar (allTrueAssign 4) 1) 2) 3 =
        hybridExampleSolution := by ext i; fin_cases i <;> decide
    rw [propagateCascade_def, hf₁]; dsimp only
    rw [propagateCascade_def, hf₂]; dsimp only
    rw [propagateCascade_def, hf₃, hsol]
  have hsteps :
      runRolloutSteps true hybridExampleFormula greedySchedule (1 * 4) 0
        (allTrueAssign 4) [] (hybridExampleFormula.negCount (allTrueAssign 4)) [] =
        (0, [1, 2, 3]) := by
    have hneg₀ : hybridExampleFormula.negCount (allTrueAssign 4) = 2 := by decide
    have hsel₀ : selectRolloutVar? hybridExampleFormula (allTrueAssign 4)
        (greedySchedule 0) = some 1 := by decide
    have hneg_sol : hybridExampleFormula.negCount hybridExampleSolution = 0 := by decide
    change runRolloutSteps true hybridExampleFormula greedySchedule (3 + 1) 0
      (allTrueAssign 4) [] (hybridExampleFormula.negCount (allTrueAssign 4)) [] = (0, [1, 2, 3])
    rw [hneg₀]; dsimp only [runRolloutSteps]; rw [hneg₀]
    simp [hsel₀, hcasc_true, hneg_sol]
  refine ⟨by decide, ?_, by rw [hcasc_false], by rw [hcasc_true], ?_, ?_, ?_, ?_, by decide⟩
  · ext i; fin_cases i <;> decide
  · rw [runRollout_def]; dsimp only; rw [hsteps, (rolloutValue_eq_zero_iff (by decide)).mpr rfl]
  · rw [runRollout_def]; dsimp only; rw [hsteps]
  · ext i; fin_cases i <;> decide
  · have hN2 :
        hybridExampleFormula.negCount
          (preprocess hybridExampleFormula (allTrueAssign 4)).1 = 2 := by decide
    have hF_eq :
        (preprocess hybridExampleFormula (allFalseAssign 4)).1 = hybridExampleSolution := by
      ext i; fin_cases i <;> decide
    have hsol0 : hybridExampleFormula.negCount hybridExampleSolution = 0 := by decide
    rw [combineTwoThreads_def]; simp [hN2, hF_eq, hsol0]

end RolloutAndDriver
end Papers.arxiv_2607_15834
