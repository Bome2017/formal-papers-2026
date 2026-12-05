module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Spallitta, Moshe Y. Vardi,
   "Extending CDCL-based Model Enumeration with Weights", arXiv:2603.10236,
   https://arxiv.org/abs/2603.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10236.CDCLIntegration
public import Papers.arxiv_2603_10236.VariablePriority
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

Formalizes all five worked examples from *Extending CDCL-based Model Enumeration with Weights*
(`arXiv:2603.10236`, Giuseppe Spallitta and Moshe Y. Vardi), together with non-degenerate joint
hypothesis witnesses for the main theorems and a compiling verification witness for the
residual-bound slip at `main.tex:807`.

## Main results

* `Papers.arxiv_2603_10236.example1_sat_weights`,
  `Papers.arxiv_2603_10236.example1_modelCount_and_wmc`: Table 1 (`main.tex:186-226`).
* `Papers.arxiv_2603_10236.example2_pruning_sound`: Example 2 (`main.tex:374-415`,
  `eq:imax`), parameterized by an arbitrary number `n` of auxiliary variables `B_1, …, B_n`.
* `Papers.arxiv_2603_10236.example3_greedy_conflict_clause`: Example 3 (`main.tex:667-694`).
* `Papers.arxiv_2603_10236.example4_completions`,
  `Papers.arxiv_2603_10236.example4_residual_negA1_discrepancy`,
  `Papers.arxiv_2603_10236.example4_residualAwareBacktrack`: Example 4 (`main.tex:762-810`),
  including the compiling witness showing `I_max({¬A_1}) = 0.56 ≠ 0.336` while
  `I_max(ε) = 0.336`.
* `Papers.arxiv_2603_10236.example5_irrelevant_and_cases`: Example 5 (`main.tex:857-916`).
* `Papers.arxiv_2603_10236.nonvacuity_cdcl_and_wme_pruning`,
  `Papers.arxiv_2603_10236.nonvacuity_residual_termination`: unconditional non-degenerate joint
  witnesses for Proposition 1 on reachable CDCL runs, `WMEStep`, and Algorithm 4 termination.
-/

public section

namespace Papers.arxiv_2603_10236

open Cslib.Logic.PL Cslib.Algorithms.Lean.CDCL

/-! ### Example 1 / Table 1 (`main.tex:186-226`) -/

/-- Formula `F = (A_1 ∨ A_2) ∧ A_3` from Section 2 (`main.tex:190`), encoding `A_1, A_2, A_3`
as `0, 1, 2 : ℕ`. -/
def ex1Formula : CNF ℕ :=
  [[(0, true), (1, true)], [(2, true)]]

/-- Variable set `{0, 1, 2}` for Example 1 (`main.tex:186`). -/
def ex1Vars : Finset ℕ := {0, 1, 2}

/-- Literal weights for Example 1 (`main.tex:196-201`):
`w(A_1) = 0.6`, `w(¬A_1) = 0.4`, `w(A_2) = 0.8`, `w(¬A_2) = 0.2`, `w(A_3) = w(¬A_3) = 0.5`. -/
noncomputable def ex1Weight : Literal ℕ → ℝ
  | (0, true) => 6 / 10
  | (0, false) => 4 / 10
  | (1, true) => 8 / 10
  | (1, false) => 2 / 10
  | (2, true) => 5 / 10
  | (2, false) => 5 / 10
  | (_, _) => 1

/-- Example 1 weights are strictly positive on `{0, 1, 2}`. -/
theorem ex1Weight_pos : IsPosWeight ex1Vars ex1Weight := by
  rw [isPosWeight_iff]
  intro v hv b
  simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> cases b <;> norm_num [ex1Weight]

/-- Helper constructing a total assignment on `ℕ` from three Booleans `(a₁, a₂, a₃)`. -/
def assign3 (a₁ a₂ a₃ : Bool) : ℕ → Bool
  | 0 => a₁
  | 1 => a₂
  | 2 => a₃
  | _ => false

private theorem totalWeight_triple (w : Literal ℕ → ℝ) (η : ℕ → Bool) :
    totalWeight ({0, 1, 2} : Finset ℕ) w η =
      w (0, η 0) * (w (1, η 1) * w (2, η 2)) := by
  rw [totalWeight_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    totalWeight_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    totalWeight_eq_prod, Finset.prod_singleton]

/-- **Table 1 (`main.tex:207-226`)**: exact evaluation of all 8 assignments of
`F = (A_1 ∨ A_2) ∧ A_3` and the weights of the 3 satisfying assignments (`0.16`, `0.06`, `0.24`). -/
theorem example1_sat_weights :
    ex1Formula.eval (assign3 false false false) = false ∧
    ex1Formula.eval (assign3 false false true) = false ∧
    ex1Formula.eval (assign3 false true false) = false ∧
    ex1Formula.eval (assign3 false true true) = true ∧
    totalWeight ex1Vars ex1Weight (assign3 false true true) = 16 / 100 ∧
    ex1Formula.eval (assign3 true false false) = false ∧
    ex1Formula.eval (assign3 true false true) = true ∧
    totalWeight ex1Vars ex1Weight (assign3 true false true) = 6 / 100 ∧
    ex1Formula.eval (assign3 true true false) = false ∧
    ex1Formula.eval (assign3 true true true) = true ∧
    totalWeight ex1Vars ex1Weight (assign3 true true true) = 24 / 100 := by
  have h011 : totalWeight ex1Vars ex1Weight (assign3 false true true) = 16 / 100 := by
    rw [ex1Vars, totalWeight_triple]; norm_num [assign3, ex1Weight]
  have h101 : totalWeight ex1Vars ex1Weight (assign3 true false true) = 6 / 100 := by
    rw [ex1Vars, totalWeight_triple]; norm_num [assign3, ex1Weight]
  have h111 : totalWeight ex1Vars ex1Weight (assign3 true true true) = 24 / 100 := by
    rw [ex1Vars, totalWeight_triple]; norm_num [assign3, ex1Weight]
  refine ⟨by decide, by decide, by decide, by decide, h011, by decide, by decide, h101,
    by decide, by decide, h111⟩

/-- **Table 1 aggregate counts (`main.tex:207-226`)**: `F = (A_1 ∨ A_2) ∧ A_3` has exactly 3
models on `{0, 1, 2}` and WMC value `0.16 + 0.06 + 0.24 = 0.46`. -/
theorem example1_modelCount_and_wmc :
    ex1Formula.modelCountOn ex1Vars = 3 ∧
      wmcValue ex1Formula ex1Vars ex1Weight = 46 / 100 := by
  let τ011 : ex1Vars → Bool := fun v ↦ assign3 false true true v.1
  let τ101 : ex1Vars → Bool := fun v ↦ assign3 true false true v.1
  let τ111 : ex1Vars → Bool := fun v ↦ assign3 true true true v.1
  have hmodels : modelsOn ex1Formula ex1Vars = {τ011, τ101, τ111} := by
    ext τ
    rw [mem_modelsOn_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h0 : (0 : ℕ) ∈ ex1Vars := by decide
    have h1 : (1 : ℕ) ∈ ex1Vars := by decide
    have h2 : (2 : ℕ) ∈ ex1Vars := by decide
    have heval : ex1Formula.eval (extendOn ex1Vars τ) =
        ((τ ⟨0, h0⟩ || τ ⟨1, h1⟩) && τ ⟨2, h2⟩) := by
      simp only [ex1Formula, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_true,
        extendOn_of_mem _ h0, extendOn_of_mem _ h1, extendOn_of_mem _ h2]
    rw [heval]
    have hfun : ∀ (a b c : Bool), τ ⟨0, h0⟩ = a → τ ⟨1, h1⟩ = b → τ ⟨2, h2⟩ = c →
        τ = fun v : ex1Vars ↦ assign3 a b c v.1 := by
      intro a b c ha hb hc
      funext ⟨x, hx⟩
      simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simpa [assign3] using ha
      · simpa [assign3] using hb
      · simpa [assign3] using hc
    cases ha : τ ⟨0, h0⟩ <;> cases hb : τ ⟨1, h1⟩ <;> cases hc : τ ⟨2, h2⟩
    · simp only [Bool.or_false, Bool.and_false, reduceCtorEq, false_iff]
      rintro (h | h | h)
      · have := congrFun h ⟨2, h2⟩; simp [τ011, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ101, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ111, assign3, hc] at this
    · simp only [Bool.or_false, Bool.false_and, reduceCtorEq, false_iff]
      rintro (h | h | h)
      · have := congrFun h ⟨1, h1⟩; simp [τ011, assign3, hb] at this
      · have := congrFun h ⟨0, h0⟩; simp [τ101, assign3, ha] at this
      · have := congrFun h ⟨0, h0⟩; simp [τ111, assign3, ha] at this
    · simp only [Bool.or_true, Bool.and_false, reduceCtorEq, false_iff]
      rintro (h | h | h)
      · have := congrFun h ⟨2, h2⟩; simp [τ011, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ101, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ111, assign3, hc] at this
    · simp only [Bool.or_true, Bool.true_and, true_iff]
      exact Or.inl (hfun false true true ha hb hc)
    · simp only [Bool.true_or, Bool.and_false, reduceCtorEq, false_iff]
      rintro (h | h | h)
      · have := congrFun h ⟨2, h2⟩; simp [τ011, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ101, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ111, assign3, hc] at this
    · simp only [Bool.true_or, Bool.true_and, true_iff]
      exact Or.inr (Or.inl (hfun true false true ha hb hc))
    · simp only [Bool.true_or, Bool.and_false, reduceCtorEq, false_iff]
      rintro (h | h | h)
      · have := congrFun h ⟨2, h2⟩; simp [τ011, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ101, assign3, hc] at this
      · have := congrFun h ⟨2, h2⟩; simp [τ111, assign3, hc] at this
    · simp only [Bool.true_or, Bool.true_and, true_iff]
      exact Or.inr (Or.inr (hfun true true true ha hb hc))
  have hne1 : τ011 ≠ τ101 := by
    intro h; have := congrFun h ⟨0, by decide⟩; simp [τ011, τ101, assign3] at this
  have hne2 : τ011 ≠ τ111 := by
    intro h; have := congrFun h ⟨0, by decide⟩; simp [τ011, τ111, assign3] at this
  have hne3 : τ101 ≠ τ111 := by
    intro h; have := congrFun h ⟨1, by decide⟩; simp [τ101, τ111, assign3] at this
  refine ⟨?_, ?_⟩
  · rw [← card_modelsOn_eq_modelCountOn, hmodels]
    simp [hne1, hne2, hne3]
  · rw [wmcValue_eq_sum, hmodels, Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    have hw1 : totalWeight ex1Vars ex1Weight (extendOn ex1Vars τ011) = 16 / 100 := by
      rw [totalWeight_extendOn_restrict]; exact example1_sat_weights.2.2.2.2.1
    have hw2 : totalWeight ex1Vars ex1Weight (extendOn ex1Vars τ101) = 6 / 100 := by
      rw [totalWeight_extendOn_restrict]; exact example1_sat_weights.2.2.2.2.2.2.2.1
    have hw3 : totalWeight ex1Vars ex1Weight (extendOn ex1Vars τ111) = 24 / 100 := by
      rw [totalWeight_extendOn_restrict]; exact example1_sat_weights.2.2.2.2.2.2.2.2.2.2
    rw [hw1, hw2, hw3]
    norm_num

/-! ### Example 2 (`main.tex:374-415`, `eq:imax`) -/

/-- Variable set `{0, 1} ∪ {2, …, n + 1}` for Example 2 (`A_1 = 0`, `A_2 = 1`,
`B_i = i + 2` for `i < n`). -/
def ex2Vars (n : ℕ) : Finset ℕ :=
  Finset.range (n + 2)

/-- Literal weight function for Example 2 (`main.tex:386-393`):
`w(A_1) = 0.6`, `w(¬A_1) = 0.4`, `w(A_2) = 0.3`, `w(¬A_2) = 0.7`, and for `B_i` (`i < n`),
`w(B_i) = β i`, `w(¬B_i) = 1 - β i`. -/
noncomputable def ex2Weight (β : ℕ → ℝ) : Literal ℕ → ℝ
  | (0, true) => 6 / 10
  | (0, false) => 4 / 10
  | (1, true) => 3 / 10
  | (1, false) => 7 / 10
  | (k + 2, true) => β k
  | (k + 2, false) => 1 - β k

/-- The auxiliary residual factor `α = ∏_{i=0}^{n-1} best(B_i)` from Equation (`eq:imax`,
`main.tex:400`). -/
noncomputable def ex2Alpha (n : ℕ) (β : ℕ → ℝ) : ℝ :=
  ∏ v ∈ (Finset.range n).image (· + 2), bestVarWeight (ex2Weight β) v

/-- Positivity of `ex2Weight β` when `β i ∈ (0, 1)` for all `i < n`. -/
theorem ex2Weight_pos {n : ℕ} {β : ℕ → ℝ} (hβ : ∀ i < n, 0 < β i ∧ β i < 1) :
    IsPosWeight (ex2Vars n) (ex2Weight β) := by
  rw [isPosWeight_iff]
  intro v hv b
  have hvlt : v < n + 2 := Finset.mem_range.mp hv
  match v with
  | 0 => cases b <;> norm_num [ex2Weight]
  | 1 => cases b <;> norm_num [ex2Weight]
  | k + 2 =>
    have hk := hβ k (by omega)
    cases b
    · simp only [ex2Weight]; linarith
    · simp only [ex2Weight]; exact hk.1

private theorem ex2Vars_eq_insert (n : ℕ) :
    ex2Vars n = insert 0 (insert 1 ((Finset.range n).image (· + 2))) := by
  ext v
  simp only [ex2Vars, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  match v with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    constructor
    · intro h; exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
    · rintro (h | h | ⟨j, hj, hEq⟩)
      · omega
      · omega
      · omega

/-- **Example 2 (`main.tex:397-415`, `eq:imax`)**: verifies `I_max(ε) = 0.42 · α`,
`0 < α ≤ 1` (and `α < 1` whenever `0 < n`), and that on trail `μ = [¬A_1, A_2]` we obtain
`w(μ) = 0.12`, `I_max(μ) = α`, `w(μ) · I_max(μ) = 0.12 · α ≤ 0.12 < 0.2`, so `μ` triggers a
weight conflict at `θ = 0.2` without assigning any `B_i`. -/
theorem example2_pruning_sound {n : ℕ} {β : ℕ → ℝ} (hβ : ∀ i < n, 0 < β i ∧ β i < 1) :
    let μ : List (Literal ℕ) := [(0, false), (1, true)]
    residualBound (ex2Vars n) (ex2Weight β) [] = (42 / 100) * ex2Alpha n β ∧
      0 < ex2Alpha n β ∧
      ex2Alpha n β ≤ 1 ∧
      (0 < n → ex2Alpha n β < 1) ∧
      partialWeight (ex2Weight β) μ = 12 / 100 ∧
      residualBound (ex2Vars n) (ex2Weight β) μ = ex2Alpha n β ∧
      optimisticBound (ex2Vars n) (ex2Weight β) μ = (12 / 100) * ex2Alpha n β ∧
      HasWeightConflict (ex2Vars n) (ex2Weight β) (2 / 10) μ := by
  have hpos := ex2Weight_pos hβ
  have h0_not : (0 : ℕ) ∉ insert (1 : ℕ) ((Finset.range n).image (· + 2)) := by
    simp
  have h1_not : (1 : ℕ) ∉ (Finset.range n).image (· + 2) := by
    simp
  have hbest0 : bestVarWeight (ex2Weight β) 0 = 6 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex2Weight]
  have hbest1 : bestVarWeight (ex2Weight β) 1 = 7 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex2Weight]
  have hinit : residualBound (ex2Vars n) (ex2Weight β) [] = (42 / 100) * ex2Alpha n β := by
    rw [residualBound_nil, ex2Vars_eq_insert, Finset.prod_insert h0_not,
      Finset.prod_insert h1_not, hbest0, hbest1, ← ex2Alpha]
    ring
  have halpha_pos : 0 < ex2Alpha n β := by
    rw [ex2Alpha]
    refine Finset.prod_pos fun v hv ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hkn : k < n := Finset.mem_range.mp hk
    exact bestVarWeight_pos hpos (Finset.mem_range.mpr (by omega))
  have hbest_lt_one : ∀ v ∈ (Finset.range n).image (· + 2),
      bestVarWeight (ex2Weight β) v < 1 := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hk' := hβ k (Finset.mem_range.mp hk)
    rw [bestVarWeight_eq_max]
    simp only [ex2Weight, max_lt_iff]
    exact ⟨hk'.2, by linarith⟩
  have halpha_le : ex2Alpha n β ≤ 1 := by
    rw [ex2Alpha]
    have hle := Finset.prod_le_prod₀
      (s := (Finset.range n).image (· + 2))
      (f := fun v ↦ bestVarWeight (ex2Weight β) v)
      (g := fun _ ↦ (1 : ℝ))
      (fun v hv ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        have hkn : k < n := Finset.mem_range.mp hk
        exact (bestVarWeight_pos hpos (Finset.mem_range.mpr (by omega))).le)
      (fun v hv ↦ (hbest_lt_one v hv).le)
    simpa only [Finset.prod_const_one] using hle
  have halpha_lt : 0 < n → ex2Alpha n β < 1 := by
    intro hn
    have hmem2 : (2 : ℕ) ∈ (Finset.range n).image (· + 2) :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
    rw [ex2Alpha, ← Finset.mul_prod_erase _ _ hmem2]
    have h2lt : bestVarWeight (ex2Weight β) 2 < 1 := hbest_lt_one 2 hmem2
    have hrest_le : ∏ x ∈ ((Finset.range n).image (· + 2)).erase 2,
        bestVarWeight (ex2Weight β) x ≤ 1 := by
      have hle := Finset.prod_le_prod₀
        (s := ((Finset.range n).image (· + 2)).erase 2)
        (f := fun v ↦ bestVarWeight (ex2Weight β) v)
        (g := fun _ ↦ (1 : ℝ))
        (fun v hv ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
          have hkn : k < n := Finset.mem_range.mp hk
          exact (bestVarWeight_pos hpos (Finset.mem_range.mpr (by omega))).le)
        (fun v hv ↦ (hbest_lt_one v (Finset.mem_of_mem_erase hv)).le)
      simpa only [Finset.prod_const_one] using hle
    have hrest_pos : 0 < ∏ x ∈ ((Finset.range n).image (· + 2)).erase 2,
        bestVarWeight (ex2Weight β) x := by
      refine Finset.prod_pos fun v hv ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
      have hkn : k < n := Finset.mem_range.mp hk
      exact bestVarWeight_pos hpos (Finset.mem_range.mpr (by omega))
    nlinarith
  let μ : List (Literal ℕ) := [(0, false), (1, true)]
  have hpw : partialWeight (ex2Weight β) μ = 12 / 100 := by
    simp only [μ, partialWeight_cons, partialWeight_nil, mul_one]
    norm_num [ex2Weight]
  have hres : residualBound (ex2Vars n) (ex2Weight β) μ = ex2Alpha n β := by
    rw [residualBound_eq_prod, ex2Alpha]
    congr 1
    ext v
    simp only [μ, trailVars_cons, trailVars_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, or_false, ex2Vars_eq_insert]
    match v with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  have hopt : optimisticBound (ex2Vars n) (ex2Weight β) μ = (12 / 100) * ex2Alpha n β := by
    rw [optimisticBound_eq, hpw, hres]
  have hvalid : IsValidTrail (ex2Vars n) μ := by
    rw [isValidTrail_cons_iff, isValidTrail_cons_iff]
    refine ⟨Finset.mem_range.mpr (by omega), by simp, Finset.mem_range.mpr (by omega),
      by simp, isValidTrail_nil _⟩
  have hconf : HasWeightConflict (ex2Vars n) (ex2Weight β) (2 / 10) μ :=
    hasWeightConflict_of_optimisticBound_lt hpos hvalid (by rw [hopt]; nlinarith)
  exact ⟨hinit, halpha_pos, halpha_le, halpha_lt, hpw, hres, hopt, hconf⟩

/-! ### Example 3 (`main.tex:667-694`) and Example 4 (`main.tex:762-810`) -/

/-- Shared weight table for Examples 3 and 4 (`main.tex:678-685, 773-780`):
`w(A_1) = 0.6`, `w(¬A_1) = 0.4`, `w(A_2) = 0.8`, `w(¬A_2) = 0.2`,
`w(A_3) = 0.7`, `w(¬A_3) = 0.3`. -/
noncomputable def ex34Weight : Literal ℕ → ℝ
  | (0, true) => 6 / 10
  | (0, false) => 4 / 10
  | (1, true) => 8 / 10
  | (1, false) => 2 / 10
  | (2, true) => 7 / 10
  | (2, false) => 3 / 10
  | (_, _) => 1

/-- Example 3/4 weights are positive on `{0, 1, 2}`. -/
theorem ex34Weight_pos : IsPosWeight ex1Vars ex34Weight := by
  rw [isPosWeight_iff]
  intro v hv b
  simp only [ex1Vars, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> cases b <;> norm_num [ex34Weight]

/-- Formula `F = (A_1 ∨ A_2 ∨ ¬A_3)` from Example 3 (`main.tex:672`). -/
def ex3Formula : CNF ℕ :=
  [[(0, true), (1, true), (2, false)]]

/-- **Example 3 (`main.tex:667-694`)**: for `μ = [¬A_1, A_2, ¬A_3]` and `θ = 0.2`, we have
`w(μ) = 0.096 < 0.2`, `GreedyConflictSet(μ, 0.2)` selects `S = [¬A_3]` with optimistic bound
`0.144 < 0.2`, learns the unit clause `C_w = [(A_3, true)]`, and preserves `thresholdWmeSet`. -/
theorem example3_greedy_conflict_clause :
    let μ : List (Literal ℕ) := [(0, false), (1, true), (2, false)]
    partialWeight ex34Weight μ = 96 / 1000 ∧
      optimisticBound ex1Vars ex34Weight [(2, false)] = 144 / 1000 ∧
      greedyConflictSet ex1Vars ex34Weight (2 / 10) μ = [(2, false)] ∧
      analyzeWeightConflictClause ex1Vars ex34Weight (2 / 10) μ = [(2, true)] ∧
      thresholdWmeSet (analyzeWeightConflictClause ex1Vars ex34Weight (2 / 10) μ :: ex3Formula)
        ex1Vars ex34Weight (2 / 10) =
      thresholdWmeSet ex3Formula ex1Vars ex34Weight (2 / 10) := by
  let μ : List (Literal ℕ) := [(0, false), (1, true), (2, false)]
  have hpw : partialWeight ex34Weight μ = 96 / 1000 := by
    simp only [μ, partialWeight_cons, partialWeight_nil, mul_one]
    norm_num [ex34Weight]
  have hbest0 : bestVarWeight ex34Weight 0 = 6 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest1 : bestVarWeight ex34Weight 1 = 8 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest2 : bestVarWeight ex34Weight 2 = 7 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hinit_res : ∏ v ∈ ex1Vars, bestVarWeight ex34Weight v = 336 / 1000 := by
    rw [ex1Vars, Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
      hbest0, hbest1, hbest2]
    norm_num
  have hopt_negA3 : optimisticBound ex1Vars ex34Weight [(2, false)] = 144 / 1000 := by
    rw [optimisticBound_eq, partialWeight_cons, partialWeight_nil, mul_one,
      residualBound_cons ex34Weight_pos (by decide : (2 : ℕ) ∈ ex1Vars) (by simp),
      residualBound_nil, hinit_res, bestLitWeight_eq_bestVarWeight]
    simp only [hbest2]
    norm_num [ex34Weight]
  have hsort : sortByWeight ex34Weight μ = [(2, false), (0, false), (1, true)] := by
    have hperm := sortByWeight_perm ex34Weight μ
    have hpw_sort := sortByWeight_pairwise ex34Weight μ
    have hlen : (sortByWeight ex34Weight μ).length = 3 := by
      rw [hperm.length_eq]; rfl
    rcases hL : sortByWeight ex34Weight μ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp [hL] at hlen
    · simp [hL] at hlen
    · simp [hL] at hlen
    · rw [hL] at hperm hpw_sort
      have ha : a ∈ μ := hperm.mem_iff.mp List.mem_cons_self
      have hb : b ∈ μ := hperm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc : c ∈ μ :=
        hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnodup : [a, b, c].Nodup := hperm.nodup_iff.mpr (by decide)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw_sort
      obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hpw_sort
      simp only [μ, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals
        simp only [ex34Weight] at hab hac hbc
        first
        | rfl
        | (simp at hnodup; done)
        | linarith
    · simp [hL] at hlen
  have hconf_step1 :
      ((WeightState.init ex1Vars ex34Weight).assign ex34Weight (2, false)).weightConflict
        (2 / 10) := by
    rw [WeightState.weightConflict_iff, WeightState.assign_partialW, WeightState.assign_residualI,
      WeightState.init_partialW, WeightState.init_residualI, hinit_res,
      bestLitWeight_eq_bestVarWeight]
    simp only [hbest2]
    norm_num [ex34Weight]
  have hset : greedyConflictSet ex1Vars ex34Weight (2 / 10) μ = [(2, false)] := by
    rw [greedyConflictSet_eq_trail, greedyConflictState_eq_loop, hsort,
      greedyConflictLoop_cons_of_conflict _ _ _ _ _ hconf_step1]
    simp
  have hclause : analyzeWeightConflictClause ex1Vars ex34Weight (2 / 10) μ = [(2, true)] := by
    rw [analyzeWeightConflictClause_eq, hset, weightConflictClause_cons, weightConflictClause_nil]
    rfl
  have hvalid : IsValidTrail ex1Vars μ := by
    rw [isValidTrail_cons_iff, isValidTrail_cons_iff, isValidTrail_cons_iff]
    exact ⟨by decide, by simp, by decide, by simp, by decide, by simp, isValidTrail_nil _⟩
  have hopt_mu : optimisticBound ex1Vars ex34Weight μ < 2 / 10 := by
    rw [optimisticBound_eq, hpw, residualBound_eq_prod]
    have hempty : ex1Vars \ (trailVars μ).toFinset = ∅ := by
      simp only [μ, trailVars_cons, trailVars_nil]; decide
    rw [hempty, Finset.prod_empty, mul_one]
    norm_num
  have hthr := thresholdWmeSet_cons_weightConflictClause ex34Weight_pos hvalid hopt_mu ex3Formula
  exact ⟨hpw, hopt_negA3, hset, hclause, hthr⟩

/-- **Example 4 completions (`main.tex:785-805`)**: verifies `η = {¬A_1, A_2, A_3}` satisfies
`F = (A_1 ∨ A_2) ∧ A_3` with weight `0.224` and checks all four completion weights under
`{¬A_1}` (`0.224`, `0.056`, `0.096`, `0.024`). -/
theorem example4_completions :
    ex1Formula.eval (assign3 false true true) = true ∧
    totalWeight ex1Vars ex34Weight (assign3 false true true) = 224 / 1000 ∧
    totalWeight ex1Vars ex34Weight (assign3 false false true) = 56 / 1000 ∧
    totalWeight ex1Vars ex34Weight (assign3 false true false) = 96 / 1000 ∧
    totalWeight ex1Vars ex34Weight (assign3 false false false) = 24 / 1000 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ex1Vars, totalWeight_triple]; norm_num [assign3, ex34Weight])

/-- **Formalization note witness for Example 4 (`main.tex:807`)**: on the trail `μ = [¬A_1]`,
the optimistic residual bound is `I_max({¬A_1}) = 0.8 · 0.7 = 0.56 ≠ 0.336` and the optimistic
upper bound is `w({¬A_1}) · I_max({¬A_1}) = 0.4 · 0.56 = 0.224 ≤ θ = 0.224`. The value
`0.6 · 0.8 · 0.7 = 0.336` cited at `main.tex:807` is instead `I_max(ε)` for the empty trail `ε`
obtained after also popping `¬A_1` (and equals `w({A_1}) · I_max({A_1})` after flipping `A_1`). -/
theorem example4_residual_negA1_discrepancy :
    residualBound ex1Vars ex34Weight [(0, false)] = 56 / 100 ∧
    residualBound ex1Vars ex34Weight [(0, false)] ≠ 336 / 1000 ∧
    optimisticBound ex1Vars ex34Weight [(0, false)] = 224 / 1000 ∧
    residualBound ex1Vars ex34Weight [] = 336 / 1000 ∧
    optimisticBound ex1Vars ex34Weight [(0, true)] = 336 / 1000 ∧
    ex1Formula.eval (assign3 true true true) = true ∧
    totalWeight ex1Vars ex34Weight (assign3 true true true) = 336 / 1000 := by
  have hbest0 : bestVarWeight ex34Weight 0 = 6 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest1 : bestVarWeight ex34Weight 1 = 8 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest2 : bestVarWeight ex34Weight 2 = 7 / 10 := by
    rw [bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hres_empty : residualBound ex1Vars ex34Weight [] = 336 / 1000 := by
    rw [residualBound_nil, ex1Vars,
      Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
      hbest0, hbest1, hbest2]
    norm_num
  have hres_negA1 : residualBound ex1Vars ex34Weight [(0, false)] = 56 / 100 := by
    rw [residualBound_cons ex34Weight_pos (by decide : (0 : ℕ) ∈ ex1Vars) (by simp),
      hres_empty, bestLitWeight_eq_bestVarWeight]
    simp only [hbest0]
    norm_num
  have hopt_negA1 : optimisticBound ex1Vars ex34Weight [(0, false)] = 224 / 1000 := by
    rw [optimisticBound_eq, partialWeight_cons, partialWeight_nil, mul_one, hres_negA1]
    norm_num [ex34Weight]
  have hopt_posA1 : optimisticBound ex1Vars ex34Weight [(0, true)] = 336 / 1000 := by
    rw [optimisticBound_eq, partialWeight_cons, partialWeight_nil, mul_one,
      residualBound_cons ex34Weight_pos (by decide : (0 : ℕ) ∈ ex1Vars) (by simp),
      hres_empty, bestLitWeight_eq_bestVarWeight]
    simp only [hbest0]
    norm_num [ex34Weight]
  have h111 : totalWeight ex1Vars ex34Weight (assign3 true true true) = 336 / 1000 := by
    rw [ex1Vars, totalWeight_triple]; norm_num [assign3, ex34Weight]
  refine ⟨hres_negA1, by rw [hres_negA1]; norm_num, hopt_negA1, hres_empty, hopt_posA1,
    by decide, h111⟩

/-- **Exact trace of Algorithm 4 on Example 4 (`main.tex:785-810`)**: starting from the full trail
`[A_3, A_2, ¬A_1]` (with `¬A_1` at decision level 1) and threshold `θ = 0.224`,
`residualAwareBacktrack` pops `A_3` (`0.224 ≤ θ`), `A_2` (`0.224 ≤ θ`), and `¬A_1`, stopping at
the empty trail `[]` with bound `0.336 > 0.224`. -/
theorem example4_residualAwareBacktrack :
    let M : Trail := [⟨(2, true), false⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]
    let st : ResidualState := ⟨M, 224 / 1000, 1⟩
    residualAwareBacktrack ex34Weight (224 / 1000) st = ⟨[], 1, 336 / 1000⟩ := by
  dsimp only
  have hbest0 : bestLitWeight ex34Weight (0, false) = 6 / 10 := by
    rw [bestLitWeight_eq_bestVarWeight, bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest1 : bestLitWeight ex34Weight (1, true) = 8 / 10 := by
    rw [bestLitWeight_eq_bestVarWeight, bestVarWeight_eq_max]; norm_num [ex34Weight]
  have hbest2 : bestLitWeight ex34Weight (2, true) = 7 / 10 := by
    rw [bestLitWeight_eq_bestVarWeight, bestVarWeight_eq_max]; norm_num [ex34Weight]
  rw [residualAwareBacktrack_cons_step _ _ _ _ _ _ (by decide)
    (by simp only [hbest2]; norm_num [ex34Weight])]
  rw [residualAwareBacktrack_cons_step _ _ _ _ _ _ (by decide)
    (by simp only [hbest1, hbest2]; norm_num [ex34Weight])]
  rw [residualAwareBacktrack_cons_stop _ _ _ _ _ _ (by decide)
    (by simp only [hbest0, hbest1, hbest2]; norm_num [ex34Weight])]
  ext
  · rfl
  · norm_num [ex34Weight]
  · simp only [hbest0, hbest1, hbest2]; norm_num

/-! ### Example 5 (`main.tex:857-916`): Weight-Based Variable Priority -/

/-- Formula `F = (A_1 ∨ A_2) ∧ A_3 ∧ (¬Z_1 ∨ A_1) ∧ (¬Z_2 ∨ A_2)` from Example 5
(`main.tex:862`), encoding `A_1, A_2, A_3, Z_1, Z_2` as `0, 1, 2, 3, 4 : ℕ`. -/
def ex5Formula : CNF ℕ :=
  [[(0, true), (1, true)], [(2, true)], [(3, false), (0, true)], [(4, false), (1, true)]]

/-- Weight-relevant variables `W_r = {0, 1, 2}` of Example 5 (`main.tex:865`). -/
def ex5Wr : Finset ℕ := {0, 1, 2}

/-- Weight-irrelevant variables `W_i = {3, 4}` of Example 5 (`main.tex:866`). -/
def ex5Wi : Finset ℕ := {3, 4}

/-- Literal weights for Example 5 (`main.tex:872-879`). -/
noncomputable def ex5Weight : Literal ℕ → ℝ
  | (0, true) => 9 / 10
  | (0, false) => 1 / 10
  | (1, true) => 8 / 10
  | (1, false) => 2 / 10
  | (2, true) => 7 / 10
  | (2, false) => 3 / 10
  | (3, _) => 5 / 10
  | (4, _) => 5 / 10
  | (_, _) => 1

/-- Example 5 weights are positive on `W_r ∪ W_i`. -/
theorem ex5Weight_pos : IsPosWeight (ex5Wr ∪ ex5Wi) ex5Weight := by
  rw [isPosWeight_iff]
  intro v hv b
  simp only [ex5Wr, ex5Wi, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with (rfl | rfl | rfl) | (rfl | rfl) <;> cases b <;> norm_num [ex5Weight]

/-- Helper constructing a total assignment on `ℕ` from five Booleans `(a₁, a₂, a₃, z₁, z₂)`. -/
def assign5 (a₁ a₂ a₃ z₁ z₂ : Bool) : ℕ → Bool
  | 0 => a₁
  | 1 => a₂
  | 2 => a₃
  | 3 => z₁
  | 4 => z₂
  | _ => false

/-- **Example 5 (`main.tex:857-916`)**: verifies `W_i = {Z_1, Z_2}` is weight-irrelevant with
constant factor `θ_i = 0.25`, Case 1 (`η_r = {A_1, ¬A_2, A_3}`) has restricted weight
`0.126 ≥ 0.1` and extends via `Z_1 = Z_2 = ⊥` to a satisfying model of weight `0.0315`, and
Case 2 (`η_r' = {¬A_1, ¬A_2, A_3}`) has restricted weight `0.014 < 0.1` so every completion over
`W_i` is pruned below `0.1 · 0.25 = 0.025`. -/
theorem example5_irrelevant_and_cases :
    Disjoint ex5Wr ex5Wi ∧
    IsWeightIrrelevant ex5Wi ex5Weight ∧
    irrelevantWeight ex5Wi ex5Weight = 25 / 100 ∧
    totalWeight ex5Wr ex5Weight (assign5 true false true false false) = 126 / 1000 ∧
    ex5Formula.eval (assign5 true false true false false) = true ∧
    totalWeight (ex5Wr ∪ ex5Wi) ex5Weight (assign5 true false true false false) = 315 / 10000 ∧
    totalWeight ex5Wr ex5Weight (assign5 false false true false false) = 14 / 1000 ∧
    HasWeightConflict (ex5Wr ∪ ex5Wi) ex5Weight ((1 / 10) * irrelevantWeight ex5Wi ex5Weight)
      [(0, false), (1, false), (2, true)] := by
  have hdisj : Disjoint ex5Wr ex5Wi := by decide
  have hirr : IsWeightIrrelevant ex5Wi ex5Weight := by
    rw [isWeightIrrelevant_iff]
    intro v hv
    simp only [ex5Wi, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> rfl
  have htheta : irrelevantWeight ex5Wi ex5Weight = 25 / 100 := by
    rw [irrelevantWeight_eq_prod, ex5Wi,
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.prod_singleton]
    norm_num [ex5Weight]
  have hcase1_r :
      totalWeight ex5Wr ex5Weight (assign5 true false true false false) = 126 / 1000 := by
    rw [ex5Wr, totalWeight_triple]; norm_num [assign5, ex5Weight]
  have hcase1_full :
      totalWeight (ex5Wr ∪ ex5Wi) ex5Weight
        (assign5 true false true false false) = 315 / 10000 := by
    rw [totalWeight_partition_eq hdisj hirr, hcase1_r, htheta]
    norm_num
  have hcase2_r :
      totalWeight ex5Wr ex5Weight (assign5 false false true false false) = 14 / 1000 := by
    rw [ex5Wr, totalWeight_triple]; norm_num [assign5, ex5Weight]
  let μ' : List (Literal ℕ) := [(0, false), (1, false), (2, true)]
  have hvalid : IsValidTrail ex5Wr μ' := by
    rw [isValidTrail_cons_iff, isValidTrail_cons_iff, isValidTrail_cons_iff]
    exact ⟨by decide, by simp, by decide, by simp, by decide, by simp, isValidTrail_nil _⟩
  have hopt_lt : optimisticBound ex5Wr ex5Weight μ' < 1 / 10 := by
    rw [optimisticBound_eq, residualBound_eq_prod]
    have hempty : ex5Wr \ (trailVars μ').toFinset = ∅ := by
      simp only [μ', trailVars_cons, trailVars_nil]; decide
    rw [hempty, Finset.prod_empty, mul_one]
    simp only [μ', partialWeight_cons, partialWeight_nil, mul_one]
    norm_num [ex5Weight]
  have hconf :
      HasWeightConflict (ex5Wr ∪ ex5Wi) ex5Weight
        ((1 / 10) * irrelevantWeight ex5Wi ex5Weight) μ' :=
    restricted_pruning_sound hdisj ex5Weight_pos hirr hvalid hopt_lt
  exact ⟨hdisj, hirr, htheta, hcase1_r, by decide, hcase1_full, hcase2_r, hconf⟩

/-! ### Unconditional Non-Degenerate Joint Witnesses for Main Theorems -/

/-- Unconditional non-degenerate joint witness for `cdcl_reachable_weight_pruning_sound` and
`WMEStep`: on the 3-variable CNF `ex3Formula = [(A_1 ∨ A_2 ∨ ¬A_3)]`, there is a 3-step CDCL
run reaching a trail `M` that triggers `WeightConflict` at `θ = 0.2`, together with a `WMEStep`
run learning the greedy weight-conflict clause `C_w = [A_3]` while preserving `thresholdWmeSet`. -/
theorem nonvacuity_cdcl_and_wme_pruning :
    let V : List ℕ := ex3Formula.vars
    let M : Trail := [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]
    let Cw : Clause ℕ := analyzeWeightConflictClause V.toFinset ex34Weight (2 / 10) (Trail.lits M)
    IsPosWeight V.toFinset ex34Weight ∧
      Relation.ReflTransGen Step (.run [] ex3Formula) (.run M ex3Formula) ∧
      (weightStateOfCDCL V ex34Weight M).weightConflict (2 / 10) ∧
      Relation.ReflTransGen (WMEStep V ex34Weight (2 / 10))
        (.run [] ex3Formula) (.run M (Cw :: ex3Formula)) := by
  have hvars_eq : ex3Formula.vars.toFinset = ex1Vars := by decide
  have hpos : IsPosWeight ex3Formula.vars.toFinset ex34Weight := by
    rw [hvars_eq]; exact ex34Weight_pos
  have hstep1 : Step (.run [] ex3Formula) (.run [⟨(0, false), true⟩] ex3Formula) :=
    Or.inl (BasicStep.decide (by decide) (by decide))
  have hstep2 : Step (.run [⟨(0, false), true⟩] ex3Formula)
      (.run [⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula) :=
    Or.inl (BasicStep.decide (by decide) (by decide))
  have hstep3 : Step (.run [⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula)
      (.run [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula) :=
    Or.inl (BasicStep.decide (by decide) (by decide))
  have hreach_cdcl :
      Relation.ReflTransGen Step (.run [] ex3Formula)
        (.run [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula) :=
    ((Relation.ReflTransGen.refl.tail hstep1).tail hstep2).tail hstep3
  have hinv := (cdcl_reachable_weight_pruning_sound hpos hreach_cdcl (2 / 10)).1
  have hopt_lt :
      optimisticBound ex3Formula.vars.toFinset ex34Weight
        (Trail.lits [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]) < 2 / 10 := by
    rw [hvars_eq, optimisticBound_eq, residualBound_eq_prod]
    have hempty : ex1Vars \
        (trailVars (Trail.lits
          [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩])).toFinset = ∅ := by
      rw [trailVars_cdclLits]; decide
    rw [hempty, Finset.prod_empty, mul_one]
    simp only [Trail.lits, List.map_cons, List.map_nil, partialWeight_cons, partialWeight_nil,
      mul_one]
    norm_num [ex34Weight]
  have hconf :
      (weightStateOfCDCL ex3Formula.vars ex34Weight
        [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]).weightConflict (2 / 10) := by
    rw [hinv.weightConflict_iff_optimisticBound_lt, weightStateOfCDCL_trail]
    exact hopt_lt
  have hw1 : WMEStep ex3Formula.vars ex34Weight (2 / 10)
      (.run [] ex3Formula) (.run [⟨(0, false), true⟩] ex3Formula) :=
    WMEStep.of_basic (WMEBasicStep.decide (by decide) (by decide))
  have hw2 : WMEStep ex3Formula.vars ex34Weight (2 / 10)
      (.run [⟨(0, false), true⟩] ex3Formula)
      (.run [⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula) :=
    WMEStep.of_basic (WMEBasicStep.decide (by decide) (by decide))
  have hw3 : WMEStep ex3Formula.vars ex34Weight (2 / 10)
      (.run [⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula)
      (.run [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula) :=
    WMEStep.of_basic (WMEBasicStep.decide (by decide) (by decide))
  have hw4 : WMEStep ex3Formula.vars ex34Weight (2 / 10)
      (.run [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩] ex3Formula)
      (.run [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]
        (analyzeWeightConflictClause ex3Formula.vars.toFinset ex34Weight (2 / 10)
          (Trail.lits [⟨(2, false), true⟩, ⟨(1, true), true⟩, ⟨(0, false), true⟩]) ::
            ex3Formula)) :=
    WMEStep.of_learn (WMELearn.weightLearn hopt_lt)
  have hreach_wme :=
    (((Relation.ReflTransGen.refl.tail hw1).tail hw2).tail hw3).tail hw4
  exact ⟨hpos, hreach_cdcl, hconf, hreach_wme⟩

/-- Unconditional non-degenerate joint witness for `residualAwareBacktrack_termination_sound`:
on `ex1Formula = (A_1 ∨ A_2) ∧ A_3` with `ex1Weight` (where `A_3` is forced at decision level 0),
starting from the top-1 model `{A_1, A_2, A_3}` (weight `0.24`), Algorithm 4 pops `A_2` and `A_1`
down to the decision-level-0 trail `[A_3]` with bound `0.24 ≤ 0.24`, certifying that no model of
`ex1Formula` has weight exceeding `0.24`. -/
theorem nonvacuity_residual_termination :
    let V : List ℕ := [0, 1, 2]
    let M : Trail := [⟨(1, true), true⟩, ⟨(0, true), true⟩, ⟨(2, true), false⟩]
    let st : ResidualState := ⟨M, 24 / 100, 1⟩
    IsPosWeight V.toFinset ex1Weight ∧
      st.Inv V ex1Weight ∧
      Trail.Entailed ex1Formula st.trail ∧
      Trail.level (residualAwareBacktrack ex1Weight (24 / 100) st).trail = 0 ∧
      (residualAwareBacktrack ex1Weight (24 / 100) st).partialW *
        (residualAwareBacktrack ex1Weight (24 / 100) st).residualI ≤ 24 / 100 ∧
      (∀ η : ℕ → Bool, ex1Formula.eval η = true →
        totalWeight V.toFinset ex1Weight η ≤ 24 / 100) := by
  let V : List ℕ := [0, 1, 2]
  have hV : V.toFinset = ex1Vars := by decide
  have hpos : IsPosWeight V.toFinset ex1Weight := by rw [hV]; exact ex1Weight_pos
  have hbest0 : bestLitWeight ex1Weight (0, true) = 6 / 10 := by
    rw [bestLitWeight_eq_bestVarWeight, bestVarWeight_eq_max]; norm_num [ex1Weight]
  have hbest1 : bestLitWeight ex1Weight (1, true) = 8 / 10 := by
    rw [bestLitWeight_eq_bestVarWeight, bestVarWeight_eq_max]; norm_num [ex1Weight]
  let M : Trail := [⟨(1, true), true⟩, ⟨(0, true), true⟩, ⟨(2, true), false⟩]
  let st : ResidualState := ⟨M, 24 / 100, 1⟩
  have hinv : st.Inv V ex1Weight := by
    rw [ResidualState.inv_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [ResidualState.toWeightState_trail, hV, Trail.lits]
      simp only [st, M, List.map_cons, List.map_nil]
      rw [isValidTrail_cons_iff, isValidTrail_cons_iff, isValidTrail_cons_iff]
      exact ⟨by decide, by simp, by decide, by simp, by decide, by simp, isValidTrail_nil _⟩
    · rw [ResidualState.toWeightState_partialW, ResidualState.toWeightState_trail]
      simp only [st, M, Trail.lits, List.map_cons, List.map_nil, partialWeight_cons,
        partialWeight_nil, mul_one]
      norm_num [ex1Weight]
    · rw [ResidualState.toWeightState_residualI, ResidualState.toWeightState_trail,
        residualBound_eq_prod, hV]
      have hempty : ex1Vars \
          (trailVars (Trail.lits
            [⟨(1, true), true⟩, ⟨(0, true), true⟩, ⟨(2, true), false⟩])).toFinset = ∅ := by
        rw [trailVars_cdclLits]; decide
      rw [hempty, Finset.prod_empty]
  have hent : Trail.Entailed ex1Formula M := by
    refine Trail.Entailed.decision _ (Trail.Entailed.decision _ (Trail.Entailed.implied _ .nil ?_))
    intro σ hσ _
    simp only [ex1Formula, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.and_eq_true] at hσ
    exact hσ.2
  have hback :
      residualAwareBacktrack ex1Weight (24 / 100) st =
        ⟨[⟨(2, true), false⟩], 5 / 10, 48 / 100⟩ := by
    dsimp only [st, M]
    rw [residualAwareBacktrack_cons_step _ _ _ _ _ _ (by decide)
      (by simp only [hbest1]; norm_num [ex1Weight])]
    rw [residualAwareBacktrack_cons_step _ _ _ _ _ _ (by decide)
      (by simp only [hbest0, hbest1]; norm_num [ex1Weight])]
    rw [residualAwareBacktrack_of_level_zero _ _ _ (by decide)]
    ext
    · rfl
    · norm_num [ex1Weight]
    · simp only [hbest0, hbest1]; norm_num
  have hlev0 : Trail.level (residualAwareBacktrack ex1Weight (24 / 100) st).trail = 0 := by
    rw [hback]; decide
  have hle :
      (residualAwareBacktrack ex1Weight (24 / 100) st).partialW *
        (residualAwareBacktrack ex1Weight (24 / 100) st).residualI ≤ 24 / 100 := by
    rw [hback]; norm_num
  have hterm :=
    residualAwareBacktrack_termination_sound hpos (24 / 100) hinv hent hlev0 hle
  exact ⟨hpos, hinv, hent, hlev0, hle, hterm⟩

end Papers.arxiv_2603_10236
