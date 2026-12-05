module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Notes on q-normed
   Spaces in Constructive Analysis", arXiv:2606.25236, https://arxiv.org/abs/2606.25236.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.Omniscience.Hierarchy
public import PaperLib.Computability.ComputableAnalysis.Omniscience.Parallelization
public import Papers.arxiv_2606_25236.TotalBoundedness

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Brouwerian Counterexamples on Finite-Dimensional q-Normed Spaces

Brouwerian counterexamples showing the constructive non-validity of normability of elements and
total boundedness of the unit ball in one-dimensional real q-normed spaces (and hence in
finite-dimensional locally convex spaces), formalized from the second half of the
"Finite-dimensional q-normed spaces" section of Douglas S. Bridges, *Notes on q-normed Spaces in
Constructive Analysis* (`arXiv:2606.25236v1`), proved under standard Lean axioms together with
Cantor-space discontinuity and Weihrauch omniscience reductions.

## Main declarations

* `literalBranch1`, `literalBranch2`, `oscillatingBinarySeq`,
  `literalBranches_overlap_and_conflict`, `literalBranch2_iff_of_monotone`: counterexample to the
  literal branch condition `a_n = 1 - a_{n-1}` on arbitrary binary sequences and equivalence with
  the upward transition `a_{n+1} = 1 ∧ a_n = 0` on nondecreasing binary sequences.
* `brouwerianCoeff`, `brouwerianQNorm`, `isQNorm_brouwerianQNorm`, `prependFalse`,
  `instIsQNormBrouwerianPrependFalse`: repaired one-dimensional Brouwerian q-normed space
  `(ℝ, brouwerianQNorm a)`.
* `exists_true_of_one_lt_lub_brouwerian`, `forall_false_of_lub_lt_two_brouwerian`,
  `qnorm_brouwerianQNorm_one_eq_one_of_forall_false`,
  `qnorm_brouwerianQNorm_one_eq_two_of_exists_true`, `lpo_decision_of_lub_cotransitive`,
  `not_exists_continuous_brouwerian_normOne`, `not_exists_continuous_locConvex_normSelector`,
  `brouwerianNormOneProblem`, `strongWeihrauchReducible_lpo_brouwerianNormOne`,
  `not_weihrauchLe_brouwerianNormOne_idBaire`,
  `not_weihrauchReducible_brouwerianNormOne_idBaire`: first Brouwerian counterexample reducing
  `LPO` to finite-dimensional q-normed and locally convex normability.
* `abs_sup_le_half_of_exists_true_quarterApprox`,
  `three_quarters_lt_sup_of_forall_false_quarterApprox`,
  `forall_false_of_half_lt_sup_quarterApprox`,
  `not_forall_false_of_sup_lt_three_quarters_quarterApprox`,
  `wlpo_decision_of_quarterApprox_cotransitive`, `not_exists_continuous_quarterApprox_sup`,
  `brouwerianQuarterApproxSupProblem`, `brouwerianQuarterApproxSupProblem_dom`,
  `strongWeihrauchReducible_lpo_brouwerianQuarterApproxSup`,
  `not_weihrauchLe_brouwerianQuarterApproxSup_idBaire`,
  `not_weihrauchReducible_brouwerianQuarterApproxSup_idBaire`: second Brouwerian counterexample
  reducing omniscience to unit-ball total boundedness.

## Source correspondence

* Brouwerian seminorm family construction (`arXiv:2606.25236v1`, lines 954–969):
  `brouwerianCoeff`, `brouwerianQNorm`, `brouwerianQNorm_le_two_mul_abs`,
  `isQNorm_brouwerianQNorm`, `prependFalse`, `instIsQNormBrouwerianPrependFalse`.
* First Brouwerian counterexample: normability of elements in finite-dimensional q-normed and
  locally convex spaces implies `LPO` (`arXiv:2606.25236v1`, lines 970–1015):
  `exists_true_of_one_lt_lub_brouwerian`, `forall_false_of_lub_lt_two_brouwerian`,
  `lpo_decision_of_lub_cotransitive`, `not_exists_continuous_brouwerian_normOne`,
  `not_exists_continuous_locConvex_normSelector`, `brouwerianNormOneProblem`,
  `strongWeihrauchReducible_lpo_brouwerianNormOne`,
  `not_weihrauchLe_brouwerianNormOne_idBaire`,
  `not_weihrauchReducible_brouwerianNormOne_idBaire`.
* Second Brouwerian counterexample (`\label{ere2}`, `arXiv:2606.25236v1`, lines 1017–1050):
  total boundedness of the unit ball in a finite-dimensional q-normed space implies `WLPO`:
  `abs_sup_le_half_of_exists_true_quarterApprox`,
  `three_quarters_lt_sup_of_forall_false_quarterApprox`,
  `forall_false_of_half_lt_sup_quarterApprox`,
  `not_forall_false_of_sup_lt_three_quarters_quarterApprox`,
  `wlpo_decision_of_quarterApprox_cotransitive`, `not_exists_continuous_quarterApprox_sup`,
  `brouwerianQuarterApproxSupProblem`, `strongWeihrauchReducible_lpo_brouwerianQuarterApproxSup`,
  `not_weihrauchReducible_brouwerianQuarterApproxSup_idBaire`.
-/

public section

open scoped NNReal Topology

namespace Papers.arxiv_2606_25236

/-! ### 1. Branch-Overlap Discrepancy Counterexample -/

section BranchOverlapDiscrepancy

/-- Literal first-branch condition `(a (n + 1) : ℕ) = 0 ∨ (a n : ℕ) = 1` at transition step `n`
for a 0-indexed binary sequence `a : ℕ → Fin 2` (representing `a_{n+2} = 0 ∨ a_{n+1} = 1`). -/
def literalBranch1 (a : ℕ → Fin 2) (n : ℕ) : Prop :=
  (a (n + 1) : ℕ) = 0 ∨ (a n : ℕ) = 1

theorem literalBranch1_def (a : ℕ → Fin 2) (n : ℕ) :
    literalBranch1 a n = ((a (n + 1) : ℕ) = 0 ∨ (a n : ℕ) = 1) := by rfl

@[simp, grind =] theorem literalBranch1_iff {a : ℕ → Fin 2} {n : ℕ} :
    literalBranch1 a n ↔ (a (n + 1) : ℕ) = 0 ∨ (a n : ℕ) = 1 := Iff.rfl

/-- Literal second-branch condition `((a (n + 1) : ℕ) : ℤ) = 1 - ((a n : ℕ) : ℤ)` at transition
step `n` for a 0-indexed binary sequence `a : ℕ → Fin 2` (representing `a_{n+2} = 1 - a_{n+1}`). -/
def literalBranch2 (a : ℕ → Fin 2) (n : ℕ) : Prop :=
  ((a (n + 1) : ℕ) : ℤ) = 1 - ((a n : ℕ) : ℤ)

theorem literalBranch2_def (a : ℕ → Fin 2) (n : ℕ) :
    literalBranch2 a n = (((a (n + 1) : ℕ) : ℤ) = 1 - ((a n : ℕ) : ℤ)) := by rfl

@[simp, grind =] theorem literalBranch2_iff {a : ℕ → Fin 2} {n : ℕ} :
    literalBranch2 a n ↔ ((a (n + 1) : ℕ) : ℤ) = 1 - ((a n : ℕ) : ℤ) := Iff.rfl

/-- Concrete binary sequence `0, 1, 0, 0, ...` (`a_1 = 0, a_2 = 1, a_3 = 0, ...`) witnessing
simultaneous satisfaction and value conflict of `literalBranch1` and `literalBranch2` at `n = 1`. -/
def oscillatingBinarySeq : ℕ → Fin 2 :=
  fun k ↦ if k = 1 then 1 else 0

theorem oscillatingBinarySeq_def :
    oscillatingBinarySeq = fun k ↦ if k = 1 then (1 : Fin 2) else 0 := by rfl

theorem oscillatingBinarySeq_apply (k : ℕ) :
    oscillatingBinarySeq k = if k = 1 then 1 else 0 := by rfl

/-- `oscillatingBinarySeq` satisfies the initial condition `a_1 = 0` (`oscillatingBinarySeq 0 = 0`).
-/
@[simp] theorem oscillatingBinarySeq_zero : oscillatingBinarySeq 0 = 0 := by rfl

@[simp] theorem oscillatingBinarySeq_one : oscillatingBinarySeq 1 = 1 := by rfl

@[simp] theorem oscillatingBinarySeq_two : oscillatingBinarySeq 2 = 0 := by rfl

/-- At `n = 1` (`1`-indexed `n = 3`), `oscillatingBinarySeq` satisfies both `literalBranch1` and
`literalBranch2`, the two branch formulas assign conflicting values `1 ≠ 2` to `x = 1`, and
`oscillatingBinarySeq 2 ≠ 1` despite `literalBranch2 oscillatingBinarySeq 1`. -/
theorem literalBranches_overlap_and_conflict :
    literalBranch1 oscillatingBinarySeq 1 ∧
      literalBranch2 oscillatingBinarySeq 1 ∧
      (1 - ((oscillatingBinarySeq 2 : ℕ) : ℝ)) * |(1 : ℝ)| ≠ 2 * |(1 : ℝ)| ∧
      oscillatingBinarySeq 2 ≠ 1 := by
  refine ⟨Or.inl rfl, by rw [literalBranch2_iff]; decide, ?_, by decide⟩
  simp only [oscillatingBinarySeq_two, Fin.val_zero, Nat.cast_zero, abs_one]
  norm_num

/-- On any nondecreasing binary sequence `a : ℕ → Fin 2`, `literalBranch2 a n` is equivalent to the
upward transition `a (n + 1) = 1 ∧ a n = 0`. -/
theorem literalBranch2_iff_of_monotone {a : ℕ → Fin 2} (hmono : Monotone a) (n : ℕ) :
    literalBranch2 a n ↔ (a (n + 1) = 1 ∧ a n = 0) := by
  have hle : a n ≤ a (n + 1) := hmono (Nat.le_succ n)
  rw [literalBranch2_iff]
  generalize a n = x0 at hle ⊢
  generalize a (n + 1) = x1 at hle ⊢
  fin_cases x0 <;> fin_cases x1 <;> [decide; decide; exact absurd hle (by decide); decide]

/-- On any nondecreasing binary sequence `a : ℕ → Fin 2`, `literalBranch1 a n` and
`literalBranch2 a n` are mutually exclusive. -/
theorem not_literalBranch1_and_literalBranch2_of_monotone {a : ℕ → Fin 2} (hmono : Monotone a)
    (n : ℕ) : ¬ (literalBranch1 a n ∧ literalBranch2 a n) := by
  rintro ⟨hb1, hb2⟩
  obtain ⟨h1, h0⟩ := (literalBranch2_iff_of_monotone hmono n).mp hb2
  rw [literalBranch1_iff, h1, h0] at hb1
  rcases hb1 with hc | hc <;> cases hc

end BranchOverlapDiscrepancy

/-! ### 2. Repaired Brouwerian q-Normed Space `(ℝ, brouwerianQNorm a)` -/

section BrouwerianQNorm

/-- Repaired piecewise seminorm weight associated with a 0-indexed binary sequence `a : ℕ → Bool`
(where `a 0 = false` represents `a_1 = 0`): equal to `2` at upward transitions
`a (n + 1) = true ∧ a n = false`, and equal to `1 - (a n).toNat` otherwise. -/
def brouwerianCoeff (a : ℕ → Bool) : ℕ → ℝ
  | 0 => if a 0 = false then 1 else 0
  | n + 1 => if a (n + 1) = true ∧ a n = false then 2 else if a (n + 1) = false then 1 else 0

/-- At index `0`, `brouwerianCoeff a 0 = 1` whenever `a 0 = false`. -/
@[simp] theorem brouwerianCoeff_zero_of_false {a : ℕ → Bool} (ha0 : a 0 = false) :
    brouwerianCoeff a 0 = 1 := by simp [brouwerianCoeff, ha0]

/-- At an upward transition `a (n + 1) = true` from `a n = false`, `brouwerianCoeff a (n + 1) = 2`.
-/
@[simp] theorem brouwerianCoeff_succ_of_transition {a : ℕ → Bool} {n : ℕ}
    (h1 : a (n + 1) = true) (h0 : a n = false) :
    brouwerianCoeff a (n + 1) = 2 := by simp [brouwerianCoeff, h1, h0]

/-- Whenever `a (n + 1) = false ∨ a n = true`, `brouwerianCoeff a (n + 1)` equals
`1 - (a (n + 1)).toNat`. -/
@[simp] theorem brouwerianCoeff_succ_of_or {a : ℕ → Bool} {n : ℕ}
    (h : a (n + 1) = false ∨ a n = true) :
    brouwerianCoeff a (n + 1) = 1 - ((a (n + 1)).toNat : ℝ) := by
  dsimp only [brouwerianCoeff]
  rcases h with h1 | h0
  · simp [h1]
  · cases a (n + 1) <;> simp [h0]

/-- If `a n = false` for all `n`, then `brouwerianCoeff a n = 1` for every `n`. -/
theorem brouwerianCoeff_eq_one_of_forall_false {a : ℕ → Bool} (ha : ∀ n : ℕ, a n = false)
    (n : ℕ) : brouwerianCoeff a n = 1 := by
  cases n with
  | zero => exact brouwerianCoeff_zero_of_false (ha 0)
  | succ m => simp [ha (m + 1)]

/-- `brouwerianCoeff a n` is nonnegative for all `a` and `n`. -/
theorem brouwerianCoeff_nonneg (a : ℕ → Bool) (n : ℕ) : 0 ≤ brouwerianCoeff a n := by
  cases n <;> dsimp only [brouwerianCoeff] <;> split_ifs <;> norm_num

/-- `brouwerianCoeff a n ≤ 2` for all `a` and `n`. -/
theorem brouwerianCoeff_le_two (a : ℕ → Bool) (n : ℕ) : brouwerianCoeff a n ≤ 2 := by
  cases n <;> dsimp only [brouwerianCoeff] <;> split_ifs <;> norm_num

/-- Countable seminorm family `n ↦ Real.toNNReal (brouwerianCoeff a n) • |·|` on `ℝ` associated with
a binary sequence `a : ℕ → Bool`. -/
noncomputable def brouwerianQNorm (a : ℕ → Bool) : SeminormFamily ℝ ℝ ℕ :=
  fun n ↦ Real.toNNReal (brouwerianCoeff a n) • normSeminorm ℝ ℝ

theorem brouwerianQNorm_def (a : ℕ → Bool) :
    brouwerianQNorm a =
      fun n ↦ Real.toNNReal (brouwerianCoeff a n) • normSeminorm ℝ ℝ := by rfl

@[simp, grind =] theorem brouwerianQNorm_apply (a : ℕ → Bool) (n : ℕ) (x : ℝ) :
    brouwerianQNorm a n x = brouwerianCoeff a n * |x| := by
  change ↑(Real.toNNReal (brouwerianCoeff a n)) * ‖x‖ = brouwerianCoeff a n * |x|
  rw [Real.coe_toNNReal _ (brouwerianCoeff_nonneg a n), Real.norm_eq_abs]

/-- Uniform pointwise upper bound `brouwerianQNorm a n x ≤ 2 * |x|`. -/
theorem brouwerianQNorm_le_two_mul_abs (a : ℕ → Bool) (n : ℕ) (x : ℝ) :
    brouwerianQNorm a n x ≤ 2 * |x| := by
  rw [brouwerianQNorm_apply]
  exact mul_le_mul_of_nonneg_right (brouwerianCoeff_le_two a n) (abs_nonneg x)

/-- Whenever `a 0 = false`, `(ℝ, brouwerianQNorm a)` is a one-dimensional real q-normed space. -/
theorem isQNorm_brouwerianQNorm {a : ℕ → Bool} (ha0 : a 0 = false) :
    IsQNorm (brouwerianQNorm a) where
  nonempty_index := ⟨0⟩
  bddAbove_range x := ⟨2 * |x|, by rintro _ ⟨n, rfl⟩; exact brouwerianQNorm_le_two_mul_abs a n x⟩
  eq_zero_of_forall_apply_eq_zero x hx := by
    have h0 := hx 0
    rw [brouwerianQNorm_apply, brouwerianCoeff_zero_of_false ha0, one_mul, abs_eq_zero] at h0
    exact h0

/-- Hypothesis-sharpness witness: without `a 0 = false`, the constant-`true` sequence yields the
identically zero seminorm family, which fails point separation in `IsQNorm`. -/
theorem not_isQNorm_brouwerianQNorm_const_true :
    ¬ IsQNorm (brouwerianQNorm fun _ ↦ true) := by
  intro hq
  have hzero : ∀ n : ℕ, brouwerianQNorm (fun _ ↦ true) n 1 = 0 := fun n ↦ by
    cases n <;> simp [brouwerianQNorm_apply, brouwerianCoeff]
  exact one_ne_zero (hq.eq_zero_of_forall_apply_eq_zero 1 hzero)

/-- Prepends `false` at index `0` to an arbitrary binary sequence `b : ℕ → Bool`, canonically
embedding `(ℕ → Bool)` into `{a : ℕ → Bool // a 0 = false}`. -/
def prependFalse (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => b n

@[simp, grind =] theorem prependFalse_zero (b : ℕ → Bool) : prependFalse b 0 = false := by rfl

@[simp, grind =] theorem prependFalse_succ (b : ℕ → Bool) (n : ℕ) :
    prependFalse b (n + 1) = b n := by rfl

/-- `b` attains `true` iff `prependFalse b` attains `true`. -/
@[simp] theorem exists_prependFalse_eq_true_iff (b : ℕ → Bool) :
    (∃ N : ℕ, prependFalse b N = true) ↔ (∃ n : ℕ, b n = true) := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, hn⟩⟩
  rintro ⟨_ | n, hN⟩
  · cases hN
  · exact ⟨n, hN⟩

/-- `b` is identically `false` iff `prependFalse b` is identically `false`. -/
@[simp] theorem forall_prependFalse_eq_false_iff (b : ℕ → Bool) :
    (∀ n : ℕ, prependFalse b n = false) ↔ (∀ n : ℕ, b n = false) := by
  refine ⟨fun h n ↦ h (n + 1), fun h n ↦ ?_⟩
  cases n with
  | zero => rfl
  | succ m => exact h m

/-- Canonical `IsQNorm` instance on `brouwerianQNorm (prependFalse b)` for any `b : ℕ → Bool`. -/
instance instIsQNormBrouwerianPrependFalse (b : ℕ → Bool) :
    IsQNorm (brouwerianQNorm (prependFalse b)) :=
  isQNorm_brouwerianQNorm (prependFalse_zero b)

/-- Constructive upward-transition extraction: if `a 0 = false` and `a N = true`, then there exists
an index `n < N` with `a (n + 1) = true` and `a n = false`. -/
private lemma exists_transition_of_true {a : ℕ → Bool} (ha0 : a 0 = false) :
    ∀ {N : ℕ}, a N = true → ∃ n < N, a (n + 1) = true ∧ a n = false
  | 0, hN => by
    rw [ha0] at hN
    cases hN
  | m + 1, hN => by
    cases hm : a m with
    | false => exact ⟨m, Nat.lt_succ_self m, hN, hm⟩
    | true =>
      obtain ⟨n, hn, htrans⟩ := exists_transition_of_true ha0 hm
      exact ⟨n, Nat.lt_succ_of_lt hn, htrans⟩

end BrouwerianQNorm

/-! ### 3. First Brouwerian Counterexample: Finite-Dimensional Normability Implies `LPO` -/

section FirstBrouwerianCounterexample

/-- Constructive witness extraction when `1 < s` for the least upper bound `s` of
`{brouwerianQNorm a n 1 | n : ℕ}`: some index `N` satisfies `1 < brouwerianQNorm a N 1` and
`a N = true`. -/
theorem exists_true_of_one_lt_lub_brouwerian {a : ℕ → Bool} {s : ℝ}
    (ha0 : a 0 = false) (hs : IsLUB (Set.range fun n ↦ brouwerianQNorm a n 1) s)
    (h1s : 1 < s) : ∃ N : ℕ, 1 < brouwerianQNorm a N 1 ∧ a N = true := by
  have hmid : 1 < (1 + s) / 2 := by linarith
  rcases isOrderLocatedAbove_iff.mp (IsLUB.isOrderLocatedAbove hs) 1 ((1 + s) / 2) hmid with
    hub | ⟨_, ⟨N, rfl⟩, hN⟩
  · have hs_le : s ≤ (1 + s) / 2 :=
      hs.2 fun y hy ↦ (hub y hy).le
    linarith
  · dsimp only at hN
    refine ⟨N, hN, ?_⟩
    cases N with
    | zero =>
      rw [brouwerianQNorm_apply, brouwerianCoeff_zero_of_false ha0, abs_one, mul_one] at hN
      exact absurd hN (lt_irrefl 1)
    | succ m =>
      cases hm1 : a (m + 1) with
      | false =>
        rw [brouwerianQNorm_apply, brouwerianCoeff_succ_of_or (Or.inl hm1), hm1, Bool.toNat_false,
          Nat.cast_zero, sub_zero, abs_one, mul_one] at hN
        exact absurd hN (lt_irrefl 1)
      | true => rfl

/-- Constructive zero-verification when `s < 2` for the least upper bound `s` of
`{brouwerianQNorm a n 1 | n : ℕ}` with `a 0 = false`: every entry `a n` equals `false`. -/
theorem forall_false_of_lub_lt_two_brouwerian {a : ℕ → Bool} {s : ℝ}
    (ha0 : a 0 = false) (hs : IsLUB (Set.range fun n ↦ brouwerianQNorm a n 1) s)
    (hs2 : s < 2) (n : ℕ) : a n = false := by
  induction n with
  | zero => exact ha0
  | succ m ih =>
    cases hm1 : a (m + 1) with
    | false => rfl
    | true =>
      have hval : brouwerianQNorm a (m + 1) 1 = 2 := by
        rw [brouwerianQNorm_apply, brouwerianCoeff_succ_of_transition hm1 ih, abs_one, mul_one]
      have hle : (2 : ℝ) ≤ s := hval ▸ hs.1 ⟨m + 1, rfl⟩
      linarith

/-- If `a n = false` for all `n`, then `qnorm (brouwerianQNorm a) 1 = 1`. -/
theorem qnorm_brouwerianQNorm_one_eq_one_of_forall_false {a : ℕ → Bool}
    (ha : ∀ n : ℕ, a n = false) : qnorm (brouwerianQNorm a) 1 = 1 := by
  have hq : IsQNorm (brouwerianQNorm a) := isQNorm_brouwerianQNorm (ha 0)
  refine le_antisymm ?_ ?_
  · rw [qnorm_le_iff]
    intro n
    rw [brouwerianQNorm_apply, brouwerianCoeff_eq_one_of_forall_false ha n, abs_one, mul_one]
  · have h0 := apply_le_qnorm (p := brouwerianQNorm a) 1 0
    rwa [brouwerianQNorm_apply, brouwerianCoeff_zero_of_false (ha 0), abs_one, mul_one] at h0

/-- If `a 0 = false` and `∃ N, a N = true`, then `qnorm (brouwerianQNorm a) 1 = 2`. -/
theorem qnorm_brouwerianQNorm_one_eq_two_of_exists_true {a : ℕ → Bool}
    (ha0 : a 0 = false) (hex : ∃ N : ℕ, a N = true) :
    qnorm (brouwerianQNorm a) 1 = 2 := by
  have hq : IsQNorm (brouwerianQNorm a) := isQNorm_brouwerianQNorm ha0
  obtain ⟨N, hN⟩ := hex
  obtain ⟨n, -, h1, h0⟩ := exists_transition_of_true ha0 hN
  refine le_antisymm ?_ ?_
  · rw [qnorm_le_iff]
    intro k
    simpa only [abs_one, mul_one] using brouwerianQNorm_le_two_mul_abs a k 1
  · have hle := apply_le_qnorm (p := brouwerianQNorm a) 1 (n + 1)
    rwa [brouwerianQNorm_apply, brouwerianCoeff_succ_of_transition h1 h0, abs_one, mul_one] at hle

/-- Constructive `LPO` decision for `b : ℕ → Bool` obtained from a least upper bound `s` of
`{brouwerianQNorm (prependFalse b) n 1 | n : ℕ}` together with cotransitive comparison
`1 < s ∨ s < 2`. -/
theorem lpo_decision_of_lub_cotransitive {b : ℕ → Bool} {s : ℝ}
    (hs : IsLUB (Set.range fun n ↦ brouwerianQNorm (prependFalse b) n 1) s)
    (hcot : 1 < s ∨ s < 2) :
    (∀ n : ℕ, b n = false) ∨ (∃ N : ℕ, b N = true) := by
  rcases hcot with h1s | hs2
  · obtain ⟨N, -, hN⟩ := exists_true_of_one_lt_lub_brouwerian (prependFalse_zero b) hs h1s
    exact Or.inr ((exists_prependFalse_eq_true_iff b).mp ⟨N, hN⟩)
  · exact Or.inl ((forall_prependFalse_eq_false_iff b).mp
      (forall_false_of_lub_lt_two_brouwerian (prependFalse_zero b) hs hs2))

private def spikeBoolSeq (k : ℕ) : ℕ → Bool :=
  fun n ↦ decide (n = k)

private lemma tendsto_spikeBoolSeq :
    Filter.Tendsto spikeBoolSeq Filter.atTop (𝓝 (fun _ : ℕ ↦ false)) := by
  rw [tendsto_pi_nhds]
  intro n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
  dsimp only [spikeBoolSeq]
  symm
  exact decide_eq_false (by omega)

/-- Cantor-space topological non-constructivity: no continuous functional `ν : (ℕ → Bool) → ℝ` can
assign to every binary sequence `b` the supremum norm of `1` in the one-dimensional q-normed space
`(ℝ, brouwerianQNorm (prependFalse b))`. -/
theorem not_exists_continuous_brouwerian_normOne :
    ¬ ∃ ν : (ℕ → Bool) → ℝ, Continuous ν ∧
      ∀ b : ℕ → Bool,
        IsLUB (Set.range fun n ↦ brouwerianQNorm (prependFalse b) n 1) (ν b) := by
  rintro ⟨ν, hcont, hν⟩
  have hν_eq : ∀ b : ℕ → Bool, ν b = qnorm (brouwerianQNorm (prependFalse b)) 1 :=
    fun b ↦ (hν b).unique
      (isNormable_of_isQNorm (p := brouwerianQNorm (prependFalse b)) 1).isLUB_qnorm
  have hν_zero : ν (fun _ ↦ false) = 1 := by
    rw [hν_eq]
    exact qnorm_brouwerianQNorm_one_eq_one_of_forall_false
      ((forall_prependFalse_eq_false_iff _).mpr fun _ ↦ rfl)
  have hν_spike : ∀ k : ℕ, ν (spikeBoolSeq k) = 2 := by
    intro k
    rw [hν_eq]
    refine qnorm_brouwerianQNorm_one_eq_two_of_exists_true (prependFalse_zero _) ?_
    exact (exists_prependFalse_eq_true_iff _).mpr ⟨k, by simp [spikeBoolSeq]⟩
  have htend : Filter.Tendsto (fun k ↦ ν (spikeBoolSeq k)) Filter.atTop
      (𝓝 (ν (fun _ ↦ false))) :=
    (hcont.tendsto _).comp tendsto_spikeBoolSeq
  change Filter.Tendsto (fun k ↦ ν (spikeBoolSeq k)) Filter.atTop
    (𝓝 (ν (fun _ ↦ false))) at htend
  simp_rw [hν_spike, hν_zero] at htend
  have heq : (1 : ℝ) = 2 := tendsto_nhds_unique htend tendsto_const_nhds
  norm_num at heq

/-- Every `(ℝ, locConvexTopology (brouwerianQNorm a))` is a locally convex real vector space. -/
theorem locallyConvexSpace_locConvexTopology_brouwerianQNorm (a : ℕ → Bool) :
    @LocallyConvexSpace ℝ ℝ _ _ _ _ (locConvexTopology (brouwerianQNorm a)) := by
  let _ : TopologicalSpace ℝ := locConvexTopology (brouwerianQNorm a)
  exact (withSeminorms_locConvexTopology (brouwerianQNorm a)).toLocallyConvexSpace

/-- For each individual index `n : ℕ` and vector `x : ℝ`, the seminorm evaluation
`b ↦ brouwerianQNorm (prependFalse b) n x` is continuous on Cantor space `ℕ → Bool`. -/
theorem continuous_brouwerianQNorm_prependFalse (n : ℕ) (x : ℝ) :
    Continuous fun b : ℕ → Bool ↦ brouwerianQNorm (prependFalse b) n x := by
  simp only [brouwerianQNorm_apply]
  refine Continuous.mul ?_ continuous_const
  cases n with
  | zero =>
    simpa only [prependFalse_zero, brouwerianCoeff_zero_of_false] using continuous_const
  | succ m =>
    have hf : (fun b : ℕ → Bool ↦ brouwerianCoeff (prependFalse b) (m + 1)) =
        (fun p : Bool × Bool ↦
          if p.1 = true ∧ p.2 = false then (2 : ℝ) else if p.1 = false then 1 else 0) ∘
        fun b : ℕ → Bool ↦ (prependFalse b (m + 1), prependFalse b m) := by
      ext b
      rfl
    rw [hf]
    refine continuous_of_discreteTopology.comp (Continuous.prodMk (continuous_apply m) ?_)
    cases m with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k

/-- Locally convex corollary: although `(ℝ, locConvexTopology (brouwerianQNorm (prependFalse b)))`
is a one-dimensional locally convex space with `WithSeminorms` and individually continuous
seminorms in `b : ℕ → Bool`, there is no continuous selector assigning the pointwise supremum norm
 across continuously varying locally convex seminorm families on finite-dimensional spaces. -/
theorem not_exists_continuous_locConvex_normSelector :
    ¬ ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
        (P : (ℕ → Bool) → SeminormFamily ℝ X ℕ),
        (∀ b : ℕ → Bool, @WithSeminorms ℝ X ℕ _ _ _ (P b) (locConvexTopology (P b))) →
        (∀ b : ℕ → Bool, @LocallyConvexSpace ℝ X _ _ _ _ (locConvexTopology (P b))) →
        (∀ b : ℕ → Bool, IsQNorm (P b)) →
        (∀ (n : ℕ) (x : X), Continuous fun b : ℕ → Bool ↦ P b n x) →
        ∀ x : X, ∃ ν : (ℕ → Bool) → ℝ, Continuous ν ∧
          ∀ b : ℕ → Bool, IsLUB (Set.range fun n ↦ P b n x) (ν b) := by
  intro hall
  exact not_exists_continuous_brouwerian_normOne <|
    hall ℝ (fun b ↦ brouwerianQNorm (prependFalse b))
      (fun _ ↦ withSeminorms_locConvexTopology _)
      (fun b ↦ locallyConvexSpace_locConvexTopology_brouwerianQNorm (prependFalse b))
      instIsQNormBrouwerianPrependFalse
      continuous_brouwerianQNorm_prependFalse
      1

/-- Weihrauch computational problem mapping a Baire-space stream `p : ℕ → ℕ` to the supremum norm
`qnorm (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))) 1` represented via
`Computability.cauchyRepReal`. -/
noncomputable def brouwerianNormOneProblem : Weihrauch.Problem (ℕ → ℕ) ℝ where
  ρX := Weihrauch.Representation.idBaire
  ρY := Computability.cauchyRepReal
  toMultifunction :=
    ⟨fun p ↦ {qnorm (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))) 1}⟩

theorem brouwerianNormOneProblem_def :
    brouwerianNormOneProblem =
      ⟨Weihrauch.Representation.idBaire, Computability.cauchyRepReal,
        ⟨fun p ↦ {qnorm (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))) 1}⟩⟩ := by rfl
@[simp, grind =] theorem brouwerianNormOneProblem_ρX :
    brouwerianNormOneProblem.ρX = Weihrauch.Representation.idBaire := by rfl
@[simp, grind =] theorem brouwerianNormOneProblem_ρY :
    brouwerianNormOneProblem.ρY = Computability.cauchyRepReal := by rfl
@[simp, grind =] theorem mem_brouwerianNormOneProblem_toMultifunction_iff {p : ℕ → ℕ} {y : ℝ} :
    y ∈ brouwerianNormOneProblem.toMultifunction p ↔
      y = qnorm (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))) 1 := by
  rw [brouwerianNormOneProblem_def]; rfl

/-- `brouwerianNormOneProblem` is total on Baire space. -/
theorem brouwerianNormOneProblem_dom : brouwerianNormOneProblem.dom = Set.univ := by
  ext p; rw [Weihrauch.Problem.dom_eq, Weihrauch.Multifunction.mem_dom_iff]
  exact ⟨fun _ ↦ Set.mem_univ p,
    fun _ ↦ ⟨_, mem_brouwerianNormOneProblem_toMultifunction_iff.mpr rfl⟩⟩

private lemma primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec_int_lt_bool : Primrec₂ fun x y : ℤ ↦ decide (x < y) := by
  have hnonneg : Primrec fun z : ℤ ↦ decide (0 ≤ z) :=
    (Primrec.eq.decide.comp Primrec.id
      (Computability.primrec_int_ofNat.comp Computability.primrec_int_natAbs)).of_eq
      fun z ↦ by cases z <;> simp; omega
  have hdiff : Primrec fun p : ℤ × ℤ ↦ p.2 - p.1 - 1 :=
    Computability.primrec_int_sub.comp
      (Computability.primrec_int_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)
  refine Primrec₂.mk ((hnonneg.comp hdiff).of_eq fun ⟨x, y⟩ ↦ Bool.eq_iff_iff.mpr ?_)
  dsimp only; simp only [decide_eq_true_eq]; omega

private def gtThreeHalvesTest (q : ℚ) : Bool := decide ((3 : ℤ) * (q.den : ℤ) < 2 * q.num)

private lemma gtThreeHalvesTest_eq_true_iff (q : ℚ) :
    gtThreeHalvesTest q = true ↔ (3 / 2 : ℝ) < (q : ℝ) := by
  rw [gtThreeHalvesTest, decide_eq_true_eq, Rat.cast_def,
    lt_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : ((3 : ℤ) * (q.den : ℤ) : ℝ) < ((2 * q.num : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr; linarith
  · have hr : ((3 : ℤ) * (q.den : ℤ) : ℝ) < ((2 * q.num : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr

private lemma computable_gtThreeHalvesTest : Computable gtThreeHalvesTest := by
  have hden_int : Computable fun q : ℚ ↦ (q.den : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp Computability.computable_rat_den
  exact primrec_int_lt_bool.to_comp.comp
    (Computability.primrec_int_mul.to_comp.comp (Computable.const (3 : ℤ)) hden_int)
    (Computability.primrec_int_mul.to_comp.comp (Computable.const (2 : ℤ))
      Computability.computable_rat_num)

private def ltFiveEighthsTest (q : ℚ) : Bool :=
  decide (8 * q.num < (5 : ℤ) * (q.den : ℤ))

private lemma ltFiveEighthsTest_eq_true_iff (q : ℚ) :
    ltFiveEighthsTest q = true ↔ (q : ℝ) < (5 / 8 : ℝ) := by
  rw [ltFiveEighthsTest, decide_eq_true_eq, Rat.cast_def,
    div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : ((8 * q.num : ℤ) : ℝ) < ((5 : ℤ) * (q.den : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr; linarith
  · have hr : ((8 * q.num : ℤ) : ℝ) < ((5 : ℤ) * (q.den : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr

private lemma computable_ltFiveEighthsTest : Computable ltFiveEighthsTest := by
  have hden_int : Computable fun q : ℚ ↦ (q.den : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp Computability.computable_rat_den
  exact primrec_int_lt_bool.to_comp.comp
    (Computability.primrec_int_mul.to_comp.comp (Computable.const (8 : ℤ))
      Computability.computable_rat_num)
    (Computability.primrec_int_mul.to_comp.comp (Computable.const (5 : ℤ)) hden_int)

private def ratCmpPostOp (m₀ : ℕ) (f : ℚ → Bool) (r : ℕ → ℕ) : Part (ℕ → ℕ) :=
  Part.some fun _ : ℕ ↦
    (f (Denumerable.ofNat ℚ ((Computability.prefixWord r (m₀ + 1)).getD m₀ 0))).toNat

private lemma isType2Computable_ratCmpPostOp (m₀ : ℕ) (f : ℚ → Bool) (hf : Computable f) :
    Computability.IsType2Computable (ratCmpPostOp m₀ f) := by
  have hget : Computable fun wi : List ℕ × ℕ ↦ wi.1.getD m₀ 0 :=
    (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const m₀)
  have hg : Computable₂ fun (w : List ℕ) (_ : ℕ) ↦
      (f (Denumerable.ofNat ℚ (w.getD m₀ 0))).toNat :=
    (primrec_bool_toNat.to_comp.comp (hf.comp ((Computable.ofNat ℚ).comp hget))).to₂
  exact Computability.isType2Computable_of_bounded_prefix (Computable.const (m₀ + 1)) hg

/-- Strong Weihrauch reduction `Computability.lpoProblem ≤_{sW} brouwerianNormOneProblem`: reading
index `2` of a `cauchyRepReal`-name (within `2^{-2} = 1/4` of `‖1‖ ∈ {1, 2}`) and comparing against
`3/2` decides `LPO`. -/
theorem strongWeihrauchReducible_lpo_brouwerianNormOne :
    Computability.StrongWeihrauchReducible Computability.lpoProblem brouwerianNormOneProblem := by
  refine Computability.strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), ratCmpPostOp 2 gtThreeHalvesTest, Computability.IsType2Computable.id,
      isType2Computable_ratCmpPostOp 2 gtThreeHalvesTest computable_gtThreeHalvesTest,
      fun p x hxp _ ↦ ?_⟩
  have hxp' : x = p := by simpa using hxp
  subst x
  let y₀ : ℝ := qnorm (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))) 1
  refine ⟨p, Part.mem_some p, p, by rw [brouwerianNormOneProblem_ρX]; simp,
    ⟨y₀, mem_brouwerianNormOneProblem_toMultifunction_iff.mpr rfl⟩, fun r v hvr hvp ↦ ?_⟩
  have hv_eq : v = y₀ := mem_brouwerianNormOneProblem_toMultifunction_iff.mp hvp
  subst v
  rw [brouwerianNormOneProblem_ρY] at hvr
  have herr := Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hvr 2
  have hzpow : (2 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 1 / 4 := by norm_num
  rw [hzpow] at herr
  change |y₀ - (Denumerable.ofNat ℚ (r 2) : ℝ)| ≤ 1 / 4 at herr
  have hget : (Computability.prefixWord r 3).getD 2 0 = r 2 :=
    Computability.getD_prefixWord r (by omega) 0
  let bOut : Bool := gtThreeHalvesTest (Denumerable.ofNat ℚ (r 2))
  have hmem_post : (fun _ : ℕ ↦ bOut.toNat) ∈ ratCmpPostOp 2 gtThreeHalvesTest r := by
    rw [ratCmpPostOp, hget]; exact Part.mem_some _
  refine ⟨fun _ ↦ bOut.toNat, hmem_post, bOut, ?_, ?_⟩
  · rw [Computability.lpoProblem_ρY, Weihrauch.Representation.mem_bool_iff]
    cases bOut <;> simp
  · rw [Computability.mem_lpoProblem_toMultifunction_iff]
    by_cases hex : ∃ n : ℕ, p n ≠ 0
    · have hy₂ : y₀ = 2 := by
        refine qnorm_brouwerianQNorm_one_eq_two_of_exists_true (prependFalse_zero _) ?_
        obtain ⟨n, hn⟩ := hex
        exact (exists_prependFalse_eq_true_iff _).mpr ⟨n, decide_eq_true hn⟩
      rw [hy₂] at herr
      have hgt_real : (3 / 2 : ℝ) < (Denumerable.ofNat ℚ (r 2) : ℝ) := by
        linarith [(abs_le.mp herr).2]
      have hb_true : bOut = true := (gtThreeHalvesTest_eq_true_iff _).mpr hgt_real
      exact ⟨fun _ ↦ hex, fun _ ↦ hb_true⟩
    · push Not at hex
      have hy₁ : y₀ = 1 :=
        qnorm_brouwerianQNorm_one_eq_one_of_forall_false
          ((forall_prependFalse_eq_false_iff _).mpr fun n ↦ decide_eq_false (not_not.mpr (hex n)))
      rw [hy₁] at herr
      have hle_real : (Denumerable.ofNat ℚ (r 2) : ℝ) < (3 / 2 : ℝ) := by
        linarith [(abs_le.mp herr).1]
      have hb_false : bOut = false := Bool.eq_false_iff.mpr fun ht ↦ by
        linarith [(gtThreeHalvesTest_eq_true_iff _).mp ht]
      exact ⟨fun hb ↦ absurd (hb_false.symm.trans hb) Bool.false_ne_true,
        fun ⟨n, hn⟩ ↦ absurd (hex n) hn⟩

/-- Ordinary Weihrauch reduction `Computability.lpoProblem ≤_W brouwerianNormOneProblem`. -/
theorem weihrauchReducible_lpo_brouwerianNormOne :
    Computability.WeihrauchReducible Computability.lpoProblem brouwerianNormOneProblem :=
  strongWeihrauchReducible_lpo_brouwerianNormOne.weihrauchReducible

/-- Continuous Weihrauch non-reducibility: `brouwerianNormOneProblem` has no continuous realizer
(`brouwerianNormOneProblem ¬≤_W^* Problem.idBaire`). -/
theorem not_weihrauchLe_brouwerianNormOne_idBaire :
    ¬ brouwerianNormOneProblem.WeihrauchLe Weihrauch.Problem.idBaire :=
  fun h ↦ Computability.not_weihrauchLe_llpo_id
    ((Computability.weihrauchReducible_llpo_lpo.trans
      weihrauchReducible_lpo_brouwerianNormOne).weihrauchLe.trans h)

/-- Computable Weihrauch uncomputability: `brouwerianNormOneProblem` is not Weihrauch reducible to
`Weihrauch.Problem.idBaire`. -/
theorem not_weihrauchReducible_brouwerianNormOne_idBaire :
    ¬ Computability.WeihrauchReducible brouwerianNormOneProblem Weihrauch.Problem.idBaire :=
  fun h ↦ not_weihrauchLe_brouwerianNormOne_idBaire h.weihrauchLe

/-- Topological compactness separation: `brouwerianNormOneProblem` is not even continuously
Weihrauch reducible to Weak König's Lemma (`Computability.wklProblem`). -/
theorem not_weihrauchLe_brouwerianNormOne_wkl :
    ¬ brouwerianNormOneProblem.WeihrauchLe Computability.wklProblem :=
  fun h ↦ Computability.not_weihrauchLe_lpo_wkl
    (weihrauchReducible_lpo_brouwerianNormOne.weihrauchLe.trans h)

end FirstBrouwerianCounterexample

/-! ### 4. Second Brouwerian Counterexample: Unit-Ball Total Boundedness Implies `WLPO` -/

section SecondBrouwerianCounterexample

/-- If `a 0 = false` and `∃ N, a N = true`, then for any nonempty finite `(1 / 4)`-approximation
`F` to `unitBall (brouwerianQNorm a)`, its maximum `ξ = F.sup' hF id` satisfies `|ξ| ≤ 1 / 2`. -/
theorem abs_sup_le_half_of_exists_true_quarterApprox {a : ℕ → Bool} {F : Finset ℝ}
    (ha0 : a 0 = false) (hF : F.Nonempty)
    (happrox : IsEpsApprox (brouwerianQNorm a) (unitBall (brouwerianQNorm a)) (F : Set ℝ) (1 / 4))
    (hex : ∃ N : ℕ, a N = true) :
    |F.sup' hF id| ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := hex
  obtain ⟨n, -, h1, h0⟩ := exists_transition_of_true ha0 hN
  have hsub := (isEpsApprox_iff.mp happrox).1
  have hx_bound : ∀ x ∈ F, |x| ≤ 1 / 2 := by
    intro x hx
    have hmem : x ∈ unitBall (brouwerianQNorm a) := hsub hx
    have hle := mem_unitBall_iff.mp hmem (n + 1)
    rw [brouwerianQNorm_apply, brouwerianCoeff_succ_of_transition h1 h0] at hle
    linarith
  rw [abs_le]
  refine ⟨?_, Finset.sup'_le hF id fun x hx ↦ (abs_le.mp (hx_bound x hx)).2⟩
  obtain ⟨x₀, hx₀⟩ := hF
  have hlo : -(1 / 2 : ℝ) ≤ x₀ := (abs_le.mp (hx_bound x₀ hx₀)).1
  exact hlo.trans (Finset.le_sup' id hx₀)

/-- If `a n = false` for all `n`, then for any nonempty finite `(1 / 4)`-approximation `F` to
`unitBall (brouwerianQNorm a)`, its maximum `ξ = F.sup' hF id` satisfies `3 / 4 < ξ`. -/
theorem three_quarters_lt_sup_of_forall_false_quarterApprox {a : ℕ → Bool} {F : Finset ℝ}
    (hF : F.Nonempty)
    (happrox : IsEpsApprox (brouwerianQNorm a) (unitBall (brouwerianQNorm a)) (F : Set ℝ) (1 / 4))
    (hall : ∀ n : ℕ, a n = false) :
    3 / 4 < F.sup' hF id := by
  have h1_ball : (1 : ℝ) ∈ unitBall (brouwerianQNorm a) := by
    rw [mem_unitBall_iff]
    intro n
    rw [brouwerianQNorm_apply, brouwerianCoeff_eq_one_of_forall_false hall n, abs_one, mul_one]
  obtain ⟨x, hxF, hx_lt⟩ := (isEpsApprox_iff.mp happrox).2 1 h1_ball
  have h0 := hx_lt 0
  rw [brouwerianQNorm_apply, brouwerianCoeff_zero_of_false (hall 0), one_mul] at h0
  have hx_gt : (3 / 4 : ℝ) < x := by linarith [(abs_lt.mp h0).2]
  exact hx_gt.trans_le (Finset.le_sup' id (Finset.mem_coe.mp hxF))

/-- Constructive zero-verification from `1 / 2 < F.sup' hF id`: every `a n` equals `false`. -/
theorem forall_false_of_half_lt_sup_quarterApprox {a : ℕ → Bool} {F : Finset ℝ}
    (ha0 : a 0 = false) (hF : F.Nonempty)
    (happrox : IsEpsApprox (brouwerianQNorm a) (unitBall (brouwerianQNorm a)) (F : Set ℝ) (1 / 4))
    (hgt : 1 / 2 < F.sup' hF id) (n : ℕ) :
    a n = false := by
  cases hn : a n with
  | false => rfl
  | true =>
    have habs := abs_sup_le_half_of_exists_true_quarterApprox ha0 hF happrox ⟨n, hn⟩
    linarith [(abs_le.mp habs).2]

/-- Constructive negation of all-zero from `F.sup' hF id < 3 / 4`: `¬ ∀ n, a n = false`. -/
theorem not_forall_false_of_sup_lt_three_quarters_quarterApprox {a : ℕ → Bool} {F : Finset ℝ}
    (hF : F.Nonempty)
    (happrox : IsEpsApprox (brouwerianQNorm a) (unitBall (brouwerianQNorm a)) (F : Set ℝ) (1 / 4))
    (hlt : F.sup' hF id < 3 / 4) :
    ¬ ∀ n : ℕ, a n = false := by
  intro hall
  have hgt := three_quarters_lt_sup_of_forall_false_quarterApprox hF happrox hall
  linarith

/-- Constructive `WLPO` decision for `b : ℕ → Bool` obtained from a nonempty finite `(1 / 4)`-
approximation `F` to `unitBall (brouwerianQNorm (prependFalse b))` and cotransitive comparison
`1 / 2 < F.sup' hF id ∨ F.sup' hF id < 3 / 4`. -/
theorem wlpo_decision_of_quarterApprox_cotransitive {b : ℕ → Bool} {F : Finset ℝ}
    (hF : F.Nonempty)
    (happrox : IsEpsApprox (brouwerianQNorm (prependFalse b))
      (unitBall (brouwerianQNorm (prependFalse b))) (F : Set ℝ) (1 / 4))
    (hcot : 1 / 2 < F.sup' hF id ∨ F.sup' hF id < 3 / 4) :
    (∀ n : ℕ, b n = false) ∨ ¬ (∀ n : ℕ, b n = false) := by
  rcases hcot with hgt | hlt
  · exact Or.inl ((forall_prependFalse_eq_false_iff b).mp
      (forall_false_of_half_lt_sup_quarterApprox (prependFalse_zero b) hF happrox hgt))
  · exact Or.inr fun hall ↦
      not_forall_false_of_sup_lt_three_quarters_quarterApprox hF happrox hlt
        ((forall_prependFalse_eq_false_iff b).mpr hall)

/-- Cantor-space topological non-constructivity: there is no family of nonempty finite `(1 / 4)`-
approximations `F b` to `unitBall (brouwerianQNorm (prependFalse b))` whose maximum
`b ↦ (F b).sup' (hF b) id` varies continuously on `ℕ → Bool`. -/
theorem not_exists_continuous_quarterApprox_sup :
    ¬ ∃ (F : (ℕ → Bool) → Finset ℝ) (hF : ∀ b, (F b).Nonempty),
      Continuous (fun b ↦ (F b).sup' (hF b) id) ∧
      ∀ b : ℕ → Bool, IsEpsApprox (brouwerianQNorm (prependFalse b))
        (unitBall (brouwerianQNorm (prependFalse b))) (F b : Set ℝ) (1 / 4) := by
  rintro ⟨F, hF, hcont, happrox⟩
  let ξ : (ℕ → Bool) → ℝ := fun b ↦ (F b).sup' (hF b) id
  have hξ_zero : 3 / 4 < ξ (fun _ ↦ false) :=
    three_quarters_lt_sup_of_forall_false_quarterApprox (hF _) (happrox _)
      ((forall_prependFalse_eq_false_iff _).mpr fun _ ↦ rfl)
  have hξ_spike : ∀ k : ℕ, ξ (spikeBoolSeq k) ≤ 1 / 2 := by
    intro k
    have habs := abs_sup_le_half_of_exists_true_quarterApprox (prependFalse_zero _)
      (hF (spikeBoolSeq k)) (happrox (spikeBoolSeq k))
      ((exists_prependFalse_eq_true_iff _).mpr ⟨k, by simp [spikeBoolSeq]⟩)
    exact (abs_le.mp habs).2
  have htend : Filter.Tendsto (fun k ↦ ξ (spikeBoolSeq k)) Filter.atTop
      (𝓝 (ξ (fun _ ↦ false))) :=
    (hcont.tendsto _).comp tendsto_spikeBoolSeq
  have hle : ξ (fun _ ↦ false) ≤ 1 / 2 :=
    le_of_tendsto htend (Filter.Eventually.of_forall hξ_spike)
  linarith

/-- Under standard Lean axioms, `unitBall (brouwerianQNorm a)` is q-totally bounded whenever
`a 0 = false` (whereas constructively any `(1 / 4)`-approximation witness decides omniscience). -/
theorem isQTotallyBounded_unitBall_brouwerianQNorm {a : ℕ → Bool} (ha0 : a 0 = false) :
    IsQTotallyBounded (brouwerianQNorm a) (unitBall (brouwerianQNorm a)) := by
  rw [isQTotallyBounded_iff]
  intro ε hε
  have hsub : unitBall (brouwerianQNorm a) ⊆ Metric.closedBall (0 : ℝ) 1 := by
    intro x hx
    have h0 := mem_unitBall_iff.mp hx 0
    rw [brouwerianQNorm_apply, brouwerianCoeff_zero_of_false ha0, one_mul] at h0
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h0
  have htb : TotallyBounded (unitBall (brouwerianQNorm a)) :=
    (isCompact_closedBall (0 : ℝ) 1).totallyBounded.subset hsub
  obtain ⟨A, hAS, hAfin, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε / 2) (half_pos hε)
  have hAne : A.Nonempty := by
    obtain ⟨x₀, hx₀A, -⟩ := Set.mem_iUnion₂.mp (hcov (zero_mem_unitBall _))
    exact ⟨x₀, hx₀A⟩
  refine ⟨A, isFinitelyEnumerable_iff.mpr ⟨hAne, hAfin⟩, isEpsApprox_iff.mpr ⟨hAS, ?_⟩⟩
  intro x hx
  obtain ⟨x', hx'A, hx'⟩ := Set.mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball, Real.dist_eq] at hx'
  refine ⟨x', hx'A, fun n ↦ ?_⟩
  calc brouwerianQNorm a n (x - x') ≤ 2 * |x - x'| := brouwerianQNorm_le_two_mul_abs a n (x - x')
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- Multi-valued Weihrauch problem mapping `p : ℕ → ℕ` to the set of maxima `ξ = F.sup' hF id` of
all nonempty finite `(1 / 4)`-approximations `F` to the unit ball of
`(ℝ, brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0)))`. -/
noncomputable def brouwerianQuarterApproxSupProblem : Weihrauch.Problem (ℕ → ℕ) ℝ where
  ρX := Weihrauch.Representation.idBaire
  ρY := Computability.cauchyRepReal
  toMultifunction := ⟨fun p ↦
    {ξ : ℝ | ∃ (F : Finset ℝ) (hF : F.Nonempty),
      IsEpsApprox (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0)))
        (unitBall (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))))
        (F : Set ℝ) (1 / 4) ∧
      ξ = F.sup' hF id}⟩

theorem brouwerianQuarterApproxSupProblem_def :
    brouwerianQuarterApproxSupProblem =
      ⟨Weihrauch.Representation.idBaire, Computability.cauchyRepReal,
        ⟨fun p ↦ {ξ : ℝ | ∃ (F : Finset ℝ) (hF : F.Nonempty),
          IsEpsApprox (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0)))
            (unitBall (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))))
            (F : Set ℝ) (1 / 4) ∧
          ξ = F.sup' hF id}⟩⟩ := by
  rfl

@[simp, grind =] theorem brouwerianQuarterApproxSupProblem_ρX :
    brouwerianQuarterApproxSupProblem.ρX = Weihrauch.Representation.idBaire := by rfl

@[simp, grind =] theorem brouwerianQuarterApproxSupProblem_ρY :
    brouwerianQuarterApproxSupProblem.ρY = Computability.cauchyRepReal := by rfl

@[simp, grind =] theorem mem_brouwerianQuarterApproxSupProblem_toMultifunction_iff
    {p : ℕ → ℕ} {ξ : ℝ} :
    ξ ∈ brouwerianQuarterApproxSupProblem.toMultifunction p ↔
      ∃ (F : Finset ℝ) (hF : F.Nonempty),
        IsEpsApprox (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0)))
          (unitBall (brouwerianQNorm (prependFalse fun n ↦ decide (p n ≠ 0))))
          (F : Set ℝ) (1 / 4) ∧
        ξ = F.sup' hF id := by
  rw [brouwerianQuarterApproxSupProblem_def]
  rfl

/-- `brouwerianQuarterApproxSupProblem` is total on Baire space (`dom = Set.univ`). -/
theorem brouwerianQuarterApproxSupProblem_dom :
    brouwerianQuarterApproxSupProblem.dom = Set.univ := by
  classical
  ext p
  rw [Weihrauch.Problem.dom_eq, Weihrauch.Multifunction.mem_dom_iff]
  refine ⟨fun _ ↦ Set.mem_univ p, fun _ ↦ ?_⟩
  have htb := isQTotallyBounded_unitBall_brouwerianQNorm
    (prependFalse_zero fun n ↦ decide (p n ≠ 0))
  obtain ⟨A, hAenum, happrox⟩ := isQTotallyBounded_iff.mp htb (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨hAne, hAfin⟩ := isFinitelyEnumerable_iff.mp hAenum
  let F : Finset ℝ := hAfin.toFinset
  have hF : F.Nonempty := hAfin.toFinset_nonempty.mpr hAne
  have hFA : (F : Set ℝ) = A := hAfin.coe_toFinset
  exact ⟨F.sup' hF id,
    mem_brouwerianQuarterApproxSupProblem_toMultifunction_iff.mpr ⟨F, hF, hFA.symm ▸ happrox, rfl⟩⟩

/-- Strong Weihrauch reduction
`Computability.lpoProblem ≤_{sW} brouwerianQuarterApproxSupProblem`: reading index `4` of any
`cauchyRepReal`-name of `ξ` (within `2^{-4} = 1/16` of `ξ`, where `ξ ≤ 1/2` if `∃ n, p n ≠ 0` and
`ξ > 3/4` if `∀ n, p n = 0`) and comparing against `5/8` decides `LPO`. -/
theorem strongWeihrauchReducible_lpo_brouwerianQuarterApproxSup :
    Computability.StrongWeihrauchReducible
      Computability.lpoProblem brouwerianQuarterApproxSupProblem := by
  refine Computability.strongWeihrauchReducible_iff_pointwise.mpr
    ⟨PFun.id (ℕ → ℕ), ratCmpPostOp 4 ltFiveEighthsTest, Computability.IsType2Computable.id,
      isType2Computable_ratCmpPostOp 4 ltFiveEighthsTest computable_ltFiveEighthsTest,
      fun p x hxp _ ↦ ?_⟩
  have hxp' : x = p := by simpa using hxp
  subst x
  have hdom : p ∈ brouwerianQuarterApproxSupProblem.dom := by
    rw [brouwerianQuarterApproxSupProblem_dom]; exact Set.mem_univ p
  rw [Weihrauch.Problem.dom_eq, Weihrauch.Multifunction.mem_dom_iff] at hdom
  refine ⟨p, Part.mem_some p, p, by rw [brouwerianQuarterApproxSupProblem_ρX]; simp, hdom,
    fun r ξ hξr hξp ↦ ?_⟩
  rw [brouwerianQuarterApproxSupProblem_ρY] at hξr
  obtain ⟨F, hF, happrox, rfl⟩ := mem_brouwerianQuarterApproxSupProblem_toMultifunction_iff.mp hξp
  have herr := Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hξr 4
  have hzpow : (2 : ℝ) ^ (-((4 : ℕ) : ℤ)) = 1 / 16 := by norm_num
  rw [hzpow] at herr
  have hget : (Computability.prefixWord r 5).getD 4 0 = r 4 :=
    Computability.getD_prefixWord r (by omega) 0
  let bOut : Bool := ltFiveEighthsTest (Denumerable.ofNat ℚ (r 4))
  have hmem_post : (fun _ : ℕ ↦ bOut.toNat) ∈ ratCmpPostOp 4 ltFiveEighthsTest r := by
    rw [ratCmpPostOp, hget]; exact Part.mem_some _
  refine ⟨fun _ ↦ bOut.toNat, hmem_post, bOut, ?_, ?_⟩
  · rw [Computability.lpoProblem_ρY, Weihrauch.Representation.mem_bool_iff]
    cases bOut <;> simp
  · rw [Computability.mem_lpoProblem_toMultifunction_iff]
    by_cases hex : ∃ n : ℕ, p n ≠ 0
    · obtain ⟨n, hn⟩ := hex
      have hex_true : ∃ N : ℕ, (prependFalse fun k ↦ decide (p k ≠ 0)) N = true :=
        (exists_prependFalse_eq_true_iff _).mpr ⟨n, decide_eq_true hn⟩
      have habs := abs_sup_le_half_of_exists_true_quarterApprox
        (prependFalse_zero _) hF happrox hex_true
      have hlt_real : (Denumerable.ofNat ℚ (r 4) : ℝ) < (5 / 8 : ℝ) := by
        linarith [(abs_le.mp habs).2, (abs_le.mp herr).1]
      have hb_true : bOut = true := (ltFiveEighthsTest_eq_true_iff _).mpr hlt_real
      exact ⟨fun _ ↦ ⟨n, hn⟩, fun _ ↦ hb_true⟩
    · push Not at hex
      have hall_false : ∀ n : ℕ, (prependFalse fun k ↦ decide (p k ≠ 0)) n = false :=
        (forall_prependFalse_eq_false_iff _).mpr fun n ↦ decide_eq_false (not_not.mpr (hex n))
      have hgt_sup := three_quarters_lt_sup_of_forall_false_quarterApprox hF happrox hall_false
      have hgt_real : (5 / 8 : ℝ) < (Denumerable.ofNat ℚ (r 4) : ℝ) := by
        linarith [(abs_le.mp herr).2]
      have hb_false : bOut = false := Bool.eq_false_iff.mpr fun ht ↦ by
        linarith [(ltFiveEighthsTest_eq_true_iff _).mp ht]
      exact ⟨fun hb ↦ absurd (hb_false.symm.trans hb) Bool.false_ne_true,
        fun ⟨n, hn⟩ ↦ absurd (hex n) hn⟩

/-- Ordinary Weihrauch reduction
`Computability.lpoProblem ≤_W brouwerianQuarterApproxSupProblem`. -/
theorem weihrauchReducible_lpo_brouwerianQuarterApproxSup :
    Computability.WeihrauchReducible Computability.lpoProblem brouwerianQuarterApproxSupProblem :=
  strongWeihrauchReducible_lpo_brouwerianQuarterApproxSup.weihrauchReducible

/-- Continuous Weihrauch non-reducibility: `brouwerianQuarterApproxSupProblem` has no continuous
realizer (`brouwerianQuarterApproxSupProblem ¬≤_W^* Problem.idBaire`). -/
theorem not_weihrauchLe_brouwerianQuarterApproxSup_idBaire :
    ¬ brouwerianQuarterApproxSupProblem.WeihrauchLe Weihrauch.Problem.idBaire :=
  fun h ↦ Computability.not_weihrauchLe_llpo_id
    ((Computability.weihrauchReducible_llpo_lpo.trans
      weihrauchReducible_lpo_brouwerianQuarterApproxSup).weihrauchLe.trans h)

/-- Computable Weihrauch uncomputability: `brouwerianQuarterApproxSupProblem` is not Weihrauch
reducible to `Weihrauch.Problem.idBaire`. -/
theorem not_weihrauchReducible_brouwerianQuarterApproxSup_idBaire :
    ¬ Computability.WeihrauchReducible
      brouwerianQuarterApproxSupProblem Weihrauch.Problem.idBaire :=
  fun h ↦ not_weihrauchLe_brouwerianQuarterApproxSup_idBaire h.weihrauchLe

/-- Topological compactness separation: `brouwerianQuarterApproxSupProblem` is not even continuously
Weihrauch reducible to Weak König's Lemma (`Computability.wklProblem`). -/
theorem not_weihrauchLe_brouwerianQuarterApproxSup_wkl :
    ¬ brouwerianQuarterApproxSupProblem.WeihrauchLe Computability.wklProblem :=
  fun h ↦ Computability.not_weihrauchLe_lpo_wkl
    (weihrauchReducible_lpo_brouwerianQuarterApproxSup.weihrauchLe.trans h)

end SecondBrouwerianCounterexample

end Papers.arxiv_2606_25236
