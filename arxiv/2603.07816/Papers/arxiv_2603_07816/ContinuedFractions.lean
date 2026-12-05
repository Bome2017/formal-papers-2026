module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import PaperLib.Algebra.ContinuedFractions.Periodic
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Continued Fractions Crash Course

This module formalizes Chapter 1 §3.2 ("Interlude: Crash course on the continued fraction") of
Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an introduction
to Combinatorics on Words* (`arXiv:2603.07816`), reusing canonical `Mathlib`, `TauCeti`, and
`PaperLib` continued-fraction carriers under standard Lean axioms.

## Main declarations

* Partial quotients and worked examples: `posCFQuot`, `posCFQuot_def`, `posCFQuot_zero`,
  `posCFQuot_succ`, `posCFQuot_inv_fract`, `finEvalInt_seventeen_div_six`,
  `posCFQuot_seventeen_div_six`, `infEvalInt_goldenRatio`, `posCFQuot_goldenRatio`.
* Proposition `prop:reminder_CF` (1) (finiteness iff rational): `cf_terminates_iff_rat`,
  `cfDigit_eventually_zero_iff_rat`.
* Proposition `prop:reminder_CF` (2) (convergence, Dirichlet error estimates, and best
  approximations): `finEvalInt_cfDigit_eq_convergent`, `finEval_posCFQuot_eq_convergent`,
  `tendsto_convs_of`, `tendsto_convergent`, `tendsto_finEvalInt_cfDigit`,
  `tendsto_finEval_posCFQuot`, `abs_sub_convergent_le_inv_mul`, `abs_sub_convergent_le_inv_sq`,
  `abs_sub_convergent_lt_inv_mul`, `abs_sub_convergent_lt_inv_sq`,
  `convergent_isBestApproxSecondKind`, `convergent_isBestApproxFirstKind`,
  `convergent_bestApprox_firstKind`.
* Proposition `prop:reminder_CF` (3) (bijection on positive irrationals): `posIrratCFEquiv`,
  `posIrratCFEquiv_apply_fst`, `posIrratCFEquiv_apply_snd`, `posIrratCFEquiv_symm_apply`.
* Proposition `prop:reminder_CF` (4) (Lagrange's theorem, both directions):
  `isQuadraticIrrational_infEvalInt_zero_of_purelyPeriodic`,
  `isQuadraticIrrational_infEvalInt_of_eventuallyPeriodic`, `lagrange_theorem`,
  `isQuadraticIrrational_goldenRatio`.

## Source correspondence

Corresponds to Chapter 1 §3.2 (`\label{subsect:crash_courseCF}`, lines 339–403) of
`Valpo_Lecture.tex` (`arXiv:2603.07816`):
* Partial quotients, Euclidean algorithm `CF(x)`, and examples `17 / 6 = [2; 1, 5]`,
  `φ = [1; 1, 1, ...]` (lines 345–370): `posCFQuot`, `posCFQuot_inv_fract`,
  `finEvalInt_seventeen_div_six`, `posCFQuot_seventeen_div_six`, `infEvalInt_goldenRatio`,
  `posCFQuot_goldenRatio`.
* Proposition `prop:reminder_CF` (1) (line 384): `cf_terminates_iff_rat`,
  `cfDigit_eventually_zero_iff_rat`.
* Proposition `prop:reminder_CF` (2) (lines 385–389): `tendsto_convs_of`,
  `tendsto_finEvalInt_cfDigit`, `tendsto_finEval_posCFQuot`, `abs_sub_convergent_le_inv_mul`,
  `abs_sub_convergent_le_inv_sq`, `convergent_isBestApproxSecondKind`,
  `convergent_isBestApproxFirstKind`, `convergent_bestApprox_firstKind`.
* Proposition `prop:reminder_CF` (3) (lines 390–396): `posIrratCFEquiv`.
* Proposition `prop:reminder_CF` (4) (line 397): `lagrange_theorem`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Partial-Quotient Sequence and Examples -/

section PartialQuotientsAndExamples

/-- The sequence of regular continued-fraction partial quotients `(a_n)_{n ≥ 0}` of a nonnegative
real number `x`, with `a_0 = ⌊x⌋₊` and `a_{k+1} = GenContFract.cfDigit (Int.fract x) (k + 1)`. -/
noncomputable def posCFQuot (x : ℝ) : ℕ → ℕ
  | 0 => ⌊x⌋₊
  | k + 1 => GenContFract.cfDigit (Int.fract x) (k + 1)

/-- Definitional expansion of `posCFQuot`. -/
theorem posCFQuot_def (x : ℝ) (n : ℕ) :
    posCFQuot x n = match n with
      | 0 => ⌊x⌋₊
      | k + 1 => GenContFract.cfDigit (Int.fract x) (k + 1) := by
  cases n <;> rfl

/-- The zeroth partial quotient of `x` is its natural floor `⌊x⌋₊`. -/
@[simp]
theorem posCFQuot_zero (x : ℝ) : posCFQuot x 0 = ⌊x⌋₊ := by rfl

/-- For `k : ℕ`, the `(k + 1)`-st partial quotient agrees with `GenContFract.cfDigit` of the
fractional part `Int.fract x`. -/
@[simp]
theorem posCFQuot_succ (x : ℝ) (k : ℕ) :
    posCFQuot x (k + 1) = GenContFract.cfDigit (Int.fract x) (k + 1) := by rfl

/-- For every `n ≥ 1`, `posCFQuot x n = GenContFract.cfDigit (Int.fract x) n`. -/
theorem posCFQuot_eq_cfDigit_of_pos {x : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    posCFQuot x n = GenContFract.cfDigit (Int.fract x) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact posCFQuot_succ x k

/-- For `x ≥ 0`, casting `posCFQuot x 0` to `ℤ` recovers the integer floor `⌊x⌋`. -/
theorem posCFQuot_zero_intCast {x : ℝ} (hx : 0 ≤ x) : (posCFQuot x 0 : ℤ) = ⌊x⌋ :=
  Int.natCast_floor_eq_floor hx

/-- Recursive step of the Euclidean continued-fraction algorithm `CF(x)`: taking the reciprocal of
the fractional part shifts the partial-quotient sequence left by one index. -/
theorem posCFQuot_inv_fract (x : ℝ) (n : ℕ) :
    posCFQuot (Int.fract x)⁻¹ n = posCFQuot x (n + 1) := by
  cases n with
  | zero =>
    rw [posCFQuot_zero, posCFQuot_succ, GenContFract.cfDigit_succ, Function.iterate_zero_apply,
      GenContFract.gaussDigit_eq_floor_inv,
      ← Int.natCast_floor_eq_floor (inv_nonneg.mpr (Int.fract_nonneg x)), Int.toNat_natCast]
  | succ k =>
    rw [posCFQuot_succ, posCFQuot_succ, ← GenContFract.gaussMap_eq_fract_inv,
      GenContFract.cfDigit_gaussMap]

/-- Every positive-index partial quotient of an irrational real number is at least `1`. -/
theorem one_le_posCFQuot_of_irrational {x : ℝ} (hirr : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ posCFQuot x n := by
  rw [posCFQuot_eq_cfDigit_of_pos hn]
  exact (GenContFract.irrational_iff_forall_one_le_cfDigit
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp (hirr.sub_intCast ⌊x⌋) n hn

/-- For `x ≥ 0`, `GenContFract.finEval (posCFQuot x) n` coincides with
`GenContFract.finEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) n`. -/
theorem finEval_posCFQuot_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    GenContFract.finEval (posCFQuot x) n =
      GenContFract.finEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) n := by
  rw [GenContFract.finEval_def, posCFQuot_zero_intCast hx, GenContFract.finEvalInt_def,
    GenContFract.finEvalInt_def]
  congr 1

/-- For `x ≥ 0` irrational, evaluating the infinite continued fraction of `posCFQuot x` recovers
`x`. -/
theorem infEval_posCFQuot_eq {x : ℝ} (hx : 0 ≤ x) (hirr : Irrational x) :
    GenContFract.infEval (posCFQuot x) = x := by
  have hfn : GenContFract.finEvalInt (posCFQuot x 0 : ℤ) (posCFQuot x) =
      GenContFract.finEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) :=
    funext fun n ↦ by simpa [GenContFract.finEval_def] using finEval_posCFQuot_eq hx n
  rw [GenContFract.infEval_def, GenContFract.infEvalInt_def, hfn, ← GenContFract.infEvalInt_def,
    GenContFract.infEvalInt_floor_cfDigit_fract_eq hirr]

/-- Worked example (lines 349–350): `[2; 1, 5] = 17 / 6`. -/
theorem finEvalInt_seventeen_div_six :
    GenContFract.finEvalInt 2 (fun k ↦ if k = 1 then 1 else if k = 2 then 5 else 0) 2 =
      (17 : ℝ) / 6 := by
  rw [GenContFract.finEvalInt_def]
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.singleton_append]
  norm_num [GenContFract.finEvalList_cons, GenContFract.finEvalList_nil]

/-- Worked example (lines 349–350): the partial quotients of `17 / 6` are `[2; 1, 5]` followed by
zeros. -/
theorem posCFQuot_seventeen_div_six :
    posCFQuot ((17 : ℝ) / 6) 0 = 2 ∧
      posCFQuot ((17 : ℝ) / 6) 1 = 1 ∧
      posCFQuot ((17 : ℝ) / 6) 2 = 5 ∧
      ∀ k ≥ 3, posCFQuot ((17 : ℝ) / 6) k = 0 := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 then 1 else if k = 2 then 5 else 0
  have hflZ : ⌊(17 : ℝ) / 6⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
  have hflN : ⌊(17 : ℝ) / 6⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hfr : Int.fract ((17 : ℝ) / 6) = GenContFract.finEvalInt 0 a 2 := by
    have h17 := finEvalInt_seventeen_div_six
    rw [GenContFract.finEvalInt_eq_add] at h17
    rw [Int.fract, hflZ]
    change (17 : ℝ) / 6 - (2 : ℤ) = GenContFract.finEvalInt 0 a 2
    push_cast at h17 ⊢; linarith
  have ha : ∀ j, 1 ≤ j → j ≤ 2 → 1 ≤ a j := fun j hj1 hj2 ↦ by
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp [a]
  have hcond : 2 ≤ 1 ∨ 2 ≤ a 2 := Or.inr (by simp [a])
  refine ⟨by rw [posCFQuot_zero, hflN], ?_, ?_, fun k hk ↦ ?_⟩
  · rw [posCFQuot_succ, hfr, GenContFract.cfDigit_finEvalInt_zero ha hcond le_rfl (by omega)]; rfl
  · rw [posCFQuot_succ, hfr, GenContFract.cfDigit_finEvalInt_zero ha hcond (by omega) le_rfl]; rfl
  · rw [posCFQuot_eq_cfDigit_of_pos (by omega), hfr,
      GenContFract.cfDigit_finEvalInt_zero_eq_zero ha hcond (by omega)]

/-- Worked example (line 349): the infinite continued fraction `[1; 1, 1, ...]` equals the golden
ratio `φ = (1 + √5) / 2`. -/
theorem infEvalInt_goldenRatio :
    GenContFract.infEvalInt 1 (fun _ ↦ 1) = Real.goldenRatio := by
  simpa [GenContFract.infEval_def, Real.goldenRatio] using
    GenContFract.golden_ratio_infEval_witness.2.1

/-- Worked example (line 349): every partial quotient of the golden ratio `φ` equals `1`. -/
theorem posCFQuot_goldenRatio (n : ℕ) : posCFQuot Real.goldenRatio n = 1 := by
  have h1 : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have h2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hflZ : ⌊Real.goldenRatio⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; exact ⟨h1.le, h2⟩
  have hflN : ⌊Real.goldenRatio⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨h1.le, h2⟩
  have hfr : Int.fract Real.goldenRatio = (√5 - 1) / 2 := by
    rw [Int.fract, hflZ, Real.goldenRatio]; push_cast; ring
  cases n with
  | zero => rw [posCFQuot_zero, hflN]
  | succ k =>
    rw [posCFQuot_succ, hfr]
    exact GenContFract.golden_ratio_infEval_witness.2.2.2.2.2 (k + 1) (Nat.succ_pos k)

end PartialQuotientsAndExamples

/-! ### 2. Proposition `prop:reminder_CF` (1): Finiteness Characterizes Rationals -/

section FinitenessIffRat

/-- Proposition `prop:reminder_CF` (1) (stream formulation): the regular continued fraction
`GenContFract.of x` terminates if and only if `x ∈ ℚ`. -/
theorem cf_terminates_iff_rat (x : ℝ) :
    (GenContFract.of x).Terminates ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rw [GenContFract.terminates_iff_rat]
  exact exists_congr fun _ ↦ eq_comm

/-- Proposition `prop:reminder_CF` (1) (partial-quotient formulation): for `x > 0`, the partial
quotients `posCFQuot x (k + 1)` eventually vanish if and only if `x ∈ ℚ`. -/
theorem cfDigit_eventually_zero_iff_rat {x : ℝ} (hx : 0 < x) :
    (∃ N : ℕ, ∀ k ≥ N, posCFQuot x (k + 1) = 0) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  have hflR : ((posCFQuot x 0 : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
    exact_mod_cast posCFQuot_zero_intCast hx.le
  constructor
  · rintro ⟨N, hN⟩
    have hnot_irr : ¬ Irrational (Int.fract x) := fun hirr ↦ by
      have hpos := (GenContFract.irrational_iff_forall_one_le_cfDigit
        ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hirr (N + 1) (Nat.succ_pos N)
      have hz := hN N le_rfl
      rw [posCFQuot_succ] at hz; omega
    obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = Int.fract x := by
      by_contra hnone; exact hnot_irr fun ⟨r, hr⟩ ↦ hnone ⟨r, hr⟩
    refine ⟨(posCFQuot x 0 : ℚ) + r, ?_⟩
    push_cast; rw [hflR, hr]; exact Int.floor_add_fract x
  · rintro ⟨q, hq⟩
    have hnot_irr : ¬ Irrational (Int.fract x) := fun hirr ↦
      hirr ⟨q - (posCFQuot x 0 : ℚ), by push_cast; rw [hq, hflR, Int.fract]⟩
    rcases GenContFract.mem_Ico_cf_trichotomy ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ with
      ⟨_, hall⟩ | ⟨n, _, _, _, htail, _⟩ | ⟨hirr, _, _⟩
    · exact ⟨0, fun k _ ↦ by rw [posCFQuot_succ, hall]⟩
    · exact ⟨n, fun k hk ↦ by rw [posCFQuot_succ]; exact htail (k + 1) (by omega)⟩
    · exact absurd hirr hnot_irr

end FinitenessIffRat

/-! ### 3. Proposition `prop:reminder_CF` (2): Convergence, Error Bounds, and Best Approximations -/

section ConvergentsAndBestApproximations

/-- For every irrational `x : ℝ`, the finite evaluation `[⌊x⌋; a_1, ..., a_n]` coincides with the
`n`-th rational convergent `x.convergent n`. -/
theorem finEvalInt_cfDigit_eq_convergent {x : ℝ} (hirr : Irrational x) (n : ℕ) :
    GenContFract.finEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) n = (x.convergent n : ℝ) := by
  induction n generalizing x with
  | zero => rw [GenContFract.finEvalInt_zero, Real.convergent_zero, Rat.cast_intCast]
  | succ n ih =>
    set y : ℝ := (Int.fract x)⁻¹
    have hy_irr : Irrational y := (hirr.sub_intCast ⌊x⌋).inv
    have ha1 : (GenContFract.cfDigit (Int.fract x) 1 : ℤ) = ⌊y⌋ := by
      rw [GenContFract.cfDigit_succ_cast_int ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ 0,
        Function.iterate_zero_apply, GenContFract.gaussDigit_eq_floor_inv]
    have hshift : GenContFract.finEvalInt ⌊y⌋ (fun i ↦ GenContFract.cfDigit (Int.fract x) (i + 1))
        n = GenContFract.finEvalInt ⌊y⌋ (GenContFract.cfDigit (Int.fract y)) n := by
      rw [GenContFract.finEvalInt_def, GenContFract.finEvalInt_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      rw [← GenContFract.cfDigit_gaussMap, GenContFract.gaussMap_eq_fract_inv]
    rw [GenContFract.finEvalInt_succ_eq, ha1, hshift, ih hy_irr,
      ← Real.convs_eq_convergent x (n + 1), GenContFract.convs_succ, Real.convs_eq_convergent y n,
      one_div]

/-- For `x ≥ 0` irrational, `GenContFract.finEval (posCFQuot x) n` agrees with the `n`-th
convergent `x.convergent n`. -/
theorem finEval_posCFQuot_eq_convergent {x : ℝ} (hx : 0 ≤ x) (hirr : Irrational x) (n : ℕ) :
    GenContFract.finEval (posCFQuot x) n = (x.convergent n : ℝ) := by
  rw [finEval_posCFQuot_eq hx n, finEvalInt_cfDigit_eq_convergent hirr n]

/-- Proposition `prop:reminder_CF` (2): the convergents `(GenContFract.of x).convs n` converge to
`x`. -/
theorem tendsto_convs_of (x : ℝ) :
    Tendsto (fun n ↦ (GenContFract.of x).convs n) atTop (𝓝 x) :=
  GenContFract.of_convergence x

/-- Proposition `prop:reminder_CF` (2): the rational convergents `(x.convergent n : ℝ)` converge to
`x`. -/
theorem tendsto_convergent (x : ℝ) :
    Tendsto (fun n ↦ (x.convergent n : ℝ)) atTop (𝓝 x) := by
  simpa [Real.convs_eq_convergent] using tendsto_convs_of x

/-- Proposition `prop:reminder_CF` (2): for irrational `x`, the finite continued-fraction
evaluations `finEvalInt ⌊x⌋ (cfDigit (Int.fract x)) n` converge to `x`. -/
theorem tendsto_finEvalInt_cfDigit {x : ℝ} (hirr : Irrational x) :
    Tendsto (fun n ↦ GenContFract.finEvalInt ⌊x⌋ (GenContFract.cfDigit (Int.fract x)) n)
      atTop (𝓝 x) := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ GenContFract.cfDigit (Int.fract x) i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp (hirr.sub_intCast ⌊x⌋)
  simpa [GenContFract.infEvalInt_floor_cfDigit_fract_eq hirr] using
    GenContFract.tendsto_finEvalInt ⌊x⌋ ha

/-- Proposition `prop:reminder_CF` (2): for `x > 0` irrational, the finite convergents
`[a_0; a_1, ..., a_n]` formed from `posCFQuot x` converge to `x`. -/
theorem tendsto_finEval_posCFQuot {x : ℝ} (hx : 0 < x) (hirr : Irrational x) :
    Tendsto (fun n ↦ GenContFract.finEval (posCFQuot x) n) atTop (𝓝 x) := by
  simpa [finEval_posCFQuot_eq hx.le] using tendsto_finEvalInt_cfDigit hirr

private lemma inv_mul_den_convergent_le_inv_sq (x : ℝ) (n : ℕ) :
    1 / ((x.convergent n).den * (x.convergent (n + 1)).den : ℝ) ≤
      1 / ((x.convergent n).den : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < (x.convergent n).den := Nat.cast_pos.mpr (x.convergent n).pos
  have hmono : ((x.convergent n).den : ℝ) ≤ (x.convergent (n + 1)).den := by
    exact_mod_cast Real.monotone_den_convergent x n.le_succ
  rw [sq]
  exact one_div_le_one_div_of_le (mul_pos hq hq) (mul_le_mul_of_nonneg_left hmono hq.le)

/-- Proposition `prop:reminder_CF` (2) (Dirichlet error estimate):
`|x - p_n / q_n| ≤ 1 / (q_n * q_{n+1})`. -/
theorem abs_sub_convergent_le_inv_mul (x : ℝ) (n : ℕ) :
    |x - (x.convergent n : ℝ)| ≤
      1 / ((x.convergent n).den * (x.convergent (n + 1)).den) :=
  Real.abs_sub_convergent_le x n

/-- Proposition `prop:reminder_CF` (2) (Dirichlet quadratic error estimate):
`|x - p_n / q_n| ≤ 1 / q_n ^ 2`. -/
theorem abs_sub_convergent_le_inv_sq (x : ℝ) (n : ℕ) :
    |x - (x.convergent n : ℝ)| ≤ 1 / ((x.convergent n).den : ℝ) ^ 2 :=
  (abs_sub_convergent_le_inv_mul x n).trans (inv_mul_den_convergent_le_inv_sq x n)

/-- Strict Dirichlet error estimate for irrational `x`:
`|x - p_n / q_n| < 1 / (q_n * q_{n+1})`. -/
theorem abs_sub_convergent_lt_inv_mul {x : ℝ} (hirr : Irrational x) (n : ℕ) :
    |x - (x.convergent n : ℝ)| <
      1 / ((x.convergent n).den * (x.convergent (n + 1)).den) := by
  have hq : (0 : ℝ) < (x.convergent n).den := Nat.cast_pos.mpr (x.convergent n).pos
  have hq1 : (0 : ℝ) < (x.convergent (n + 1)).den := Nat.cast_pos.mpr (x.convergent (n + 1)).pos
  have hid := Real.den_convergent_mul_abs_err_add_eq_one (hirr.not_of_terminatedAt n)
  have herr1_pos : 0 < |((x.convergent (n + 1)).den : ℝ) * x - (x.convergent (n + 1)).num| :=
    abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hirr ⟨x.convergent (n + 1), by
      rw [Rat.cast_def, div_eq_iff hq1.ne']; linarith⟩)
  have hlt1 : ((x.convergent (n + 1)).den : ℝ) *
      |((x.convergent n).den : ℝ) * x - (x.convergent n).num| < 1 := by nlinarith
  have hlin : |x - (x.convergent n : ℝ)| =
      |((x.convergent n).den : ℝ) * x - (x.convergent n).num| / (x.convergent n).den := by
    rw [show x - (x.convergent n : ℝ) =
        (((x.convergent n).den : ℝ) * x - (x.convergent n).num) / (x.convergent n).den by
          rw [Rat.cast_def]; field_simp [hq.ne'],
      abs_div, abs_of_pos hq]
  rw [hlin, lt_div_iff₀ (mul_pos hq hq1)]
  calc |((x.convergent n).den : ℝ) * x - (x.convergent n).num| / (x.convergent n).den *
        ((x.convergent n).den * (x.convergent (n + 1)).den)
      = ((x.convergent (n + 1)).den : ℝ) *
          |((x.convergent n).den : ℝ) * x - (x.convergent n).num| := by field_simp [hq.ne']
    _ < 1 := hlt1

/-- Strict quadratic Dirichlet error estimate for irrational `x`:
`|x - p_n / q_n| < 1 / q_n ^ 2`. -/
theorem abs_sub_convergent_lt_inv_sq {x : ℝ} (hirr : Irrational x) (n : ℕ) :
    |x - (x.convergent n : ℝ)| < 1 / ((x.convergent n).den : ℝ) ^ 2 :=
  (abs_sub_convergent_lt_inv_mul hirr n).trans_le (inv_mul_den_convergent_le_inv_sq x n)

/-- Proposition `prop:reminder_CF` (2) (best approximation of the second kind): for irrational `x`
and `k ≥ 1`, the `k`-th convergent `p_k / q_k = x.convergent k` is a best approximation of the
second kind to `x`. -/
theorem convergent_isBestApproxSecondKind {x : ℝ} (hirr : Irrational x) {k : ℕ} (hk : 1 ≤ k) :
    Real.IsBestApproxSecondKind x (x.convergent k).num (x.convergent k).den :=
  hirr.isBestApproxSecondKind_convergent_of_one_le hk

/-- Proposition `prop:reminder_CF` (2) (best approximation of the first kind, predicate form): for
irrational `x` and `k ≥ 1`, `x.convergent k` is a best approximation of the first kind to `x`. -/
theorem convergent_isBestApproxFirstKind {x : ℝ} (hirr : Irrational x) {k : ℕ} (hk : 1 ≤ k) :
    Real.IsBestApproxFirstKind x (x.convergent k).num (x.convergent k).den :=
  (convergent_isBestApproxSecondKind hirr hk).isBestApproxFirstKind

/-- Proposition `prop:reminder_CF` (2) (best approximation of the first kind, explicit inequality):
for irrational `x` and `k ≥ 1`, no distinct rational `p / q` with `1 ≤ q ≤ q_k` lies as close to
`x` as `p_k / q_k = x.convergent k`. -/
theorem convergent_bestApprox_firstKind {x : ℝ} (hirr : Irrational x) {k : ℕ} (hk : 1 ≤ k)
    {p : ℤ} {q : ℕ} (hq1 : 1 ≤ q) (hqk : q ≤ (x.convergent k).den)
    (hne : (p : ℝ) / q ≠ (x.convergent k : ℝ)) :
    |x - (x.convergent k : ℝ)| < |x - (p : ℝ) / q| := by
  have hfirst := convergent_isBestApproxFirstKind hirr hk
  have hneQ : (p : ℚ) / q ≠ ((x.convergent k).num : ℚ) / (x.convergent k).den := fun heq ↦ by
    apply hne
    have hcast := congrArg (Rat.cast (K := ℝ)) heq
    push_cast at hcast
    rwa [← Rat.cast_def] at hcast
  simpa [Rat.cast_def] using hfirst.2 p q hq1 hqk hneQ

end ConvergentsAndBestApproximations

/-! ### 4. Proposition `prop:reminder_CF` (3): Bijection `ℝ_{>0} \ ℚ ≃ ℕ × (ℕ → ℕ+)` -/

section PositiveIrrationalBijection

private lemma cfDigit_fract_pos {x : ℝ} (hirr : Irrational x) (k : ℕ) :
    0 < GenContFract.cfDigit (Int.fract x) (k + 1) :=
  (GenContFract.irrational_iff_forall_one_le_cfDigit
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp (hirr.sub_intCast ⌊x⌋) (k + 1) (Nat.succ_pos k)

private lemma one_le_pnatTail (a : ℕ → ℕ+) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ (if i = 0 then 0 else (a (i - 1) : ℕ)) := by
  have hne : i ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact (a (i - 1)).pos

/-- Proposition `prop:reminder_CF` (3): explicit bijection between positive irrational real numbers
`ℝ_{>0} \ ℚ` and continued-fraction partial-quotient sequences `ℕ × (ℕ → ℕ+)`. -/
noncomputable def posIrratCFEquiv : {x : ℝ // 0 < x ∧ Irrational x} ≃ ℕ × (ℕ → ℕ+) where
  toFun x := (⌊x.1⌋₊, fun k ↦ ⟨GenContFract.cfDigit (Int.fract x.1) (k + 1),
    cfDigit_fract_pos x.2.2 k⟩)
  invFun p :=
    let b : ℕ → ℕ := fun k ↦ if k = 0 then 0 else (p.2 (k - 1) : ℕ)
    have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun _ hi ↦ one_le_pnatTail p.2 hi
    ⟨GenContFract.infEvalInt (p.1 : ℤ) b,
      by
        rw [GenContFract.infEvalInt_eq_add (p.1 : ℤ) hb, Int.cast_natCast]
        linarith [GenContFract.infEvalInt_zero_pos hb, Nat.cast_nonneg (α := ℝ) p.1],
      GenContFract.irrational_infEvalInt (p.1 : ℤ) hb⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    simp only [PNat.mk_coe]
    have hseq : (fun k : ℕ ↦ if k = 0 then 0 else GenContFract.cfDigit (Int.fract x.1)
        (k - 1 + 1)) = GenContFract.cfDigit (Int.fract x.1) := by
      funext k; cases k <;> simp
    rw [hseq, Int.natCast_floor_eq_floor x.2.1.le,
      GenContFract.infEvalInt_floor_cfDigit_fract_eq x.2.2]
  right_inv p := by
    rcases p with ⟨a₀, a⟩
    let b : ℕ → ℕ := fun k ↦ if k = 0 then 0 else (a (k - 1) : ℕ)
    have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun _ hi ↦ one_le_pnatTail a hi
    set r : ℝ := GenContFract.infEvalInt 0 b
    have hr0 : 0 < r := GenContFract.infEvalInt_zero_pos hb
    have hr1 : r < 1 := GenContFract.infEvalInt_zero_lt_one hb
    have hval : GenContFract.infEvalInt (a₀ : ℤ) b = (a₀ : ℝ) + r := by
      simpa [r] using GenContFract.infEvalInt_eq_add (a₀ : ℤ) hb
    have hflN : ⌊GenContFract.infEvalInt (a₀ : ℤ) b⌋₊ = a₀ := by
      rw [hval, Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩
    have hflZ : ⌊GenContFract.infEvalInt (a₀ : ℤ) b⌋ = (a₀ : ℤ) := by
      rw [hval, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract (GenContFract.infEvalInt (a₀ : ℤ) b) = r := by
      rw [Int.fract, hflZ, hval]; push_cast; ring
    refine Prod.ext hflN (funext fun k ↦ Subtype.ext ?_)
    dsimp only
    rw [hfr, GenContFract.cfDigit_infEvalInt_zero hb (Nat.succ_pos k)]
    rfl

/-- First coordinate of `posIrratCFEquiv x` is `⌊x.1⌋₊`. -/
@[simp]
theorem posIrratCFEquiv_apply_fst (x : {x : ℝ // 0 < x ∧ Irrational x}) :
    (posIrratCFEquiv x).1 = ⌊x.1⌋₊ := by rfl

/-- Second coordinate of `posIrratCFEquiv x` at index `k` has value
`GenContFract.cfDigit (Int.fract x.1) (k + 1)`. -/
@[simp]
theorem posIrratCFEquiv_apply_snd (x : {x : ℝ // 0 < x ∧ Irrational x}) (k : ℕ) :
    ((posIrratCFEquiv x).2 k : ℕ) = GenContFract.cfDigit (Int.fract x.1) (k + 1) := by rfl

/-- Underlying real value of `posIrratCFEquiv.symm p`. -/
@[simp]
theorem posIrratCFEquiv_symm_apply (p : ℕ × (ℕ → ℕ+)) :
    (posIrratCFEquiv.symm p : ℝ) =
      GenContFract.infEvalInt (p.1 : ℤ) (fun k ↦ if k = 0 then 0 else (p.2 (k - 1) : ℕ)) := by rfl

/-- Expresses the first coordinate of `posIrratCFEquiv x` via `posCFQuot`. -/
theorem posIrratCFEquiv_apply_fst_eq_posCFQuot (x : {x : ℝ // 0 < x ∧ Irrational x}) :
    (posIrratCFEquiv x).1 = posCFQuot x.1 0 := by rfl

/-- Expresses the second coordinate of `posIrratCFEquiv x` via `posCFQuot`. -/
theorem posIrratCFEquiv_apply_snd_eq_posCFQuot (x : {x : ℝ // 0 < x ∧ Irrational x}) (k : ℕ) :
    ((posIrratCFEquiv x).2 k : ℕ) = posCFQuot x.1 (k + 1) := by rfl

end PositiveIrrationalBijection

/-! ### 5. Proposition `prop:reminder_CF` (4): Lagrange's Theorem -/

section LagrangeTheorem

private lemma infEvalInt_congr_pos {a₀ : ℤ} {a b : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = b i) :
    GenContFract.infEvalInt a₀ a = GenContFract.infEvalInt a₀ b := by
  have hfin : GenContFract.finEvalInt a₀ a = GenContFract.finEvalInt a₀ b := funext fun n ↦ by
    rw [GenContFract.finEvalInt_def, GenContFract.finEvalInt_def]
    congr 1
    exact List.map_congr_left fun i _ ↦ h (i + 1) (Nat.succ_pos i)
  rw [GenContFract.infEvalInt_def, GenContFract.infEvalInt_def, hfin]

/-- Purely periodic infinite regular continued fractions `[0; b_1, b_2, ...]` with positive period
`m` evaluate to quadratic irrationals. -/
theorem isQuadraticIrrational_infEvalInt_zero_of_purelyPeriodic {b : ℕ → ℕ}
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) {m : ℕ} (hm : 0 < m)
    (hper : ∀ i, 1 ≤ i → b (i + m) = b i) :
    Real.IsQuadraticIrrational (GenContFract.infEvalInt 0 b) := by
  set y : ℝ := GenContFract.infEvalInt 0 b
  have hy_pos : 0 < y := GenContFract.infEvalInt_zero_pos hb
  have hshift : GenContFract.infEvalInt 0 (fun i ↦ b (m + i)) = y :=
    infEvalInt_congr_pos fun i hi ↦ by rw [Nat.add_comm]; exact hper i hi
  have hmob := GenContFract.infEvalInt_eq_mobius_tail 0 hb hm
  rw [hshift] at hmob
  set pm : ℤ := GenContFract.cfNumSeqInt 0 b m
  set pm1 : ℤ := GenContFract.cfNumSeqInt 0 b (m - 1)
  set qm : ℕ := GenContFract.cfDenSeq b m
  set qm1 : ℕ := GenContFract.cfDenSeq b (m - 1)
  have hqm_pos : (0 : ℝ) < qm :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hb j hj)
  have hqm1_pos : 0 < qm1 := GenContFract.cfDenSeq_pos fun j hj _ ↦ hb j hj
  have hden_pos : (0 : ℝ) < (qm : ℝ) + y * qm1 := by positivity
  have hmul : y * ((qm : ℝ) + y * qm1) = (pm : ℝ) + y * pm1 := by
    have h := congrArg (· * ((qm : ℝ) + y * qm1)) hmob
    simpa [div_mul_cancel₀ _ hden_pos.ne'] using h
  refine ⟨GenContFract.irrational_infEvalInt 0 hb,
    (qm1 : ℤ), (qm : ℤ) - pm1, -pm, by exact_mod_cast hqm1_pos.ne', ?_⟩
  push_cast; linear_combination hmul

private lemma isQuadraticIrrational_infEvalInt_zero_of_eventuallyPeriodic :
    ∀ (s : ℕ) {a : ℕ → ℕ}, (∀ i, 1 ≤ i → 1 ≤ a i) →
      (∃ m : ℕ, 0 < m ∧ ∀ k ≥ s, a (k + m + 1) = a (k + 1)) →
      Real.IsQuadraticIrrational (GenContFract.infEvalInt 0 a)
  | 0, a, ha, ⟨m, hm, hper⟩ =>
    isQuadraticIrrational_infEvalInt_zero_of_purelyPeriodic ha hm fun i hi ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hper k (Nat.zero_le k)
  | s + 1, a, ha, ⟨m, hm, hper⟩ => by
    let a' : ℕ → ℕ := fun i ↦ a (i + 1)
    have ha' : ∀ i, 1 ≤ i → 1 ≤ a' i := fun i hi ↦ ha (i + 1) (by omega)
    have hq' : Real.IsQuadraticIrrational (GenContFract.infEvalInt 0 a') :=
      isQuadraticIrrational_infEvalInt_zero_of_eventuallyPeriodic s ha'
        ⟨m, hm, fun k hk ↦ by
          dsimp only [a']
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using hper (k + 1) (by omega)⟩
    have hstep : GenContFract.infEvalInt 0 a =
        (GenContFract.infEvalInt 0 a' + ((a 1 : ℤ) : ℝ))⁻¹ := by
      rw [GenContFract.infEvalInt_zero_eq_gaussBranch ha, GenContFract.gaussBranch_eq_inv,
        Int.cast_natCast, add_comm]
    rw [hstep]
    exact (hq'.add_intCast (a 1 : ℤ)).inv

/-- Every eventually periodic infinite regular continued fraction `[a₀; a_1, a_2, ...]` with
positive partial quotients evaluates to a quadratic irrational. -/
theorem isQuadraticIrrational_infEvalInt_of_eventuallyPeriodic (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {s m : ℕ} (hm : 0 < m)
    (hper : ∀ k ≥ s, a (k + m + 1) = a (k + 1)) :
    Real.IsQuadraticIrrational (GenContFract.infEvalInt a₀ a) := by
  rw [GenContFract.infEvalInt_eq_add a₀ ha, add_comm]
  exact (isQuadraticIrrational_infEvalInt_zero_of_eventuallyPeriodic s ha ⟨m, hm, hper⟩).add_intCast
    a₀

/-- Proposition `prop:reminder_CF` (4) (**Lagrange's theorem**): a positive irrational real number
`x` is a quadratic irrational if and only if its continued-fraction partial-quotient sequence is
eventually periodic. -/
theorem lagrange_theorem {x : ℝ} (hx : 0 < x) (hirr : Irrational x) :
    Real.IsQuadraticIrrational x ↔
      ∃ s m : ℕ, 0 < m ∧ ∀ k ≥ s, posCFQuot x (k + m + 1) = posCFQuot x (k + 1) := by
  constructor
  · intro hquad
    obtain ⟨s, m, hm, -, hper⟩ := hquad.exists_eventuallyPeriodic_cfDigit
    exact ⟨s, m, hm, fun k hk ↦ by simpa [posCFQuot_succ] using hper k hk⟩
  · rintro ⟨s, m, hm, hper⟩
    have ha : ∀ i, 1 ≤ i → 1 ≤ posCFQuot x i := fun _ hi ↦
      one_le_posCFQuot_of_irrational hirr hi
    have hquad := isQuadraticIrrational_infEvalInt_of_eventuallyPeriodic (posCFQuot x 0 : ℤ)
      ha hm hper
    rwa [← GenContFract.infEval_def, infEval_posCFQuot_eq hx.le hirr] at hquad

/-- Non-vacuity witness for Lagrange's theorem: the golden ratio `φ = [1; 1, 1, ...]` is a
quadratic irrational. -/
theorem isQuadraticIrrational_goldenRatio : Real.IsQuadraticIrrational Real.goldenRatio := by
  rw [lagrange_theorem Real.goldenRatio_pos Real.goldenRatio_irrational]
  exact ⟨0, 1, Nat.zero_lt_one, fun k _ ↦ by
    rw [posCFQuot_goldenRatio, posCFQuot_goldenRatio]⟩

end LagrangeTheorem

end Papers.arxiv_2603_07816
