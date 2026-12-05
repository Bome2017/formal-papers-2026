module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Approximating Pi (and
   other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy",
   arXiv:2609.25098 (v1), https://arxiv.org/abs/2609.25098v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.Harmonic.OddZetaBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified 21-Digit Rational Bounds on Zeta(3) and Euler's Constant

Unconditional 21-decimal-digit rational enclosures for `(riemannZeta 3).re` and
`Real.eulerMascheroniConstant` under standard Lean axioms, supporting the PSLQ error bounds
in `Papers.arxiv_2609_25098.PSLQApprox`.

## Main declarations

* `Papers.arxiv_2609_25098.zeta3_re_gt_d21`, `Papers.arxiv_2609_25098.zeta3_re_lt_d21`:
  certified 21-decimal-digit bounds on `(riemannZeta 3).re`.
* `Papers.arxiv_2609_25098.eulerMascheroniConstant_gt_d21`,
  `Papers.arxiv_2609_25098.eulerMascheroniConstant_lt_d21`: certified 21-decimal-digit bounds on
  `Real.eulerMascheroniConstant`.

## Source correspondence

* `reddy.tex`, lines 166–177 (`Zeta(3)` and `gamma` values used in
  `BestRadF(Zeta(3), gamma, 10)` and `BestRadF(Zeta(3), gamma, 20)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25098

/-- Certified 21-decimal-digit lower bound on `(riemannZeta 3).re`. -/
theorem zeta3_re_gt_d21 :
    (1202056903159594285399 : ℝ) / 10 ^ 21 < (riemannZeta 3).re := by
  have h23 : 2 ≤ 3 := by decide
  have htail := Harmonic.le_oddZetaTail_three (N := 30) (by decide)
  have hsum : Harmonic.oddZeta 3 =
      (∑ k ∈ Finset.range 30, 1 / (2 * (k : ℝ) + 1) ^ 3) + Harmonic.oddZetaTail 3 30 :=
    Harmonic.oddZeta_eq_sum_range_add_oddZetaTail h23 30
  have hdef : Harmonic.oddZeta 3 = (1 - 1 / (2 : ℝ) ^ 3) * (riemannZeta 3).re :=
    Harmonic.oddZeta_def 3
  have hnum : (1202056903159594285399 : ℝ) / 10 ^ 21 * (1 - 1 / (2 : ℝ) ^ 3) <
      (∑ k ∈ Finset.range 30, 1 / (2 * (k : ℝ) + 1) ^ 3) +
        (1 / 4 / (2 * (30 : ℝ)) ^ 2 - 1 / 4 / (2 * (30 : ℝ)) ^ 4 +
          7 / 12 / (2 * (30 : ℝ)) ^ 6 - 31 / 12 / (2 * (30 : ℝ)) ^ 8 +
          381 / 20 / (2 * (30 : ℝ)) ^ 10 - 2555 / 12 / (2 * (30 : ℝ)) ^ 12) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Certified 21-decimal-digit upper bound on `(riemannZeta 3).re`. -/
theorem zeta3_re_lt_d21 :
    (riemannZeta 3).re < (1202056903159594285400 : ℝ) / 10 ^ 21 := by
  have h23 : 2 ≤ 3 := by decide
  have htail := Harmonic.oddZetaTail_three_le (N := 30) (by decide)
  have hsum : Harmonic.oddZeta 3 =
      (∑ k ∈ Finset.range 30, 1 / (2 * (k : ℝ) + 1) ^ 3) + Harmonic.oddZetaTail 3 30 :=
    Harmonic.oddZeta_eq_sum_range_add_oddZetaTail h23 30
  have hdef : Harmonic.oddZeta 3 = (1 - 1 / (2 : ℝ) ^ 3) * (riemannZeta 3).re :=
    Harmonic.oddZeta_def 3
  have hnum : (∑ k ∈ Finset.range 30, 1 / (2 * (k : ℝ) + 1) ^ 3) +
      (1 / 4 / (2 * (30 : ℝ)) ^ 2 - 1 / 4 / (2 * (30 : ℝ)) ^ 4 +
        7 / 12 / (2 * (30 : ℝ)) ^ 6 - 31 / 12 / (2 * (30 : ℝ)) ^ 8 +
        381 / 20 / (2 * (30 : ℝ)) ^ 10 - 2555 / 12 / (2 * (30 : ℝ)) ^ 12 +
        1414477 / 420 / (2 * (30 : ℝ)) ^ 14) <
      (1202056903159594285400 : ℝ) / 10 ^ 21 * (1 - 1 / (2 : ℝ) ^ 3) := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem harmonic_hundred_eq :
    (harmonic 100 : ℝ) =
      (14466636279520351160221518043104131447711 : ℝ) /
        2788815009188499086581352357412492142272 := by
  have hsum : (harmonic 100 : ℝ) = ∑ i ∈ Finset.range 100, ((i + 1 : ℝ))⁻¹ := by
    simp [harmonic]
  rw [hsum]
  norm_num [Finset.sum_range_succ]

private theorem log_bounds_of_exp_taylor {y lo hi : ℝ} {n : ℕ}
    (hy : 0 < y) (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ 1) (hn : 0 < n)
    (hlo : (∑ i ∈ Finset.range n, lo ^ i / (i.factorial : ℝ)) +
      lo ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) < y)
    (hhi : y < ∑ i ∈ Finset.range n, hi ^ i / (i.factorial : ℝ)) :
    lo < Real.log y ∧ Real.log y < hi := by
  refine ⟨(Real.lt_log_iff_exp_lt hy).mpr ?_, (Real.log_lt_iff_lt_exp hy).mpr ?_⟩
  · exact lt_of_le_of_lt (Real.exp_bound' hlo0 (le_trans hlohi hhi1) hn) hlo
  · exact lt_of_lt_of_le hhi (Real.sum_le_exp_of_nonneg (le_trans hlo0 hlohi) n)

private theorem log_four_thirds_bounds :
    (287682072451780927439219 : ℝ) / 10 ^ 24 < Real.log (4 / 3) ∧
      Real.log (4 / 3) < (287682072451780927439220 : ℝ) / 10 ^ 24 :=
  log_bounds_of_exp_taylor (n := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem log_nine_eighths_bounds :
    (117783035656383454538794 : ℝ) / 10 ^ 24 < Real.log (9 / 8) ∧
      Real.log (9 / 8) < (117783035656383454538795 : ℝ) / 10 ^ 24 :=
  log_bounds_of_exp_taylor (n := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem log_two_five_six_div_bounds :
    (241872536420486724272539 : ℝ) / 10 ^ 24 < Real.log (256 / 201) ∧
      Real.log (256 / 201) < (241872536420486724272540 : ℝ) / 10 ^ 24 :=
  log_bounds_of_exp_taylor (n := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem log_two_hundred_one_half_bounds :
    (461015772749913044164808 : ℝ) / 10 ^ 23 < Real.log (201 / 2) ∧
      Real.log (201 / 2) < (461015772749913044164811 : ℝ) / 10 ^ 23 := by
  have h2 : (2 : ℝ) = (4 / 3) ^ 2 * (9 / 8) := by norm_num
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h201 : (201 / 2 : ℝ) = 2 ^ 7 / (256 / 201) := by norm_num
  have hlog201 : Real.log (201 / 2) = 7 * Real.log 2 - Real.log (256 / 201) := by
    rw [h201, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  obtain ⟨h43_lo, h43_hi⟩ := log_four_thirds_bounds
  obtain ⟨h98_lo, h98_hi⟩ := log_nine_eighths_bounds
  obtain ⟨h256_lo, h256_hi⟩ := log_two_five_six_div_bounds
  norm_num at h43_lo h43_hi h98_lo h98_hi h256_lo h256_hi
  rw [hlog201, hlog2]
  constructor <;> { norm_num; linarith }

private theorem poly9_le_log_div_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤
      Real.log (1 + u) - Real.log (1 - u) := by
  let f : ℝ → ℝ := fun x ↦
    Real.log (1 + x) - Real.log (1 - x) -
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
    refine ((Real.continuousOn_log.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn
      fun x hx ↦ ?_).sub (Real.continuousOn_log.comp
        (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn fun x hx ↦ ?_)).sub ?_
    · have h0 : (0 : ℝ) ≤ x := hx.1
      have hpos : 0 < 1 + x := by linarith
      exact ne_of_gt hpos
    · have h1 : x ≤ 1 / 2 := hx.2
      have hpos : 0 < 1 - x := by linarith
      exact ne_of_gt hpos
    · fun_prop
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 (1 / 2))) := by
    rw [interior_Icc]
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    refine (((differentiableAt_id.const_add 1).log hx1).sub
      ((differentiableAt_id.const_sub 1).log hx2)).sub ?_ |>.differentiableWithinAt
    fun_prop
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont hf_diff fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log hx2
    have hd3 : HasDerivAt (fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8)) x := by
      have hp := (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).add ((hasDerivAt_pow 7 x).div_const 7)).add
        ((hasDerivAt_pow 9 x).div_const 9)).const_mul 2
      refine hp.congr_deriv ?_
      dsimp
      ring
    have hdf : deriv f x = (1 + x)⁻¹ - (-1 / (1 - x)) -
        2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) := ((hd1.sub hd2).sub hd3).deriv
    rw [hdf]
    have hpos1 : 0 < 1 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 - x := by linarith [hx.2]
    have hnn : 0 ≤ 2 * x ^ 10 / ((1 + x) * (1 - x)) := by positivity
    have hid : (1 + x)⁻¹ - (-1 / (1 - x)) - 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) =
        2 * x ^ 10 / ((1 + x) * (1 - x)) := by
      field_simp [hx1, hx2]
      ring
    linarith
  have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp only [f] at hle
  norm_num at hle
  linarith

private theorem log_div_sub_le_poly11 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.log (1 + u) - Real.log (1 - u) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) + 8 / 33 * u ^ 11 := by
  let g : ℝ → ℝ := fun x ↦
    (Real.log (1 + x) - Real.log (1 - x)) -
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9) - 8 / 33 * x ^ 11
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ((Real.continuousOn_log.comp
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn fun x hx ↦ ?_).sub
      (Real.continuousOn_log.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn
        fun x hx ↦ ?_)) (by fun_prop)) (by fun_prop)
    · have h0 : (0 : ℝ) ≤ x := hx.1
      have hpos : 0 < 1 + x := by linarith
      exact ne_of_gt hpos
    · have h1 : x ≤ 1 / 2 := hx.2
      have hpos : 0 < 1 - x := by linarith
      exact ne_of_gt hpos
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 (1 / 2))) := by
    rw [interior_Icc]
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub (DifferentiableAt.sub
      (((differentiableAt_id.const_add 1).log hx1).sub
        ((differentiableAt_id.const_sub 1).log hx2)) ?_) ?_) <;> fun_prop
  have hg_anti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hg_cont hg_diff fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log hx2
    have hd3 : HasDerivAt
        (fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9))
        (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8)) x := by
      have hp := (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).add ((hasDerivAt_pow 7 x).div_const 7)).add
        ((hasDerivAt_pow 9 x).div_const 9)).const_mul 2
      refine hp.congr_deriv ?_
      dsimp
      ring
    have hd4 : HasDerivAt (fun t : ℝ ↦ 8 / 33 * t ^ 11) (8 / 3 * x ^ 10) x := by
      have hp := (hasDerivAt_pow 11 x).const_mul (8 / 33)
      refine hp.congr_deriv ?_
      dsimp
      ring
    have hdg : deriv g x =
        ((1 + x)⁻¹ - (-1 / (1 - x))) - 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) -
          8 / 3 * x ^ 10 := (((hd1.sub hd2).sub hd3).sub hd4).deriv
    rw [hdg]
    have hpos1 : 0 < 1 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 - x := by linarith [hx.2]
    have hfac : 4 * x ^ 2 - 1 ≤ 0 := by nlinarith [hx.1, hx.2]
    have hnum : 2 * x ^ 10 * (4 * x ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
    have hdiv_nonpos : 2 * x ^ 10 * (4 * x ^ 2 - 1) / (3 * ((1 + x) * (1 - x))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    have hid : ((1 + x)⁻¹ - (-1 / (1 - x))) - 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8) -
        8 / 3 * x ^ 10 = 2 * x ^ 10 * (4 * x ^ 2 - 1) / (3 * ((1 + x) * (1 - x))) := by
      field_simp [hx1, hx2]
      ring
    rw [hid]
    exact hdiv_nonpos
  have hle := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp only [g] at hle
  norm_num at hle
  linarith

private noncomputable def deTempleTailLo (k : ℕ) : ℝ :=
  let u : ℝ := 1 / ((k : ℝ) + 1 / 2)
  1 / 24 * u ^ 2 - 7 / 960 * u ^ 4 + 31 / 8064 * u ^ 6 - 127 / 30720 * u ^ 8

private noncomputable def deTempleTailHi (k : ℕ) : ℝ :=
  let u : ℝ := 1 / ((k : ℝ) + 1 / 2)
  deTempleTailLo k + 1 / 132 * u ^ 10

private theorem deTemple_step_bounds {k : ℕ} (hk : 100 ≤ k) :
    deTempleTailLo k - deTempleTailLo (k + 1) ≤
        Real.deTempleSeq k - Real.deTempleSeq (k + 1) ∧
      Real.deTempleSeq k - Real.deTempleSeq (k + 1) ≤
        deTempleTailHi k - deTempleTailHi (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hdiff : Real.deTempleSeq (100 + m) - Real.deTempleSeq (100 + m + 1) =
      Real.log (1 + 1 / (2 * ((m : ℝ) + 101))) -
        Real.log (1 - 1 / (2 * ((m : ℝ) + 101))) - 1 / ((m : ℝ) + 101) := by
    rw [Real.deTempleSeq_apply, Real.deTempleSeq_apply, harmonic_succ]
    push_cast
    have hpos1 : (0 : ℝ) < 1 + 1 / (2 * ((m : ℝ) + 101)) := by positivity
    have hpos2 : (0 : ℝ) < 1 - 1 / (2 * ((m : ℝ) + 101)) := by
      have : 1 / (2 * ((m : ℝ) + 101)) ≤ 1 / 202 := by gcongr; linarith
      linarith
    have hden1 : (1 - 1 / (2 * ((m : ℝ) + 101))) ≠ 0 := ne_of_gt hpos2
    have hden2 : ((m : ℝ) + 100 + 1 / 2) ≠ 0 := by positivity
    have hdiv : (1 + 1 / (2 * ((m : ℝ) + 101))) / (1 - 1 / (2 * ((m : ℝ) + 101))) =
        ((m : ℝ) + 100 + 1 + 1 / 2) / ((m : ℝ) + 100 + 1 / 2) := by
      rw [div_eq_div_iff hden1 hden2]
      field_simp
      ring
    rw [← Real.log_div (ne_of_gt hpos1) hden1, hdiv,
      Real.log_div (by positivity) (by positivity)]
    ring
  set u : ℝ := 1 / (2 * ((m : ℝ) + 101))
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    dsimp [u]
    have : (2 : ℝ) ≤ 2 * ((m : ℝ) + 101) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hlog_lo := poly9_le_log_div_sub hu0 hu1
  have hlog_hi := log_div_sub_le_poly11 hu0 hu1
  have hpoly_lo :
      deTempleTailLo (100 + m) - deTempleTailLo (100 + m + 1) + 1 / ((m : ℝ) + 101) ≤
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) := by
    dsimp [deTempleTailLo, u]
    push_cast
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity
  have hpoly_hi :
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) + 8 / 33 * u ^ 11 ≤
        deTempleTailHi (100 + m) - deTempleTailHi (100 + m + 1) + 1 / ((m : ℝ) + 101) := by
    dsimp [deTempleTailHi, deTempleTailLo, u]
    push_cast
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity
  rw [hdiff]
  exact ⟨by linarith, by linarith⟩

private theorem tendsto_deTempleTailLo :
    Filter.Tendsto (fun m : ℕ ↦ deTempleTailLo (m + 100)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / (((m + 100 : ℕ) : ℝ) + 1 / 2))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 100))
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦
        ((24 : ℝ)⁻¹ * (1 / (((m + 100 : ℕ) : ℝ) + 1 / 2)) ^ 2 -
            (7 / 960 : ℝ) * (1 / (((m + 100 : ℕ) : ℝ) + 1 / 2)) ^ 4) +
          ((31 / 8064 : ℝ) * (1 / (((m + 100 : ℕ) : ℝ) + 1 / 2)) ^ 6 -
            (127 / 30720 : ℝ) * (1 / (((m + 100 : ℕ) : ℝ) + 1 / 2)) ^ 8))
      Filter.atTop (nhds 0) := by
    simpa using (((hinv.pow 2).const_mul ((24 : ℝ)⁻¹)).sub
      ((hinv.pow 4).const_mul (7 / 960))).add
      (((hinv.pow 6).const_mul (31 / 8064)).sub ((hinv.pow 8).const_mul (127 / 30720)))
  refine hlim.congr fun m ↦ ?_
  dsimp [deTempleTailLo]
  ring

private theorem tendsto_deTempleTailHi :
    Filter.Tendsto (fun m : ℕ ↦ deTempleTailHi (m + 100)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / (((m + 100 : ℕ) : ℝ) + 1 / 2))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 100))
  simpa [deTempleTailHi] using tendsto_deTempleTailLo.add ((hinv.pow 10).const_mul ((132 : ℝ)⁻¹))

private theorem deTempleSeq_hundred_sub_gamma_bounds :
    deTempleTailLo 100 ≤ Real.deTempleSeq 100 - Real.eulerMascheroniConstant ∧
      Real.deTempleSeq 100 - Real.eulerMascheroniConstant ≤ deTempleTailHi 100 := by
  have h_fin : ∀ m : ℕ,
      deTempleTailLo 100 - deTempleTailLo (m + 100) ≤
          Real.deTempleSeq 100 - Real.deTempleSeq (m + 100) ∧
        Real.deTempleSeq 100 - Real.deTempleSeq (m + 100) ≤
          deTempleTailHi 100 - deTempleTailHi (m + 100) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hstep_lo, hstep_hi⟩ := deTemple_step_bounds (k := m + 100) (by omega)
      have hadd : m + 1 + 100 = m + 100 + 1 := by omega
      rw [hadd]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hseq : Filter.Tendsto (fun m : ℕ ↦ Real.deTempleSeq (m + 100))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_deTempleSeq.comp (Filter.tendsto_add_atTop_nat 100)
  have hlim_lo : Filter.Tendsto
      (fun m : ℕ ↦ deTempleTailLo 100 - deTempleTailLo (m + 100))
      Filter.atTop (nhds (deTempleTailLo 100)) := by
    simpa using tendsto_const_nhds.sub tendsto_deTempleTailLo
  have hlim_hi : Filter.Tendsto
      (fun m : ℕ ↦ deTempleTailHi 100 - deTempleTailHi (m + 100))
      Filter.atTop (nhds (deTempleTailHi 100)) := by
    simpa using tendsto_const_nhds.sub tendsto_deTempleTailHi
  have hlim_seq : Filter.Tendsto
      (fun m : ℕ ↦ Real.deTempleSeq 100 - Real.deTempleSeq (m + 100))
      Filter.atTop (nhds (Real.deTempleSeq 100 - Real.eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub hseq
  exact ⟨le_of_tendsto_of_tendsto' hlim_lo hlim_seq fun m ↦ (h_fin m).1,
    le_of_tendsto_of_tendsto' hlim_seq hlim_hi fun m ↦ (h_fin m).2⟩

/-- Certified 21-decimal-digit lower bound on `Real.eulerMascheroniConstant`. -/
theorem eulerMascheroniConstant_gt_d21 :
    (577215664901532860606 : ℝ) / 10 ^ 21 < Real.eulerMascheroniConstant := by
  obtain ⟨_, hhi⟩ := deTempleSeq_hundred_sub_gamma_bounds
  obtain ⟨_, hlog_hi⟩ := log_two_hundred_one_half_bounds
  have hdt : Real.deTempleSeq 100 = (harmonic 100 : ℝ) - Real.log (201 / 2) := by
    rw [Real.deTempleSeq_apply]
    norm_num
  have hh100 := harmonic_hundred_eq
  have htail : deTempleTailHi 100 <
      (14466636279520351160221518043104131447711 : ℝ) /
        2788815009188499086581352357412492142272 -
      (461015772749913044164811 : ℝ) / 10 ^ 23 -
      (577215664901532860606 : ℝ) / 10 ^ 21 := by
    dsimp [deTempleTailHi, deTempleTailLo]
    norm_num
  linarith

/-- Certified 21-decimal-digit upper bound on `Real.eulerMascheroniConstant`. -/
theorem eulerMascheroniConstant_lt_d21 :
    Real.eulerMascheroniConstant < (577215664901532860607 : ℝ) / 10 ^ 21 := by
  obtain ⟨hlo, _⟩ := deTempleSeq_hundred_sub_gamma_bounds
  obtain ⟨hlog_lo, _⟩ := log_two_hundred_one_half_bounds
  have hdt : Real.deTempleSeq 100 = (harmonic 100 : ℝ) - Real.log (201 / 2) := by
    rw [Real.deTempleSeq_apply]
    norm_num
  have hh100 := harmonic_hundred_eq
  have htail :
      (14466636279520351160221518043104131447711 : ℝ) /
        2788815009188499086581352357412492142272 -
      (461015772749913044164808 : ℝ) / 10 ^ 23 -
      (577215664901532860607 : ℝ) / 10 ^ 21 < deTempleTailLo 100 := by
    dsimp [deTempleTailLo]
    norm_num
  linarith

end Papers.arxiv_2609_25098
