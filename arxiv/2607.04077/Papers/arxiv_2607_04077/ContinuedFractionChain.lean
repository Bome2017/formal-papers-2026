module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Victor Feldman, "Anomalous Partial
   Quotients in the Continued Fraction of $\sqrt{\zeta(3)-S_N}$", arXiv:2607.04077,
   https://arxiv.org/abs/2607.04077v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2607_04077.EulerMaclaurin
public import Papers.arxiv_2607_04077.PellArithmetic

import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell-Index Euler–Maclaurin Inversion and the Continued-Fraction Chain

This module formalizes under standard Lean axioms the Pell-index Laurent expansions, the six-step
continued-fraction floor-and-invert chain, the main theorem on the initial partial quotients of
$\sqrt{\zeta(3) - S_{N_k}}$, the partial-quotient growth asymptotics, concrete intended-domain
evaluations, and threshold sharpness in `arXiv:2607.04077`.

## Main declarations

* `Papers.arxiv_2607_04077.zeta3Tail_pellIndex_lt_pellTailApprox`,
  `Papers.arxiv_2607_04077.zeta3Tail_pellIndex_approx`: rational cancellation at the Pell indices
  $N_k = (Q_{2k+1} - 1) / 2$ via $2 N_k^2 + 2 N_k + 1 = M_k^2$, establishing the degree-$14$
  Laurent approximation of $R_{N_k}$ in $M_k = P_{2k+1}$ within $O(M_k^{-16})$ for all $k \ge 1$.
* `Papers.arxiv_2607_04077.inv_sqrt_zeta3Tail_pellIndex_approx`,
  `Papers.arxiv_2607_04077.exists_const_inv_sqrt_zeta3Tail_pellIndex_approx`: the degree-$11$
  Laurent expansion of $1 / \sqrt{R_{N_k}}$ in $M_k$ within $O(M_k^{-13})$ for all $k \ge 1$.
* `Papers.arxiv_2607_04077.pellRemainder`, `pellRemainder_approx`, `pellRemainder_pos`,
  `pellRemainder_lt_one_sixth`: the positive remainder $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$
  and its degree-$11$ asymptotic expansion and unit-interval bounds.
* `Papers.arxiv_2607_04077.sqrt_zeta3Tail_pellIndex_cf_h`,
  `sqrt_zeta3Tail_pellIndex_partDen_zero`, `sqrt_zeta3Tail_pellIndex_partDen_one`,
  `sqrt_zeta3Tail_pellIndex_partDen_two_of_two_le`, `sqrt_zeta3Tail_pellIndex_partDen_two`,
  `sqrt_zeta3Tail_pellIndex_partDen_three`, `sqrt_zeta3Tail_pellIndex_partDen_four`,
  `sqrt_zeta3Tail_pellIndex_partDen_five`: step-by-step determination of the head term $0$ and the
  first six partial denominators of `GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))`.
* `Papers.arxiv_2607_04077.sqrt_zeta3Tail_pellIndex_continuedFraction`: the main theorem
  determining the initial simple continued fraction
  $[0;\, M_k - 1,\, 1,\, 6 M_k^3 + 12 M_k - 2,\, 1,\, \lfloor (10 M_k - 261) / 261 \rfloor,\,
  \lfloor 261 / r_k \rfloor + \epsilon_k,\, \ldots]$ of $\sqrt{\zeta(3) - S_{N_k}}$ for all
  $k \ge 3$.
* `Papers.arxiv_2607_04077.tendsto_partDen_zero_div_pellM`,
  `tendsto_partDen_two_div_pellM_cube`, `tendsto_partDen_four_div_pellM`,
  `partDen_five_formula_mem_Icc_twoSixtyOne`, `partDen_five_formula_mem_Icc_thirtyTwo`: asymptotic
  growth rates and uniform bounds for the partial quotients as $k \to \infty$.
* `Papers.arxiv_2607_04077.sqrt_zeta3Tail_pellIndex_three_witness`,
  `sqrt_zeta3Tail_pellIndex_four_witness`, `sqrt_zeta3Tail_pellIndex_fiftySeven_partDen_five`,
  `not_partDen_two_formula_at_one`, `sqrt_zeta3Tail_pellIndex_two_partDen_three`,
  `sqrt_zeta3Tail_pellIndex_two_partDen_four`, `not_main_cf_formula_at_two`: concrete evaluations at
  $k = 3, 4, 57$ and sharpness counterexamples at $k = 1, 2$.

## Source correspondence

* Section 1.2 (`\ref{thm:main}`, `\eqref{eq:main-cf}`, `\ref{rem:growth}`, lines 99–126 of
  `q2.tex`): `sqrt_zeta3Tail_pellIndex_continuedFraction`, `tendsto_partDen_zero_div_pellM`,
  `tendsto_partDen_two_div_pellM_cube`, `tendsto_partDen_four_div_pellM`,
  `partDen_five_formula_mem_Icc_twoSixtyOne`, `partDen_five_formula_mem_Icc_thirtyTwo`.
* Section 2 (`\ref{lem:key}`, `\eqref{eq:key-expansion}`, `\eqref{eq:R-expansion}`, lines 134–138
  and 155–249 of `q2.tex`): `zeta3Tail_pellIndex_lt_pellTailApprox`,
  `zeta3Tail_pellIndex_approx`, `inv_sqrt_zeta3Tail_pellIndex_approx`,
  `exists_const_inv_sqrt_zeta3Tail_pellIndex_approx`.
* Section 3 (`\ref{sec:chain}`, `\eqref{eq:eps}`, Steps 0–5, lines 261–369 of `q2.tex`):
  `pellRemainder`, `pellRemainder_approx`, `pellRemainder_pos`, `pellRemainder_lt_one_sixth`,
  `floor_inv_sqrt_zeta3Tail_pellIndex`, `sqrt_zeta3Tail_pellIndex_cf_h`,
  `sqrt_zeta3Tail_pellIndex_partDen_zero` through `sqrt_zeta3Tail_pellIndex_partDen_five`.

## Formalization Notes

None in the theorems proved in this module; see `Papers.arxiv_2607_04077.PellArithmetic` for the
modular-divisibility note on the proof of $r_k \neq 0$ in `q2.tex` (lines 363–367).
-/

public section

open scoped Topology

namespace Papers.arxiv_2607_04077

/-! ### Section 2: Rational cancellation and Pell-index Euler–Maclaurin expansions -/

private lemma zeta3Tail_le_emAntidiff_add_inv_pow_eighteen {N : ℕ} (hN : 3 ≤ N) :
    zeta3Tail N ≤ emAntidiff (N + 1) + 196 / ((N : ℝ) + 1) ^ 18 := by
  have hsum : Summable (fun m : ℕ ↦ -emDefect (m + N + 1)) := (summable_emDefect N).neg
  have htail_eq : zeta3Tail N = emAntidiff (N + 1) + ∑' m : ℕ, -emDefect (m + N + 1) := by
    rw [zeta3Tail_eq_emAntidiff_sub_tsum, tsum_neg]; ring
  rw [htail_eq, hsum.tsum_eq_zero_add]
  have h0 : -emDefect ((0 : ℕ) + N + 1) ≤ 10445 / ((N : ℝ) + 1) ^ 21 := by
    have hm1 : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have habs := abs_emDefect_le_tight hm1
    have hsimp : ((0 : ℕ) : ℝ) + (N : ℝ) + 1 = (N : ℝ) + 1 := by simp
    rw [hsimp] at habs ⊢
    exact (le_abs_self _).trans (by simpa [abs_neg] using habs)
  have hrest : (∑' b : ℕ, -emDefect (((b + 1 : ℕ) : ℝ) + (N : ℝ) + 1)) ≤
      523 / ((N : ℝ) + 1) ^ 20 := by
    have henc := (zeta3Tail_enclosure_tight (N := N + 1) (by omega)).2
    rw [zeta3Tail_eq_emAntidiff_sub_tsum] at henc
    have heq : (∑' b : ℕ, -emDefect (((b + 1 : ℕ) : ℝ) + (N : ℝ) + 1)) =
        -∑' m : ℕ, emDefect ((m : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) := by
      rw [tsum_neg]; congr 1
      exact tsum_congr fun m ↦ by congr 1; push_cast; ring
    have hcast : ((N + 1 : ℕ) : ℝ) ^ 20 = ((N : ℝ) + 1) ^ 20 := by push_cast; rfl
    rw [heq]; rw [hcast] at henc; linarith
  let j : ℝ := (N : ℝ) + 1
  have hj4 : (4 : ℝ) ≤ j := by
    dsimp [j]; linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hj0 : (0 : ℝ) < j := by linarith
  let t : ℝ := j - 4
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hgap : 0 < 196 / j ^ 18 - (10445 / j ^ 21 + 523 / j ^ 20) := by
    have hid : 196 / j ^ 18 - (10445 / j ^ 21 + 523 / j ^ 20) =
        (7 + 8885 * t + 2352 * t ^ 2 + 196 * t ^ 3) / j ^ 21 := by
      have hj_eq : j = 4 + t := by dsimp [t]; ring
      field_simp [hj0.ne']; rw [hj_eq]; ring
    rw [hid]; positivity
  dsimp [j] at hgap; linarith

private lemma pellTailApprox_enclosure {k : ℕ} (hk : 1 ≤ k) :
    pellTailApprox (pellM k) - 1625 / (pellM k : ℝ) ^ 16 < zeta3Tail (pellIndex k) ∧
      zeta3Tail (pellIndex k) < pellTailApprox (pellM k) := by
  have hN3 : 3 ≤ pellIndex k := three_le_pellIndex hk
  let x : ℝ := (pellIndex k : ℝ)
  let j : ℝ := x + 1
  let t : ℝ := x - 3
  let M : ℝ := (pellM k : ℝ)
  let s : ℝ := M ^ 2
  have ht : 0 ≤ t := by
    dsimp [t, x]; linarith [show (3 : ℝ) ≤ (pellIndex k : ℝ) by exact_mod_cast hN3]
  have hj0 : (0 : ℝ) < j := by dsimp [j, x]; positivity
  have hM0 : (0 : ℝ) < M := by dsimp [M]; exact_mod_cast pellM_pos k
  have hs0 : (0 : ℝ) < s := by dsimp [s]; positivity
  have hs_eq : s = 2 * (3 + t) ^ 2 + 2 * (3 + t) + 1 := by
    have hsq : M ^ 2 = 2 * x ^ 2 + 2 * x + 1 := by
      dsimp [M, x]; exact_mod_cast (two_mul_pellIndex_sq_add k).symm
    have hx_eq : x = 3 + t := by dsimp [t]; ring
    dsimp [s]; rw [hsq, hx_eq]
  have hj_eq : j = 4 + t := by dsimp [j, t]; ring
  have hphi_frac : emAntidiff j =
      (210 * j ^ 16 + 210 * j ^ 15 + 105 * j ^ 14 - 35 * j ^ 12 + 35 * j ^ 10 -
        63 * j ^ 8 + 175 * j ^ 6 - 691 * j ^ 4 + 3675 * j ^ 2 - 25319) / (420 * j ^ 18) := by
    rw [emAntidiff_def]; field_simp [hj0.ne']; ring
  have htail_frac : pellTailApprox M =
      (105 * s ^ 7 + 35 * s ^ 5 - 70 * s ^ 4 + 301 * s ^ 3 - 1820 * s ^ 2 + 15303 * s) /
        (105 * s ^ 8) := by
    rw [pellTailApprox_def]; dsimp [s]; field_simp [hM0.ne']; ring
  have hM16 : M ^ 16 = s ^ 8 := by dsimp [s]; ring
  constructor
  · have hlo_enc : emAntidiff j < zeta3Tail (pellIndex k) :=
      (zeta3Tail_enclosure_tight (N := pellIndex k) (by omega)).1
    have hpos : 0 < emAntidiff j - (pellTailApprox M - 1625 / M ^ 16) := by
      have hsub : emAntidiff j - (pellTailApprox M - 1625 / M ^ 16) =
          (14902866342034825 + 61859381856090952 * t + 120284595881025275 * t ^ 2 +
            145420017575183232 * t ^ 3 + 122322454929820845 * t ^ 4 +
            75896677208188536 * t ^ 5 + 35923457323051487 * t ^ 6 +
            13227832810474064 * t ^ 7 + 3828357479674657 * t ^ 8 +
            873458025268808 * t ^ 9 + 156517162222483 * t ^ 10 +
            21787133106144 * t ^ 11 + 2308678346301 * t ^ 12 +
            180016108712 * t ^ 13 + 9751412657 * t ^ 14 +
            329992418 * t ^ 15 + 5491234 * t ^ 16 + 18144 * t ^ 17 + 252 * t ^ 18) /
            (420 * j ^ 18 * s ^ 8) := by
        rw [hphi_frac, htail_frac, hM16]; field_simp [hj0.ne', hs0.ne']; rw [hs_eq, hj_eq]; ring
      rw [hsub]; positivity
    dsimp [M] at hpos; linarith
  · have hhi_enc : zeta3Tail (pellIndex k) ≤ emAntidiff j + 196 / j ^ 18 :=
      zeta3Tail_le_emAntidiff_add_inv_pow_eighteen hN3
    have hpos : 0 < pellTailApprox M - (emAntidiff j + 196 / j ^ 18) := by
      have hsub : pellTailApprox M - (emAntidiff j + 196 / j ^ 18) =
          (19437141374035175 + 92921873569349048 * t + 209871626585534725 * t ^ 2 +
            297523704046896768 * t ^ 3 + 296626570653379155 * t ^ 4 +
            220817949730051464 * t ^ 5 + 127176040630228513 * t ^ 6 +
            57924514970389936 * t ^ 7 + 21144206084339423 * t ^ 8 +
            6229511105718712 * t ^ 9 + 1484118076423277 * t ^ 10 +
            285065202141216 * t ^ 11 + 43784756431299 * t ^ 12 +
            5299937667928 * t ^ 13 + 493870977103 * t ^ 14 +
            34132748062 * t ^ 15 + 1644194846 * t ^ 16 +
            49121856 * t ^ 17 + 682248 * t ^ 18) / (420 * j ^ 18 * s ^ 8) := by
        rw [hphi_frac, htail_frac]; field_simp [hj0.ne', hs0.ne']; rw [hs_eq, hj_eq]; ring
      rw [hsub]; positivity
    dsimp [M] at hpos; linarith

/-- For every $k \ge 1$, the tail $R_{N_k}$ at the Pell index $N_k$ is strictly bounded above by
its degree-$14$ Laurent expansion `pellTailApprox (pellM k)` in $M_k = P_{2k+1}$. -/
theorem zeta3Tail_pellIndex_lt_pellTailApprox {k : ℕ} (hk : 1 ≤ k) :
    zeta3Tail (pellIndex k) < pellTailApprox (pellM k) :=
  (pellTailApprox_enclosure hk).2

/-- At every Pell index $N_k$ ($k \ge 1$), the tail $R_{N_k} = \zeta(3) - S_{N_k}$ agrees with its
purely rational degree-$14$ Laurent expansion `pellTailApprox (pellM k)` in $M_k$ up to an explicit
error of $2000 / M_k^{16}$. -/
theorem zeta3Tail_pellIndex_approx {k : ℕ} (hk : 1 ≤ k) :
    |zeta3Tail (pellIndex k) - pellTailApprox (pellM k)| ≤ 2000 / (pellM k : ℝ) ^ 16 := by
  obtain ⟨hlo, hhi⟩ := pellTailApprox_enclosure hk
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have h1625 : 1625 / (pellM k : ℝ) ^ 16 ≤ 2000 / (pellM k : ℝ) ^ 16 := by gcongr; norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma lt_inv_sqrt_of_mul_sq_lt {a r : ℝ} (hr : 0 < r) (h : r * a ^ 2 < 1) :
    a < 1 / Real.sqrt r := by
  have hinv : 0 < 1 / Real.sqrt r := by have := Real.sqrt_pos.mpr hr; positivity
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans_lt hinv
  · refine lt_of_pow_lt_pow_left₀ 2 hinv.le ?_
    rw [div_pow, one_pow, Real.sq_sqrt hr.le, lt_div_iff₀ hr]; linarith

private lemma inv_sqrt_lt_of_one_lt_mul_sq {b r : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : 1 < r * b ^ 2) :
    1 / Real.sqrt r < b := by
  refine lt_of_pow_lt_pow_left₀ 2 hb ?_
  rw [div_pow, one_pow, Real.sq_sqrt hr.le, div_lt_iff₀ hr]; linarith

private lemma inv_sqrt_zeta3Tail_pellIndex_approx_tight {k : ℕ} (hk : 1 ≤ k) :
    |1 / Real.sqrt (zeta3Tail (pellIndex k)) - pellInvSqrtApprox (pellM k)| ≤
      850 / (pellM k : ℝ) ^ 13 := by
  obtain ⟨hR_lo, hR_hi⟩ := pellTailApprox_enclosure hk
  set r : ℝ := zeta3Tail (pellIndex k)
  have hr : 0 < r := zeta3Tail_pos (pellIndex k)
  let M : ℝ := (pellM k : ℝ)
  let s : ℝ := M ^ 2
  let u : ℝ := s - 25
  have hM5 : (5 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast five_le_pellM hk
  have hM0 : (0 : ℝ) < M := by linarith
  have hs25 : (25 : ℝ) ≤ s := by dsimp [s]; nlinarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hs_eq : s = 25 + u := by dsimp [u]; ring
  have htail_hi : pellTailApprox M =
      (105 * s ^ 7 + 35 * s ^ 5 - 70 * s ^ 4 + 301 * s ^ 3 - 1820 * s ^ 2 + 15303 * s) /
        (105 * s ^ 8) := by
    rw [pellTailApprox_def]; dsimp [s]; field_simp [hM0.ne']; ring
  have htail_lo : pellTailApprox M - 1625 / M ^ 16 =
      (105 * s ^ 7 + 35 * s ^ 5 - 70 * s ^ 4 + 301 * s ^ 3 - 1820 * s ^ 2 + 15303 * s -
        105 * 1625) / (105 * s ^ 8) := by
    have hM16 : M ^ 16 = s ^ 8 := by dsimp [s]; ring
    rw [htail_hi, hM16]; field_simp [hs0.ne']
  rw [abs_le]
  constructor
  · set a : ℝ := pellInvSqrtApprox M - 850 / M ^ 13
    have ha_sq : a ^ 2 =
        (15120 * s ^ 7 - 2520 * s ^ 5 + 5040 * s ^ 4 - 21042 * s ^ 3 + 128520 * s ^ 2 -
          1088635 * s - 15120 * 850) ^ 2 / (15120 ^ 2 * s ^ 13) := by
      dsimp [a, s]; rw [pellInvSqrtApprox_def]; field_simp [hM0.ne']; ring
    have hcert_pos : 0 < 1 - pellTailApprox M * a ^ 2 := by
      have hcert : 1 - pellTailApprox M * a ^ 2 =
          (1513539142865454017195871944531250 + 847436204830566051680097348625000 * u +
            220295731919685952509842360420000 * u ^ 2 +
            35241320243300247305548152518450 * u ^ 3 +
            3875889045267078075655474032950 * u ^ 4 +
            310018902019324368180041444930 * u ^ 5 +
            18598016901803278808287262165 * u ^ 6 +
            850053277938622010727210793 * u ^ 7 +
            29746927142618266613705715 * u ^ 8 +
            793120366723488193079571 * u ^ 9 +
            15859799457769837324440 * u ^ 10 + 230650237805996171520 * u ^ 11 +
            2306126567382277500 * u ^ 12 + 14189245739778060 * u ^ 13 +
            40534152321600 * u ^ 14) / (105 * 15120 ^ 2 * s ^ 21) := by
        rw [htail_hi, ha_sq]; field_simp [hs0.ne']; rw [hs_eq]; ring
      rw [hcert]; positivity
    have hmul : r * a ^ 2 ≤ pellTailApprox M * a ^ 2 :=
      mul_le_mul_of_nonneg_right hR_hi.le (sq_nonneg a)
    have hlt : a < 1 / Real.sqrt r := lt_inv_sqrt_of_mul_sq_lt hr (by linarith)
    dsimp [a, M] at hlt; linarith
  · set b : ℝ := pellInvSqrtApprox M + 850 / M ^ 13
    have hb_eq : b = M * (15120 * s ^ 7 - 2520 * s ^ 5 + 5040 * s ^ 4 - 21042 * s ^ 3 +
        128520 * s ^ 2 - 1088635 * s + 15120 * 850) / (15120 * M ^ 14) := by
      dsimp [b, s]; rw [pellInvSqrtApprox_def]; field_simp [hM0.ne']; ring
    have hb_num_pos : 0 < 15120 * s ^ 7 - 2520 * s ^ 5 + 5040 * s ^ 4 - 21042 * s ^ 3 +
        128520 * s ^ 2 - 1088635 * s + 15120 * 850 := by
      have hid : 15120 * s ^ 7 - 2520 * s ^ 5 + 5040 * s ^ 4 - 21042 * s ^ 3 +
          128520 * s ^ 2 - 1088635 * s + 15120 * 850 =
          92262252804875 + 25835202758615 * u + 3100404950370 * u ^ 2 +
            206703482958 * u ^ 3 + 8268440040 * u ^ 4 + 198447480 * u ^ 5 +
            2646000 * u ^ 6 + 15120 * u ^ 7 := by
        rw [hs_eq]; ring
      rw [hid]; positivity
    have hb_nonneg : 0 ≤ b := by rw [hb_eq]; positivity
    have hb_sq : b ^ 2 =
        (15120 * s ^ 7 - 2520 * s ^ 5 + 5040 * s ^ 4 - 21042 * s ^ 3 + 128520 * s ^ 2 -
          1088635 * s + 15120 * 850) ^ 2 / (15120 ^ 2 * s ^ 13) := by
      dsimp [b, s]; rw [pellInvSqrtApprox_def]; field_simp [hM0.ne']; ring
    have hcert_pos : 0 < (pellTailApprox M - 1625 / M ^ 16) * b ^ 2 - 1 := by
      have hcert : (pellTailApprox M - 1625 / M ^ 16) * b ^ 2 - 1 =
          (75209255419749541921919145703125 + 42148580796213551330602966718750 * u +
            10968668172398922487781058011875 * u ^ 2 +
            1756897882952023474602821511550 * u ^ 3 +
            193503120634821089192076404050 * u ^ 4 +
            15502578876008147429992920070 * u ^ 5 +
            931664425292721838838189335 * u ^ 6 +
            42667304454653678143229207 * u ^ 7 +
            1496330721146997498054285 * u ^ 8 +
            39989172892070662920429 * u ^ 9 +
            801680780035535155560 * u ^ 10 + 11690740534242228480 * u ^ 11 +
            117230538118522500 * u ^ 12 + 723557340221940 * u ^ 13 +
            2073856478400 * u ^ 14) / (105 * 15120 ^ 2 * s ^ 21) := by
        rw [htail_lo, hb_sq]; field_simp [hs0.ne']; rw [hs_eq]; ring
      rw [hcert]; positivity
    have hmul : (pellTailApprox M - 1625 / M ^ 16) * b ^ 2 ≤ r * b ^ 2 :=
      mul_le_mul_of_nonneg_right hR_lo.le (sq_nonneg b)
    have hlt : 1 / Real.sqrt r < b := inv_sqrt_lt_of_one_lt_mul_sq hr hb_nonneg (by linarith)
    dsimp [b, M] at hlt; linarith

/-- For every $k \ge 1$, the reciprocal square-root tail $1 / \sqrt{R_{N_k}}$ at the Pell index
$N_k$ agrees with its degree-$11$ Laurent expansion `pellInvSqrtApprox (pellM k)` in $M_k$ within
$25000 / M_k^{13}$. -/
theorem inv_sqrt_zeta3Tail_pellIndex_approx {k : ℕ} (hk : 1 ≤ k) :
    |1 / Real.sqrt (zeta3Tail (pellIndex k)) - pellInvSqrtApprox (pellM k)| ≤
      25000 / (pellM k : ℝ) ^ 13 := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  exact (inv_sqrt_zeta3Tail_pellIndex_approx_tight hk).trans (by gcongr; norm_num)

/-- Existence of an explicit positive constant $C$ uniformly bounding the $O(M_k^{-13})$ error in
the degree-$11$ Laurent expansion of $1 / \sqrt{R_{N_k}}$ across all $k \ge 1$. -/
theorem exists_const_inv_sqrt_zeta3Tail_pellIndex_approx :
    ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      |1 / Real.sqrt (zeta3Tail (pellIndex k)) - pellInvSqrtApprox (pellM k)| ≤
        C / (pellM k : ℝ) ^ 13 :=
  ⟨25000, by norm_num, fun _ hk ↦ inv_sqrt_zeta3Tail_pellIndex_approx hk⟩

/-! ### Section 3: The remainder $\varepsilon_k$ and unit-interval estimates -/

/-- The Pell-index remainder $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$ measuring the deficit of
$1 / \sqrt{R_{N_k}}$ below the odd-index Pell integer $M_k = P_{2k+1}$. -/
noncomputable def pellRemainder (k : ℕ) : ℝ :=
  (pellM k : ℝ) - 1 / Real.sqrt (zeta3Tail (pellIndex k))

/-- Definitional unfolding of `pellRemainder`. -/
theorem pellRemainder_def (k : ℕ) :
    pellRemainder k = (pellM k : ℝ) - 1 / Real.sqrt (zeta3Tail (pellIndex k)) := by rfl

/-- Rearranged relation $1 / \sqrt{R_{N_k}} = M_k - \varepsilon_k$. -/
theorem inv_sqrt_zeta3Tail_pellIndex_eq_sub_pellRemainder (k : ℕ) :
    1 / Real.sqrt (zeta3Tail (pellIndex k)) = (pellM k : ℝ) - pellRemainder k := by
  rw [pellRemainder_def]; ring

private lemma pellRemainder_approx_tight {k : ℕ} (hk : 1 ≤ k) :
    |pellRemainder k -
        (1 / (6 * (pellM k : ℝ) ^ 3) - 1 / (3 * (pellM k : ℝ) ^ 5) +
          167 / (120 * (pellM k : ℝ) ^ 7) - 17 / (2 * (pellM k : ℝ) ^ 9) +
          217727 / (3024 * (pellM k : ℝ) ^ 11))| ≤
      850 / (pellM k : ℝ) ^ 13 := by
  have heq : pellRemainder k -
      (1 / (6 * (pellM k : ℝ) ^ 3) - 1 / (3 * (pellM k : ℝ) ^ 5) +
        167 / (120 * (pellM k : ℝ) ^ 7) - 17 / (2 * (pellM k : ℝ) ^ 9) +
        217727 / (3024 * (pellM k : ℝ) ^ 11)) =
      -(1 / Real.sqrt (zeta3Tail (pellIndex k)) - pellInvSqrtApprox (pellM k)) := by
    rw [pellRemainder_def, pellInvSqrtApprox_def]; ring
  rw [heq, abs_neg]
  exact inv_sqrt_zeta3Tail_pellIndex_approx_tight hk

/-- Degree-$11$ Laurent approximation of $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$ in $M_k$,
valid for all $k \ge 1$ with error at most $25000 / M_k^{13}$. -/
theorem pellRemainder_approx {k : ℕ} (hk : 1 ≤ k) :
    |pellRemainder k -
        (1 / (6 * (pellM k : ℝ) ^ 3) - 1 / (3 * (pellM k : ℝ) ^ 5) +
          167 / (120 * (pellM k : ℝ) ^ 7) - 17 / (2 * (pellM k : ℝ) ^ 9) +
          217727 / (3024 * (pellM k : ℝ) ^ 11))| ≤
      25000 / (pellM k : ℝ) ^ 13 := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  exact (pellRemainder_approx_tight hk).trans (by gcongr; norm_num)

private lemma one_div_cubic_lt_pellRemainder {k : ℕ} (hk : 1 ≤ k) :
    1 / (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ)) < pellRemainder k := by
  have habs := (abs_le.mp (pellRemainder_approx_tight hk)).1
  set M : ℝ := (pellM k : ℝ)
  let t : ℝ := M - 5
  have hM5 : (5 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast five_le_pellM hk
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hB0 : (0 : ℝ) < 6 * M ^ 3 + 12 * M := by positivity
  set e_lo : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) - 850 / M ^ 13
  have he_lo : e_lo ≤ pellRemainder k := by dsimp [e_lo, M]; linarith
  have hlt : 1 / (6 * M ^ 3 + 12 * M) < e_lo := by
    rw [div_lt_iff₀ hB0]
    have hid : e_lo * (6 * M ^ 3 + 12 * M) - 1 =
        (94759301250 + 185140616250 * t + 156225811800 * t ^ 2 + 76164369120 * t ^ 3 +
          23753519250 * t ^ 4 + 4912261170 * t ^ 5 + 672454440 * t ^ 6 +
          58676184 * t ^ 7 + 2959740 * t ^ 8 + 65772 * t ^ 9) / (15120 * M ^ 13) := by
      have hM_eq : M = 5 + t := by dsimp [t]; ring
      dsimp [e_lo]; field_simp [hM0.ne']; rw [hM_eq]; ring
    have hpos : 0 < e_lo * (6 * M ^ 3 + 12 * M) - 1 := by rw [hid]; positivity
    linarith
  exact hlt.trans_le he_lo

private lemma pellRemainder_lt_one_div_six_cube {k : ℕ} (hk : 1 ≤ k) :
    pellRemainder k < 1 / (6 * (pellM k : ℝ) ^ 3) := by
  have habs := (abs_le.mp (pellRemainder_approx hk)).2
  set M : ℝ := (pellM k : ℝ)
  let t : ℝ := M - 5
  have hM5 : (5 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast five_le_pellM hk
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  set e_hi : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) + 25000 / M ^ 13
  have he_hi : pellRemainder k ≤ e_hi := by dsimp [e_hi, M]; linarith
  have hpos : 0 < 1 / (6 * M ^ 3) - e_hi := by
    have hcert : 1 / (6 * M ^ 3) - e_hi =
        (986308406250 + 2698412156250 * t + 2901773737500 * t ^ 2 + 1796324047500 * t ^ 3 +
          733123629750 * t ^ 4 + 208750961190 * t ^ 5 + 42360343200 * t ^ 6 +
          6124144320 * t ^ 7 + 618018660 * t ^ 8 + 41453748 * t ^ 9 +
          1663200 * t ^ 10 + 30240 * t ^ 11) / (90720 * M ^ 16) := by
      have hM_eq : M = 5 + t := by dsimp [t]; ring
      dsimp [e_hi]; field_simp [hM0.ne']; rw [hM_eq]; ring
    rw [hcert]; positivity
  linarith

/-- For every $k \ge 1$, the remainder $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$ is strictly
positive. -/
theorem pellRemainder_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pellRemainder k := by
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  exact (by positivity : 0 < 1 / (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ))).trans
    (one_div_cubic_lt_pellRemainder hk)

/-- For every $k \ge 1$, the remainder $\varepsilon_k = M_k - 1 / \sqrt{R_{N_k}}$ satisfies
$\varepsilon_k < 1 / 6$. -/
theorem pellRemainder_lt_one_sixth {k : ℕ} (hk : 1 ≤ k) : pellRemainder k < 1 / 6 := by
  have hM1 : (1 : ℝ) ≤ (pellM k : ℝ) := by exact_mod_cast one_le_pellM k
  have hle : 1 / (6 * (pellM k : ℝ) ^ 3) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [one_le_pow₀ (n := 3) hM1]
  exact (pellRemainder_lt_one_div_six_cube hk).trans_le hle

private lemma pellRemainder_lt_step2 {k : ℕ} (hk : 2 ≤ k) :
    pellRemainder k < 1 / (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1) := by
  have habs := (abs_le.mp (pellRemainder_approx (k := k) (by omega))).2
  set M : ℝ := (pellM k : ℝ)
  let t : ℝ := M - 29
  have hM29 : (29 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast twentyNine_le_pellM hk
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hB0 : (0 : ℝ) < 6 * M ^ 3 + 12 * M - 1 := by
    linarith [one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ M)]
  set e_hi : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) + 25000 / M ^ 13
  have he_hi : pellRemainder k ≤ e_hi := by dsimp [e_hi, M]; linarith
  have hlt : e_hi < 1 / (6 * M ^ 3 + 12 * M - 1) := by
    rw [lt_div_iff₀ hB0]
    have hid : 1 - e_hi * (6 * M ^ 3 + 12 * M - 1) =
        (112297363169959843 + 70903266458806192 * t + 16022075481240121 * t ^ 2 +
          1937069352887112 * t ^ 3 + 144991742166372 * t ^ 4 + 7166244431082 * t ^ 5 +
          239534205498 * t ^ 6 + 5383269864 * t ^ 7 + 78197868 * t ^ 8 +
          665028 * t ^ 9 + 2520 * t ^ 10) / (15120 * M ^ 13) := by
      have hM_eq : M = 29 + t := by dsimp [t]; ring
      dsimp [e_hi]; field_simp [hM0.ne']; rw [hM_eq]; ring
    have hpos : 0 < 1 - e_hi * (6 * M ^ 3 + 12 * M - 1) := by rw [hid]; positivity
    linarith
  exact he_hi.trans_lt hlt

private lemma pellRemainder_lt_step3 {k : ℕ} (hk : 3 ≤ k) :
    pellRemainder k < 2 / (12 * (pellM k : ℝ) ^ 3 + 24 * (pellM k : ℝ) - 1) := by
  have habs := (abs_le.mp (pellRemainder_approx (k := k) (by omega))).2
  set M : ℝ := (pellM k : ℝ)
  let t : ℝ := M - 169
  have hM169 : (169 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast oneSixtyNine_le_pellM hk
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hB0 : (0 : ℝ) < 12 * M ^ 3 + 24 * M - 1 := by
    linarith [one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ M)]
  set e_hi : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) + 25000 / M ^ 13
  have he_hi : pellRemainder k ≤ e_hi := by dsimp [e_hi, M]; linarith
  have hlt : e_hi < 2 / (12 * M ^ 3 + 24 * M - 1) := by
    rw [lt_div_iff₀ hB0]
    have hid : 2 - e_hi * (12 * M ^ 3 + 24 * M - 1) =
        (33100404026086600248826249 + 2046102573173987517769166 * t +
          56812181630988334058497 * t ^ 2 + 933216564615962982984 * t ^ 3 +
          10044292446902235234 * t ^ 4 + 74024551741254216 * t ^ 5 +
          378347121991314 * t ^ 6 + 1324368250128 * t ^ 7 +
          3038733936 * t ^ 8 + 4127256 * t ^ 9 + 2520 * t ^ 10) / (15120 * M ^ 13) := by
      have hM_eq : M = 169 + t := by dsimp [t]; ring
      dsimp [e_hi]; field_simp [hM0.ne']; rw [hM_eq]; ring
    have hpos : 0 < 2 - e_hi * (12 * M ^ 3 + 24 * M - 1) := by rw [hid]; positivity
    linarith
  exact he_hi.trans_lt hlt

/-! ### Floor-and-invert translation lemmas for `GenContFract.of` -/

private lemma of_partDens_get?_zero {w : ℝ} (hw : Int.fract w ≠ 0) :
    (GenContFract.of w).partDens.get? 0 = some (⌊(Int.fract w)⁻¹⌋ : ℝ) :=
  GenContFract.partDen_eq_s_b (GenContFract.of_s_head hw)

private lemma of_partDens_get?_succ (w : ℝ) (n : ℕ) :
    (GenContFract.of w).partDens.get? (n + 1) =
      (GenContFract.of (Int.fract w)⁻¹).partDens.get? n := by
  rcases h : (GenContFract.of (Int.fract w)⁻¹).s.get? n with _ | gp
  · have h1 : (GenContFract.of w).s.get? (n + 1) = none := by rw [GenContFract.of_s_succ, h]
    rw [GenContFract.partDen_none_iff_s_none.mpr h1, GenContFract.partDen_none_iff_s_none.mpr h]
  · have h1 : (GenContFract.of w).s.get? (n + 1) = some gp := by rw [GenContFract.of_s_succ, h]
    rw [GenContFract.partDen_eq_s_b h1, GenContFract.partDen_eq_s_b h]

private lemma step_partDens {x : ℝ} {b : ℤ} (hlo : (b : ℝ) < x) (hhi : x < (b : ℝ) + 1) :
    ⌊x⌋ = b ∧
      (GenContFract.of x).partDens.get? 0 = some (⌊1 / (x - (b : ℝ))⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of x).partDens.get? (m + 1) =
        (GenContFract.of (1 / (x - (b : ℝ)))).partDens.get? m := by
  have hfl : ⌊x⌋ = b := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  have hfr : Int.fract x = x - (b : ℝ) := by rw [Int.fract, hfl]
  have hne : Int.fract x ≠ 0 := by rw [hfr]; linarith
  have hinv : (Int.fract x)⁻¹ = 1 / (x - (b : ℝ)) := by rw [hfr, one_div]
  exact ⟨hfl, by rw [of_partDens_get?_zero hne, hinv], fun m ↦ by rw [of_partDens_get?_succ, hinv]⟩

/-! ### Steps 0–5 of the continued-fraction chain -/

private noncomputable def cfVal0 (k : ℕ) : ℝ := 1 / Real.sqrt (zeta3Tail (pellIndex k))
private noncomputable def cfVal1 (k : ℕ) : ℝ := 1 / (cfVal0 k - ((pellM k : ℤ) - 1 : ℝ))
private noncomputable def cfVal2 (k : ℕ) : ℝ := 1 / (cfVal1 k - 1)

private noncomputable def cfVal3 (k : ℕ) : ℝ :=
  1 / (cfVal2 k - (6 * (pellM k : ℤ) ^ 3 + 12 * (pellM k : ℤ) - 2 : ℝ))

private noncomputable def cfVal4 (k : ℕ) : ℝ := 1 / (cfVal3 k - 1)

private noncomputable def cfVal5 (k : ℕ) : ℝ :=
  1 / (cfVal4 k - (((10 * (pellM k : ℤ) - 261) / 261 : ℤ) : ℝ))

private lemma cf_root_partDens {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).h = 0 ∧
      (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 0 =
        some (⌊cfVal0 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? (m + 1) =
        (GenContFract.of (cfVal0 k)).partDens.get? m := by
  have hN1 : 1 ≤ pellIndex k := le_trans (by decide : 1 ≤ 3) (three_le_pellIndex hk)
  set v : ℝ := Real.sqrt (zeta3Tail (pellIndex k))
  have hv0 : 0 < v := Real.sqrt_pos.mpr (zeta3Tail_pos (pellIndex k))
  have hv1 : v < 1 := sqrt_zeta3Tail_lt_one hN1
  obtain ⟨hfl, hp0, hps⟩ :=
    step_partDens (x := v) (b := 0) (by simpa using hv0) (by simpa using hv1)
  have hcf0 : 1 / (v - ((0 : ℤ) : ℝ)) = cfVal0 k := by simp [cfVal0, v]
  rw [hcf0] at hp0 hps
  exact ⟨by simp [GenContFract.of_h_eq_floor, hfl], hp0, hps⟩

/-- For every $k \ge 1$, the reciprocal square-root tail $1 / \sqrt{R_{N_k}}$ lies strictly in the
unit interval $(M_k - 1, M_k)$. -/
theorem inv_sqrt_zeta3Tail_pellIndex_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    (pellM k : ℝ) - 1 < 1 / Real.sqrt (zeta3Tail (pellIndex k)) ∧
      1 / Real.sqrt (zeta3Tail (pellIndex k)) < (pellM k : ℝ) := by
  rw [inv_sqrt_zeta3Tail_pellIndex_eq_sub_pellRemainder]
  exact ⟨by linarith [pellRemainder_lt_one_sixth hk], by linarith [pellRemainder_pos hk]⟩

/-- For every $k \ge 1$, the integer part $\lfloor 1 / \sqrt{R_{N_k}} \rfloor$ equals $M_k - 1$. -/
theorem floor_inv_sqrt_zeta3Tail_pellIndex {k : ℕ} (hk : 1 ≤ k) :
    ⌊1 / Real.sqrt (zeta3Tail (pellIndex k))⌋ = (pellM k : ℤ) - 1 := by
  obtain ⟨hlo, hhi⟩ := inv_sqrt_zeta3Tail_pellIndex_mem_Ioo hk
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- For every $k \ge 1$, the head integer part of the simple continued fraction of
$\sqrt{R_{N_k}}$ vanishes. -/
theorem sqrt_zeta3Tail_pellIndex_cf_h {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).h = 0 :=
  (cf_root_partDens hk).1

/-- For every $k \ge 1$, the initial partial denominator $\mathrm{PQ}_0$ of $\sqrt{R_{N_k}}$
equals $M_k - 1$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_zero {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 0 =
      some ((pellM k : ℝ) - 1) := by
  rw [(cf_root_partDens hk).2.1]
  dsimp [cfVal0]
  rw [floor_inv_sqrt_zeta3Tail_pellIndex hk]
  push_cast; rfl

private lemma cfVal0_step {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (cfVal0 k)).partDens.get? 0 = some (⌊cfVal1 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (cfVal0 k)).partDens.get? (m + 1) =
        (GenContFract.of (cfVal1 k)).partDens.get? m := by
  obtain ⟨hlo, hhi⟩ := inv_sqrt_zeta3Tail_pellIndex_mem_Ioo hk
  obtain ⟨_, hp0, hps⟩ := step_partDens (x := cfVal0 k) (b := (pellM k : ℤ) - 1)
    (by dsimp [cfVal0]; push_cast; linarith) (by dsimp [cfVal0]; push_cast; linarith)
  have h1 : 1 / (cfVal0 k - (((pellM k : ℤ) - 1 : ℤ) : ℝ)) = cfVal1 k := by
    dsimp [cfVal1]; push_cast; rfl
  rw [h1] at hp0 hps
  exact ⟨hp0, hps⟩

private lemma cfVal1_eq {k : ℕ} : cfVal1 k = 1 / (1 - pellRemainder k) := by
  dsimp [cfVal1, cfVal0]
  rw [inv_sqrt_zeta3Tail_pellIndex_eq_sub_pellRemainder]
  congr 1; push_cast; ring

private lemma cfVal1_bounds {k : ℕ} (hk : 1 ≤ k) : 1 < cfVal1 k ∧ cfVal1 k < 2 := by
  rw [cfVal1_eq]
  have he_pos : 0 < pellRemainder k := pellRemainder_pos hk
  have he_lt : pellRemainder k < 1 / 6 := pellRemainder_lt_one_sixth hk
  have hd_pos : 0 < 1 - pellRemainder k := by linarith
  exact ⟨(lt_div_iff₀ hd_pos).mpr (by linarith), (div_lt_iff₀ hd_pos).mpr (by linarith)⟩

private lemma cfVal1_step {k : ℕ} (hk : 1 ≤ k) :
    ⌊cfVal1 k⌋ = 1 ∧
      (GenContFract.of (cfVal1 k)).partDens.get? 0 = some (⌊cfVal2 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (cfVal1 k)).partDens.get? (m + 1) =
        (GenContFract.of (cfVal2 k)).partDens.get? m := by
  obtain ⟨hlo, hhi⟩ := cfVal1_bounds hk
  obtain ⟨hfl, hp0, hps⟩ := step_partDens (x := cfVal1 k) (b := 1)
    (by simpa using hlo) (by norm_num; exact hhi)
  have h2 : 1 / (cfVal1 k - ((1 : ℤ) : ℝ)) = cfVal2 k := by dsimp [cfVal2]; push_cast; rfl
  rw [h2] at hp0 hps
  exact ⟨hfl, hp0, hps⟩

/-- For every $k \ge 1$, the partial denominator $\mathrm{PQ}_1$ of $\sqrt{R_{N_k}}$ equals $1$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_one {k : ℕ} (hk : 1 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 1 = some 1 := by
  rw [(cf_root_partDens hk).2.2 0, (cfVal0_step hk).1, (cfVal1_step hk).1]; norm_num

private lemma cfVal2_eq {k : ℕ} (hk : 1 ≤ k) : cfVal2 k = 1 / pellRemainder k - 1 := by
  dsimp [cfVal2]; rw [cfVal1_eq]
  have he0 : pellRemainder k ≠ 0 := (pellRemainder_pos hk).ne'
  have hd0 : 1 - pellRemainder k ≠ 0 := by linarith [pellRemainder_lt_one_sixth hk]
  field_simp [he0, hd0]; ring

private lemma cfVal2_bounds {k : ℕ} (hk : 2 ≤ k) :
    6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 2 < cfVal2 k ∧
      cfVal2 k < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [cfVal2_eq hk1]
  have he0 : 0 < pellRemainder k := pellRemainder_pos hk1
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hB1 : 0 < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1 := by
    linarith [one_le_pow₀ (n := 3) (by exact_mod_cast one_le_pellM k : (1 : ℝ) ≤ pellM k)]
  have hB0 : 0 < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) := by positivity
  have hinv_lo : 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1 < 1 / pellRemainder k := by
    rw [lt_div_iff₀ he0]; linarith [(lt_div_iff₀ hB1).mp (pellRemainder_lt_step2 hk)]
  have hinv_hi : 1 / pellRemainder k < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) := by
    rw [div_lt_iff₀ he0]; linarith [(div_lt_iff₀ hB0).mp (one_div_cubic_lt_pellRemainder hk1)]
  exact ⟨by linarith, by linarith⟩

private lemma cfVal2_step {k : ℕ} (hk : 2 ≤ k) :
    ⌊cfVal2 k⌋ = 6 * (pellM k : ℤ) ^ 3 + 12 * (pellM k : ℤ) - 2 ∧
      (GenContFract.of (cfVal2 k)).partDens.get? 0 = some (⌊cfVal3 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (cfVal2 k)).partDens.get? (m + 1) =
        (GenContFract.of (cfVal3 k)).partDens.get? m := by
  obtain ⟨hlo, hhi⟩ := cfVal2_bounds hk
  set b2 : ℤ := 6 * (pellM k : ℤ) ^ 3 + 12 * (pellM k : ℤ) - 2
  obtain ⟨hfl, hp0, hps⟩ := step_partDens (x := cfVal2 k) (b := b2)
    (by dsimp [b2]; push_cast; linarith) (by dsimp [b2]; push_cast; linarith)
  have h3 : 1 / (cfVal2 k - (b2 : ℝ)) = cfVal3 k := by
    dsimp [cfVal3, b2]; congr 1; push_cast; ring
  rw [h3] at hp0 hps
  exact ⟨hfl, hp0, hps⟩

/-- Across the sharp index range $k \ge 2$, the anomalous cubic partial denominator $\mathrm{PQ}_2$
of $\sqrt{R_{N_k}}$ equals $6 M_k^3 + 12 M_k - 2$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_two_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 2 =
      some (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 2) := by
  have hk1 : 1 ≤ k := by omega
  rw [show (2 : ℕ) = 1 + 1 by rfl, (cf_root_partDens hk1).2.2 1, (cfVal0_step hk1).2 0,
    (cfVal1_step hk1).2.1, (cfVal2_step hk).1]
  push_cast; rfl

/-- For every $k \ge 3$, the partial denominator $\mathrm{PQ}_2$ of $\sqrt{R_{N_k}}$ equals
$6 M_k^3 + 12 M_k - 2$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_two {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 2 =
      some (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 2) :=
  sqrt_zeta3Tail_pellIndex_partDen_two_of_two_le (by omega)

private lemma cfVal3_eq {k : ℕ} (hk : 1 ≤ k) :
    cfVal3 k = 1 / (1 / pellRemainder k - (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1)) := by
  dsimp [cfVal3]; rw [cfVal2_eq hk]; congr 1; push_cast; ring

private lemma cfVal3_bounds {k : ℕ} (hk : 3 ≤ k) : 1 < cfVal3 k ∧ cfVal3 k < 2 := by
  have hk1 : 1 ≤ k := by omega
  rw [cfVal3_eq hk1]
  have he0 : 0 < pellRemainder k := pellRemainder_pos hk1
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hB_half : 0 < 12 * (pellM k : ℝ) ^ 3 + 24 * (pellM k : ℝ) - 1 := by
    linarith [one_le_pow₀ (n := 3) (by exact_mod_cast one_le_pellM k : (1 : ℝ) ≤ pellM k)]
  have hB0 : 0 < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) := by positivity
  have hinv_lo : (12 * (pellM k : ℝ) ^ 3 + 24 * (pellM k : ℝ) - 1) / 2 < 1 / pellRemainder k := by
    rw [div_lt_div_iff₀ zero_lt_two he0]
    linarith [(lt_div_iff₀ hB_half).mp (pellRemainder_lt_step3 hk)]
  have hinv_hi : 1 / pellRemainder k < 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) := by
    rw [div_lt_iff₀ he0]; linarith [(div_lt_iff₀ hB0).mp (one_div_cubic_lt_pellRemainder hk1)]
  set d3 : ℝ := 1 / pellRemainder k - (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 1)
  have hd3_lo : 1 / 2 < d3 := by dsimp [d3]; linarith
  have hd3_hi : d3 < 1 := by dsimp [d3]; linarith
  have hd3_pos : 0 < d3 := by linarith
  exact ⟨(lt_div_iff₀ hd3_pos).mpr (by linarith), (div_lt_iff₀ hd3_pos).mpr (by linarith)⟩

private lemma cfVal3_step {k : ℕ} (hk : 3 ≤ k) :
    ⌊cfVal3 k⌋ = 1 ∧
      (GenContFract.of (cfVal3 k)).partDens.get? 0 = some (⌊cfVal4 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (cfVal3 k)).partDens.get? (m + 1) =
        (GenContFract.of (cfVal4 k)).partDens.get? m := by
  obtain ⟨hlo, hhi⟩ := cfVal3_bounds hk
  obtain ⟨hfl, hp0, hps⟩ := step_partDens (x := cfVal3 k) (b := 1)
    (by simpa using hlo) (by norm_num; exact hhi)
  have h4 : 1 / (cfVal3 k - ((1 : ℤ) : ℝ)) = cfVal4 k := by dsimp [cfVal4]; push_cast; rfl
  rw [h4] at hp0 hps
  exact ⟨hfl, hp0, hps⟩

/-- For every $k \ge 3$, the partial denominator $\mathrm{PQ}_3$ of $\sqrt{R_{N_k}}$ equals $1$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_three {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 3 = some 1 := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [show (3 : ℕ) = 2 + 1 by rfl, (cf_root_partDens hk1).2.2 2, (cfVal0_step hk1).2 1,
    (cfVal1_step hk1).2.2 0, (cfVal2_step hk2).2.1, (cfVal3_step hk).1]
  norm_num

private lemma cfVal4_eq_mobius {k : ℕ} (hk : 3 ≤ k) :
    let B : ℝ := 6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ)
    cfVal4 k = (1 - (B - 1) * pellRemainder k) / (B * pellRemainder k - 1) := by
  intro B
  have hk1 : 1 ≤ k := by omega
  dsimp [cfVal4]
  rw [cfVal3_eq hk1]
  set e : ℝ := pellRemainder k
  have he0 : 0 < e := pellRemainder_pos hk1
  have hB0 : 0 < B := by
    dsimp [B]; have : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
    positivity
  have hBe : 1 < B * e := by linarith [(div_lt_iff₀ hB0).mp (one_div_cubic_lt_pellRemainder hk1)]
  set d3 : ℝ := 1 / e - (B - 1)
  have hd3_eq : d3 = (1 - (B - 1) * e) / e := by
    dsimp [d3]; rw [eq_div_iff he0.ne']; field_simp [he0.ne']
  have hd3_pos : 0 < d3 := by
    obtain ⟨hlo, _⟩ := cfVal2_bounds (k := k) (by omega)
    rw [cfVal2_eq hk1] at hlo
    dsimp [d3, B, e] at *; linarith
  have h1_sub_d3 : 1 / d3 - 1 = (B * e - 1) / (1 - (B - 1) * e) := by
    have hnum_pos : 0 < 1 - (B - 1) * e := by
      have := mul_pos hd3_pos he0; rw [hd3_eq, div_mul_cancel₀ _ he0.ne'] at this; exact this
    rw [hd3_eq, one_div_div, div_sub_one hnum_pos.ne']
    congr 1; ring
  change 1 / (1 / d3 - 1) = (1 - (B - 1) * e) / (B * e - 1)
  rw [h1_sub_d3, one_div_div]

private lemma mobius_anti {B e₁ e₂ : ℝ} (h1 : 0 < B * e₁ - 1) (h2 : 0 < B * e₂ - 1)
    (hle : e₁ ≤ e₂) :
    (1 - (B - 1) * e₂) / (B * e₂ - 1) ≤ (1 - (B - 1) * e₁) / (B * e₁ - 1) := by
  rw [div_le_div_iff₀ h2 h1]
  linarith [show (1 - (B - 1) * e₁) * (B * e₂ - 1) - (1 - (B - 1) * e₂) * (B * e₁ - 1) =
    e₂ - e₁ by ring]

private lemma cfVal4_asymptotic_bounds {k : ℕ} (hk : 3 ≤ k) :
    let M : ℝ := (pellM k : ℝ)
    (10 * M - 261) / 261 + 5120 / (22707 * M) - 1 / M ^ 3 < cfVal4 k ∧
      cfVal4 k < (10 * M - 261) / 261 + 5120 / (22707 * M) + 1 / M ^ 3 := by
  intro M
  have habs := abs_le.mp (pellRemainder_approx (k := k) (by omega))
  let t : ℝ := M - 169
  have hM169 : (169 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast oneSixtyNine_le_pellM hk
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hM_eq : M = 169 + t := by dsimp [t]; ring
  set B : ℝ := 6 * M ^ 3 + 12 * M
  set e_lo : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) - 25000 / M ^ 13
  set e_hi : ℝ := 1 / (6 * M ^ 3) - 1 / (3 * M ^ 5) + 167 / (120 * M ^ 7) -
    17 / (2 * M ^ 9) + 217727 / (3024 * M ^ 11) + 25000 / M ^ 13
  have he_lo : e_lo ≤ pellRemainder k := by dsimp [e_lo, M]; linarith [habs.1]
  have he_hi : pellRemainder k ≤ e_hi := by dsimp [e_hi, M]; linarith [habs.2]
  have hden_lo_pos : 0 < B * e_lo - 1 := by
    have hden_lo_eq : B * e_lo - 1 =
        (7394375716622177216020074 + 393807471812281194328506 * t +
          9321387138729667995864 * t ^ 2 + 128703573630458984448 * t ^ 3 +
          1142383209565460538 * t ^ 4 + 6759871312649586 * t ^ 5 +
          26666772527304 * t ^ 6 + 67625988696 * t ^ 7 +
          100039212 * t ^ 8 + 65772 * t ^ 9) / (15120 * M ^ 13) := by
      dsimp [B, e_lo]; field_simp [hM0.ne']; rw [hM_eq]; ring
    rw [hden_lo_eq]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hden_mid_pos : 0 < B * pellRemainder k - 1 := by
    linarith [mul_le_mul_of_nonneg_left he_lo hB0.le]
  have hden_hi_pos : 0 < B * e_hi - 1 := by
    linarith [mul_le_mul_of_nonneg_left he_hi hB0.le]
  have hmob_lo : (1 - (B - 1) * e_hi) / (B * e_hi - 1) ≤ cfVal4 k := by
    rw [cfVal4_eq_mobius hk]; exact mobius_anti hden_mid_pos hden_hi_pos he_hi
  have hmob_hi : cfVal4 k ≤ (1 - (B - 1) * e_lo) / (B * e_lo - 1) := by
    rw [cfVal4_eq_mobius hk]; exact mobius_anti hden_lo_pos hden_mid_pos he_lo
  constructor
  · refine lt_of_lt_of_le ?_ hmob_lo
    rw [lt_div_iff₀ hden_hi_pos]
    have hpos : 0 < (1 - (B - 1) * e_hi) -
        ((10 * M - 261) / 261 + 5120 / (22707 * M) - 1 / M ^ 3) * (B * e_hi - 1) := by
      have hcert : (1 - (B - 1) * e_hi) -
          ((10 * M - 261) / 261 + 5120 / (22707 * M) - 1 / M ^ 3) * (B * e_hi - 1) =
          (24151129173358322193800697969 + 1380551698609911727217372253 * t +
            34630446095376967744905594 * t ^ 2 + 501261588331413779302242 * t ^ 3 +
            4620123842770946288727 * t ^ 4 + 28147683823438747251 * t ^ 5 +
            113431587922462992 * t ^ 6 + 291703602048576 * t ^ 7 +
            434509420878 * t ^ 8 + 285673518 * t ^ 9) / (22707 * 15120 * M ^ 16) := by
        dsimp [B, e_hi]; field_simp [hM0.ne']; rw [hM_eq]; ring
      rw [hcert]; positivity
    linarith
  · refine lt_of_le_of_lt hmob_hi ?_
    rw [div_lt_iff₀ hden_lo_pos]
    have hpos : 0 < ((10 * M - 261) / 261 + 5120 / (22707 * M) + 1 / M ^ 3) * (B * e_lo - 1) -
        (1 - (B - 1) * e_lo) := by
      have hcert : ((10 * M - 261) / 261 + 5120 / (22707 * M) + 1 / M ^ 3) * (B * e_lo - 1) -
          (1 - (B - 1) * e_lo) =
          (296114613061583636713226942667 + 15860102022324584166813399231 * t +
            377264819309416328567262102 * t ^ 2 + 5231003911219636544419230 * t ^ 3 +
            46593356291352878584005 * t ^ 4 + 276478153096349551353 * t ^ 5 +
            1092944723072520864 * t ^ 6 + 2775516728591568 * t ^ 7 +
            4108671352890 * t ^ 8 + 2701296090 * t ^ 9) / (22707 * 15120 * M ^ 16) := by
        dsimp [B, e_lo]; field_simp [hM0.ne']; rw [hM_eq]; ring
      rw [hcert]; positivity
    linarith

/-- Real floor identity $\lfloor (10 M_k - 261) / 261 \rfloor = (10 M_k - 261) / 261$ matching
Euclidean integer division for every $k \in \mathbb{N}$. -/
theorem floor_ten_mul_pellM_sub_div (k : ℕ) :
    ⌊(10 * (pellM k : ℝ) - 261) / 261⌋ = (10 * (pellM k : ℤ) - 261) / 261 := by
  have heuc : (10 * (pellM k : ℝ) - 261) =
      261 * (((10 * (pellM k : ℤ) - 261) / 261 : ℤ) : ℝ) + (pellMod k : ℝ) := by
    exact_mod_cast ten_mul_pellM_sub_eq_ediv_add_pellMod k
  have hdiv : (10 * (pellM k : ℝ) - 261) / 261 =
      (((10 * (pellM k : ℤ) - 261) / 261 : ℤ) : ℝ) + (pellMod k : ℝ) / 261 := by
    rw [heuc]; ring
  have hr_lo : (0 : ℝ) ≤ (pellMod k : ℝ) / 261 := by positivity
  have hr_hi : (pellMod k : ℝ) / 261 < 1 := by
    have : (pellMod k : ℝ) ≤ 260 := by exact_mod_cast pellMod_le_twoSixty k
    linarith
  rw [hdiv]
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma delta5_bounds {k : ℕ} (hk : 3 ≤ k) :
    let q4 : ℤ := (10 * (pellM k : ℤ) - 261) / 261
    let M : ℝ := (pellM k : ℝ)
    (pellMod k : ℝ) / 261 + 5119 / (22707 * M) < cfVal4 k - (q4 : ℝ) ∧
      cfVal4 k - (q4 : ℝ) < (pellMod k : ℝ) / 261 + 5121 / (22707 * M) := by
  intro q4 M
  obtain ⟨hlo, hhi⟩ := cfVal4_asymptotic_bounds hk
  have heuc : (10 * M - 261) / 261 = (q4 : ℝ) + (pellMod k : ℝ) / 261 := by
    have h1 : (10 * M - 261) = 261 * (q4 : ℝ) + (pellMod k : ℝ) := by
      dsimp [M, q4]; exact_mod_cast ten_mul_pellM_sub_eq_ediv_add_pellMod k
    rw [h1]; ring
  have hM169 : (169 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast oneSixtyNine_le_pellM hk
  have hM0 : (0 : ℝ) < M := by linarith
  have hcube : 1 / M ^ 3 < 1 / (22707 * M) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : 169 ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith
  have hsub1 : 5119 / (22707 * M) < 5120 / (22707 * M) - 1 / M ^ 3 := by
    have : 5120 / (22707 * M) - 5119 / (22707 * M) = 1 / (22707 * M) := by ring
    linarith
  have hsub2 : 5120 / (22707 * M) + 1 / M ^ 3 < 5121 / (22707 * M) := by
    have : 5121 / (22707 * M) - 5120 / (22707 * M) = 1 / (22707 * M) := by ring
    linarith
  rw [heuc] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma cfVal4_step {k : ℕ} (hk : 3 ≤ k) :
    ⌊cfVal4 k⌋ = (10 * (pellM k : ℤ) - 261) / 261 ∧
      (GenContFract.of (cfVal4 k)).partDens.get? 0 = some (⌊cfVal5 k⌋ : ℝ) ∧
      ∀ m : ℕ, (GenContFract.of (cfVal4 k)).partDens.get? (m + 1) =
        (GenContFract.of (cfVal5 k)).partDens.get? m := by
  obtain ⟨hd_lo, hd_hi⟩ := delta5_bounds hk
  set q4 : ℤ := (10 * (pellM k : ℤ) - 261) / 261
  have hM169 : (169 : ℝ) ≤ (pellM k : ℝ) := by exact_mod_cast oneSixtyNine_le_pellM hk
  have hr_nonneg : (0 : ℝ) ≤ (pellMod k : ℝ) / 261 := by positivity
  have hr_hi : (pellMod k : ℝ) ≤ 260 := by exact_mod_cast pellMod_le_twoSixty k
  have herr_pos : (0 : ℝ) < 5119 / (22707 * (pellM k : ℝ)) := by positivity
  have herr_hi : 5121 / (22707 * (pellM k : ℝ)) < 1 / 261 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  exact step_partDens (x := cfVal4 k) (b := q4) (by linarith) (by linarith)

/-- For every $k \ge 3$, the linear partial denominator $\mathrm{PQ}_4$ of $\sqrt{R_{N_k}}$ equals
$\lfloor (10 M_k - 261) / 261 \rfloor$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_four {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 4 =
      some (⌊(10 * (pellM k : ℝ) - 261) / 261⌋ : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [show (4 : ℕ) = 3 + 1 by rfl, (cf_root_partDens hk1).2.2 3, (cfVal0_step hk1).2 2,
    (cfVal1_step hk1).2.2 1, (cfVal2_step hk2).2.2 0, (cfVal3_step hk).2.1,
    (cfVal4_step hk).1, floor_ten_mul_pellM_sub_div]

/-- Real floor identity $\lfloor 261 / r_k \rfloor = 261 / r_k$ matching Euclidean integer
division for every $k \in \mathbb{N}$ (guarded by $r_k \ge 1$). -/
theorem floor_twoSixtyOne_div_pellMod (k : ℕ) :
    ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ = (261 : ℤ) / (pellMod k : ℤ) := by
  set r : ℕ := pellMod k
  have hr_pos : 0 < r := pellMod_pos k
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  set q : ℕ := 261 / r
  set rho : ℕ := 261 % r
  have heuc_nat : r * q + rho = 261 := Nat.div_add_mod 261 r
  have hrho_lt : rho < r := Nat.mod_lt 261 hr_pos
  have hdiv : (261 : ℝ) / (r : ℝ) = (q : ℝ) + (rho : ℝ) / (r : ℝ) := by
    have hcast : (261 : ℝ) = (r : ℝ) * (q : ℝ) + (rho : ℝ) := by exact_mod_cast heuc_nat.symm
    rw [hcast]; field_simp [hr_real.ne']
  have hfr_lo : (0 : ℝ) ≤ (rho : ℝ) / (r : ℝ) := by positivity
  have hfr_hi : (rho : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_real).mpr (by exact_mod_cast hrho_lt)
  have hq_int : ((q : ℕ) : ℤ) = (261 : ℤ) / (r : ℤ) := Int.natCast_ediv 261 r
  rw [hdiv, ← hq_int]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Compatibility between the real-floor expression $\lfloor 261 / r_k \rfloor + \epsilon_k$ and
`pqFiveFormula k`. -/
theorem floor_twoSixtyOne_div_pellMod_add_pellEps_eq_pqFiveFormula (k : ℕ) :
    ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k = pqFiveFormula k := by
  rw [floor_twoSixtyOne_div_pellMod, pqFiveFormula_def]

private lemma pellM_mul_pellMod_mul_mod_ge {k : ℕ} (hk : 3 ≤ k)
    (hndvd : ¬ ((pellMod k : ℤ) ∣ 261)) :
    15363 ≤ pellM k * (pellMod k * (261 % pellMod k)) := by
  obtain rfl | rfl | hk5 : k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  · simp [pellM_three, pellMod_three]
  · simp [pellM_four, pellMod_four]
  · have hM := fiveSevenFourOne_le_pellM hk5
    have horb := pellMod_orbit_mul_le hndvd
    exact le_trans (by norm_num : 15363 ≤ 5741 * 10) (Nat.mul_le_mul hM (by omega))

/-- For every $k \ge 3$ in the non-divisor case $r_k \nmid 261$, the fifth partial denominator
$\mathrm{PQ}_5$ of $\sqrt{R_{N_k}}$ equals $\lfloor 261 / r_k \rfloor$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_five_of_not_dvd {k : ℕ} (hk : 3 ≤ k)
    (hndvd : ¬ ((pellMod k : ℤ) ∣ 261)) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 5 =
      some (⌊(261 : ℝ) / (pellMod k : ℝ)⌋ : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  rw [show (5 : ℕ) = 4 + 1 by rfl, (cf_root_partDens hk1).2.2 4, (cfVal0_step hk1).2 3,
    (cfVal1_step hk1).2.2 2, (cfVal2_step hk2).2.2 1, (cfVal3_step hk).2.2 0,
    (cfVal4_step hk).2.1]
  congr 1
  obtain ⟨hd_lo, hd_hi⟩ := delta5_bounds hk
  set d5 : ℝ := cfVal4 k - (((10 * (pellM k : ℤ) - 261) / 261 : ℤ) : ℝ)
  set r : ℕ := pellMod k
  set q5 : ℕ := 261 / r
  set rho : ℕ := 261 % r
  have hr_pos : 0 < r := pellMod_pos k
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
  have hd5_gt : (r : ℝ) / 261 < d5 := by
    linarith [show (0 : ℝ) < 5119 / (22707 * (pellM k : ℝ)) by positivity]
  have hd5_pos : 0 < d5 := (by positivity : (0 : ℝ) < (r : ℝ) / 261).trans hd5_gt
  have heuc_nat : r * q5 + rho = 261 := Nat.div_add_mod 261 r
  have hrho_lt : rho < r := Nat.mod_lt 261 hr_pos
  have hrho_pos : 1 ≤ rho := one_le_twoSixtyOne_mod_pellMod hndvd
  have hr_le : r ≤ 260 := pellMod_le_twoSixty k
  have hq5_pos : 1 ≤ q5 := Nat.div_pos (by omega : r ≤ 261) hr_pos
  have hfloor_eq : ⌊(261 : ℝ) / (r : ℝ)⌋ = (q5 : ℤ) := by
    rw [floor_twoSixtyOne_div_pellMod]; exact (Int.natCast_ediv 261 r).symm
  rw [hfloor_eq]; congr 1; dsimp [cfVal5]
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · refine le_of_lt ((lt_div_iff₀ hd5_pos).mpr ?_)
    have hq_real : (0 : ℝ) < (q5 : ℝ) := by exact_mod_cast hq5_pos
    have hmul_hi : (q5 : ℝ) * d5 < (q5 : ℝ) * ((r : ℝ) / 261 + 5121 / (22707 * (pellM k : ℝ))) :=
      mul_lt_mul_of_pos_left hd_hi hq_real
    have hprod_nat : 5121 * q5 < 87 * pellM k * rho := by
      have h15363 : 15363 ≤ pellM k * (r * rho) := pellM_mul_pellMod_mul_mod_ge hk hndvd
      refine Nat.lt_of_mul_lt_mul_right (a := r) ?_
      calc
        5121 * q5 * r = 5121 * (r * q5) := by ring
        _ < 5121 * 261 := by omega
        _ = 87 * 15363 := by norm_num
        _ ≤ 87 * (pellM k * (r * rho)) := Nat.mul_le_mul_left 87 h15363
        _ = 87 * pellM k * rho * r := by ring
    have hprod_real : (5121 : ℝ) * (q5 : ℝ) < 87 * (pellM k : ℝ) * (rho : ℝ) := by
      exact_mod_cast hprod_nat
    have hqr_cast : (r : ℝ) * (q5 : ℝ) = 261 - (rho : ℝ) := by
      have : (r : ℝ) * (q5 : ℝ) + (rho : ℝ) = 261 := by exact_mod_cast heuc_nat
      linarith
    have hid : 1 - (q5 : ℝ) * ((r : ℝ) / 261 + 5121 / (22707 * (pellM k : ℝ))) =
        (87 * (pellM k : ℝ) * (rho : ℝ) - 5121 * (q5 : ℝ)) / (22707 * (pellM k : ℝ)) := by
      field_simp [hM0.ne']
      linarith [congrArg (· * (87 * (pellM k : ℝ))) hqr_cast]
    have hrem_pos : 0 < 1 - (q5 : ℝ) * ((r : ℝ) / 261 + 5121 / (22707 * (pellM k : ℝ))) := by
      rw [hid]; exact div_pos (by linarith) (by positivity)
    push_cast; linarith
  · have hinv_lt : 1 / d5 < 261 / (r : ℝ) := (div_lt_div_iff₀ hd5_pos hr_real).mpr (by linarith)
    have h261_lt : (261 : ℝ) / (r : ℝ) < (q5 : ℝ) + 1 := by
      rw [div_lt_iff₀ hr_real]
      have hc : (r : ℝ) * (q5 : ℝ) + (rho : ℝ) = 261 := by exact_mod_cast heuc_nat
      have hlt : (rho : ℝ) < (r : ℝ) := by exact_mod_cast hrho_lt
      linarith
    push_cast; linarith

/-- For every $k \ge 3$ in the divisor case $r_k \mid 261$ (equivalently $r_k = 29$ and
$k \equiv 57, 62 \pmod{60}$), the fifth partial denominator $\mathrm{PQ}_5$ of $\sqrt{R_{N_k}}$
equals $\lfloor 261 / r_k \rfloor - 1 = 8$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_five_of_dvd {k : ℕ} (hk : 3 ≤ k)
    (hdvd : (pellMod k : ℤ) ∣ 261) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 5 =
      some ((⌊(261 : ℝ) / (pellMod k : ℝ)⌋ - 1 : ℤ) : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hr29 : pellMod k = 29 := (pellMod_dvd_twoSixtyOne_iff_eq_twentyNine k).mp hdvd
  have hk57 : 57 ≤ k := fiftySeven_le_of_dvd_of_three_le hdvd hk
  have hM5741 : (5741 : ℝ) ≤ (pellM k : ℝ) := by
    exact_mod_cast fiveSevenFourOne_le_pellM (by omega : 5 ≤ k)
  rw [show (5 : ℕ) = 4 + 1 by rfl, (cf_root_partDens hk1).2.2 4, (cfVal0_step hk1).2 3,
    (cfVal1_step hk1).2.2 2, (cfVal2_step hk2).2.2 1, (cfVal3_step hk).2.2 0,
    (cfVal4_step hk).2.1]
  congr 1
  obtain ⟨hd_lo, hd_hi⟩ := delta5_bounds hk
  rw [hr29] at hd_lo hd_hi ⊢
  have hfl29 : ⌊(261 : ℝ) / ((29 : ℕ) : ℝ)⌋ = 9 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl29]; norm_num
  set d5 : ℝ := cfVal4 k - (((10 * (pellM k : ℤ) - 261) / 261 : ℤ) : ℝ)
  have h29 : ((29 : ℕ) : ℝ) / 261 = 1 / 9 := by norm_num
  have hd5_gt : (1 : ℝ) / 9 < d5 := by
    linarith [show (0 : ℝ) < 5119 / (22707 * (pellM k : ℝ)) by positivity]
  have hd5_lt : d5 < 1 / 8 := by
    have herr : 5121 / (22707 * (pellM k : ℝ)) < 1 / 72 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hd5_pos : 0 < d5 := by linarith
  dsimp [cfVal5]
  have hfl8 : ⌊1 / d5⌋ = 8 := Int.floor_eq_iff.mpr
    ⟨le_of_lt ((lt_div_iff₀ hd5_pos).mpr (by norm_num; linarith)),
      (div_lt_iff₀ hd5_pos).mpr (by norm_num; linarith)⟩
  rw [hfl8]; norm_num

/-- For every $k \ge 3$, the fifth partial denominator $\mathrm{PQ}_5$ of $\sqrt{R_{N_k}}$ equals
$\lfloor 261 / r_k \rfloor + \epsilon_k$. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_five {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 5 =
      some ((⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k : ℤ) : ℝ) := by
  by_cases hdvd : (pellMod k : ℤ) ∣ 261
  · rw [pellEps_of_dvd hdvd, ← sub_eq_add_neg]
    exact sqrt_zeta3Tail_pellIndex_partDen_five_of_dvd hk hdvd
  · rw [pellEps_of_not_dvd hdvd, add_zero]
    exact sqrt_zeta3Tail_pellIndex_partDen_five_of_not_dvd hk hdvd

/-- Equivalent formulation expressing the fifth partial denominator of $\sqrt{R_{N_k}}$ directly as
`pqFiveFormula k`. -/
theorem sqrt_zeta3Tail_pellIndex_partDen_five_eq_pqFiveFormula {k : ℕ} (hk : 3 ≤ k) :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))).partDens.get? 5 =
      some (pqFiveFormula k : ℝ) := by
  rw [sqrt_zeta3Tail_pellIndex_partDen_five hk,
    floor_twoSixtyOne_div_pellMod_add_pellEps_eq_pqFiveFormula]

/-! ### Main Theorem, asymptotic growth rates, concrete witnesses, and sharpness -/

/-- For all $k \ge 3$, the simple continued fraction of $\sqrt{\zeta(3) - S_{N_k}}$ at the Pell
index $N_k = (Q_{2k+1} - 1) / 2$ has head term $0$ and begins with the six partial quotients
$M_k - 1$, $1$, $6 M_k^3 + 12 M_k - 2$, $1$, $\lfloor (10 M_k - 261) / 261 \rfloor$, and
$\lfloor 261 / r_k \rfloor + \epsilon_k$, where $M_k = P_{2k+1}$ and $r_k = (10 M_k) \bmod 261$. -/
theorem sqrt_zeta3Tail_pellIndex_continuedFraction {k : ℕ} (hk : 3 ≤ k) :
    let g := GenContFract.of (Real.sqrt (zeta3Tail (pellIndex k)))
    g.h = 0 ∧
      g.partDens.get? 0 = some ((pellM k : ℝ) - 1) ∧
      g.partDens.get? 1 = some 1 ∧
      g.partDens.get? 2 = some (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 2) ∧
      g.partDens.get? 3 = some 1 ∧
      g.partDens.get? 4 = some (⌊(10 * (pellM k : ℝ) - 261) / 261⌋ : ℝ) ∧
      g.partDens.get? 5 = some ((⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k : ℤ) : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  exact ⟨sqrt_zeta3Tail_pellIndex_cf_h hk1,
    sqrt_zeta3Tail_pellIndex_partDen_zero hk1,
    sqrt_zeta3Tail_pellIndex_partDen_one hk1,
    sqrt_zeta3Tail_pellIndex_partDen_two hk,
    sqrt_zeta3Tail_pellIndex_partDen_three hk,
    sqrt_zeta3Tail_pellIndex_partDen_four hk,
    sqrt_zeta3Tail_pellIndex_partDen_five hk⟩

/-- Divergence $M_k \to \infty$ as $k \to \infty$. -/
theorem tendsto_pellM_atTop :
    Filter.Tendsto (fun k : ℕ ↦ (pellM k : ℝ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun k ↦ by exact_mod_cast pellM_strictMono.id_le k)
    tendsto_natCast_atTop_atTop

private lemma tendsto_inv_pellM_atTop :
    Filter.Tendsto (fun k : ℕ ↦ ((pellM k : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_pellM_atTop

/-- Asymptotic growth rate $\mathrm{PQ}_0 / M_k = (M_k - 1) / M_k \to 1$ as $k \to \infty$. -/
theorem tendsto_partDen_zero_div_pellM :
    Filter.Tendsto (fun k : ℕ ↦ ((pellM k : ℝ) - 1) / (pellM k : ℝ)) Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ 1 - ((pellM k : ℝ))⁻¹) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_pellM_atTop
  rw [sub_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  have hM0 : (pellM k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellM_pos k)).ne'
  field_simp [hM0]

/-- Anomalous cubic growth rate $\mathrm{PQ}_2 / M_k^3 = (6 M_k^3 + 12 M_k - 2) / M_k^3 \to 6$ as
$k \to \infty$. -/
theorem tendsto_partDen_two_div_pellM_cube :
    Filter.Tendsto
      (fun k : ℕ ↦ (6 * (pellM k : ℝ) ^ 3 + 12 * (pellM k : ℝ) - 2) / (pellM k : ℝ) ^ 3)
      Filter.atTop (𝓝 6) := by
  have h2 : Filter.Tendsto (fun k : ℕ ↦ 12 * (((pellM k : ℝ))⁻¹ ^ 2)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_pellM_atTop.pow 2)
  have h3 : Filter.Tendsto (fun k : ℕ ↦ 2 * (((pellM k : ℝ))⁻¹ ^ 3)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_pellM_atTop.pow 3)
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ 6 + 12 * (((pellM k : ℝ))⁻¹ ^ 2) - 2 * (((pellM k : ℝ))⁻¹ ^ 3))
      Filter.atTop (𝓝 6) := by
    simpa using (tendsto_const_nhds.add h2).sub h3
  refine hlim.congr fun k ↦ ?_
  have hM0 : (pellM k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pellM_pos k)).ne'
  field_simp [hM0]

/-- Linear growth rate $\mathrm{PQ}_4 / M_k = \lfloor (10 M_k - 261) / 261 \rfloor / M_k \to
10 / 261$ as $k \to \infty$. -/
theorem tendsto_partDen_four_div_pellM :
    Filter.Tendsto (fun k : ℕ ↦ (⌊(10 * (pellM k : ℝ) - 261) / 261⌋ : ℝ) / (pellM k : ℝ))
      Filter.atTop (𝓝 (10 / 261)) := by
  have hlo_lim : Filter.Tendsto
      (fun k : ℕ ↦ (10 : ℝ) / 261 - (522 / 261) * ((pellM k : ℝ))⁻¹)
      Filter.atTop (𝓝 (10 / 261)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_pellM_atTop)
  have hhi_lim : Filter.Tendsto (fun _ : ℕ ↦ (10 : ℝ) / 261) Filter.atTop (𝓝 (10 / 261)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim (fun k ↦ ?_) (fun k ↦ ?_)
  · have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
    have hfl_gt : (10 * (pellM k : ℝ) - 261) / 261 - 1 <
        (⌊(10 * (pellM k : ℝ) - 261) / 261⌋ : ℝ) := Int.sub_one_lt_floor _
    have heq : (10 : ℝ) / 261 - (522 / 261) * ((pellM k : ℝ))⁻¹ =
        ((10 * (pellM k : ℝ) - 261) / 261 - 1) / (pellM k : ℝ) := by
      field_simp [hM0.ne']; ring
    rw [heq]
    exact (div_le_div_iff_of_pos_right hM0).mpr hfl_gt.le
  · have hM0 : (0 : ℝ) < (pellM k : ℝ) := by exact_mod_cast pellM_pos k
    have hfl_le : (⌊(10 * (pellM k : ℝ) - 261) / 261⌋ : ℝ) ≤
        (10 * (pellM k : ℝ) - 261) / 261 := Int.floor_le _
    rw [div_le_iff₀ hM0]
    linarith [show (10 : ℝ) / 261 * (pellM k : ℝ) = 10 * (pellM k : ℝ) / 261 by ring]

/-- Uniform boundedness $1 \le \lfloor 261 / r_k \rfloor + \epsilon_k \le 261$ of the fifth partial
quotient expression across all $k \in \mathbb{N}$. -/
theorem partDen_five_formula_mem_Icc_twoSixtyOne (k : ℕ) :
    1 ≤ ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k ∧
      ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k ≤ 261 := by
  rw [floor_twoSixtyOne_div_pellMod_add_pellEps_eq_pqFiveFormula]
  obtain ⟨hlo, hhi⟩ := pqFiveFormula_mem_Icc k
  exact ⟨hlo, by omega⟩

/-- Sharp uniform boundedness $1 \le \lfloor 261 / r_k \rfloor + \epsilon_k \le 32$ of the fifth
partial quotient expression across all $k \in \mathbb{N}$ (with $32$ attained at $k = 6$). -/
theorem partDen_five_formula_mem_Icc_thirtyTwo (k : ℕ) :
    1 ≤ ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k ∧
      ⌊(261 : ℝ) / (pellMod k : ℝ)⌋ + pellEps k ≤ 32 := by
  rw [floor_twoSixtyOne_div_pellMod_add_pellEps_eq_pqFiveFormula]
  exact pqFiveFormula_mem_Icc k

/-- Concrete intended-domain evaluation at $k = 3$ ($N_3 = 119$, $M_3 = 169$, $r_3 = 124$): the
simple continued fraction of $\sqrt{\zeta(3) - S_{119}}$ begins with
$[0;\, 168,\, 1,\, 28962880,\, 1,\, 5,\, 2]$. -/
theorem sqrt_zeta3Tail_pellIndex_three_witness :
    let g := GenContFract.of (Real.sqrt (zeta3Tail 119))
    g.h = 0 ∧
      g.partDens.get? 0 = some 168 ∧
      g.partDens.get? 1 = some 1 ∧
      g.partDens.get? 2 = some 28962880 ∧
      g.partDens.get? 3 = some 1 ∧
      g.partDens.get? 4 = some 5 ∧
      g.partDens.get? 5 = some 2 := by
  obtain ⟨hh, h0, h1, h2, h3, h4, h5⟩ :=
    sqrt_zeta3Tail_pellIndex_continuedFraction (k := 3) (by decide)
  rw [pellIndex_three] at hh h0 h1 h2 h3 h4 h5
  rw [pellM_three] at h0 h2 h4
  rw [pellMod_three] at h5
  have heps : pellEps 3 = 0 := pellEps_of_not_dvd (by rw [pellMod_three]; decide)
  have hf4 : ⌊(10 * ((169 : ℕ) : ℝ) - 261) / 261⌋ = 5 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf5 : ⌊(261 : ℝ) / ((124 : ℕ) : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hf4] at h4
  rw [heps, hf5] at h5
  norm_num at h0 h2 h4 h5
  exact ⟨hh, h0, h1, h2, h3, h4, h5⟩

/-- Concrete intended-domain evaluation at $k = 4$ ($N_4 = 696$, $M_4 = 985$, $r_4 = 193$): the
simple continued fraction of $\sqrt{\zeta(3) - S_{696}}$ begins with
$[0;\, 984,\, 1,\, 5734041568,\, 1,\, 36,\, 1]$. -/
theorem sqrt_zeta3Tail_pellIndex_four_witness :
    let g := GenContFract.of (Real.sqrt (zeta3Tail 696))
    g.h = 0 ∧
      g.partDens.get? 0 = some 984 ∧
      g.partDens.get? 1 = some 1 ∧
      g.partDens.get? 2 = some 5734041568 ∧
      g.partDens.get? 3 = some 1 ∧
      g.partDens.get? 4 = some 36 ∧
      g.partDens.get? 5 = some 1 := by
  obtain ⟨hh, h0, h1, h2, h3, h4, h5⟩ :=
    sqrt_zeta3Tail_pellIndex_continuedFraction (k := 4) (by decide)
  rw [pellIndex_four] at hh h0 h1 h2 h3 h4 h5
  rw [pellM_four] at h0 h2 h4
  rw [pellMod_four] at h5
  have heps : pellEps 4 = 0 := pellEps_of_not_dvd (by rw [pellMod_four]; decide)
  have hf4 : ⌊(10 * ((985 : ℕ) : ℝ) - 261) / 261⌋ = 36 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf5 : ⌊(261 : ℝ) / ((193 : ℕ) : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hf4] at h4
  rw [heps, hf5] at h5
  norm_num at h0 h2 h4 h5
  exact ⟨hh, h0, h1, h2, h3, h4, h5⟩

/-- Concrete non-vacuity witness for the exceptional divisor branch $r_k \mid 261$ at $k = 57$:
$r_{57} = 29 \mid 261$, $\epsilon_{57} = -1$, and the fifth partial quotient equals $8 = 9 - 1$. -/
theorem sqrt_zeta3Tail_pellIndex_fiftySeven_partDen_five :
    (pellMod 57 : ℤ) ∣ 261 ∧
      pellEps 57 = -1 ∧
      (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 57)))).partDens.get? 5 = some 8 := by
  have hdvd : (pellMod 57 : ℤ) ∣ 261 := by rw [pellMod_fiftySeven]; decide
  have heps : pellEps 57 = -1 := pellEps_of_dvd hdvd
  refine ⟨hdvd, heps, ?_⟩
  rw [sqrt_zeta3Tail_pellIndex_partDen_five (k := 57) (by decide), pellMod_fiftySeven, heps]
  have hf : ⌊(261 : ℝ) / ((29 : ℕ) : ℝ)⌋ = 9 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hf]; norm_num

/-- Sharpness of $k \ge 2$ for the cubic formula: at $k = 1$ ($N_1 = 3$, $M_1 = 5$), the second
partial denominator of $\sqrt{\zeta(3) - S_3}$ does not equal $6 M_1^3 + 12 M_1 - 2 = 808$ (since
$1 / \varepsilon_1 - 1 \in (803, 805)$). -/
theorem not_partDen_two_formula_at_one :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 1)))).partDens.get? 2 ≠
      some (6 * (pellM 1 : ℝ) ^ 3 + 12 * (pellM 1 : ℝ) - 2) := by
  have hk1 : 1 ≤ 1 := le_rfl
  have habs := abs_le.mp (pellRemainder_approx_tight hk1)
  rw [pellM_one] at habs ⊢
  have he_hi : pellRemainder 1 < (1 : ℝ) / 804 := by norm_num at habs; linarith [habs.2]
  have he_lo : (1 : ℝ) / 806 < pellRemainder 1 := by norm_num at habs; linarith [habs.1]
  have he0 : 0 < pellRemainder 1 := by linarith
  have hx2_hi : cfVal2 1 < 805 := by
    rw [cfVal2_eq hk1]
    have : 1 / pellRemainder 1 < 806 := (div_lt_iff₀ he0).mpr (by linarith)
    linarith
  have hfl_le : ⌊cfVal2 1⌋ ≤ 804 := (Int.floor_le_iff).mpr (by norm_num; exact hx2_hi)
  have hp2 : (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 1)))).partDens.get? 2 =
      some (⌊cfVal2 1⌋ : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, (cf_root_partDens hk1).2.2 1, (cfVal0_step hk1).2 0,
      (cfVal1_step hk1).2.1]
  rw [hp2]
  intro hEq
  injection hEq with hval
  have h808 : (6 * ((5 : ℕ) : ℝ) ^ 3 + 12 * ((5 : ℕ) : ℝ) - 2) = 808 := by norm_num
  rw [h808] at hval
  have hcast : (⌊cfVal2 1⌋ : ℝ) ≤ 804 := by exact_mod_cast hfl_le
  linarith

/-- At $k = 2$ ($N_2 = 20$, $M_2 = 29$), the formula $\lfloor (10 M_2 - 261) / 261 \rfloor$
evaluates to $0$. -/
theorem floor_ten_mul_pellM_two_sub_div :
    ⌊(10 * (pellM 2 : ℝ) - 261) / 261⌋ = 0 := by
  rw [pellM_two]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Exact evaluation at $k = 2$ ($N_2 = 20$, $M_2 = 29$): the third partial denominator of
$\sqrt{\zeta(3) - S_{20}}$ equals $9 \neq 1$, demonstrating sharpness of $k \ge 3$ for
$\mathrm{PQ}_3 = 1$. -/
theorem sqrt_zeta3Tail_pellIndex_two_partDen_three :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 2)))).partDens.get? 3 = some 9 := by
  have hk1 : 1 ≤ 2 := by decide
  have hk2 : 2 ≤ 2 := le_rfl
  rw [show (3 : ℕ) = 2 + 1 by rfl, (cf_root_partDens hk1).2.2 2, (cfVal0_step hk1).2 1,
    (cfVal1_step hk1).2.2 0, (cfVal2_step hk2).2.1]
  have habs := abs_le.mp (pellRemainder_approx hk1)
  rw [pellM_two] at habs
  have he0 : 0 < pellRemainder 2 := pellRemainder_pos hk1
  have hinv_lo : 146681 + (26 : ℝ) / 250 < 1 / pellRemainder 2 := by
    rw [lt_div_iff₀ he0]; norm_num at habs ⊢; linarith [habs.2]
  have hinv_hi : 1 / pellRemainder 2 < 146681 + (27 : ℝ) / 250 := by
    rw [div_lt_iff₀ he0]; norm_num at habs ⊢; linarith [habs.1]
  have hc3 : cfVal3 2 = 1 / (1 / pellRemainder 2 - 146681) := by
    rw [cfVal3_eq hk1, pellM_two]; norm_num
  have hd_pos : 0 < 1 / pellRemainder 2 - 146681 := by linarith
  have hx3_lo : 9 < cfVal3 2 := by rw [hc3]; exact (lt_div_iff₀ hd_pos).mpr (by linarith)
  have hx3_hi : cfVal3 2 < 10 := by rw [hc3]; exact (div_lt_iff₀ hd_pos).mpr (by linarith)
  have hfl : ⌊cfVal3 2⌋ = 9 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]; norm_num

/-- Exact evaluation at $k = 2$ ($N_2 = 20$, $M_2 = 29$): the fourth partial denominator of
$\sqrt{\zeta(3) - S_{20}}$ equals $2$. -/
theorem sqrt_zeta3Tail_pellIndex_two_partDen_four :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 2)))).partDens.get? 4 = some 2 := by
  have hk1 : 1 ≤ 2 := by decide
  have hk2 : 2 ≤ 2 := le_rfl
  have habs := abs_le.mp (pellRemainder_approx hk1)
  rw [pellM_two] at habs
  have he0 : 0 < pellRemainder 2 := pellRemainder_pos hk1
  have hinv_lo : 146681 + (2 : ℝ) / 19 < 1 / pellRemainder 2 := by
    rw [lt_div_iff₀ he0]; norm_num at habs ⊢; linarith [habs.2]
  have hinv_hi : 1 / pellRemainder 2 < 146681 + (3 : ℝ) / 28 := by
    rw [div_lt_iff₀ he0]; norm_num at habs ⊢; linarith [habs.1]
  have hc3 : cfVal3 2 = 1 / (1 / pellRemainder 2 - 146681) := by
    rw [cfVal3_eq hk1, pellM_two]; norm_num
  have hd_pos : 0 < 1 / pellRemainder 2 - 146681 := by linarith
  have hx3_lo : 9 + (1 : ℝ) / 3 < cfVal3 2 := by
    rw [hc3]; exact (lt_div_iff₀ hd_pos).mpr (by linarith)
  have hx3_hi : cfVal3 2 < 9 + (1 : ℝ) / 2 := by
    rw [hc3]; exact (div_lt_iff₀ hd_pos).mpr (by linarith)
  obtain ⟨_, hp0, _⟩ := step_partDens (x := cfVal3 2) (b := 9)
    (by norm_num; linarith) (by norm_num; linarith)
  rw [show (4 : ℕ) = 3 + 1 by rfl, (cf_root_partDens hk1).2.2 3, (cfVal0_step hk1).2 2,
    (cfVal1_step hk1).2.2 1, (cfVal2_step hk2).2.2 0, hp0]
  have hd4_pos : 0 < cfVal3 2 - ((9 : ℤ) : ℝ) := by norm_num; linarith
  have hfl4 : ⌊1 / (cfVal3 2 - ((9 : ℤ) : ℝ))⌋ = 2 := Int.floor_eq_iff.mpr
    ⟨le_of_lt ((lt_div_iff₀ hd4_pos).mpr (by norm_num; linarith)),
      (div_lt_iff₀ hd4_pos).mpr (by norm_num; linarith)⟩
  rw [hfl4]; norm_num

/-- Sharpness of the threshold $k \ge 3$ in the main theorem: at $k = 2$ ($N_2 = 20$, $M_2 = 29$),
every partial denominator of `GenContFract.of` is at least $1$, whereas
$\lfloor (10 M_2 - 261) / 261 \rfloor = 0$, so the fourth partial denominator does not match the
formula of the main theorem. -/
theorem not_main_cf_formula_at_two :
    (GenContFract.of (Real.sqrt (zeta3Tail (pellIndex 2)))).partDens.get? 4 ≠
      some (⌊(10 * (pellM 2 : ℝ) - 261) / 261⌋ : ℝ) := by
  intro h
  have hone : (1 : ℝ) ≤ (⌊(10 * (pellM 2 : ℝ) - 261) / 261⌋ : ℝ) :=
    GenContFract.of_one_le_get?_partDen h
  rw [floor_ten_mul_pellM_two_sub_div] at hone
  norm_num at hone

end Papers.arxiv_2607_04077

end
