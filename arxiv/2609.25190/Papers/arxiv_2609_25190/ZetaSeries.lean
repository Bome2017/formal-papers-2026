module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, "On the Euler transform
   and the floor function", arXiv:2609.25190, https://arxiv.org/abs/2609.25190. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2609_25190.EulerTransform

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Floor-Weighted Series Involving the Riemann Zeta Function

This module formalizes Section 3.3 of Robert Frontczak,
*On the Euler transform and the floor function* (`arXiv:2609.25190`), establishing special values
and functional equations for the digamma, trigamma (`Real.polygamma 1`), and Gamma functions
(including Kölbig's evaluation of `\psi'(3/4)` via the Catalan constant `catalanConstant`),
generating series for `\zeta(n)` and `\zeta(n) - 1`, and all four propositions (`\eqref{zeta1}`–
`\eqref{zeta10}`) in both `HasSum` and `tsum` forms, proved under standard Lean axioms.

## Main declarations

- `catalanConstant`, `catalanConstant_def`, `summable_catalanConstant_series`,
  `hasSum_catalanConstant`.
- `digamma_one_add_complex`, `digamma_one_add_real`, `digamma_one_half`, `digamma_one_fourth`,
  `digamma_three_fourths`, `digamma_five_fourths`, `digamma_three_halves`,
  `digamma_seven_fourths`, `polygamma_one_one_fourth`, `polygamma_one_three_fourths`,
  `Gamma_three_fourths_div_five_fourths`.
- `hasSum_riemannZeta_mul_pow_complex`, `hasSum_riemannZeta_mul_pow_real`,
  `hasSum_riemannZeta_odd_mul_pow_real`, `tsum_riemannZeta_odd_half`,
  `erratum_odd_zeta_gf_lower_index`, `hasSum_riemannZeta_div_mul_pow_real`,
  `hasSum_riemannZeta_odd_div_mul_pow_real`, `tsum_riemannZeta_odd_div_half`,
  `hasSum_riemannZeta_sub_one_mul_pow_real`, `hasSum_riemannZeta_sub_one_div_mul_pow_real`,
  `hasSum_riemannZeta_odd_sub_one`, `tsum_riemannZeta_odd_sub_one`.
- Propositions 13–16 (`\eqref{zeta1}`–`\eqref{zeta10}`):
  - `hasSum_floor_zeta_div_two_pow`, `tsum_floor_zeta_div_two_pow`,
    `hasSum_floor_zeta_div_four_pow`, `tsum_floor_zeta_div_four_pow`.
  - `hasSum_floor_zeta_div_mul_two_pow`, `tsum_floor_zeta_div_mul_two_pow`,
    `hasSum_floor_zeta_div_mul_four_pow`, `tsum_floor_zeta_div_mul_four_pow`.
  - `hasSum_floor_zeta_sub_one`, `tsum_floor_zeta_sub_one`,
    `hasSum_floor_zeta_sub_one_div`, `tsum_floor_zeta_sub_one_div`,
    `hasSum_floor_zeta_sub_one_div_two_pow`, `tsum_floor_zeta_sub_one_div_two_pow`,
    `hasSum_floor_zeta_sub_one_div_four_pow`, `tsum_floor_zeta_sub_one_div_four_pow`.
  - `hasSum_floor_alt_zeta_div_two_pow`, `tsum_floor_alt_zeta_div_two_pow`,
    `hasSum_floor_odd_zeta_div_four_pow`, `tsum_floor_odd_zeta_div_four_pow`,
    `tsum_nat_odd_zeta_div_four_pow`.

## Source correspondence

- `arxiv-2609.25190` (`arXiv:2609.25190`, Section 3.3, lines 540–673):
  - Catalan constant `G` (L562–563): `catalanConstant`, `hasSum_catalanConstant`.
  - Functional equation `\eqref{fkt_eq}` (L596), Kölbig's `\psi'(3/4)` (L589–592), Gamma ratio
    (L631), and digamma values at `1/4, 1/2, 3/4, 5/4, 3/2, 7/4`: `digamma_one_add_complex`,
    `digamma_one_add_real`, `polygamma_one_three_fourths`, `Gamma_three_fourths_div_five_fourths`,
    `digamma_one_half`, `digamma_one_fourth`, `digamma_three_fourths`, `digamma_five_fourths`,
    `digamma_three_halves`, `digamma_seven_fourths`.
  - Generating series `\eqref{zeta_gf1}` (L568), L580, L593, `\eqref{zeta_gf2}` (L618), L625,
    L629, L654, L656: `hasSum_riemannZeta_mul_pow_complex`, `hasSum_riemannZeta_mul_pow_real`,
    `tsum_riemannZeta_odd_half`, `hasSum_riemannZeta_odd_mul_pow_real`,
    `hasSum_riemannZeta_div_mul_pow_real`, `tsum_riemannZeta_odd_div_half`,
    `hasSum_riemannZeta_odd_div_mul_pow_real`, `hasSum_riemannZeta_sub_one_div_mul_pow_real`,
    `hasSum_riemannZeta_odd_sub_one`.
  - Proposition 13 (`\eqref{zeta1}`, `\eqref{zeta2}`, L552–602): `hasSum_floor_zeta_div_two_pow`,
    `tsum_floor_zeta_div_two_pow`, `hasSum_floor_zeta_div_four_pow`,
    `tsum_floor_zeta_div_four_pow`.
  - Proposition 14 (`\eqref{zeta3}`, `\eqref{zeta4}`, L604–633):
    `hasSum_floor_zeta_div_mul_two_pow`, `tsum_floor_zeta_div_mul_two_pow`,
    `hasSum_floor_zeta_div_mul_four_pow`, `tsum_floor_zeta_div_mul_four_pow`.
  - Proposition 15 (`\eqref{zeta5}`–`\eqref{zeta8}`, L635–659): `hasSum_floor_zeta_sub_one`,
    `tsum_floor_zeta_sub_one`, `hasSum_floor_zeta_sub_one_div`, `tsum_floor_zeta_sub_one_div`,
    `hasSum_floor_zeta_sub_one_div_two_pow`, `tsum_floor_zeta_sub_one_div_two_pow`,
    `hasSum_floor_zeta_sub_one_div_four_pow`, `tsum_floor_zeta_sub_one_div_four_pow`.
  - Proposition 16 (`\eqref{zeta9}`, `\eqref{zeta10}`, L663–672):
    `hasSum_floor_alt_zeta_div_two_pow`, `tsum_floor_alt_zeta_div_two_pow`,
    `hasSum_floor_odd_zeta_div_four_pow`, `tsum_floor_odd_zeta_div_four_pow`,
    `tsum_nat_odd_zeta_div_four_pow`.

## Formalization Notes

- **Odd zeta generating series lower index in Proposition 13 (L593)**: Line 593 displays the sum
  from `n = 2`, `\sum_{n=2}^\infty \zeta(2n+1) z^{2n} = -(\psi(1+z) + \psi(1-z))/2 - \gamma`,
  omitting the `n = 1` term `\zeta(3) z^2` (`erratum_odd_zeta_gf_lower_index` proves the mismatch
  at `z = 1/2`). The true identity starts at `n = 1` (`hasSum_riemannZeta_odd_mul_pow_real`),
  which is the form actually applied in L599 to prove `\eqref{zeta2}`.
-/

public section

namespace Papers.arxiv_2609_25190

open Filter Finset
open scoped Topology

/-! ### Section 1: Catalan Constant -/

/-- Catalan's constant `G = ∑' k : ℕ, (-1) ^ k / (2 * k + 1) ^ 2`. -/
noncomputable def catalanConstant : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `catalanConstant`. -/
theorem catalanConstant_def :
    catalanConstant = ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 := by
  rfl

/-- Absolute summability of the defining series for `catalanConstant`. -/
theorem summable_catalanConstant_series :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) := by
  refine (Harmonic.summable_one_div_two_mul_add_one_pow (by decide : 2 ≤ 2)).of_norm_bounded
    fun k ↦ ?_
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]

/-- `HasSum` characterization of `catalanConstant`. -/
theorem hasSum_catalanConstant :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) catalanConstant := by
  rw [catalanConstant_def]
  exact summable_catalanConstant_series.hasSum

/-! ### Section 2: Digamma, Trigamma, and Gamma Identities -/

private lemma forall_nat_ne_neg_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) :=
  fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma forall_nat_complex_ne_neg_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
  have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma forall_int_ne_quarter {k : ℤ} : (1 / 4 : ℝ) ≠ (k : ℝ) := fun hk ↦ by
  have h4 : (1 : ℝ) = (4 * k : ℤ) := by push_cast; linarith
  have h4z : (1 : ℤ) = 4 * k := by exact_mod_cast h4
  omega

private lemma forall_int_ne_quarter_complex {k : ℤ} : (1 / 4 : ℂ) ≠ (k : ℂ) := fun hk ↦ by
  have hre := congrArg Complex.re hk
  have h14 : ((1 / 4 : ℂ)).re = (1 / 4 : ℝ) := by norm_num
  rw [h14, Complex.intCast_re] at hre
  exact forall_int_ne_quarter hre

private lemma cot_pi_mul_quarter : Complex.cot (Real.pi * (1 / 4 : ℂ)) = 1 := by
  have hne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cot_eq_cos_div_sin,
    show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self hne]

/-- Digamma reflection-shift functional equation in `ℂ`:
`ψ(1 + z) = ψ(1 - z) + 1 / z - π * cot(π * z)` for `z ∉ ℤ`. -/
theorem digamma_one_add_complex {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    Complex.digamma (1 + z) =
      Complex.digamma (1 - z) + 1 / z - Real.pi * Complex.cot (Real.pi * z) := by
  have hz_nat : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m ↦ by simpa using hz (-(m : ℤ))
  have h1 := Complex.digamma_apply_add_one z hz_nat
  have h2 := Complex.digamma_one_sub hz
  rw [add_comm z 1] at h1; rw [h1, h2, one_div]; ring

/-- Real digamma reflection-shift functional equation:
`ψ(1 + x) = ψ(1 - x) + 1 / x - π * cot(π * x)` for `x ∉ ℤ`. -/
theorem digamma_one_add_real {x : ℝ} (hx : ∀ n : ℤ, x ≠ (n : ℝ)) :
    Real.digamma (1 + x) =
      Real.digamma (1 - x) + 1 / x - Real.pi * Real.cot (Real.pi * x) := by
  have hxc : ∀ n : ℤ, (x : ℂ) ≠ (n : ℂ) := fun n hn ↦ hx n (by exact_mod_cast hn)
  have hre := congrArg Complex.re (digamma_one_add_complex hxc)
  have h1 : (Complex.digamma (1 + (x : ℂ))).re = Real.digamma (1 + x) := by
    rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal,
      Complex.ofReal_re]
  have h2 : (Complex.digamma (1 - (x : ℂ))).re = Real.digamma (1 - x) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal,
      Complex.ofReal_re]
  have h3 : (Complex.cot (Real.pi * (x : ℂ))).re = Real.cot (Real.pi * x) := by
    rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cot, Complex.ofReal_re]
  rw [h1, Complex.sub_re, Complex.add_re, h2,
    show (1 : ℂ) / (x : ℂ) = ((1 / x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h3] at hre
  exact hre

/-- Special value `Real.digamma (1 / 2) = -γ - 2 * log 2`. -/
theorem digamma_one_half :
    Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  have hre := congrArg Complex.re Complex.digamma_one_half
  have hl : (Complex.digamma (1 / 2 : ℂ)).re = Real.digamma (1 / 2) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.digamma_ofReal,
      Complex.ofReal_re]
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
  rw [hl, hlog2, show -2 * ((Real.log 2 : ℝ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) =
    ((-Real.eulerMascheroniConstant - 2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re] at hre
  exact hre

/-- Special value `Real.digamma (1 / 4) = -γ - π / 2 - 3 * log 2`. -/
theorem digamma_one_fourth :
    Real.digamma (1 / 4) = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  have hdup := Complex.digamma_two_mul (s := (1 / 4 : ℂ)) fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have href := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) fun _ ↦ forall_int_ne_quarter_complex
  rw [cot_pi_mul_quarter, mul_one, show (1 : ℂ) - 1 / 4 = 3 / 4 by ring] at href
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by ring, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by ring, href,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_log zero_le_two] at hdup
  have hreal : Real.digamma (1 / 2) =
      1 / 2 * (Real.digamma (1 / 4) + (Real.digamma (1 / 4) + Real.pi)) + Real.log 2 := by
    have hre := congrArg Complex.re hdup
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  rw [digamma_one_half] at hreal
  linarith

/-- Special value `Real.digamma (3 / 4) = -γ + π / 2 - 3 * log 2`. -/
theorem digamma_three_fourths :
    Real.digamma (3 / 4) = -Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  have href := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) fun _ ↦ forall_int_ne_quarter_complex
  rw [cot_pi_mul_quarter, mul_one, show (1 : ℂ) - 1 / 4 = 3 / 4 by ring,
    show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_add] at href
  have hreal : Real.digamma (3 / 4) = Real.digamma (1 / 4) + Real.pi := by exact_mod_cast href
  rw [hreal, digamma_one_fourth]; ring

/-- Special value `Real.digamma (5 / 4) = 4 - γ - π / 2 - 3 * log 2`. -/
theorem digamma_five_fourths :
    Real.digamma (5 / 4) = 4 - Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos (by norm_num)), digamma_one_fourth]; ring

/-- Special value `Real.digamma (3 / 2) = 2 - γ - 2 * log 2`. -/
theorem digamma_three_halves :
    Real.digamma (3 / 2) = 2 - Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos (by norm_num)), digamma_one_half]; ring

/-- Special value `Real.digamma (7 / 4) = 4 / 3 - γ + π / 2 - 3 * log 2`. -/
theorem digamma_seven_fourths :
    Real.digamma (7 / 4) =
      4 / 3 - Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos (by norm_num)), digamma_three_fourths]
  ring

private lemma hasSum_pair_even_odd {f : ℕ → ℝ} {L : ℝ} (hf : HasSum f L) :
    HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) L := by
  have hpair_s : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) :=
    (hf.summable.comp_injective fun _ _ h ↦ by omega).add
      (hf.summable.comp_injective fun _ _ h ↦ by omega)
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1))) atTop (𝓝 L) := by
    have hsum_eq : ∀ N : ℕ, ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1)) =
        ∑ m ∈ range (2 * N), f m := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega, sum_range_succ,
          sum_range_succ, add_assoc]
    simp_rw [hsum_eq]
    exact hf.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩)
  rw [← tendsto_nhds_unique hpair_s.hasSum.tendsto_sum_nat htend]
  exact hpair_s.hasSum

private lemma polygamma_one_quarter_sub_three_quarters :
    Real.polygamma 1 (1 / 4) - Real.polygamma 1 (3 / 4) = 16 * catalanConstant := by
  have h14 := Real.hasSum_polygamma_of_pos (m := 1) le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
  have h34 := Real.hasSum_polygamma_of_pos (m := 1) le_rfl (by norm_num : (0 : ℝ) < 3 / 4)
  have hdiff : HasSum (fun k : ℕ ↦ 16 / (4 * (k : ℝ) + 1) ^ 2 - 16 / (4 * (k : ℝ) + 3) ^ 2)
      (Real.polygamma 1 (1 / 4) - Real.polygamma 1 (3 / 4)) := by
    refine (h14.sub h34).congr_fun fun k ↦ ?_
    simp only [Nat.factorial_one, Nat.cast_one, show (1 : ℕ) + 1 = 2 by rfl, neg_one_sq, one_mul]
    rw [show (1 / 4 + (k : ℝ)) = (4 * (k : ℝ) + 1) / 4 by ring,
      show (3 / 4 + (k : ℝ)) = (4 * (k : ℝ) + 3) / 4 by ring,
      div_pow, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]; norm_num
  have hcat : HasSum (fun k : ℕ ↦ 16 / (4 * (k : ℝ) + 1) ^ 2 - 16 / (4 * (k : ℝ) + 3) ^ 2)
      (16 * catalanConstant) := by
    refine (hasSum_pair_even_odd (hasSum_catalanConstant.mul_left 16)).congr_fun fun k ↦ ?_
    have hev : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hev, one_mul]
    rw [hev, hodd]; push_cast; ring
  exact hdiff.unique hcat

/-- Trigamma value at `1 / 4`: `Real.polygamma 1 (1 / 4) = π ^ 2 + 8 * G`. -/
theorem polygamma_one_one_fourth :
    Real.polygamma 1 (1 / 4) = Real.pi ^ 2 + 8 * catalanConstant := by
  have hadd := Real.polygamma_one_one_sub_add (x := 1 / 4) (fun _ ↦ forall_int_ne_quarter)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hadd
  have hsq : (Real.pi / (Real.sqrt 2 / 2)) ^ 2 = 2 * Real.pi ^ 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp; nlinarith [hs]
  rw [hsq] at hadd
  linarith [polygamma_one_quarter_sub_three_quarters]

/-- Kölbig's evaluation of the trigamma function at `3 / 4`:
`Real.polygamma 1 (3 / 4) = π ^ 2 - 8 * G`. -/
theorem polygamma_one_three_fourths :
    Real.polygamma 1 (3 / 4) = Real.pi ^ 2 - 8 * catalanConstant := by
  linarith [polygamma_one_one_fourth, polygamma_one_quarter_sub_three_quarters]

/-- Gamma ratio identity:
`Γ(3 / 4) / Γ(5 / 4) = 4 * √2 * π / Γ(1 / 4) ^ 2`. -/
theorem Gamma_three_fourths_div_five_fourths :
    Real.Gamma (3 / 4) / Real.Gamma (5 / 4) =
      4 * Real.sqrt 2 * Real.pi / Real.Gamma (1 / 4) ^ 2 := by
  have h14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h54 : Real.Gamma (5 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
  have h34 : Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi / Real.Gamma (1 / 4) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [eq_div_iff h14_pos.ne']
    have h1 : Real.pi / (Real.sqrt 2 / 2) = Real.sqrt 2 * Real.pi := by
      field_simp; nlinarith [hsq]
    linarith [href, h1]
  rw [h54, h34]; field_simp [h14_pos.ne']

/-! ### Section 3: Generic Power-Series & Zeta Bounds -/

private lemma riemannZeta_add_two_re_le_two (m : ℕ) :
    (riemannZeta ((m + 2 : ℕ) : ℂ)).re ≤ 2 := by
  rw [← Harmonic.tsum_one_div_nat_add_one_pow (by omega : 2 ≤ m + 2)]
  have hle : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (m + 2) ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega))
  have h2 : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    rw [Harmonic.tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 2),
      show ((2 : ℕ) : ℂ) = 2 by norm_num, Harmonic.riemannZeta_two_re]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  exact (Summable.tsum_le_tsum hle (Harmonic.summable_one_div_nat_add_one_pow (by omega))
    (Harmonic.summable_one_div_nat_add_one_pow (by decide))).trans (h2.le.trans hpi)

private lemma riemannZeta_sub_one_eq_tsum (k : ℕ) (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re - 1 = ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ^ k := by
  have h := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ k)).mpr
    (Harmonic.hasSum_one_div_nat_add_one_pow hk)
  simp only [sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at h
  rw [← h.tsum_eq]; exact tsum_congr fun m ↦ by push_cast; ring_nf

private lemma riemannZeta_sub_one_nonneg (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ (riemannZeta (k : ℂ)).re - 1 := by
  rw [riemannZeta_sub_one_eq_tsum k hk]; exact tsum_nonneg fun _ ↦ by positivity

private lemma hasSum_telescope_one :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun m ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by linarith))]
  have hsum_eq : ∀ N : ℕ, ∑ m ∈ range N, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  simp_rw [hsum_eq]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma riemannZeta_sub_one_le_four_div_two_pow (k : ℕ) (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).re - 1 ≤ 4 / (2 : ℝ) ^ k := by
  rw [riemannZeta_sub_one_eq_tsum k hk]
  have hsumm : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2) ^ k) :=
    ((summable_nat_add_iff 1).mpr (Harmonic.summable_one_div_nat_add_one_pow hk)).congr fun m ↦ by
      push_cast; ring_nf
  have hbound : ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ^ k ≤
      (4 / (2 : ℝ) ^ k) * ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := fun m ↦ by
    have hpow : (2 : ℝ) ^ (k - 2) * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 2) ^ k := by
      have h1 : (2 : ℝ) ^ (k - 2) ≤ ((m : ℝ) + 2) ^ (k - 2) :=
        pow_le_pow_left₀ zero_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m]) _
      calc (2 : ℝ) ^ (k - 2) * ((m : ℝ) + 2) ^ 2
          ≤ ((m : ℝ) + 2) ^ (k - 2) * ((m : ℝ) + 2) ^ 2 := by gcongr
        _ = ((m : ℝ) + 2) ^ k := by rw [← pow_add, show k - 2 + 2 = k by omega]
    have h2pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show k - 2 + 2 = k by omega]
    have hsub : (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) =
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by field_simp; ring
    rw [hsub, h2pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
    have h2c : (2 : ℝ) ^ (k - 2) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤
        (2 : ℝ) ^ (k - 2) * ((m : ℝ) + 2) ^ 2 := by gcongr
    nlinarith [hpow, h2c]
  exact (Summable.tsum_le_tsum hbound hsumm (hasSum_telescope_one.summable.mul_left _)).trans_eq
    (by rw [tsum_mul_left, hasSum_telescope_one.tsum_eq, mul_one])

private lemma hasSum_of_shift_two {a : ℕ → ℝ} {L : ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (h : HasSum (fun n : ℕ ↦ a (n + 2)) L) : HasSum a L := by
  rw [← hasSum_nat_add_iff' 2]; simpa [sum_range_succ, ha0, ha1] using h

private lemma hasSum_odd_real {a : ℕ → ℝ} {f1 fm1 : ℝ}
    (hf1 : HasSum a f1) (hfm1 : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) fm1) :
    HasSum (fun n : ℕ ↦ a (2 * n + 1)) (1 / 2 * (f1 - fm1)) := by
  have hodd := Complex.hasSum_re (floorEulerSum_limit_odd_hasSum (a := fun k ↦ (a k : ℂ))
    (Complex.ofRealCLM.hasSum hf1) ((Complex.ofRealCLM.hasSum hfm1).congr_fun fun k ↦ by simp))
  simpa using hodd

private lemma hasSum_odd_power_from_two {c : ℕ → ℝ} {x f1 fm1 : ℝ}
    (hpos : HasSum (fun n : ℕ ↦ c n * x ^ (n + 2)) f1)
    (hneg : HasSum (fun n : ℕ ↦ c n * (-x) ^ (n + 2)) fm1) :
    HasSum (fun n : ℕ ↦ c (2 * n + 1) * x ^ (2 * n + 3)) (1 / 2 * (f1 - fm1)) := by
  let a : ℕ → ℝ := fun k ↦ if k < 2 then 0 else c (k - 2) * x ^ k
  have ha1 : HasSum a f1 :=
    hasSum_of_shift_two (by simp [a]) (by simp [a]) <| hpos.congr_fun fun n ↦ by simp [a]
  have ham1 : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) fm1 :=
    hasSum_of_shift_two (by simp [a]) (by simp [a]) <| hneg.congr_fun fun n ↦ by
      simp only [a, show ¬(n + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [neg_eq_neg_one_mul x, mul_pow]; ring
  have hshift :=
    (hasSum_nat_add_iff' 1 (f := fun n ↦ a (2 * n + 1))).mpr (hasSum_odd_real ha1 ham1)
  simp only [sum_range_one, mul_zero, zero_add, a, show 1 < 2 by decide, ↓reduceIte,
    sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  simp only [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show ¬(2 * n + 3 < 2) by omega,
    ↓reduceIte, show 2 * n + 3 - 2 = 2 * n + 1 by omega]

private lemma hasSum_power_div_of_deriv {c : ℕ → ℝ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C / R ^ (n + 2)) {G g : ℝ → ℝ} (hG0 : G 0 = 0)
    (hg : ∀ w : ℝ, |w| < R → HasSum (fun n : ℕ ↦ c n * w ^ (n + 2)) (w * g w))
    (hG : ∀ w ∈ Set.Ioo (-R) R, HasDerivAt G (g w) w) (hg0 : g 0 = 0) {x : ℝ} (hx : |x| < R) :
    HasSum (fun n : ℕ ↦ c n / ((n + 2 : ℕ) : ℝ) * x ^ (n + 2)) (G x) := by
  let S : ℝ → ℝ := fun w ↦ ∑' n : ℕ, c n / ((n + 2 : ℕ) : ℝ) * w ^ (n + 2)
  have hsumm : ∀ w : ℝ, |w| < R →
      Summable (fun n : ℕ ↦ c n / ((n + 2 : ℕ) : ℝ) * w ^ (n + 2)) := fun w hw ↦ by
    have hlt : |w| / R < 1 := (div_lt_one hR).mpr hw
    have hgeom : Summable (fun n : ℕ ↦ C * (|w| / R) ^ (n + 2)) :=
      ((summable_geometric_of_lt_one (by positivity) hlt).mul_left C).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    refine hgeom.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)), div_pow]
    have h1 : |c n| / ((n + 2 : ℕ) : ℝ) ≤ C / R ^ (n + 2) :=
      (div_le_self (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n + 2))).trans (hc n)
    calc |c n| / ((n + 2 : ℕ) : ℝ) * |w| ^ (n + 2)
        ≤ (C / R ^ (n + 2)) * |w| ^ (n + 2) := by gcongr
      _ = C * (|w| ^ (n + 2) / R ^ (n + 2)) := by ring
  have hderiv : ∀ w ∈ Set.Ioo (-R) R, HasDerivAt (fun u ↦ S u - G u) 0 w := fun w hw ↦ by
    have habs : |w| < R := abs_lt.mpr hw
    obtain ⟨r, hwr, hrR⟩ := exists_between habs
    have hr0 : 0 < r := (abs_nonneg w).trans_lt hwr
    have hlt : r / R < 1 := (div_lt_one hR).mpr hrR
    have hu : Summable (fun n : ℕ ↦ (C / R) * (r / R) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hlt).mul_left _).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    have hS : HasDerivAt S (∑' n : ℕ, c n * w ^ (n + 1)) w := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun (n : ℕ) (u : ℝ) ↦ c n / ((n + 2 : ℕ) : ℝ) * u ^ (n + 2))
        (g' := fun (n : ℕ) (u : ℝ) ↦ c n * u ^ (n + 1))
        hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected (y₀ := 0)
        (fun n u _ ↦ ?_) (fun n u hu_mem ↦ ?_) (Metric.mem_ball_self hr0) (by simp)
        (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
      · refine ((hasDerivAt_pow (n + 2) u).const_mul _).congr_deriv ?_
        have hn_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show n + 2 - 1 = n + 1 by omega]; field_simp [hn_ne]
      · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu_mem
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, div_pow]
        have hup : |u| ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg u) hu_mem.le _
        calc |c n| * |u| ^ (n + 1)
            ≤ (C / R ^ (n + 2)) * r ^ (n + 1) :=
              mul_le_mul (hc n) hup (pow_nonneg (abs_nonneg u) _) (by positivity)
          _ = C / R * (r ^ (n + 1) / R ^ (n + 1)) := by
              rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
    have hS_val : (∑' n : ℕ, c n * w ^ (n + 1)) = g w := by
      by_cases hw0 : w = 0
      · subst hw0; rw [hg0]
        exact (tsum_congr fun n ↦ by rw [zero_pow (by omega), mul_zero]).trans tsum_zero
      · have h1 := (hg w habs).tsum_eq
        have h2 : ∑' n : ℕ, c n * w ^ (n + 2) = w * ∑' n : ℕ, c n * w ^ (n + 1) := by
          rw [← tsum_mul_left]
          exact tsum_congr fun n ↦ by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
        rw [h2] at h1; exact mul_left_cancel₀ hw0 h1
    exact (hS.sub (hG w hw)).congr_deriv (by rw [hS_val, sub_self])
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-R) R).isPreconnected
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).deriv) (abs_lt.mp hx) ⟨by linarith, hR⟩
  have h0 : S 0 - G 0 = 0 := by simp [S, hG0]
  rw [h0, sub_eq_zero] at hconst
  rw [← hconst]; exact (hsumm x hx).hasSum

private lemma hasSum_mul_nat_power_of_deriv {c : ℕ → ℝ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C / R ^ (n + 2)) {f : ℝ → ℝ}
    (hf : ∀ w : ℝ, |w| < R → HasSum (fun n : ℕ ↦ c n * w ^ (n + 2)) (f w))
    {x df : ℝ} (hx : |x| < R) (hdf : HasDerivAt f df x) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (c n * x ^ (n + 2))) (x * df) := by
  let S : ℝ → ℝ := fun w ↦ ∑' n : ℕ, c n * w ^ (n + 2)
  obtain ⟨r, hxr, hrR⟩ := exists_between hx
  have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
  have hlt : r / R < 1 := (div_lt_one hR).mpr hrR
  have hu : Summable (fun n : ℕ ↦ (C / R) * ((n + 2 : ℕ) : ℝ) * (r / R) ^ (n + 1)) := by
    have hnn := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg (by positivity)]; exact hlt : ‖r / R‖ < 1)
    have hg := summable_geometric_of_lt_one (by positivity) hlt
    refine (((hnn.add (hg.mul_left 2)).mul_left (r / R)).mul_left (C / R)).congr fun n ↦ ?_
    simp only [pow_succ]; push_cast; ring
  have hS_deriv : HasDerivAt S (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * c n * x ^ (n + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℝ) ↦ c n * w ^ (n + 2))
      (g' := fun (n : ℕ) (w : ℝ) ↦ ((n + 2 : ℕ) : ℝ) * c n * w ^ (n + 1))
      hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected (y₀ := 0)
      (fun n w _ ↦ ?_) (fun n w hw ↦ ?_) (Metric.mem_ball_self hr0) (by simp)
      (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
    · refine ((hasDerivAt_pow (n + 2) w).const_mul _).congr_deriv ?_
      rw [show n + 2 - 1 = n + 1 by omega]; ring
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)), div_pow]
      have hup : |w| ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg w) hw.le _
      calc ((n + 2 : ℕ) : ℝ) * |c n| * |w| ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (C / R ^ (n + 2)) * r ^ (n + 1) := by gcongr; exact hc n
        _ = C / R * ((n + 2 : ℕ) : ℝ) * (r ^ (n + 1) / R ^ (n + 1)) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
  have hS_eq : f =ᶠ[𝓝 x] S := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa [Real.norm_eq_abs] using hx :
      x ∈ Metric.ball (0 : ℝ) R)] with w hw
    exact (hf w (by simpa [Real.norm_eq_abs] using hw)).tsum_eq.symm
  have hval := (hS_deriv.congr_of_eventuallyEq hS_eq).unique hdf
  have hsumm : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * c n * x ^ (n + 1)) := by
    refine hu.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)), div_pow]
    have hup : |x| ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg x) hxr.le _
    calc ((n + 2 : ℕ) : ℝ) * |c n| * |x| ^ (n + 1)
        ≤ ((n + 2 : ℕ) : ℝ) * (C / R ^ (n + 2)) * r ^ (n + 1) := by gcongr; exact hc n
      _ = C / R * ((n + 2 : ℕ) : ℝ) * (r ^ (n + 1) / R ^ (n + 1)) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
  have hmul := hsumm.hasSum.mul_left x
  rw [hval] at hmul
  exact hmul.congr_fun fun n ↦ by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring

private lemma floor_nat_div_two_eq (k : ℕ) :
    (⌊(k : ℝ) / 2⌋ : ℝ) = ((k / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ zero_lt_two]; push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, Int.floor_natCast, Int.cast_natCast]
  · rw [show (2 * m + 1) / 2 = m by omega]; push_cast
    rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, Int.floor_natCast_add,
      show ⌊(1 : ℝ) / 2⌋ = 0 by norm_num, add_zero, Int.cast_natCast]

private lemma hasSum_floor_power_from_two {c : ℕ → ℝ} {x f1 fm1 df1 : ℝ}
    (hpos : HasSum (fun n : ℕ ↦ c n * x ^ (n + 2)) f1)
    (hneg : HasSum (fun n : ℕ ↦ c n * (-x) ^ (n + 2)) fm1)
    (hder : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (c n * x ^ (n + 2))) df1) :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) * c k * x ^ (k + 2))
      (1 / 2 * (df1 - 1 / 2 * (f1 - fm1))) := by
  let a : ℕ → ℝ := fun k ↦ if k < 2 then 0 else c (k - 2) * x ^ k
  have hf1 : HasSum a f1 :=
    hasSum_of_shift_two (by simp [a]) (by simp [a]) <| hpos.congr_fun fun n ↦ by simp [a]
  have hfm1 : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) fm1 :=
    hasSum_of_shift_two (by simp [a]) (by simp [a]) <| hneg.congr_fun fun n ↦ by
      simp only [a, show ¬(n + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [neg_eq_neg_one_mul x, mul_pow]; ring
  have hdf1 : HasSum (fun k : ℕ ↦ (k : ℝ) * a k) df1 :=
    hasSum_of_shift_two (by simp [a]) (by simp [a]) <| hder.congr_fun fun n ↦ by simp [a]
  have hlim := floorEulerSum_limit_real_hasSum hf1 hfm1 hdf1
  rw [(hasSum_odd_real hf1 hfm1).tsum_eq] at hlim
  have hshift := (hasSum_nat_add_iff' 2 (f := fun k ↦ ((k / 2 : ℕ) : ℝ) * a k)).mpr hlim
  simp only [sum_range_succ, sum_range_zero, a, show 0 < 2 by decide, show 1 < 2 by decide,
    ↓reduceIte, mul_zero, add_zero, sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [floor_nat_div_two_eq]
  simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]; ring

/-! ### Section 4: Zeta Generating Series -/

/-- Digamma generating series for the Riemann zeta function in `ℂ`: for `‖z‖ < 1`,
`∑_{n=2}^\infty ζ(n) z^n = -z (ψ(1 - z) + γ)`. -/
theorem hasSum_riemannZeta_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ riemannZeta ((n + 2 : ℕ) : ℂ) * z ^ (n + 2))
      (-z * (Complex.digamma (1 - z) + Real.eulerMascheroniConstant)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦ z ^ (p.1 + 2) / ((p.2 : ℂ) + 1) ^ (p.1 + 2)
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ = ‖z‖ ^ (p.1 + 2) / ((p.2 : ℝ) + 1) ^ (p.1 + 2) :=
    fun ⟨m, n⟩ ↦ by
      dsimp only [F]
      rw [norm_div, norm_pow,
        show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simp_rw [hF_norm]
      exact ((Harmonic.summable_one_div_nat_add_one_pow (by omega : 2 ≤ m + 2)).mul_left
        (‖z‖ ^ (m + 2))).congr fun _ ↦ by ring
    · have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ) * ‖z‖ ^ (m + 2)) :=
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2).comp_injective
          (fun _ _ h ↦ Nat.add_right_cancel h)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hgeom
      simp_rw [hF_norm, div_eq_mul_inv, tsum_mul_left]
      have hts : (∑' n : ℕ, (((n : ℝ) + 1) ^ (m + 2))⁻¹) =
          (riemannZeta ((m + 2 : ℕ) : ℂ)).re := by
        simpa [one_div] using Harmonic.tsum_one_div_nat_add_one_pow (by omega : 2 ≤ m + 2)
      rw [hts, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (riemannZeta_add_two_re_le_two m)
        (pow_nonneg (norm_nonneg z) _)
  have hsumF : Summable F := hsum_norm.of_norm
  have hrow : ∀ m : ℕ, (∑' n : ℕ, F (m, n)) = riemannZeta ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) :=
    fun m ↦ by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) m]), ← tsum_mul_right]
      exact tsum_congr fun n ↦ by simp only [F, Complex.cpow_natCast]; ring
  have hcol : ∀ n : ℕ, (∑' m : ℕ, F (m, n)) = -z * (1 / ((n : ℂ) + 1) - 1 / (1 - z + n)) :=
    fun n ↦ by
      have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hratio : ‖z / ((n : ℂ) + 1)‖ < 1 := by
        rw [norm_div, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
          simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)]
        exact (div_le_self (norm_nonneg z) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt hz
      have hmul := (hasSum_geometric_of_norm_lt_one hratio).mul_left (z ^ 2 / ((n : ℂ) + 1) ^ 2)
      rw [show (fun m : ℕ ↦ z ^ 2 / ((n : ℂ) + 1) ^ 2 * (z / ((n : ℂ) + 1)) ^ m) =
          fun m ↦ F (m, n) by
        funext m; simp only [F, div_pow]
        rw [div_mul_div_comm, ← pow_add, ← pow_add, show 2 + m = m + 2 by omega]] at hmul
      have h1zn_ne : (1 : ℂ) - z + n ≠ 0 := fun h0 ↦ by
        rw [show z = (n : ℂ) + 1 by linear_combination -h0, div_self hn_ne, norm_one] at hratio
        exact lt_irrefl 1 hratio
      rw [hmul.tsum_eq, show (1 : ℂ) - z / ((n : ℂ) + 1) = (1 - z + n) / ((n : ℂ) + 1) by
        field_simp [hn_ne]; ring, inv_div]
      field_simp [hn_ne, h1zn_ne]; ring
  have h1z_np : ∀ m : ℕ, (1 : ℂ) - z ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Complex.re_le_norm z, hz, Nat.cast_nonneg (α := ℝ) m]
  have hsum_row : Summable (fun m : ℕ ↦ riemannZeta ((m + 2 : ℕ) : ℂ) * z ^ (m + 2)) := by
    have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ) * ‖z‖ ^ (m + 2)) :=
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    refine hgeom.of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_pow, ← Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ m + 2),
      Complex.norm_real, Real.norm_of_nonneg (Harmonic.riemannZeta_nat_re_pos (by omega)).le]
    exact mul_le_mul_of_nonneg_right (riemannZeta_add_two_re_le_two m)
      (pow_nonneg (norm_nonneg z) _)
  have htsum_eq : (∑' m : ℕ, riemannZeta ((m + 2 : ℕ) : ℂ) * z ^ (m + 2)) =
      -z * (Complex.digamma (1 - z) + Real.eulerMascheroniConstant) := by
    simp_rw [← hrow]
    rw [(Summable.tsum_comm (f := fun m n ↦ F (m, n)) hsumF).symm]
    simp_rw [hcol, tsum_mul_left]
    rw [Complex.digamma_eq_gaussSeries h1z_np]; ring
  rw [← htsum_eq]; exact hsum_row.hasSum

/-- Digamma generating series for the Riemann zeta function in `ℝ`: for `|x| < 1`,
`∑_{n=2}^\infty (Re ζ(n)) x^n = -x (ψ(1 - x) + γ)`. -/
theorem hasSum_riemannZeta_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (riemannZeta ((n + 2 : ℕ) : ℂ)).re * x ^ (n + 2))
      (-x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant)) := by
  have hxc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hre := Complex.hasSum_re (hasSum_riemannZeta_mul_pow_complex hxc)
  have hrhs : (-(x : ℂ) * (Complex.digamma (1 - (x : ℂ)) + Real.eulerMascheroniConstant)).re =
      -x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal]
    simp
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  have h1 : riemannZeta ((n + 2 : ℕ) : ℂ) * (x : ℂ) ^ (n + 2) =
      (((riemannZeta ((n + 2 : ℕ) : ℂ)).re * x ^ (n + 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Harmonic.coe_re_riemannZeta_nat (by omega)]
  rw [h1, Complex.ofReal_re]

/-- Odd-index zeta generating series starting at `n = 1`: for `|x| < 1`,
`∑_{n=1}^\infty ζ(2n + 1) x^(2n) = -(ψ(1 + x) + ψ(1 - x)) / 2 - γ`. -/
theorem hasSum_riemannZeta_odd_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * x ^ (2 * n + 2))
      (-(1 / 2) * (Real.digamma (1 + x) + Real.digamma (1 - x)) -
        Real.eulerMascheroniConstant) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [add_zero, sub_zero, Real.digamma_one,
      show -(1 / 2 : ℝ) * (-Real.eulerMascheroniConstant + -Real.eulerMascheroniConstant) -
        Real.eulerMascheroniConstant = 0 by ring]
    exact hasSum_zero.congr_fun fun n ↦ by rw [zero_pow (by omega), mul_zero]
  · have hneg := hasSum_riemannZeta_mul_pow_real (x := -x) (by rwa [abs_neg])
    rw [sub_neg_eq_add, neg_neg] at hneg
    have hodd := (hasSum_odd_power_from_two (hasSum_riemannZeta_mul_pow_real hx) hneg).div_const x
    rw [show 1 / 2 * (-x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant) -
        x * (Real.digamma (1 + x) + Real.eulerMascheroniConstant)) / x =
        -(1 / 2) * (Real.digamma (1 + x) + Real.digamma (1 - x)) -
          Real.eulerMascheroniConstant by field_simp [hx0]; ring] at hodd
    refine hodd.congr_fun fun n ↦ ?_
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
      show x ^ (2 * n + 3) = x ^ (2 * n + 2) * x by rw [← pow_succ], ← mul_assoc,
      mul_div_cancel_right₀ _ hx0]

/-- Odd-argument zeta evaluation at `1 / 2`:
`∑' n : ℕ, ζ(2n + 3) / 2 ^ (2n + 3) = log 2 - 1 / 2`. -/
theorem tsum_riemannZeta_odd_half :
    ∑' n : ℕ, (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * n + 3) =
      Real.log 2 - 1 / 2 := by
  have h := (hasSum_riemannZeta_odd_mul_pow_real (x := 1 / 2) (by norm_num)).mul_left (1 / 2)
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    digamma_three_halves, digamma_one_half] at h
  have hts := h.tsum_eq
  rw [show (1 / 2 : ℝ) * (-(1 / 2) * (2 - Real.eulerMascheroniConstant - 2 * Real.log 2 +
      (-Real.eulerMascheroniConstant - 2 * Real.log 2)) - Real.eulerMascheroniConstant) =
      Real.log 2 - 1 / 2 by ring] at hts
  rw [← hts]
  exact tsum_congr fun n ↦ by
    rw [one_div_pow, show 2 * n + 3 = (2 * n + 2) + 1 by omega, pow_succ]; ring

/-- Counterexample at `z = 1 / 2`: starting the odd-zeta generating series at `n = 2` (i.e.
`ζ(2n + 5) z^(2n + 4)`) instead of `n = 1` differs from `-(ψ(1 + z) + ψ(1 - z)) / 2 - γ` by
`ζ(3) / 4 > 0`. -/
theorem erratum_odd_zeta_gf_lower_index :
    ∑' n : ℕ, (riemannZeta ((2 * (n + 2) + 1 : ℕ) : ℂ)).re * (1 / 2 : ℝ) ^ (2 * (n + 2)) ≠
      -(1 / 2) * (Real.digamma (1 + 1 / 2) + Real.digamma (1 - 1 / 2)) -
        Real.eulerMascheroniConstant := by
  have h := hasSum_riemannZeta_odd_mul_pow_real (x := 1 / 2) (by norm_num)
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
    (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re * (1 / 2 : ℝ) ^ (2 * n + 2))).mpr h
  rw [sum_range_one] at hshift
  have hts :
      ∑' n : ℕ, (riemannZeta ((2 * (n + 2) + 1 : ℕ) : ℂ)).re * (1 / 2 : ℝ) ^ (2 * (n + 2)) =
      -(1 / 2) * (Real.digamma (1 + 1 / 2) + Real.digamma (1 - 1 / 2)) -
        Real.eulerMascheroniConstant - (riemannZeta ((3 : ℕ) : ℂ)).re * (1 / 2 : ℝ) ^ 2 := by
    rw [← hshift.tsum_eq]
    exact tsum_congr fun n ↦ by
      rw [show 2 * (n + 2) + 1 = 2 * (n + 1) + 3 by omega,
        show 2 * (n + 2) = 2 * (n + 1) + 2 by omega]
  rw [hts]
  have hpos : 0 < (riemannZeta ((3 : ℕ) : ℂ)).re := Harmonic.riemannZeta_nat_re_pos (by decide)
  have hterm : 0 < (riemannZeta ((3 : ℕ) : ℂ)).re * (1 / 2 : ℝ) ^ 2 := by positivity
  linarith

/-- Log-Gamma generating series for `ζ(n) / n` in `ℝ`: for `|x| < 1`,
`∑_{n=2}^\infty (Re ζ(n) / n) x^n = log (Γ(1 - x)) - γ x`. -/
theorem hasSum_riemannZeta_div_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (riemannZeta ((n + 2 : ℕ) : ℂ)).re / ((n + 2 : ℕ) : ℝ) * x ^ (n + 2))
      (Real.log (Real.Gamma (1 - x)) - Real.eulerMascheroniConstant * x) := by
  refine hasSum_power_div_of_deriv (R := 1) (C := 2) zero_lt_one zero_le_two (fun n ↦ ?_)
    (G := fun w ↦ Real.log (Real.Gamma (1 - w)) - Real.eulerMascheroniConstant * w)
    (g := fun w ↦ -(Real.digamma (1 - w) + Real.eulerMascheroniConstant))
    (by simp) (fun w hw ↦ by
      rw [show w * -(Real.digamma (1 - w) + Real.eulerMascheroniConstant) =
        -w * (Real.digamma (1 - w) + Real.eulerMascheroniConstant) by ring]
      exact hasSum_riemannZeta_mul_pow_real hw)
    (fun w hw ↦ ?_) (by simp [Real.digamma_one]) hx
  · rw [one_pow, div_one, abs_of_pos (Harmonic.riemannZeta_nat_re_pos (by omega))]
    exact riemannZeta_add_two_re_le_two n
  · have h1w : 0 < 1 - w := by linarith [hw.2]
    have hlogG :
        HasDerivAt (fun u ↦ Real.log (Real.Gamma (1 - u))) (-Real.digamma (1 - w)) w := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log_Gamma (forall_nat_ne_neg_of_pos h1w)).comp w
          ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w))
    exact (hlogG.sub ((hasDerivAt_id w).const_mul Real.eulerMascheroniConstant)).congr_deriv
      (by ring)

/-- Odd-index log-Gamma zeta generating series: for `|x| < 1`,
`∑_{n=1}^\infty (ζ(2n + 1) / (2n + 1)) x^(2n + 1) = (1 / 2) log (Γ(1 - x) / Γ(1 + x)) - γ x`. -/
theorem hasSum_riemannZeta_odd_div_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re /
        ((2 * n + 3 : ℕ) : ℝ) * x ^ (2 * n + 3))
      (1 / 2 * Real.log (Real.Gamma (1 - x) / Real.Gamma (1 + x)) -
        Real.eulerMascheroniConstant * x) := by
  have hneg := hasSum_riemannZeta_div_mul_pow_real (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add, mul_neg, sub_neg_eq_add] at hneg
  have hodd := hasSum_odd_power_from_two (hasSum_riemannZeta_div_mul_pow_real hx) hneg
  have hlog : Real.log (Real.Gamma (1 - x) / Real.Gamma (1 + x)) =
      Real.log (Real.Gamma (1 - x)) - Real.log (Real.Gamma (1 + x)) :=
    Real.log_div (Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hx).2])).ne'
      (Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hx).1])).ne'
  rw [show 1 / 2 * ((Real.log (Real.Gamma (1 - x)) - Real.eulerMascheroniConstant * x) -
      (Real.log (Real.Gamma (1 + x)) + Real.eulerMascheroniConstant * x)) =
      1 / 2 * Real.log (Real.Gamma (1 - x) / Real.Gamma (1 + x)) -
        Real.eulerMascheroniConstant * x by rw [hlog]; ring] at hodd
  exact hodd.congr_fun fun n ↦ by rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega]

/-- Odd-argument log-Gamma zeta evaluation at `1 / 2`:
`∑' n : ℕ, ζ(2n + 3) / ((2n + 3) * 2 ^ (2n + 3)) = (log 2 - γ) / 2`. -/
theorem tsum_riemannZeta_odd_div_half :
    ∑' n : ℕ, (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re /
        (((2 * n + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n + 3)) =
      1 / 2 * (Real.log 2 - Real.eulerMascheroniConstant) := by
  have h := hasSum_riemannZeta_odd_div_mul_pow_real (x := 1 / 2) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)] at h
  have hG_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show Real.Gamma (1 / 2) / (1 / 2 * Real.Gamma (1 / 2)) = 2 by field_simp [hG_ne],
    show 1 / 2 * Real.log 2 - Real.eulerMascheroniConstant * (1 / 2) =
      1 / 2 * (Real.log 2 - Real.eulerMascheroniConstant) by ring] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun n ↦ by rw [one_div_pow]; ring

/-- Shifted zeta-minus-one generating series on `|x| < 2`:
`∑_{n=2}^\infty (ζ(n) - 1) x^n = -x (ψ(2 - x) + γ - 1)`. -/
theorem hasSum_riemannZeta_sub_one_mul_pow_real {x : ℝ} (hx : |x| < 2) :
    HasSum (fun n : ℕ ↦ ((riemannZeta ((n + 2 : ℕ) : ℂ)).re - 1) * x ^ (n + 2))
      (-x * (Real.digamma (2 - x) + Real.eulerMascheroniConstant - 1)) := by
  let F : ℕ × ℕ → ℝ := fun p ↦ x ^ (p.1 + 2) / ((p.2 : ℝ) + 2) ^ (p.1 + 2)
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ = |x| ^ (p.1 + 2) / ((p.2 : ℝ) + 2) ^ (p.1 + 2) :=
    fun ⟨m, n⟩ ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simp_rw [hF_norm]
      have hs : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ (m + 2)) :=
        ((summable_nat_add_iff 1).mpr
          (Harmonic.summable_one_div_nat_add_one_pow (by omega : 2 ≤ m + 2))).congr
          fun _ ↦ by push_cast; ring_nf
      exact (hs.mul_left (|x| ^ (m + 2))).congr fun _ ↦ by ring
    · have hgeom : Summable (fun m : ℕ ↦ (4 : ℝ) * (|x| / 2) ^ (m + 2)) :=
        ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4).comp_injective
          (fun _ _ h ↦ Nat.add_right_cancel h)
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hgeom
      simp_rw [hF_norm, div_eq_mul_inv, tsum_mul_left]
      have hts : (∑' n : ℕ, (((n : ℝ) + 2) ^ (m + 2))⁻¹) =
          (riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1 := by
        simpa [one_div] using (riemannZeta_sub_one_eq_tsum (m + 2) (by omega)).symm
      rw [hts]
      have hb := riemannZeta_sub_one_le_four_div_two_pow (m + 2) (by omega)
      calc |x| ^ (m + 2) * ((riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1)
          ≤ |x| ^ (m + 2) * (4 / (2 : ℝ) ^ (m + 2)) := by gcongr
        _ = 4 * (|x| * 2⁻¹) ^ (m + 2) := by rw [mul_pow, inv_pow]; ring
  have hsumF : Summable F := hsum_norm.of_norm
  have hrow : ∀ m : ℕ, (∑' n : ℕ, F (m, n)) =
      ((riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1) * x ^ (m + 2) := fun m ↦ by
    rw [riemannZeta_sub_one_eq_tsum (m + 2) (by omega), ← tsum_mul_right]
    exact tsum_congr fun _ ↦ by simp only [F]; ring
  have hcol : ∀ n : ℕ, (∑' m : ℕ, F (m, n)) =
      -x * ((1 / ((n : ℝ) + 1) - 1 / (2 - x + n)) - (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) :=
    fun n ↦ by
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hratio : |x / ((n : ℝ) + 2)| < 1 := by
        rw [abs_div, abs_of_pos hn2_pos, div_lt_one hn2_pos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmul := (hasSum_geometric_of_abs_lt_one hratio).mul_left (x ^ 2 / ((n : ℝ) + 2) ^ 2)
      rw [show (fun m : ℕ ↦ x ^ 2 / ((n : ℝ) + 2) ^ 2 * (x / ((n : ℝ) + 2)) ^ m) =
          fun m ↦ F (m, n) by
        funext m; simp only [F, div_pow]
        rw [div_mul_div_comm, ← pow_add, ← pow_add, show 2 + m = m + 2 by omega]] at hmul
      have h2xn_pos : 0 < 2 - x + (n : ℝ) := by
        linarith [(abs_lt.mp hx).2, Nat.cast_nonneg (α := ℝ) n]
      rw [hmul.tsum_eq, show 1 - x / ((n : ℝ) + 2) = (2 - x + n) / ((n : ℝ) + 2) by
        field_simp [hn2_pos.ne']; ring, inv_div]
      field_simp [hn2_pos.ne', h2xn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  have hgauss : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / (2 - x + n))
      (Real.digamma (2 - x) + Real.eulerMascheroniConstant) := by
    have h2x_pos : 0 < 2 - x := by linarith [(abs_lt.mp hx).2]
    have hc := Complex.digamma_eq_gaussSeries (forall_nat_complex_ne_neg_of_pos h2x_pos)
    have hre := Complex.hasSum_re (Complex.summable_gaussSeries ((2 - x : ℝ) : ℂ)).hasSum
    have heq : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((2 - x : ℝ) : ℂ) + n))).re =
        Real.digamma (2 - x) + Real.eulerMascheroniConstant := by
      have h1 := congrArg Complex.re hc
      rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re] at h1
      linarith
    rw [heq] at hre
    refine hre.congr_fun fun n ↦ ?_
    rw [show (1 : ℂ) / ((n : ℂ) + 1) - 1 / (((2 - x : ℝ) : ℂ) + n) =
        (((1 : ℝ) / ((n : ℝ) + 1) - 1 / (2 - x + n) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hsum_row :
      Summable (fun m : ℕ ↦ ((riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1) * x ^ (m + 2)) := by
    have hgeom : Summable (fun m : ℕ ↦ (4 : ℝ) * (|x| / 2) ^ (m + 2)) :=
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)
    refine hgeom.of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (riemannZeta_sub_one_nonneg (m + 2) (by omega)), div_pow]
    have hb := riemannZeta_sub_one_le_four_div_two_pow (m + 2) (by omega)
    calc ((riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1) * |x| ^ (m + 2)
        ≤ (4 / (2 : ℝ) ^ (m + 2)) * |x| ^ (m + 2) := by gcongr
      _ = 4 * (|x| ^ (m + 2) / (2 : ℝ) ^ (m + 2)) := by ring
  have htsum_eq : (∑' m : ℕ, ((riemannZeta ((m + 2 : ℕ) : ℂ)).re - 1) * x ^ (m + 2)) =
      -x * (Real.digamma (2 - x) + Real.eulerMascheroniConstant - 1) := by
    simp_rw [← hrow]
    rw [(Summable.tsum_comm (f := fun m n ↦ F (m, n)) hsumF).symm]
    simp_rw [hcol, tsum_mul_left, (hgauss.sub hasSum_telescope_one).tsum_eq]
  rw [← htsum_eq]; exact hsum_row.hasSum

/-- Shifted log-Gamma zeta-minus-one generating series on `|x| < 2`:
`∑_{n=2}^\infty ((ζ(n) - 1) / n) x^n = log (Γ(2 - x)) + x (1 - γ)`. -/
theorem hasSum_riemannZeta_sub_one_div_mul_pow_real {x : ℝ} (hx : |x| < 2) :
    HasSum (fun n : ℕ ↦
        ((riemannZeta ((n + 2 : ℕ) : ℂ)).re - 1) / ((n + 2 : ℕ) : ℝ) * x ^ (n + 2))
      (Real.log (Real.Gamma (2 - x)) + x * (1 - Real.eulerMascheroniConstant)) := by
  refine hasSum_power_div_of_deriv (R := 2) (C := 4) zero_lt_two (by norm_num) (fun n ↦ ?_)
    (G := fun w ↦ Real.log (Real.Gamma (2 - w)) + w * (1 - Real.eulerMascheroniConstant))
    (g := fun w ↦ -(Real.digamma (2 - w) + Real.eulerMascheroniConstant - 1))
    (by simp) (fun w hw ↦ by
      rw [show w * -(Real.digamma (2 - w) + Real.eulerMascheroniConstant - 1) =
        -w * (Real.digamma (2 - w) + Real.eulerMascheroniConstant - 1) by ring]
      exact hasSum_riemannZeta_sub_one_mul_pow_real hw)
    (fun w hw ↦ ?_) ?_ hx
  · rw [abs_of_nonneg (riemannZeta_sub_one_nonneg (n + 2) (by omega))]
    exact riemannZeta_sub_one_le_four_div_two_pow (n + 2) (by omega)
  · have h2w : 0 < 2 - w := by linarith [hw.2]
    have hlogG :
        HasDerivAt (fun u ↦ Real.log (Real.Gamma (2 - u))) (-Real.digamma (2 - w)) w := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log_Gamma (forall_nat_ne_neg_of_pos h2w)).comp w
          ((hasDerivAt_const w (2 : ℝ)).sub (hasDerivAt_id w))
    exact (hlogG.add ((hasDerivAt_id w).mul_const (1 - Real.eulerMascheroniConstant))).congr_deriv
      (by ring)
  · rw [sub_zero, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos zero_lt_one), Real.digamma_one]; ring

/-- Odd-index shifted zeta sum: `∑_{n=1}^\infty (ζ(2n + 1) - 1) = 1 / 4`. -/
theorem hasSum_riemannZeta_odd_sub_one :
    HasSum (fun n : ℕ ↦ (riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re - 1) (1 / 4) := by
  have h1 := hasSum_riemannZeta_sub_one_mul_pow_real (x := 1) (by norm_num)
  have hm1 := hasSum_riemannZeta_sub_one_mul_pow_real (x := -1) (by norm_num)
  have hdig3 : Real.digamma 3 = -Real.eulerMascheroniConstant + 3 / 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num,
      Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos (by norm_num)),
      show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos zero_lt_one), Real.digamma_one]; ring
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.digamma_one,
    show (-1 : ℝ) * (-Real.eulerMascheroniConstant + Real.eulerMascheroniConstant - 1) = 1 by
      ring] at h1
  rw [show (2 : ℝ) - (-1) = 3 by norm_num, hdig3,
    show -(-1 : ℝ) * (-Real.eulerMascheroniConstant + 3 / 2 + Real.eulerMascheroniConstant - 1) =
      1 / 2 by ring] at hm1
  have hodd := hasSum_odd_power_from_two h1 hm1
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at hodd
  exact hodd.congr_fun fun n ↦ by rw [one_pow, mul_one, show 2 * n + 1 + 2 = 2 * n + 3 by omega]

/-- `tsum` form of `hasSum_riemannZeta_odd_sub_one`:
`∑' n : ℕ, (ζ(2n + 3) - 1) = 1 / 4`. -/
theorem tsum_riemannZeta_odd_sub_one :
    ∑' n : ℕ, ((riemannZeta ((2 * n + 3 : ℕ) : ℂ)).re - 1) = 1 / 4 :=
  hasSum_riemannZeta_odd_sub_one.tsum_eq

/-! ### Section 5: General Floor-Weighted Zeta Series Lemmas -/

private lemma hasDerivAt_digamma_sub (c : ℝ) {x : ℝ} (hx : 0 < c - x) :
    HasDerivAt (fun w : ℝ ↦ Real.digamma (c - w)) (-Real.polygamma 1 (c - x)) x := by
  have hd := (Real.differentiableAt_polygamma 0 (x := c - x)
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).hasDerivAt
  have hd' : HasDerivAt Real.digamma (Real.polygamma 1 (c - x)) (c - x) := by
    have heq : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
    rw [heq, ← Real.polygamma_one] at hd; exact hd
  simpa [Function.comp_def] using hd'.comp x ((hasDerivAt_const x c).sub (hasDerivAt_id x))

private lemma hasSum_floor_zeta_pow_general {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re * x ^ (k + 2))
      (1 / 2 * (x * (-(Real.digamma (1 - x) + Real.eulerMascheroniConstant) +
          x * Real.polygamma 1 (1 - x)) -
        1 / 2 * (-x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant) -
          x * (Real.digamma (1 + x) + Real.eulerMascheroniConstant)))) := by
  have hneg := hasSum_riemannZeta_mul_pow_real (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add, neg_neg] at hneg
  have hdf : HasDerivAt (fun w : ℝ ↦ -w * (Real.digamma (1 - w) + Real.eulerMascheroniConstant))
      (-(Real.digamma (1 - x) + Real.eulerMascheroniConstant) +
        x * Real.polygamma 1 (1 - x)) x := by
    refine (((hasDerivAt_id x).neg).mul
      ((hasDerivAt_digamma_sub 1 (by linarith [(abs_lt.mp hx).2])).add_const _)).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; ring
  have hder := hasSum_mul_nat_power_of_deriv (R := 1) (C := 2) zero_lt_one zero_le_two
    (fun n ↦ by
      rw [one_pow, div_one, abs_of_pos (Harmonic.riemannZeta_nat_re_pos (by omega))]
      exact riemannZeta_add_two_re_le_two n)
    (fun _ hw ↦ hasSum_riemannZeta_mul_pow_real hw) hx hdf
  exact hasSum_floor_power_from_two (hasSum_riemannZeta_mul_pow_real hx) hneg hder

private lemma hasSum_floor_zeta_div_pow_general {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re / ((k + 2 : ℕ) : ℝ)) * x ^ (k + 2))
      (1 / 2 * (-x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant) -
        1 / 2 * ((Real.log (Real.Gamma (1 - x)) - Real.eulerMascheroniConstant * x) -
          (Real.log (Real.Gamma (1 + x)) + Real.eulerMascheroniConstant * x)))) := by
  have hneg := hasSum_riemannZeta_div_mul_pow_real (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add, mul_neg, sub_neg_eq_add] at hneg
  have hder : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
        (((riemannZeta ((n + 2 : ℕ) : ℂ)).re / ((n + 2 : ℕ) : ℝ)) * x ^ (n + 2)))
      (-x * (Real.digamma (1 - x) + Real.eulerMascheroniConstant)) :=
    (hasSum_riemannZeta_mul_pow_real hx).congr_fun fun n ↦ by
      have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn]
  exact hasSum_floor_power_from_two (hasSum_riemannZeta_div_mul_pow_real hx) hneg hder

private lemma hasSum_floor_zeta_sub_one_div_pow_general {x : ℝ} (hx : |x| < 2) :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / ((k + 2 : ℕ) : ℝ)) * x ^ (k + 2))
      (1 / 2 * (-x * (Real.digamma (2 - x) + Real.eulerMascheroniConstant - 1) -
        1 / 2 * ((Real.log (Real.Gamma (2 - x)) + x * (1 - Real.eulerMascheroniConstant)) -
          (Real.log (Real.Gamma (2 + x)) - x * (1 - Real.eulerMascheroniConstant))))) := by
  have hneg := hasSum_riemannZeta_sub_one_div_mul_pow_real (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add, neg_mul, ← sub_eq_add_neg] at hneg
  have hder : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) *
        ((((riemannZeta ((n + 2 : ℕ) : ℂ)).re - 1) / ((n + 2 : ℕ) : ℝ)) * x ^ (n + 2)))
      (-x * (Real.digamma (2 - x) + Real.eulerMascheroniConstant - 1)) :=
    (hasSum_riemannZeta_sub_one_mul_pow_real hx).congr_fun fun n ↦ by
      have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn]
  exact hasSum_floor_power_from_two (hasSum_riemannZeta_sub_one_div_mul_pow_real hx) hneg hder

/-! ### Section 6: Proposition 13 (`\eqref{zeta1}` and `\eqref{zeta2}`) -/

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ ζ(k) / 2^k = (π^2 + 4) / 16`. -/
theorem hasSum_floor_zeta_div_two_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (k + 2))
      ((Real.pi ^ 2 + 4) / 16) := by
  have h := hasSum_floor_zeta_pow_general (x := 1 / 2) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    digamma_one_half, digamma_three_halves, Real.polygamma_one_one_half] at h
  have hrhs : 1 / 2 * (1 / 2 * (-(-Real.eulerMascheroniConstant - 2 * Real.log 2 +
      Real.eulerMascheroniConstant) + 1 / 2 * (Real.pi ^ 2 / 2)) -
      1 / 2 * (-(1 / 2) * (-Real.eulerMascheroniConstant - 2 * Real.log 2 +
        Real.eulerMascheroniConstant) - 1 / 2 * (2 - Real.eulerMascheroniConstant -
        2 * Real.log 2 + Real.eulerMascheroniConstant))) = (Real.pi ^ 2 + 4) / 16 := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [one_div_pow]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_div_two_pow`:
`∑' k, ⌊(k + 2) / 2⌋ ζ(k + 2) / 2^(k + 2) = (π^2 + 4) / 16`. -/
theorem tsum_floor_zeta_div_two_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (k + 2) =
      (Real.pi ^ 2 + 4) / 16 :=
  hasSum_floor_zeta_div_two_pow.tsum_eq

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ ζ(k) / 2^(2k) = (1 + π^2 / 8 - π / 4 - G) / 4`. -/
theorem hasSum_floor_zeta_div_four_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * (k + 2)))
      (1 / 4 * (1 + Real.pi ^ 2 / 8 - Real.pi / 4 - catalanConstant)) := by
  have h := hasSum_floor_zeta_pow_general (x := 1 / 4) (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num,
    digamma_three_fourths, digamma_five_fourths, polygamma_one_three_fourths] at h
  have hrhs : 1 / 2 * (1 / 4 * (-(-Real.eulerMascheroniConstant + Real.pi / 2 -
      3 * Real.log 2 + Real.eulerMascheroniConstant) + 1 / 4 *
        (Real.pi ^ 2 - 8 * catalanConstant)) -
      1 / 2 * (-(1 / 4) * (-Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 +
        Real.eulerMascheroniConstant) - 1 / 4 * (4 - Real.eulerMascheroniConstant -
        Real.pi / 2 - 3 * Real.log 2 + Real.eulerMascheroniConstant))) =
      1 / 4 * (1 + Real.pi ^ 2 / 8 - Real.pi / 4 - catalanConstant) := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by
    rw [one_div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_div_four_pow`:
`∑' k, ⌊(k + 2) / 2⌋ ζ(k + 2) / 2^(2(k + 2)) = (1 + π^2 / 8 - π / 4 - G) / 4`. -/
theorem tsum_floor_zeta_div_four_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * (k + 2)) =
      1 / 4 * (1 + Real.pi ^ 2 / 8 - Real.pi / 4 - catalanConstant) :=
  hasSum_floor_zeta_div_four_pow.tsum_eq

/-! ### Section 7: Proposition 14 (`\eqref{zeta3}` and `\eqref{zeta4}`) -/

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ ζ(k) / (k * 2^k) = (log 2 + γ) / 4`. -/
theorem hasSum_floor_zeta_div_mul_two_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)))
      ((Real.log 2 + Real.eulerMascheroniConstant) / 4) := by
  have h := hasSum_floor_zeta_div_pow_general (x := 1 / 2) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
    digamma_one_half, Real.Gamma_add_one (by norm_num),
    Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
  have hrhs : 1 / 2 * (-(1 / 2 : ℝ) * (-Real.eulerMascheroniConstant - 2 * Real.log 2 +
      Real.eulerMascheroniConstant) - 1 / 2 * ((Real.log (Real.Gamma (1 / 2)) -
      Real.eulerMascheroniConstant * (1 / 2)) - (-Real.log 2 + Real.log (Real.Gamma (1 / 2)) +
      Real.eulerMascheroniConstant * (1 / 2)))) =
      (Real.log 2 + Real.eulerMascheroniConstant) / 4 := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [one_div_pow]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_div_mul_two_pow`:
`∑' k, ⌊(k + 2) / 2⌋ ζ(k + 2) / ((k + 2) * 2^(k + 2)) = (log 2 + γ) / 4`. -/
theorem tsum_floor_zeta_div_mul_two_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) =
      (Real.log 2 + Real.eulerMascheroniConstant) / 4 :=
  hasSum_floor_zeta_div_mul_two_pow.tsum_eq

private lemma log_Gamma_three_fourths_sub_five_fourths :
    Real.log (Real.Gamma (3 / 4)) - Real.log (Real.Gamma (5 / 4)) =
      5 / 2 * Real.log 2 + Real.log Real.pi - 2 * Real.log (Real.Gamma (1 / 4)) := by
  have h14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [← Real.log_div h34_pos.ne' h54_pos.ne', Gamma_three_fourths_div_five_fourths,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) Real.pi_pos.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt zero_le_two, Real.log_pow,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ ζ(k) / (k * 2^(2k)) = (2 log Γ(1/4) + γ/2 - π/4 - log(2π)) / 4`. -/
theorem hasSum_floor_zeta_div_mul_four_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 2))))
      (1 / 4 * (2 * Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 2 -
        Real.pi / 4 - Real.log (2 * Real.pi))) := by
  have h := hasSum_floor_zeta_div_pow_general (x := 1 / 4) (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num,
    digamma_three_fourths] at h
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  have hrhs : 1 / 2 * (-(1 / 4 : ℝ) * (-Real.eulerMascheroniConstant + Real.pi / 2 -
      3 * Real.log 2 + Real.eulerMascheroniConstant) - 1 / 2 * ((Real.log (Real.Gamma (3 / 4)) -
      Real.eulerMascheroniConstant * (1 / 4)) - (Real.log (Real.Gamma (5 / 4)) +
      Real.eulerMascheroniConstant * (1 / 4)))) =
      1 / 4 * (2 * Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 2 -
        Real.pi / 4 - Real.log (2 * Real.pi)) := by
    rw [hlog2pi]; linarith [log_Gamma_three_fourths_sub_five_fourths]
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by
    rw [one_div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_div_mul_four_pow`. -/
theorem tsum_floor_zeta_div_mul_four_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 2))) =
      1 / 4 * (2 * Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 2 -
        Real.pi / 4 - Real.log (2 * Real.pi)) :=
  hasSum_floor_zeta_div_mul_four_pow.tsum_eq

/-! ### Section 8: Proposition 15 (`\eqref{zeta5}`–`\eqref{zeta8}`) -/

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ (ζ(k) - 1) = (9 + 2 π^2) / 24`. -/
theorem hasSum_floor_zeta_sub_one :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1))
      ((9 + 2 * Real.pi ^ 2) / 24) := by
  have h1 := hasSum_riemannZeta_sub_one_mul_pow_real (x := 1) (by norm_num)
  have hm1 := hasSum_riemannZeta_sub_one_mul_pow_real (x := -1) (by norm_num)
  have hdf :
      HasDerivAt (fun w : ℝ ↦ -w * (Real.digamma (2 - w) + Real.eulerMascheroniConstant - 1))
        (-(Real.digamma (2 - 1) + Real.eulerMascheroniConstant - 1) +
          1 * Real.polygamma 1 (2 - 1)) 1 := by
    refine (((hasDerivAt_id (1 : ℝ)).neg).mul
      (((hasDerivAt_digamma_sub 2 (by norm_num)).add_const _).sub_const _)).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; ring
  have hder := hasSum_mul_nat_power_of_deriv (R := 2) (C := 4) zero_lt_two (by norm_num)
    (fun n ↦ by
      rw [abs_of_nonneg (riemannZeta_sub_one_nonneg (n + 2) (by omega))]
      exact riemannZeta_sub_one_le_four_div_two_pow (n + 2) (by omega))
    (fun _ hw ↦ hasSum_riemannZeta_sub_one_mul_pow_real hw) (x := 1) (by norm_num) hdf
  have hdig3 : Real.digamma 3 = -Real.eulerMascheroniConstant + 3 / 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num,
      Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos (by norm_num)),
      show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (forall_nat_ne_neg_of_pos zero_lt_one), Real.digamma_one]; ring
  have h := hasSum_floor_power_from_two h1 hm1 hder
  rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - (-1) = 3 by norm_num,
    Real.digamma_one, hdig3, Real.polygamma_one_one] at h
  have hrhs : 1 / 2 * (1 * (-(-Real.eulerMascheroniConstant + Real.eulerMascheroniConstant - 1) +
      1 * (Real.pi ^ 2 / 6)) - 1 / 2 * (-1 * (-Real.eulerMascheroniConstant +
      Real.eulerMascheroniConstant - 1) - -(-1) * (-Real.eulerMascheroniConstant + 3 / 2 +
      Real.eulerMascheroniConstant - 1))) = (9 + 2 * Real.pi ^ 2) / 24 := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [one_pow, mul_one]

/-- Evaluated `tsum` form of `hasSum_floor_zeta_sub_one`. -/
theorem tsum_floor_zeta_sub_one :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) =
      (9 + 2 * Real.pi ^ 2) / 24 :=
  hasSum_floor_zeta_sub_one.tsum_eq

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ (ζ(k) - 1) / k = (2 γ + log 2) / 4`. -/
theorem hasSum_floor_zeta_sub_one_div :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / ((k + 2 : ℕ) : ℝ))
      ((2 * Real.eulerMascheroniConstant + Real.log 2) / 4) := by
  have h := hasSum_floor_zeta_sub_one_div_pow_general (x := 1) (by norm_num)
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
    norm_num
  rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, Real.digamma_one,
    Real.Gamma_one, Real.log_one, hG3] at h
  have hrhs : 1 / 2 * (-1 * (-Real.eulerMascheroniConstant + Real.eulerMascheroniConstant - 1) -
      1 / 2 * ((0 + 1 * (1 - Real.eulerMascheroniConstant)) -
        (Real.log 2 - 1 * (1 - Real.eulerMascheroniConstant)))) =
      (2 * Real.eulerMascheroniConstant + Real.log 2) / 4 := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [one_pow, mul_one]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_sub_one_div`. -/
theorem tsum_floor_zeta_sub_one_div :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) / ((k + 2 : ℕ) : ℝ) =
      (2 * Real.eulerMascheroniConstant + Real.log 2) / 4 :=
  hasSum_floor_zeta_sub_one_div.tsum_eq

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ (ζ(k) - 1) / (k * 2^k) = (γ + log 6 - 2) / 4`. -/
theorem hasSum_floor_zeta_sub_one_div_two_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) /
          (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)))
      ((Real.eulerMascheroniConstant + Real.log 6 - 2) / 4) := by
  have h := hasSum_floor_zeta_sub_one_div_pow_general (x := 1 / 2) (by norm_num)
  have hG52 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    digamma_three_halves, hG52,
    Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    Real.log_div (by norm_num) two_ne_zero] at h
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hrhs : 1 / 2 * (-(1 / 2 : ℝ) * (2 - Real.eulerMascheroniConstant - 2 * Real.log 2 +
      Real.eulerMascheroniConstant - 1) - 1 / 2 * ((Real.log (Real.Gamma (3 / 2)) +
      1 / 2 * (1 - Real.eulerMascheroniConstant)) - (Real.log 3 - Real.log 2 +
      Real.log (Real.Gamma (3 / 2)) - 1 / 2 * (1 - Real.eulerMascheroniConstant)))) =
      (Real.eulerMascheroniConstant + Real.log 6 - 2) / 4 := by rw [hlog6]; ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by rw [one_div_pow]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_sub_one_div_two_pow`. -/
theorem tsum_floor_zeta_sub_one_div_two_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) /
          (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)) =
      (Real.eulerMascheroniConstant + Real.log 6 - 2) / 4 :=
  hasSum_floor_zeta_sub_one_div_two_pow.tsum_eq

private lemma log_Gamma_seven_fourths_sub_nine_fourths :
    Real.log (Real.Gamma (7 / 4)) - Real.log (Real.Gamma (9 / 4)) =
      5 / 2 * Real.log 2 + Real.log Real.pi - 2 * Real.log (Real.Gamma (1 / 4)) -
        2 * Real.artanh (1 / 4) := by
  have hG74 : Real.Gamma (7 / 4) = 3 / 4 * Real.Gamma (3 / 4) := by
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG94 : Real.Gamma (9 / 4) = 5 / 4 * Real.Gamma (5 / 4) := by
    rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hartanh : Real.artanh (1 / 4) = 1 / 2 * (Real.log 5 - Real.log 3) := by
    rw [Real.artanh_eq_half_log (by norm_num),
      show ((1 : ℝ) + 1 / 4) / (1 - 1 / 4) = 5 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  rw [hG74, hG94,
    Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  linarith [log_Gamma_three_fourths_sub_five_fourths, hartanh]

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ (ζ(k) - 1) / (k * 2^(2k)) =
 (log Γ(1/4) + γ/4 + artanh(1/4) - π/8 - 1/3 - (1/2) log(2π)) / 2`. -/
theorem hasSum_floor_zeta_sub_one_div_four_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) /
          (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 2))))
      (1 / 2 * (Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 4 +
        Real.artanh (1 / 4) - Real.pi / 8 - 1 / 3 - 1 / 2 * Real.log (2 * Real.pi))) := by
  have h := hasSum_floor_zeta_sub_one_div_pow_general (x := 1 / 4) (by norm_num)
  rw [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num, show (2 : ℝ) + 1 / 4 = 9 / 4 by norm_num,
    digamma_seven_fourths] at h
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  have hrhs : 1 / 2 * (-(1 / 4 : ℝ) * (4 / 3 - Real.eulerMascheroniConstant + Real.pi / 2 -
      3 * Real.log 2 + Real.eulerMascheroniConstant - 1) - 1 / 2 *
      ((Real.log (Real.Gamma (7 / 4)) + 1 / 4 * (1 - Real.eulerMascheroniConstant)) -
        (Real.log (Real.Gamma (9 / 4)) - 1 / 4 * (1 - Real.eulerMascheroniConstant)))) =
      1 / 2 * (Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 4 +
        Real.artanh (1 / 4) - Real.pi / 8 - 1 / 3 - 1 / 2 * Real.log (2 * Real.pi)) := by
    rw [hlog2pi]; linarith [log_Gamma_seven_fourths_sub_nine_fourths]
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by
    rw [one_div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring

/-- Evaluated `tsum` form of `hasSum_floor_zeta_sub_one_div_four_pow`. -/
theorem tsum_floor_zeta_sub_one_div_four_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        ((riemannZeta ((k + 2 : ℕ) : ℂ)).re - 1) /
          (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (k + 2))) =
      1 / 2 * (Real.log (Real.Gamma (1 / 4)) + Real.eulerMascheroniConstant / 4 +
        Real.artanh (1 / 4) - Real.pi / 8 - 1 / 3 - 1 / 2 * Real.log (2 * Real.pi)) :=
  hasSum_floor_zeta_sub_one_div_four_pow.tsum_eq

/-! ### Section 9: Proposition 16 (`\eqref{zeta9}` and `\eqref{zeta10}`) -/

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=2}^\infty ⌊k / 2⌋ (-1)^k ζ(k) / 2^k = (π^2 - 4) / 16`. -/
theorem hasSum_floor_alt_zeta_div_two_pow :
    HasSum (fun k : ℕ ↦ (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (k + 2) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (k + 2))
      ((Real.pi ^ 2 - 4) / 16) := by
  have h := hasSum_floor_zeta_pow_general (x := -(1 / 2)) (by norm_num)
  have hpoly32 : Real.polygamma 1 (3 / 2) = Real.pi ^ 2 / 2 - 4 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.polygamma_add_one_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 2),
      Real.polygamma_one_one_half]; norm_num; ring
  rw [show (1 : ℝ) - -(1 / 2) = 3 / 2 by norm_num, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num,
    digamma_three_halves, digamma_one_half, hpoly32] at h
  have hrhs : 1 / 2 * (-(1 / 2 : ℝ) * (-(2 - Real.eulerMascheroniConstant - 2 * Real.log 2 +
      Real.eulerMascheroniConstant) + -(1 / 2) * (Real.pi ^ 2 / 2 - 4)) -
      1 / 2 * (-(-(1 / 2)) * (2 - Real.eulerMascheroniConstant - 2 * Real.log 2 +
        Real.eulerMascheroniConstant) - (-(1 / 2)) * (-Real.eulerMascheroniConstant -
        2 * Real.log 2 + Real.eulerMascheroniConstant))) = (Real.pi ^ 2 - 4) / 16 := by ring
  rw [hrhs] at h
  exact h.congr_fun fun k ↦ by
    rw [neg_eq_neg_one_mul (1 / 2 : ℝ), mul_pow, one_div_pow]; ring

/-- Evaluated `tsum` form of `hasSum_floor_alt_zeta_div_two_pow`. -/
theorem tsum_floor_alt_zeta_div_two_pow :
    ∑' k : ℕ, (⌊((k + 2 : ℕ) : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (k + 2) *
        (riemannZeta ((k + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (k + 2) =
      (Real.pi ^ 2 - 4) / 16 :=
  hasSum_floor_alt_zeta_div_two_pow.tsum_eq

/-- Unconditional sum evaluation (`HasSum` form):
`∑_{k=1}^\infty ⌊(2k + 1) / 2⌋ ζ(2k + 1) / 2^(2k) = 1 / 2`, derived by subtracting
`hasSum_floor_alt_zeta_div_two_pow` from `hasSum_floor_zeta_div_two_pow`. -/
theorem hasSum_floor_odd_zeta_div_four_pow :
    HasSum (fun k : ℕ ↦ (⌊(2 * ((k + 1 : ℕ) : ℝ) + 1) / 2⌋ : ℝ) *
        (riemannZeta ((2 * (k + 1) + 1 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * (k + 1)))
      (1 / 2) := by
  have hdiff := hasSum_floor_zeta_div_two_pow.sub hasSum_floor_alt_zeta_div_two_pow
  rw [show (Real.pi ^ 2 + 4) / 16 - (Real.pi ^ 2 - 4) / 16 = 1 / 2 by ring] at hdiff
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    fun k₁ k₂ (h : 2 * k₁ + 1 = 2 * k₂ + 1) ↦ by omega
  have hsub := (hinj.hasSum_iff (f := fun m : ℕ ↦
      (⌊((m + 2 : ℕ) : ℝ) / 2⌋ : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (m + 2) -
        (⌊((m + 2 : ℕ) : ℝ) / 2⌋ : ℝ) * (-1 : ℝ) ^ (m + 2) *
          (riemannZeta ((m + 2 : ℕ) : ℂ)).re / (2 : ℝ) ^ (m + 2)) fun m hm ↦ ?_).mpr hdiff
  · refine hsub.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
    rw [show (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul], pow_succ]
    push_cast; ring
  · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [show (-1 : ℝ) ^ (2 * r + 2) = 1 by
        rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul, neg_one_sq, one_pow]]; ring
    · exact False.elim (hm ⟨r, rfl⟩)

/-- Evaluated `tsum` form of `hasSum_floor_odd_zeta_div_four_pow`. -/
theorem tsum_floor_odd_zeta_div_four_pow :
    ∑' k : ℕ, (⌊(2 * ((k + 1 : ℕ) : ℝ) + 1) / 2⌋ : ℝ) *
        (riemannZeta ((2 * (k + 1) + 1 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * (k + 1)) =
      1 / 2 :=
  hasSum_floor_odd_zeta_div_four_pow.tsum_eq

/-- Simplified form of `tsum_floor_odd_zeta_div_four_pow` using `⌊(2m + 1) / 2⌋ = m`:
`∑_{k=1}^\infty k * ζ(2k + 1) / 2^(2k) = 1 / 2`. -/
theorem tsum_nat_odd_zeta_div_four_pow :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        (riemannZeta ((2 * (k + 1) + 1 : ℕ) : ℂ)).re / (2 : ℝ) ^ (2 * (k + 1)) =
      1 / 2 := by
  rw [← tsum_floor_odd_zeta_div_four_pow]
  refine tsum_congr fun k ↦ ?_
  have hfl : (⌊(2 * ((k + 1 : ℕ) : ℝ) + 1) / 2⌋ : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    have h := floor_nat_div_two_eq (2 * (k + 1) + 1)
    rw [show (2 * (k + 1) + 1) / 2 = k + 1 by omega] at h
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  rw [hfl]

end Papers.arxiv_2609_25190

end
