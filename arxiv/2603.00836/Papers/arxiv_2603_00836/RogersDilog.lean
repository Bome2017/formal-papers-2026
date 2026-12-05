module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00836.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rogers Dilogarithm Properties for `arXiv:2603.00836v3`

This module develops the real-analytic properties and functional equations of `rogersDilog`
(defined in `Papers.arxiv-2603.00836.Defs` via `Complex.polylog 2 (x : ℂ)`) corresponding to
Section 1 (`\eqref{eq:Ldef}`–`\eqref{eq:dup}`) of Cetin Hakimoglu-Brown, *On a conjecture due to
Kanade related to Nahm sums* (`arXiv:2603.00836v3`, `main.tex`),
proved under standard Lean axioms:

* special values at $0$, $1$, and $1/2$, and power-series expansion on $(-1, 1)$
  (`\eqref{eq:Ldef}`);
* open-interval differentiability on $(0, 1)$ and continuity on $[0, 1]$;
* Euler's reflection identity (`\eqref{eq:reflection}`), Rogers' five-term functional equation on
  $\{(x, y) \in [0, 1]^2 : x y < 1\}$ (`\eqref{eq:fiveterm}`), and the duplication formula
  (`\eqref{eq:dup}`), together with their cleared-denominator forms.

## Main declarations

* `Papers.arxiv_2603_00836.rogersDilog_zero`
* `Papers.arxiv_2603_00836.rogersDilog_hasSum_ofReal`
* `Papers.arxiv_2603_00836.rogersDilog_eq_tsum`
* `Papers.arxiv_2603_00836.rogersDilog_one`
* `Papers.arxiv_2603_00836.hasDerivAt_rogersDilog`
* `Papers.arxiv_2603_00836.continuousOn_rogersDilog_Icc`
* `Papers.arxiv_2603_00836.rogersDilog_add_rogersDilog_one_sub`
* `Papers.arxiv_2603_00836.rogersDilog_reflection`
* `Papers.arxiv_2603_00836.rogersDilog_one_sub`
* `Papers.arxiv_2603_00836.rogersDilog_one_half`
* `Papers.arxiv_2603_00836.rogersDilog_five_term`
* `Papers.arxiv_2603_00836.rogersDilog_five_term_of_eq`
* `Papers.arxiv_2603_00836.rogersDilog_sq`
* `Papers.arxiv_2603_00836.rogersDilog_sq_of_eq`
-/

public section

namespace Papers.arxiv_2603_00836

open Filter Set
open scoped Topology

/-! ### Power Series and Special Values (`\eqref{eq:Ldef}`) -/

/-- The Rogers dilogarithm vanishes at $0$: $\mathrm{L}(0) = 0$. -/
@[simp, grind =]
theorem rogersDilog_zero : rogersDilog 0 = 0 := by
  simp [rogersDilog_def]

private lemma hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two

private lemma polylog_two_term_ofReal (x : ℝ) (n : ℕ) :
    (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (2 : ℂ)) =
      ((x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  push_cast
  rfl

private lemma summable_real_polylog_two {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  refine hasSum_one_div_add_one_sq.summable.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (sq_nonneg (n + 1 : ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (sq_nonneg _)

private lemma hasSum_polylog_two_ofReal_le {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      ((Complex.polylog 2 (x : ℂ)).re) := by
  have hsum := (summable_real_polylog_two hx).hasSum
  have hC : HasSum (fun n : ℕ ↦ (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (2 : ℂ)))
      (((∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ)) := by
    refine (Complex.ofRealCLM.hasSum hsum).congr_fun fun n ↦ ?_
    simpa only [Complex.ofRealCLM_apply] using polylog_two_term_ofReal x n
  have hpoly : Complex.polylog 2 (x : ℂ) =
      ((∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.polylog_def]
    exact hC.tsum_eq
  rw [hpoly, Complex.ofReal_re]
  exact hsum

/-- Real power-series representation of $\mathrm{Re}\,\mathrm{Li}_2(x)$ on $(-1, 1)$:
$\sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)^2} = \mathrm{Re}\,\mathrm{Li}_2(x)$. -/
theorem rogersDilog_hasSum_ofReal {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      ((Complex.polylog 2 (x : ℂ)).re) :=
  hasSum_polylog_two_ofReal_le hx.le

/-- Series formula for the Rogers dilogarithm on $(0, 1)$ (`\eqref{eq:Ldef}`):
$\mathrm{L}(x) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)^2} + \frac{1}{2}\log x\log(1 - x)$. -/
theorem rogersDilog_eq_tsum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    rogersDilog x =
      (∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) +
        (1 / 2 : ℝ) * Real.log x * Real.log (1 - x) := by
  have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  rw [rogersDilog_def, (rogersDilog_hasSum_ofReal hx).tsum_eq]

/-- Basel evaluation of the Rogers dilogarithm: $\mathrm{L}(1) = \pi^2 / 6$. -/
@[simp, grind =]
theorem rogersDilog_one : rogersDilog 1 = Real.pi ^ 2 / 6 := by
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      ((Complex.polylog 2 ((1 : ℝ) : ℂ)).re) :=
    hasSum_polylog_two_ofReal_le (by norm_num)
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    simpa only [one_pow] using hasSum_one_div_add_one_sq
  rw [rogersDilog_def, Complex.ofReal_one, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
    ← h1.unique h2, sub_self, Real.log_zero, mul_zero, add_zero]

/-! ### Differentiability on $(0, 1)$ and Continuity on $[0, 1]$ -/

/-- Derivative of the Rogers dilogarithm on $(0, 1)$:
$\mathrm{L}'(x) = -\frac{\log(1 - x)}{2x} - \frac{\log x}{2(1 - x)}$. -/
theorem hasDerivAt_rogersDilog {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt rogersDilog (-Real.log (1 - x) / (2 * x) - Real.log x / (2 * (1 - x))) x := by
  have hw : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx1
  have hxC0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hd_polyC : HasDerivAt (fun t : ℝ ↦ Complex.polylog 2 (t : ℂ))
      (-Complex.log (1 - (x : ℂ)) / (x : ℂ)) x := by
    have h := ((Complex.hasDerivAt_polylog 2 hw hxC0).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      x Complex.ofRealCLM.hasDerivAt
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.polylog_one_eq hw] at h
    simpa [Function.comp_def] using h
  have hd_re : HasDerivAt (fun t : ℝ ↦ (Complex.polylog 2 (t : ℂ)).re)
      (-Real.log (1 - x) / x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_polyC
    have hval : (-Complex.log (1 - (x : ℂ)) / (x : ℂ)).re = -Real.log (1 - x) / x := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h1x_pos.le]
      have hcast : -(Real.log (1 - x) : ℂ) / (x : ℂ) =
          ((-Real.log (1 - x) / x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    simpa [Function.comp_def, hval] using h
  have hd_log1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hd_log2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    (((hasDerivAt_id x).const_sub (1 : ℝ)).log h1x_pos.ne').congr_deriv (by simp only [id_eq])
  have hd_corr : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * Real.log (1 - t))
      ((1 / 2 : ℝ) * x⁻¹ * Real.log (1 - x) +
        (1 / 2 : ℝ) * Real.log x * (-1 / (1 - x))) x :=
    ((hd_log1.const_mul (1 / 2 : ℝ)).mul hd_log2).congr_deriv (by ring)
  have hd_sum : HasDerivAt rogersDilog
      (-Real.log (1 - x) / x + ((1 / 2 : ℝ) * x⁻¹ * Real.log (1 - x) +
        (1 / 2 : ℝ) * Real.log x * (-1 / (1 - x)))) x := by
    refine (hd_re.add hd_corr).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    exact rogersDilog_def t
  refine hd_sum.congr_deriv ?_
  have hx_ne : x ≠ 0 := hx0.ne'
  have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
  field_simp
  ring

private lemma continuousOn_polylog_two_re_Icc :
    ContinuousOn (fun t : ℝ ↦ (Complex.polylog 2 (t : ℂ)).re) (Set.Icc (0 : ℝ) 1) := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ t ^ (n + 1) / ((n + 1 : ℝ) ^ 2)
  let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)
  have hbound : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f n t‖ ≤ u n := by
    intro n t ht
    dsimp [f, u]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (sq_nonneg _)
  have hunif : TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, f n t)
      (fun t ↦ ∑' n : ℕ, f n t) Filter.atTop (Set.Icc (0 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hasSum_one_div_add_one_sq.summable hbound
  have hcont_part : ∀ᶠ N in Filter.atTop,
      ContinuousOn (fun t ↦ ∑ n ∈ Finset.range N, f n t) (Set.Icc (0 : ℝ) 1) :=
    Eventually.of_forall fun N ↦ by
      induction N with
      | zero => simp [continuousOn_const]
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (((continuous_pow (N + 1)).div_const ((N + 1 : ℝ) ^ 2)).continuousOn)
  have hcont_tsum : ContinuousOn (fun t ↦ ∑' n : ℕ, f n t) (Set.Icc (0 : ℝ) 1) :=
    hunif.continuousOn hcont_part.frequently
  refine hcont_tsum.congr fun t ht ↦ ?_
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  exact (hasSum_polylog_two_ofReal_le ht_abs).tsum_eq.symm

private lemma continuousAt_log_mul_log_one_sub_zero :
    ContinuousAt (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) 0 := by
  rw [continuousAt_iff_punctured_nhds, Real.log_zero, zero_mul]
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[≠] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)).congr_deriv (by norm_num)
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log (1 - t) / t))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hmul.mul hslope
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  field_simp

private lemma continuousOn_log_mul_log_one_sub_Icc :
    ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * Real.log (1 - t))
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hc : ContinuousAt (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact continuousAt_log_mul_log_one_sub_zero
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · have hcomp : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t) * Real.log (1 - (1 - t))) 1 :=
          (show ContinuousAt (fun u : ℝ ↦ Real.log u * Real.log (1 - u)) (1 - 1) by
            simpa only [sub_self] using continuousAt_log_mul_log_one_sub_zero).comp
            (continuous_const.sub continuous_id).continuousAt
        refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp only [Function.comp_def]
        rw [sub_sub_cancel, mul_comm]
      · exact (Real.continuousAt_log hx0.ne').mul
          ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hx1).ne')
  have hmul : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log t * Real.log (1 - t))) x :=
    continuousAt_const.mul hc
  exact (hmul.congr (Eventually.of_forall fun t ↦ (mul_assoc _ _ _).symm)).continuousWithinAt

/-- Continuity of the Rogers dilogarithm on the closed unit interval $[0, 1]$. -/
theorem continuousOn_rogersDilog_Icc : ContinuousOn rogersDilog (Set.Icc (0 : ℝ) 1) :=
  (continuousOn_polylog_two_re_Icc.add continuousOn_log_mul_log_one_sub_Icc).congr
    fun t _ ↦ rogersDilog_def t

/-! ### Reflection, Five-Term, and Duplication Functional Equations -/

private lemma eq_of_hasDerivAt_zero_on_convex {D : Set ℝ} (hD : Convex ℝ D) {g : ℝ → ℝ}
    (hg : ContinuousOn g D) (hg' : ∀ x ∈ interior D, HasDerivAt g 0 x)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) : g a = g b := by
  have hmono : MonotoneOn g D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hg
      (fun x hx ↦ (hg' x hx).hasDerivWithinAt) fun _ _ ↦ le_rfl
  have hanti : MonotoneOn (fun x ↦ -g x) D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hg.neg
      (fun x hx ↦ ((hg' x hx).neg.congr_deriv neg_zero).hasDerivWithinAt) fun _ _ ↦ le_rfl
  linarith [hmono ha hb hab, hanti ha hb hab]

/-- Euler's reflection identity on $[0, 1]$ (`\eqref{eq:reflection}`):
$\mathrm{L}(x) + \mathrm{L}(1 - x) = \pi^2 / 6$. -/
theorem rogersDilog_add_rogersDilog_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog x + rogersDilog (1 - x) = Real.pi ^ 2 / 6 := by
  let g : ℝ → ℝ := fun t ↦ rogersDilog t + rogersDilog (1 - t)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_rogersDilog_Icc.add (continuousOn_rogersDilog_Icc.comp
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_)
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt g 0 t := by
    intro t ht
    rw [interior_Icc, Set.mem_Ioo] at ht
    have hd1 := hasDerivAt_rogersDilog ht.1 ht.2
    have hd2 := (hasDerivAt_rogersDilog (sub_pos.mpr ht.2) (by linarith)).comp t
      ((hasDerivAt_id t).const_sub (1 : ℝ))
    refine (hd1.add hd2).congr_deriv ?_
    rw [sub_sub_cancel]
    ring
  have hgx : g x = g 1 :=
    eq_of_hasDerivAt_zero_on_convex (convex_Icc 0 1) hg_cont hg_deriv
      ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
  have hg1 : g 1 = Real.pi ^ 2 / 6 := by
    simp [g, rogersDilog_one, rogersDilog_zero]
  exact hgx.trans hg1

/-- Reflection identity with right-hand side $\mathrm{L}(1)$ (`\eqref{eq:reflection}`):
$\mathrm{L}(x) + \mathrm{L}(1 - x) = \mathrm{L}(1)$. -/
theorem rogersDilog_reflection {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog x + rogersDilog (1 - x) = rogersDilog 1 := by
  rw [rogersDilog_one]
  exact rogersDilog_add_rogersDilog_one_sub hx0 hx1

/-- Solved form of Euler's reflection identity on $[0, 1]$:
$\mathrm{L}(1 - x) = \pi^2 / 6 - \mathrm{L}(x)$. -/
theorem rogersDilog_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog (1 - x) = Real.pi ^ 2 / 6 - rogersDilog x := by
  linarith [rogersDilog_add_rogersDilog_one_sub hx0 hx1]

/-- Midpoint evaluation of the Rogers dilogarithm: $\mathrm{L}(1/2) = \pi^2 / 12$. -/
theorem rogersDilog_one_half : rogersDilog (1 / 2) = Real.pi ^ 2 / 12 := by
  have h := rogersDilog_add_rogersDilog_one_sub (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

private lemma hasDerivAt_five_term_u {x t : ℝ} (h1xt : 1 - x * t ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ x * (1 - w) / (1 - x * w))
      (x * (x - 1) / (1 - x * t) ^ 2) t := by
  have hnum : HasDerivAt (fun w : ℝ ↦ x * (1 - w)) (-x) t :=
    (((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul x).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℝ ↦ 1 - x * w) (-x) t :=
    (((hasDerivAt_id t).const_mul x).const_sub (1 : ℝ)).congr_deriv (by ring)
  refine (hnum.div hden h1xt).congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_five_term_v {x t : ℝ} (h1xt : 1 - x * t ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ w * (1 - x) / (1 - x * w))
      ((1 - x) / (1 - x * t) ^ 2) t := by
  have hnum : HasDerivAt (fun w : ℝ ↦ w * (1 - x)) (1 - x) t :=
    ((hasDerivAt_id t).mul_const (1 - x)).congr_deriv (one_mul _)
  have hden : HasDerivAt (fun w : ℝ ↦ 1 - x * w) (-x) t :=
    (((hasDerivAt_id t).const_mul x).const_sub (1 : ℝ)).congr_deriv (by ring)
  refine (hnum.div hden h1xt).congr_deriv ?_
  field_simp
  ring

private lemma five_term_deriv_zero {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun w : ℝ ↦ rogersDilog x + rogersDilog w - rogersDilog (x * w) -
      rogersDilog (x * (1 - w) / (1 - x * w)) - rogersDilog (w * (1 - x) / (1 - x * w)))
      0 t := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hxt_pos : 0 < x * t := mul_pos hx0 ht0
  have hxt_lt : x * t < 1 := (mul_le_of_le_one_right hx0.le ht1.le).trans_lt hx1
  have h1xt_pos : 0 < 1 - x * t := sub_pos.mpr hxt_lt
  have h1xt_ne : 1 - x * t ≠ 0 := h1xt_pos.ne'
  have h1tx_ne : 1 - t * x ≠ 0 := by rwa [mul_comm]
  set u : ℝ := x * (1 - t) / (1 - x * t)
  set v : ℝ := t * (1 - x) / (1 - x * t)
  have hu0 : 0 < u := div_pos (mul_pos hx0 h1t_pos) h1xt_pos
  have hu1 : u < 1 := (div_lt_one h1xt_pos).mpr (by nlinarith)
  have hv0 : 0 < v := div_pos (mul_pos ht0 h1x_pos) h1xt_pos
  have hv1 : v < 1 := (div_lt_one h1xt_pos).mpr (by nlinarith)
  have hu_one_sub : 1 - u = (1 - x) / (1 - x * t) := by
    dsimp only [u]; field_simp; ring
  have hv_one_sub : 1 - v = (1 - t) / (1 - x * t) := by
    dsimp only [v]; field_simp; ring
  have hd_t := (hasDerivAt_rogersDilog ht0 ht1).const_add (rogersDilog x)
  have hd_xt := (hasDerivAt_rogersDilog hxt_pos hxt_lt).comp t
    ((hasDerivAt_id t).const_mul x |>.congr_deriv (mul_one x))
  have hd_u := (hasDerivAt_rogersDilog hu0 hu1).comp t (hasDerivAt_five_term_u h1xt_ne)
  have hd_v := (hasDerivAt_rogersDilog hv0 hv1).comp t (hasDerivAt_five_term_v h1xt_ne)
  refine (((hd_t.sub hd_xt).sub hd_u).sub hd_v).congr_deriv ?_
  have hlog_xt : Real.log (x * t) = Real.log x + Real.log t :=
    Real.log_mul hx0.ne' ht0.ne'
  have hlog_u : Real.log u = Real.log x + Real.log (1 - t) - Real.log (1 - x * t) := by
    dsimp only [u]
    rw [Real.log_div (mul_pos hx0 h1t_pos).ne' h1xt_ne, Real.log_mul hx0.ne' h1t_pos.ne']
  have hlog_1u : Real.log (1 - u) = Real.log (1 - x) - Real.log (1 - x * t) := by
    rw [hu_one_sub, Real.log_div h1x_pos.ne' h1xt_ne]
  have hlog_v : Real.log v = Real.log t + Real.log (1 - x) - Real.log (1 - x * t) := by
    dsimp only [v]
    rw [Real.log_div (mul_pos ht0 h1x_pos).ne' h1xt_ne, Real.log_mul ht0.ne' h1x_pos.ne']
  have hlog_1v : Real.log (1 - v) = Real.log (1 - t) - Real.log (1 - x * t) := by
    rw [hv_one_sub, Real.log_div h1t_pos.ne' h1xt_ne]
  change (-Real.log (1 - t) / (2 * t) - Real.log t / (2 * (1 - t))) -
      (-Real.log (1 - x * t) / (2 * (x * t)) - Real.log (x * t) / (2 * (1 - x * t))) * x -
      (-Real.log (1 - u) / (2 * u) - Real.log u / (2 * (1 - u))) *
        (x * (x - 1) / (1 - x * t) ^ 2) -
      (-Real.log (1 - v) / (2 * v) - Real.log v / (2 * (1 - v))) *
        ((1 - x) / (1 - x * t) ^ 2) = 0
  rw [hlog_xt, hlog_u, hlog_1u, hlog_v, hlog_1v, hu_one_sub, hv_one_sub]
  dsimp only [u, v]
  have hx_ne : x ≠ 0 := hx0.ne'
  have ht_ne : t ≠ 0 := ht0.ne'
  have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
  have h1t_ne : 1 - t ≠ 0 := h1t_pos.ne'
  field_simp
  ring

/-- Rogers' five-term functional equation on $\{(x, y) \in [0, 1]^2 : x y < 1\}$
(`\eqref{eq:fiveterm}`):
$\mathrm{L}(x) + \mathrm{L}(y) = \mathrm{L}(x y) +
\mathrm{L}\!\left(\frac{x(1 - y)}{1 - x y}\right) +
\mathrm{L}\!\left(\frac{y(1 - x)}{1 - x y}\right)$. -/
theorem rogersDilog_five_term {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x * y < 1) :
    rogersDilog x + rogersDilog y =
      rogersDilog (x * y) + rogersDilog (x * (1 - y) / (1 - x * y)) +
        rogersDilog (y * (1 - x) / (1 - x * y)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · have hy_lt : y < 1 := by simpa using hxy
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy_lt.ne'
    simp [div_self h1y, add_comm]
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt
  · have hx_lt' : x < 1 := by simpa using hxy
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt'.ne'
    simp [div_self h1x]
  let F : ℝ → ℝ := fun t ↦
    rogersDilog x + rogersDilog t - rogersDilog (x * t) -
      rogersDilog (x * (1 - t) / (1 - x * t)) - rogersDilog (t * (1 - x) / (1 - x * t))
  have hxt_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, x * t < 1 := fun _ ht ↦
    (mul_le_of_le_one_right hx_pos.le ht.2).trans_lt hx_lt
  have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - x * t ≠ 0 := fun t ht ↦
    (sub_pos.mpr (hxt_lt t ht)).ne'
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ rogersDilog (x * t)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_rogersDilog_Icc.comp (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ ⟨mul_nonneg hx_pos.le ht.1, (hxt_lt t ht).le⟩
    have h2 : ContinuousOn (fun t : ℝ ↦ rogersDilog (x * (1 - t) / (1 - x * t)))
        (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_rogersDilog_Icc.comp
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hden_ne)
        fun t ht ↦ ?_
      have hpos : 0 < 1 - x * t := sub_pos.mpr (hxt_lt t ht)
      exact ⟨div_nonneg (mul_nonneg hx_pos.le (sub_nonneg.mpr ht.2)) hpos.le,
        (div_le_one hpos).mpr (by nlinarith [ht.1, ht.2])⟩
    have h3 : ContinuousOn (fun t : ℝ ↦ rogersDilog (t * (1 - x) / (1 - x * t)))
        (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_rogersDilog_Icc.comp
        ((continuousOn_id.mul continuousOn_const).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hden_ne)
        fun t ht ↦ ?_
      have hpos : 0 < 1 - x * t := sub_pos.mpr (hxt_lt t ht)
      exact ⟨div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr hx1)) hpos.le,
        (div_le_one hpos).mpr (by nlinarith [ht.1, ht.2])⟩
    exact (((continuousOn_const.add continuousOn_rogersDilog_Icc).sub h1).sub h2).sub h3
  have hF_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt F 0 t := by
    intro t ht
    rw [interior_Icc, Set.mem_Ioo] at ht
    exact five_term_deriv_zero hx_pos hx_lt ht.1 ht.2
  have hFy : F 0 = F y :=
    eq_of_hasDerivAt_zero_on_convex (convex_Icc 0 1) hF_cont hF_deriv
      ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy1⟩ hy0
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hFy
  dsimp only [F] at hFy
  linarith

/-- Cleared-denominator form of Rogers' five-term functional equation on
$\{(x, y) \in [0, 1]^2 : x y < 1\}$. -/
theorem rogersDilog_five_term_of_eq {x y t₁ t₂ t₃ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x * y < 1)
    (ht₁ : x * y = t₁) (ht₂ : x * (1 - y) = t₂ * (1 - t₁))
    (ht₃ : y * (1 - x) = t₃ * (1 - t₁)) :
    rogersDilog x + rogersDilog y =
      rogersDilog t₁ + rogersDilog t₂ + rogersDilog t₃ := by
  subst ht₁
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have ht₂_eq : t₂ = x * (1 - y) / (1 - x * y) := (eq_div_iff h1xy).mpr ht₂.symm
  have ht₃_eq : t₃ = y * (1 - x) / (1 - x * y) := (eq_div_iff h1xy).mpr ht₃.symm
  rw [ht₂_eq, ht₃_eq]
  exact rogersDilog_five_term hx0 hx1 hy0 hy1 hxy

/-- Duplication formula on $[0, 1]$ (`\eqref{eq:dup}`):
$\mathrm{L}(x^2) = 2\,\mathrm{L}(x) - 2\,\mathrm{L}\!\left(\frac{x}{1 + x}\right)$. -/
theorem rogersDilog_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog (x ^ 2) = 2 * rogersDilog x - 2 * rogersDilog (x / (1 + x)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · rw [one_pow, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, rogersDilog_one_half,
      rogersDilog_one]
    ring
  · have hxx : x * x < 1 := (mul_le_of_le_one_right hx0 hx1).trans_lt hx_lt
    have hfive := rogersDilog_five_term hx0 hx1 hx0 hx1 hxx
    have h1px : 1 + x ≠ 0 := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hdiv : x * (1 - x) / (1 - x * x) = x / (1 + x) := by
      field_simp
      ring
    rw [hdiv, ← sq x] at hfive
    linarith

/-- Cleared-denominator duplication identity on $[0, 1]$. -/
theorem rogersDilog_sq_of_eq {x t₁ t₂ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ht₁ : x ^ 2 = t₁) (ht₂ : x = t₂ * (1 + x)) :
    rogersDilog t₁ = 2 * rogersDilog x - 2 * rogersDilog t₂ := by
  have h1x : 1 + x ≠ 0 := by linarith
  have ht₂_eq : t₂ = x / (1 + x) := (eq_div_iff h1x).mpr ht₂.symm
  rw [← ht₁, ht₂_eq]
  exact rogersDilog_sq hx0 hx1

end Papers.arxiv_2603_00836
