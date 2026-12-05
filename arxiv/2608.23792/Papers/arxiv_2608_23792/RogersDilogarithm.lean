module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extensions of the Real Rogers Dilogarithm and Literature Identities

This module extends the canonical real Rogers dilogarithm `Real.rogersDilog` (imported from
`PaperLib.Analysis.SpecialFunctions.RogersDilogarithm`) to the entire real line $\mathbb{R}$,
establishes the Rogers five-term relation with Lichtenbaum's sign correction, congruences modulo
$\pi^2\mathbb{Q}$, and the one-variable dilogarithm identities of Lima and Kirillov--Lewin in
Lean under standard Lean axioms:
* the complex Rogers dilogarithm $L(x) = \mathrm{Li}_2(x) + \frac{1}{2}\log x \log(1 - x)$, its
  agreement with `Real.rogersDilog x = \mathrm{Re}\,L(x)`, cut-free decomposition
  $L_{\mathbb{R}}(x) = \mathrm{Re}\,\mathrm{Li}_2(x) + \frac{1}{2}\log|x|\log|1 - x|$, closed-unit
  interval agreement with `MultipleZeta.polylog 2`, agreement with $L$ on $(0, 1)$, explicit
  evaluation of $\mathrm{Re}\,\mathrm{Li}_2(x)$ on $(1, \infty)$, equality of the upper and lower
  branch-cut boundary real parts $\mathrm{Re}\,\mathrm{Li}_2(x \pm i0)$, and the closed-unit-disk
  duplication formula $\mathrm{Li}_2(z) + \mathrm{Li}_2(-z) = \frac{1}{2}\mathrm{Li}_2(z^2)$;
* global reflection, positive/negative inversion, and duplication functional equations for
  `Real.rogersDilog`, special value at $2$, global continuity on $\mathbb{R}$, cut-free
  differentiability on $\mathbb{R} \setminus \{0, 1\}$, and constancy on order-connected subsets of
  $\mathbb{R}$ when the derivative vanishes outside a finite exceptional set;
* Rogers' five-term combination $\mathcal{A}(x, y)$ and its exact piecewise constant evaluation
  ($-\pi^2$ when $x < 0, y < 0, xy > 1$, and $0$ otherwise);
* congruence modulo $\pi^2\mathbb{Q}$ (`ModPiSqRat`), $\mathbb{Q}$-linear equivalence properties,
  modulo-$\pi^2\mathbb{Q}$ reflection/inversion/duplication/five-term rules, and the six-element
  anharmonic orbit congruences;
* Lima's three-term one-variable identity on $(-\infty, 2)$ (together with its complex corollary
  on $(0, 1)$) and the nine-term Kirillov--Lewin one-variable identity on $(-1, 1)$.

## Main declarations

* `Papers.arxiv_2608_23792.rogersL`,
  `Papers.arxiv_2608_23792.ofReal_multipleZeta_polylog_two_eq`,
  `Papers.arxiv_2608_23792.rogersDilog_eq_re_add_half_log_abs`,
  `Papers.arxiv_2608_23792.rogersDilog_eq_re_rogersL`,
  `Papers.arxiv_2608_23792.rogersDilog_eq_polylog_add_half_log`,
  `Papers.arxiv_2608_23792.rogersL_ofReal_eq_rogersDilog`,
  `Papers.arxiv_2608_23792.re_polylog_two_ofReal_of_one_lt`,
  `Papers.arxiv_2608_23792.tendsto_re_polylog_two_of_one_lt`,
  `Papers.arxiv_2608_23792.polylog_two_add_polylog_two_neg`
* `Papers.arxiv_2608_23792.rogersDilog_add_one_sub_univ`,
  `Papers.arxiv_2608_23792.rogersDilog_add_inv_of_pos`,
  `Papers.arxiv_2608_23792.rogersDilog_add_inv_of_neg`,
  `Papers.arxiv_2608_23792.rogersDilog_add_one_div_of_pos`,
  `Papers.arxiv_2608_23792.rogersDilog_add_one_div_of_neg`,
  `Papers.arxiv_2608_23792.rogersDilog_add_neg_univ`,
  `Papers.arxiv_2608_23792.rogersDilog_two`,
  `Papers.arxiv_2608_23792.continuous_rogersDilog`,
  `Papers.arxiv_2608_23792.hasDerivAt_rogersDilog_ne`,
  `Papers.arxiv_2608_23792.eq_of_ordConnected_of_hasDerivAt_zero_off_finset`
* `Papers.arxiv_2608_23792.rogersFiveTerm`, `Papers.arxiv_2608_23792.rogersFiveTerm_symm`,
  `Papers.arxiv_2608_23792.rogersFiveTerm_eq`
* `Papers.arxiv_2608_23792.ModPiSqRat`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_neg_inv`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_one_div`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_neg_one_sub`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_sq`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersFiveTerm`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_one_div_one_sub`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_sub_one_div`,
  `Papers.arxiv_2608_23792.modPiSqRat_rogersDilog_div_sub_one`
* `Papers.arxiv_2608_23792.lima_identity`, `Papers.arxiv_2608_23792.lima_identity_rogersL`,
  `Papers.arxiv_2608_23792.kirillov_lewin_identity`

## Source correspondence

Corresponds to Sections 1 and 2 of `main.tex`
(`arXiv:2608.23792`, lines 53--257):
* Equation : `rogersL`, `rogersL_def`
* Equation  and branch-cut boundary remarks (lines 73--80): canonical
  `Real.rogersDilog`, `rogersDilog_eq_re_add_half_log_abs`, `rogersDilog_eq_re_rogersL`,
  `rogersDilog_eq_polylog_add_half_log`, `rogersL_ofReal_eq_rogersDilog`,
  `re_polylog_two_ofReal_of_one_lt`, `tendsto_re_polylog_two_of_one_lt`, `continuous_rogersDilog`,
  `hasDerivAt_rogersDilog_ne`
* Equation  and special values (lines 82--91): canonical
  `Real.rogersDilog_zero`, `Real.rogersDilog_one`, `Real.rogersDilog_one_half`,
  `Real.rogersDilog_neg_one`, `Real.rogersDilog_div_sub_one`, `rogersDilog_add_one_sub_univ`,
  `rogersDilog_add_inv_of_pos`, `rogersDilog_add_inv_of_neg`, `rogersDilog_add_one_div_of_pos`,
  `rogersDilog_add_one_div_of_neg`, `rogersDilog_add_neg_univ`, `rogersDilog_two`
* Equations  and : `rogersFiveTerm`, `rogersFiveTerm_def`,
  `rogersFiveTerm_symm`, `rogersFiveTerm_eq`
* Equation : `ModPiSqRat`, `modPiSqRat_iff`, `modPiSqRat_rogersDilog_neg_inv`,
  `modPiSqRat_rogersDilog_one_div`, `modPiSqRat_rogersDilog_neg_one_sub`,
  `modPiSqRat_rogersDilog_sq`, `modPiSqRat_rogersFiveTerm`,
  `modPiSqRat_rogersDilog_one_div_one_sub`, `modPiSqRat_rogersDilog_sub_one_div`,
  `modPiSqRat_rogersDilog_div_sub_one`
* Equation : `lima_identity`, `lima_identity_rogersL`
* Equation : `kirillov_lewin_identity`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Complex and Real Rogers Dilogarithms -/

/-- The complex Rogers dilogarithm $L(x) = \mathrm{Li}_2(x) + \frac{1}{2}\log x \log(1 - x)$,
defined using the principal complex dilogarithm and the principal complex logarithm. -/
noncomputable def rogersL (x : ℂ) : ℂ :=
  TauCeti.Polylog.polylog 2 x + (1 / 2 : ℂ) * Complex.log x * Complex.log (1 - x)

/-- Definitional unfolding of `rogersL`. -/
theorem rogersL_def (x : ℂ) :
    rogersL x =
      TauCeti.Polylog.polylog 2 x + (1 / 2 : ℂ) * Complex.log x * Complex.log (1 - x) := by rfl

/-- On $[-1, 1]$, the real power-series dilogarithm `MultipleZeta.polylog 2 x` cast to `ℂ`
agrees with `TauCeti.Polylog.polylog 2 (x : ℂ)`. -/
theorem ofReal_multipleZeta_polylog_two_eq {x : ℝ} (hx : |x| ≤ 1) :
    (MultipleZeta.polylog 2 x : ℂ) = TauCeti.Polylog.polylog 2 (x : ℂ) := by
  have h1 : HasSum (fun n : ℕ ↦ (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (MultipleZeta.polylog 2 x : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum
      (MultipleZeta.hasSum_polylog_of_abs_le_one (by norm_num : 2 ≤ 2) hx)
  exact h1.unique (TauCeti.Polylog.hasSum_polylog_two (by simpa [Complex.norm_real] using hx))

/-- For every $x \in \mathbb{R}$, the canonical real Rogers dilogarithm `Real.rogersDilog x`
equals $\mathrm{Re}\,\mathrm{Li}_2(x) + \frac{1}{2}\log|x|\log|1 - x|$. -/
theorem rogersDilog_eq_re_add_half_log_abs (x : ℝ) :
    Real.rogersDilog x =
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re + (1 / 2 : ℝ) * Real.log |x| * Real.log |1 - x| := by
  rw [Real.rogersDilog_def, Real.log_abs, Real.log_abs]

/-- For every $x \in \mathbb{R}$, `Real.rogersDilog x` equals the real part of the complex Rogers
dilogarithm $\mathrm{Re}\,L(x) = \mathrm{Re}\bigl[\mathrm{Li}_2(x) +
\frac{1}{2}\log x \log(1 - x)\bigr]$, because $x$ and $1 - x$ cannot both be negative so at
least one of $\arg x$ and $\arg(1 - x)$ vanishes. -/
theorem rogersDilog_eq_re_rogersL (x : ℝ) :
    Real.rogersDilog x = (rogersL (x : ℂ)).re := by
  have h1x : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have harg : Complex.arg (x : ℂ) * Complex.arg ((1 - x : ℝ) : ℂ) = 0 := by
    by_cases hx : 0 ≤ x
    · rw [Complex.arg_ofReal_of_nonneg hx, zero_mul]
    · rw [Complex.arg_ofReal_of_nonneg (x := 1 - x) (by linarith), mul_zero]
  have hhalf : ((1 / 2 : ℂ) * Complex.log (x : ℂ) * Complex.log ((1 - x : ℝ) : ℂ)).re =
      (1 / 2 : ℝ) * Real.log |x| * Real.log |1 - x| := by
    rw [mul_assoc, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re,
      Complex.log_re, Complex.log_re, Complex.log_im, Complex.log_im, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, harg, sub_zero]
    ring
  rw [rogersDilog_eq_re_add_half_log_abs, rogersL_def, h1x, Complex.add_re, hhalf]

/-- On the closed interval $|x| \le 1$, the real Rogers dilogarithm agrees with the real power
series dilogarithm plus $\frac{1}{2}\log|x|\log|1 - x|$. -/
theorem rogersDilog_eq_polylog_add_half_log {x : ℝ} (hx : |x| ≤ 1) :
    Real.rogersDilog x =
      MultipleZeta.polylog 2 x + (1 / 2 : ℝ) * Real.log |x| * Real.log |1 - x| := by
  rw [rogersDilog_eq_re_add_half_log_abs, ← ofReal_multipleZeta_polylog_two_eq hx,
    Complex.ofReal_re]

/-- On $(0, 1)$, the complex Rogers dilogarithm $L(x)$ is real-valued and agrees with
`Real.rogersDilog x`. -/
theorem rogersL_ofReal_eq_rogersDilog {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    rogersL (x : ℂ) = (Real.rogersDilog x : ℂ) := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1.le⟩
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  rw [rogersL_def, rogersDilog_eq_polylog_add_half_log hx_abs,
    ← ofReal_multipleZeta_polylog_two_eq hx_abs, abs_of_pos hx0, abs_of_pos h1x_pos,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hx0.le, ← Complex.ofReal_log h1x_pos.le]
  push_cast; ring

/-- Closed-unit-disk duplication identity for the principal complex dilogarithm:
for $\|z\| \le 1$, $\mathrm{Li}_2(z) + \mathrm{Li}_2(-z) = \frac{1}{2}\,\mathrm{Li}_2(z^2)$. -/
theorem polylog_two_add_polylog_two_neg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    TauCeti.Polylog.polylog 2 z + TauCeti.Polylog.polylog 2 (-z) =
      (1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (z ^ 2) := by
  have hz_neg : ‖-z‖ ≤ 1 := by simpa using hz
  have hz_sq : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hs_sum : HasSum
      (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) + (-z) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (TauCeti.Polylog.polylog 2 z + TauCeti.Polylog.polylog 2 (-z)) :=
    (TauCeti.Polylog.hasSum_polylog_two hz).add (TauCeti.Polylog.hasSum_polylog_two hz_neg)
  have hs_even : HasSum
      (fun k : ℕ ↦
        z ^ (2 * k + 1) / ((2 * k + 1 : ℂ) ^ 2) + (-z) ^ (2 * k + 1) / ((2 * k + 1 : ℂ) ^ 2))
      0 := by
    have h0 : (fun k : ℕ ↦
        z ^ (2 * k + 1) / ((2 * k + 1 : ℂ) ^ 2) + (-z) ^ (2 * k + 1) / ((2 * k + 1 : ℂ) ^ 2)) =
        fun _ ↦ 0 := by
      ext k
      have hodd : (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ z
      rw [hodd]; ring
    rw [h0]; exact hasSum_zero
  have hs_odd : HasSum
      (fun k : ℕ ↦
        z ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 2) +
          (-z) ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 2))
      ((1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (z ^ 2)) := by
    refine ((TauCeti.Polylog.hasSum_polylog_two hz_sq).mul_left (1 / 2 : ℂ)).congr_fun fun k ↦ ?_
    have hev : (-z) ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_sq]
    have hev2 : z ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    have hden : (((2 * k + 1 : ℕ) + 1 : ℂ) ^ 2) = 4 * ((k + 1 : ℂ) ^ 2) := by
      push_cast; ring
    rw [hev, hev2, hden]
    generalize (z ^ 2) ^ (k + 1) = a
    generalize ((k + 1 : ℂ) ^ 2) = b
    ring
  have hs_comb : HasSum
      (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) + (-z) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (0 + (1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (z ^ 2)) := by
    refine HasSum.even_add_odd ?_ ?_
    · simpa [Nat.cast_mul, Nat.cast_ofNat] using hs_even
    · simpa using hs_odd
  simpa using hs_sum.unique hs_comb

/-! ### Branch-Cut Real Part, Boundary Limits, and Inversion Formulas -/

private lemma intervalIntegrable_neg_log_one_sub_div_unit :
    IntervalIntegrable (fun u : ℝ ↦ (-Complex.log (1 - (u : ℂ))) / (u : ℂ)) volume 0 1 := by
  have hleft_real : IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u) / u) volume 0 (1 / 2) := by
    let g : ℝ → ℝ := fun u ↦ if u = 0 then 1 else -Real.log (1 - u) / u
    have hg_cont : ContinuousOn g (Set.uIcc 0 (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]; intro u hu
      by_cases hu0 : u = 0
      · subst hu0
        have hd : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) 1 0 :=
          ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))).log
            (by norm_num)).neg).congr_deriv (by norm_num)
        have hsl : Tendsto (fun s : ℝ ↦ -Real.log (1 - s) / s) (𝓝[≠] 0) (𝓝 1) :=
          (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun s ↦ by simp [div_eq_inv_mul]
        refine (continuousAt_iff_punctured_nhds.mpr ?_).continuousWithinAt
        refine (hsl.congr' ?_).trans_eq
          (congrArg nhds (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm)
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (mem_compl_singleton_iff.mp hs)).symm
      · have hopen : IsOpen {s : ℝ | s ≠ 0 ∧ s < 1} := isOpen_ne.inter (isOpen_gt' 1)
        have hc : ContinuousAt (fun s : ℝ ↦ -Real.log (1 - s) / s) u := by
          have h1u : 1 - u ≠ 0 := by linarith [hu.2]
          fun_prop (disch := assumption)
        refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
        filter_upwards [hopen.mem_nhds ⟨hu0, by linarith [hu.2]⟩] with s hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hs.1
    refine hg_cont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with u hu
    rw [Set.uIoc_of_le (by norm_num)] at hu
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.ne'
  have hright_real : IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u) / u) volume (1 / 2) 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ ↦ -Real.log (1 - u)) volume (1 / 2) 1 :=
      ((by simpa [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_log'
        (a := 1 - (1 / 2 : ℝ)) (b := 1 - 1)).comp_sub_left 1 :
          IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 / 2) 1).neg).congr_ae
        (Eventually.of_forall fun _ ↦ rfl)
    have hinv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.uIcc (1 / 2) 1) :=
      ContinuousOn.inv₀ continuousOn_id fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu; linarith [hu.1]
    simpa [div_eq_mul_inv] using hlog.mul_continuousOn hinv
  have hreal := hleft_real.trans hright_real
  have hrealC : IntervalIntegrable (fun u : ℝ ↦ ((-Real.log (1 - u) / u : ℝ) : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hreal.1, Complex.ofRealCLM.integrable_comp hreal.2⟩
  refine hrealC.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [show ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ≠ 1 by rw [ae_iff]; simp] with u hu1 hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)).le]
  push_cast; rfl

private lemma intervalIntegrable_polylog_two_gt_one {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hleft : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 x⁻¹ := by
    have hcomp : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - ((x * t : ℝ) : ℂ))) /
        ((x * t : ℝ) : ℂ)) volume 0 x⁻¹ := by
      simpa [mul_zero, mul_inv_cancel₀ hx0.ne'] using
        intervalIntegrable_neg_log_one_sub_div_unit.comp_mul_left (c := x)
    refine (hcomp.const_mul (x : ℂ)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_pos.le] at ht
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.1.ne', Complex.ofReal_ne_zero.mpr hx0.ne']
  have hright : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume x⁻¹ 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (x * t - 1)) volume x⁻¹ 1 := by
      simpa [sub_add_cancel, mul_div_cancel_left₀ _ hx0.ne', div_self hx0.ne'] using
        ((intervalIntegral.intervalIntegrable_log' (a := x * x⁻¹ - 1)
          (b := x * 1 - 1)).comp_sub_right 1).comp_mul_left (c := x)
    have hlogC : IntervalIntegrable (fun t : ℝ ↦ (Real.log (x * t - 1) : ℂ)) volume x⁻¹ 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hlog.1, Complex.ofRealCLM.integrable_comp hlog.2⟩
    have hnum : IntervalIntegrable
        (fun t : ℝ ↦ -((Real.log (x * t - 1) : ℂ) + (Real.pi : ℂ) * Complex.I)) volume x⁻¹ 1 :=
      ((hlogC.add (intervalIntegrable_const (c := (Real.pi : ℂ) * Complex.I))).neg).congr_ae
        (Eventually.of_forall fun _ ↦ rfl)
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹) (Set.uIcc x⁻¹ 1) :=
      ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [Set.uIcc_of_le hinv_lt.le] at ht
        exact Complex.ofReal_ne_zero.mpr (hinv_pos.trans_le ht.1).ne'
    refine (hnum.mul_continuousOn hinv_cont).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_lt.le] at ht
    have hpos : 0 < x * t - 1 := sub_pos.mpr
      (by simpa [mul_inv_cancel₀ hx0.ne'] using mul_lt_mul_of_pos_left ht.1 hx0)
    rw [show 1 - (t : ℂ) * (x : ℂ) = ((x * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
      Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one, div_eq_mul_inv]
  exact hleft.trans hright

/-- On the branch cut $(1, \infty)$, the real part of the principal complex dilogarithm satisfies
$\mathrm{Re}\,\mathrm{Li}_2(x) = \frac{\pi^2}{3} - \frac{1}{2}(\log x)^2 -
\mathrm{Li}_2(x^{-1})$. -/
theorem re_polylog_two_ofReal_of_one_lt {x : ℝ} (hx : 1 < x) :
    (TauCeti.Polylog.polylog 2 (x : ℂ)).re =
      Real.pi ^ 2 / 3 - (1 / 2 : ℝ) * (Real.log x) ^ 2 - MultipleZeta.polylog 2 x⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hxt_gt : ∀ {t : ℝ}, x⁻¹ < t → 1 < x * t := fun ht ↦ by
    simpa [mul_inv_cancel₀ hx0.ne'] using mul_lt_mul_of_pos_left ht hx0
  have hint := intervalIntegrable_polylog_two_gt_one hx
  have hmem_uIcc : x⁻¹ ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩
  have hsplit : TauCeti.Polylog.polylog 2 (x : ℂ) =
      (∫ t : ℝ in (0 : ℝ)..x⁻¹, (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) +
      (∫ t : ℝ in x⁻¹..1, (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) := by
    rw [TauCeti.Polylog.polylog_two_eq_integral]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left hmem_uIcc))
      (hint.mono_set (Set.uIcc_subset_uIcc_right hmem_uIcc))).symm
  have hleft_val : (∫ t : ℝ in (0 : ℝ)..x⁻¹,
      (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) = (Real.pi ^ 2 / 6 : ℂ) := by
    let φ : ℝ → ℂ := fun u ↦ (-Complex.log (1 - (u : ℂ))) / (u : ℂ)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hcongr : (∫ t : ℝ in (0 : ℝ)..x⁻¹, (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) =
        (x : ℂ) * ∫ t : ℝ in (0 : ℝ)..x⁻¹, φ (x * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hinv_pos.le] at ht
      dsimp only [φ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.1.ne', hxC]
    have hphi1 : ∫ u : ℝ in (0 : ℝ)..1, φ u = TauCeti.Polylog.polylog 2 1 := by
      simpa [φ] using (TauCeti.Polylog.polylog_two_eq_integral 1).symm
    rw [hcongr, intervalIntegral.integral_comp_mul_left φ hx0.ne', mul_zero,
      mul_inv_cancel₀ hx0.ne', hphi1, TauCeti.Polylog.polylog_two_one, Complex.real_smul]
    push_cast; field_simp [hxC]
  have hint_right := hint.mono_set (Set.uIcc_subset_uIcc_right hmem_uIcc)
  have hre_ae : ∀ t ∈ Set.uIoc x⁻¹ 1,
      ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re = (-Real.log (x * t - 1)) / t := by
    intro t ht; rw [Set.uIoc_of_le hinv_lt.le] at ht
    have hxt : 0 < x * t - 1 := sub_pos.mpr (hxt_gt ht.1)
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.neg_re, Complex.log_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (1 : ℂ) - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs,
      show |1 - t * x| = x * t - 1 from by rw [mul_comm t x, abs_sub_comm]; exact abs_of_pos hxt,
      div_eq_mul_inv]
  have hright_re : (∫ t : ℝ in x⁻¹..1, (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re =
      ∫ t : ℝ in x⁻¹..1, (-Real.log (x * t - 1)) / t := by
    have hcomm := (Complex.reCLM.intervalIntegral_comp_comm hint_right).symm
    simp only [Complex.reCLM_apply] at hcomm
    exact hcomm.trans (intervalIntegral.integral_congr_ae (Eventually.of_forall hre_ae))
  have hsplit_log : ∀ t ∈ Set.uIoc x⁻¹ 1, (-Real.log (x * t - 1)) / t =
      (-Real.log (x * t)) / t + (-Real.log (1 - (x * t)⁻¹)) / t := by
    intro t ht; rw [Set.uIoc_of_le hinv_lt.le] at ht
    have ht0 : 0 < t := hinv_pos.trans ht.1
    have hxt1 : 1 < x * t := hxt_gt ht.1
    rw [show x * t - 1 = (x * t) * (1 - (x * t)⁻¹) by field_simp [hx0.ne', ht0.ne'],
      Real.log_mul (zero_lt_one.trans hxt1).ne' (sub_pos.mpr (inv_lt_one_of_one_lt₀ hxt1)).ne']
    ring
  have hint_total : IntervalIntegrable (fun t : ℝ ↦ (-Real.log (x * t - 1)) / t) volume x⁻¹ 1 := by
    have hint_re : IntervalIntegrable
        (fun t : ℝ ↦ ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re) volume x⁻¹ 1 :=
      ⟨Complex.reCLM.integrable_comp hint_right.1, Complex.reCLM.integrable_comp hint_right.2⟩
    refine hint_re.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall hre_ae
  have hcont_A : ContinuousOn (fun t : ℝ ↦ (-Real.log (x * t)) / t) (Set.uIcc x⁻¹ 1) := by
    rw [Set.uIcc_of_le hinv_lt.le]
    exact ContinuousOn.div (ContinuousOn.neg (ContinuousOn.log
      (continuousOn_const.mul continuousOn_id)
      fun t ht ↦ (mul_pos hx0 (hinv_pos.trans_le ht.1)).ne'))
      continuousOn_id fun t ht ↦ (hinv_pos.trans_le ht.1).ne'
  have hint_A : IntervalIntegrable (fun t : ℝ ↦ (-Real.log (x * t)) / t) volume x⁻¹ 1 :=
    hcont_A.intervalIntegrable
  have hint_B : IntervalIntegrable (fun t : ℝ ↦ (-Real.log (1 - (x * t)⁻¹)) / t) volume x⁻¹ 1 := by
    refine (hint_total.sub hint_A).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t ht
    change (-Real.log (x * t - 1)) / t - (-Real.log (x * t)) / t = (-Real.log (1 - (x * t)⁻¹)) / t
    linarith [hsplit_log t ht]
  have hval_A : ∫ t : ℝ in x⁻¹..1, (-Real.log (x * t)) / t = -(1 / 2 : ℝ) * (Real.log x) ^ 2 := by
    let F₁ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (Real.log (x * t)) ^ 2
    have hderiv_A : ∀ t ∈ Set.uIcc x⁻¹ 1, HasDerivAt F₁ ((-Real.log (x * t)) / t) t := by
      intro t ht; rw [Set.uIcc_of_le hinv_lt.le] at ht
      have ht0 : 0 < t := hinv_pos.trans_le ht.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (x * s)) (x / (x * t)) t :=
        (((hasDerivAt_id' t).const_mul x).log (mul_pos hx0 ht0).ne').congr_deriv (by ring)
      exact ((hd1.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by field_simp [hx0.ne', ht0.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_A hint_A]
    simp [F₁, mul_inv_cancel₀ hx0.ne']
  have hval_B : ∫ t : ℝ in x⁻¹..1, (-Real.log (1 - (x * t)⁻¹)) / t =
      Real.pi ^ 2 / 6 - MultipleZeta.polylog 2 x⁻¹ := by
    let F₂ : ℝ → ℝ := fun t ↦ -MultipleZeta.polylog 2 (x * t)⁻¹
    have hcont_B : ContinuousOn F₂ (Set.Icc x⁻¹ 1) := by
      refine ContinuousOn.neg ((MultipleZeta.continuousOn_polylog_of_two_le
        (by norm_num : 2 ≤ 2)).comp ?_ fun t ht ↦ ?_)
      · exact ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ (mul_pos hx0 (hinv_pos.trans_le ht.1)).ne'
      · have hxt_ge : 1 ≤ x * t := by
          simpa [mul_inv_cancel₀ hx0.ne'] using mul_le_mul_of_nonneg_left ht.1 hx0.le
        exact ⟨by linarith [inv_pos.mpr (zero_lt_one.trans_le hxt_ge)],
          inv_le_one_of_one_le₀ hxt_ge⟩
    have hderiv_B : ∀ t ∈ Set.Ioo x⁻¹ 1, HasDerivAt F₂ ((-Real.log (1 - (x * t)⁻¹)) / t) t := by
      intro t ht
      have ht0 : 0 < t := hinv_pos.trans ht.1
      have hxt1 : 1 < x * t := hxt_gt ht.1
      have hinv_xt_pos : 0 < (x * t)⁻¹ := inv_pos.mpr (zero_lt_one.trans hxt1)
      have hd_in : HasDerivAt (fun s : ℝ ↦ (x * s)⁻¹) (-(x / (x * t) ^ 2)) t :=
        (((hasDerivAt_id' t).const_mul x).inv (zero_lt_one.trans hxt1).ne').congr_deriv (by ring)
      have hd_out := MultipleZeta.hasDerivAt_polylog_two hinv_xt_pos.ne'
        (abs_lt.mpr ⟨by linarith, inv_lt_one_of_one_lt₀ hxt1⟩)
      refine ((hd_out.comp t hd_in).neg).congr_deriv ?_
      field_simp [hx0.ne', ht0.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hinv_lt.le hcont_B hderiv_B hint_B]
    simp only [F₂, mul_one, mul_inv_cancel₀ hx0.ne', inv_one, MultipleZeta.polylog_two_one]; ring
  have hsum_AB : ∫ t : ℝ in x⁻¹..1, (-Real.log (x * t - 1)) / t =
      (∫ t : ℝ in x⁻¹..1, (-Real.log (x * t)) / t) +
      (∫ t : ℝ in x⁻¹..1, (-Real.log (1 - (x * t)⁻¹)) / t) := by
    rw [← intervalIntegral.integral_add hint_A hint_B]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall hsplit_log)
  rw [hsplit, Complex.add_re, hleft_val, hright_re, hsum_AB, hval_A, hval_B,
    show ((Real.pi ^ 2 / 6 : ℂ)).re = Real.pi ^ 2 / 6 from by
      rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]]
  ring

/-- Along the branch cut $(1, \infty)$, both upper and lower boundary limits
$\mathrm{Re}\,\mathrm{Li}_2(x + i\varepsilon)$ as $\varepsilon \to 0$ ($\varepsilon \ne 0$)
converge to $\mathrm{Re}\,\mathrm{Li}_2(x)$. -/
theorem tendsto_re_polylog_two_of_one_lt {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ ↦ (TauCeti.Polylog.polylog 2 ((x : ℂ) + (ε : ℂ) * Complex.I)).re)
      (𝓝[≠] 0) (𝓝 (TauCeti.Polylog.polylog 2 (x : ℂ)).re) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  let z : ℝ → ℂ := fun ε ↦ (x : ℂ) + (ε : ℂ) * Complex.I
  let F : ℝ → ℝ := fun ε ↦
    -Real.pi ^ 2 / 6 - (1 / 2 : ℝ) * ((Real.log ‖z ε‖) ^ 2 - (|Complex.arg (z ε)| - Real.pi) ^ 2) -
      (TauCeti.Polylog.polylog 2 (z ε)⁻¹).re
  have hz0 : z 0 = (x : ℂ) := by simp [z]
  have hz_c0 : ContinuousAt z 0 := (by fun_prop : Continuous z).continuousAt
  have hz0_ne : z 0 ≠ 0 := by rw [hz0]; exact Complex.ofReal_ne_zero.mpr hx0.ne'
  have hz0_slit : z 0 ∈ Complex.slitPlane := Or.inl (by simp [z, hx0])
  have h1zinv_slit : 1 - (z 0)⁻¹ ∈ Complex.slitPlane := by
    rw [hz0, ← Complex.ofReal_inv]
    exact Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
  have hF_tendsto : Tendsto F (𝓝 0) (𝓝 (F 0)) := by
    have ht_log : Tendsto (fun ε : ℝ ↦ Real.log ‖z ε‖) (𝓝 0) (𝓝 (Real.log ‖z 0‖)) :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz0_ne)).tendsto.comp
        ((continuous_norm.tendsto (z 0)).comp hz_c0.tendsto)
    have ht_arg : Tendsto (fun ε : ℝ ↦ Complex.arg (z ε)) (𝓝 0) (𝓝 (Complex.arg (z 0))) :=
      (Complex.continuousAt_arg hz0_slit).tendsto.comp hz_c0.tendsto
    have hopen_slit : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have ht_poly : Tendsto (fun ε : ℝ ↦ (TauCeti.Polylog.polylog 2 (z ε)⁻¹).re) (𝓝 0)
        (𝓝 (TauCeti.Polylog.polylog 2 (z 0)⁻¹).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt
          (hopen_slit.mem_nhds h1zinv_slit)).tendsto.comp
          ((continuousAt_inv₀ hz0_ne).tendsto.comp hz_c0.tendsto))
    dsimp only [F]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul ((ht_log.pow 2).sub
      ((((continuous_abs.tendsto _).comp ht_arg).sub tendsto_const_nhds).pow 2)))).sub ht_poly
  have hF0 : F 0 = (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
    have hpoly0 : (TauCeti.Polylog.polylog 2 (z 0)⁻¹).re = MultipleZeta.polylog 2 x⁻¹ := by
      rw [hz0, ← Complex.ofReal_inv, ← ofReal_multipleZeta_polylog_two_eq
        (abs_le.mpr ⟨by linarith [inv_pos.mpr hx0], hinv_lt.le⟩), Complex.ofReal_re]
    dsimp only [F]
    rw [show ‖z 0‖ = x by rw [hz0, Complex.norm_of_nonneg hx0.le],
      show Complex.arg (z 0) = 0 by rw [hz0, Complex.arg_ofReal_of_nonneg hx0.le],
      hpoly0, re_polylog_two_ofReal_of_one_lt hx, abs_zero]
    ring
  rw [← hF0]
  refine (hF_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := mem_compl_singleton_iff.mp hε
  have hε_im : (z ε).im = ε := by simp [z]
  have heuler := congrArg Complex.re
    (TauCeti.Polylog.polylog_two_add_polylog_two_inv (z := z ε) (Or.inr (by simp [z, hε0])))
  have harg_sq : (Complex.arg (-(z ε))) ^ 2 = (|Complex.arg (z ε)| - Real.pi) ^ 2 := by
    rcases lt_or_gt_of_ne hε0 with hlt | hgt
    · have him_neg : (z ε).im < 0 := by rwa [hε_im]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg,
        abs_of_neg (Complex.arg_neg_iff.mpr him_neg)]; ring
    · have him_pos : 0 < (z ε).im := by rwa [hε_im]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos,
        abs_of_nonneg (Complex.arg_nonneg_iff.mpr him_pos.le)]
  have hlog_sq_re : ((Complex.log (-(z ε))) ^ 2).re =
      (Real.log ‖z ε‖) ^ 2 - (|Complex.arg (z ε)| - Real.pi) ^ 2 := by
    rw [sq, Complex.mul_re, Complex.log_re, Complex.log_im, norm_neg, ← sq, ← sq, harg_sq]
  have hpi_re : ((Real.pi ^ 2 / 6 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hhalf_re : ((1 / 2 : ℂ) * (Complex.log (-(z ε))) ^ 2).re =
      (1 / 2 : ℝ) * ((Real.log ‖z ε‖) ^ 2 - (|Complex.arg (z ε)| - Real.pi) ^ 2) := by
    rw [Complex.mul_re, hlog_sq_re]; norm_num
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, hpi_re, hhalf_re] at heuler
  dsimp only [F]; linarith

private lemma rogersDilog_add_inv_of_one_lt {x : ℝ} (hx : 1 < x) :
    Real.rogersDilog x + Real.rogersDilog x⁻¹ = Real.pi ^ 2 / 3 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  rw [rogersDilog_eq_re_add_half_log_abs x, re_polylog_two_ofReal_of_one_lt hx,
    rogersDilog_eq_polylog_add_half_log (abs_le.mpr ⟨by linarith, hinv_lt.le⟩), abs_of_pos hx0,
    show |1 - x| = x - 1 from by rw [abs_sub_comm]; exact abs_of_pos hx1,
    abs_of_pos hinv_pos, abs_of_pos (sub_pos.mpr hinv_lt), Real.log_inv,
    show 1 - x⁻¹ = (x - 1) / x by field_simp [hx0.ne'], Real.log_div hx1.ne' hx0.ne']
  ring

/-- Positive-argument inversion identity for the real Rogers dilogarithm:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(x^{-1}) = \pi^2 / 3$ for every $x > 0$. -/
theorem rogersDilog_add_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.rogersDilog x + Real.rogersDilog x⁻¹ = Real.pi ^ 2 / 3 := by
  rcases lt_trichotomy x 1 with hxlt | rfl | hxgt
  · have h := rogersDilog_add_inv_of_one_lt (one_lt_inv₀ hx |>.mpr hxlt)
    rwa [inv_inv, add_comm] at h
  · rw [inv_one, Real.rogersDilog_one]; ring
  · exact rogersDilog_add_inv_of_one_lt hxgt

/-- Negative-argument inversion identity for the real Rogers dilogarithm:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(x^{-1}) = -\pi^2 / 6$ for every $x < 0$. -/
theorem rogersDilog_add_inv_of_neg {x : ℝ} (hx : x < 0) :
    Real.rogersDilog x + Real.rogersDilog x⁻¹ = -(Real.pi ^ 2 / 6) := by
  have hx0 : x ≠ 0 := hx.ne
  have hneg_pos : 0 < -x := neg_pos.mpr hx
  have h1x_pos : 0 < 1 - x := by linarith
  have heuler := congrArg Complex.re
    (TauCeti.Polylog.polylog_two_add_polylog_two_inv (z := (x : ℂ))
      (Or.inl (by simp only [Complex.neg_re, Complex.ofReal_re]; linarith)))
  have hlog : Complex.log (-(x : ℂ)) = (Real.log (-x) : ℂ) := by
    rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_log hneg_pos.le]
  have hre : (TauCeti.Polylog.polylog 2 (x : ℂ)).re +
      (TauCeti.Polylog.polylog 2 ((x⁻¹ : ℝ) : ℂ)).re =
      -Real.pi ^ 2 / 6 - (1 / 2 : ℝ) * (Real.log (-x)) ^ 2 := by
    rw [← Complex.ofReal_inv, hlog] at heuler
    have hpi_re : ((Real.pi ^ 2 / 6 : ℂ)).re = Real.pi ^ 2 / 6 := by
      rw [show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have hsq_re : (((1 / 2 : ℂ) * ((Real.log (-x) : ℂ)) ^ 2)).re =
        (1 / 2 : ℝ) * (Real.log (-x)) ^ 2 := by
      rw [show (1 / 2 : ℂ) * ((Real.log (-x) : ℂ)) ^ 2 =
        (((1 / 2 : ℝ) * (Real.log (-x)) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, hpi_re, hsq_re] at heuler
    linarith
  rw [rogersDilog_eq_re_add_half_log_abs x, rogersDilog_eq_re_add_half_log_abs x⁻¹]
  have hlog_1inv : Real.log |1 - x⁻¹| = Real.log (1 - x) - Real.log (-x) := by
    have hrew : 1 - x⁻¹ = (1 - x) / (-x) := by
      rw [eq_div_iff hneg_pos.ne']; linear_combination mul_inv_cancel₀ hx0
    rw [hrew, abs_of_pos (div_pos h1x_pos hneg_pos), Real.log_div h1x_pos.ne' hneg_pos.ne']
  rw [abs_of_neg hx, abs_of_pos h1x_pos,
    show Real.log |x⁻¹| = -Real.log (-x) by rw [abs_inv, abs_of_neg hx, Real.log_inv], hlog_1inv]
  linear_combination hre

/-- Positive-argument inversion identity written with $1 / x$:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(1 / x) = \pi^2 / 3$ for every $x > 0$. -/
theorem rogersDilog_add_one_div_of_pos {x : ℝ} (hx : 0 < x) :
    Real.rogersDilog x + Real.rogersDilog (1 / x) = Real.pi ^ 2 / 3 := by
  simpa only [one_div] using rogersDilog_add_inv_of_pos hx

/-- Negative-argument inversion identity written with $1 / x$:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(1 / x) = -\pi^2 / 6$ for every $x < 0$. -/
theorem rogersDilog_add_one_div_of_neg {x : ℝ} (hx : x < 0) :
    Real.rogersDilog x + Real.rogersDilog (1 / x) = -(Real.pi ^ 2 / 6) := by
  simpa only [one_div] using rogersDilog_add_inv_of_neg hx

/-! ### Global Continuity, Cut-Free Derivative, and Constancy off Finite Sets -/

/-- The canonical real Rogers dilogarithm `Real.rogersDilog` is continuous on all of
$\mathbb{R}$. -/
theorem continuous_rogersDilog : Continuous Real.rogersDilog := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ 1 with hxlt | rfl | hxgt
  · exact Real.continuousOn_rogersDilog_Iic.continuousAt (Iic_mem_nhds hxlt)
  · rw [continuousAt_iff_continuous_left_right]
    have hleft : ContinuousWithinAt Real.rogersDilog (Iic 1) 1 :=
      Real.continuousOn_rogersDilog_Iic 1 le_rfl
    refine ⟨hleft, ?_⟩
    rw [ContinuousWithinAt, Real.rogersDilog_one]
    have ht_inv0 : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[≥] (1 : ℝ)) (𝓝 1) := by
      simpa using ((continuousAt_inv₀ (one_ne_zero' ℝ)).tendsto).mono_left nhdsWithin_le_nhds
    have ht_inv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[≥] (1 : ℝ)) (𝓝[≤] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ ↦ x⁻¹) ht_inv0
        (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ inv_le_one_of_one_le₀ hx)
    have ht_sub : Tendsto (fun x : ℝ ↦ Real.pi ^ 2 / 3 - Real.rogersDilog x⁻¹) (𝓝[≥] 1)
        (𝓝 (Real.pi ^ 2 / 3 - Real.rogersDilog 1)) :=
      tendsto_const_nhds.sub (hleft.tendsto.comp ht_inv)
    rw [Real.rogersDilog_one, show Real.pi ^ 2 / 3 - Real.pi ^ 2 / 6 = Real.pi ^ 2 / 6 by ring]
      at ht_sub
    refine ht_sub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    linarith [rogersDilog_add_inv_of_pos (zero_lt_one.trans_le hx)]
  · have hx0 : 0 < x₀ := zero_lt_one.trans hxgt
    rw [ContinuousAt]
    have hc_inv : ContinuousAt Real.rogersDilog x₀⁻¹ :=
      Real.continuousOn_rogersDilog_Iic.continuousAt (Iic_mem_nhds (inv_lt_one_of_one_lt₀ hxgt))
    have ht_inv := hc_inv.tendsto.comp (continuousAt_inv₀ hx0.ne').tendsto
    have ht_sub := (tendsto_const_nhds (x := Real.pi ^ 2 / 3)).sub ht_inv
    rw [Function.comp_def, show Real.pi ^ 2 / 3 - Real.rogersDilog x₀⁻¹ = Real.rogersDilog x₀ by
      linarith [rogersDilog_add_inv_of_pos hx0]] at ht_sub
    refine ht_sub.congr' ?_
    filter_upwards [Ioi_mem_nhds hx0] with x hx
    linarith [rogersDilog_add_inv_of_pos hx]

/-- Global cut-free derivative of `Real.rogersDilog` on $\mathbb{R} \setminus \{0, 1\}$:
$L_{\mathbb{R}}'(x) = -\frac{1}{2}\!\left(\frac{\log|1 - x|}{x} + \frac{\log|x|}{1 - x}\right)$. -/
theorem hasDerivAt_rogersDilog_ne {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt Real.rogersDilog (-(Real.log |1 - x| / x + Real.log |x| / (1 - x)) / 2) x := by
  rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
  · refine (Real.hasDerivAt_rogersDilog hxlt hx0).congr_deriv ?_
    have h1x : 1 - x ≠ 0 := by linarith
    simp only [Real.log_abs]; field_simp [hx0, h1x]; ring
  · have hx_pos : 0 < x := zero_lt_one.trans hxgt
    have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hd_sub := ((Real.hasDerivAt_rogersDilog (inv_lt_one_of_one_lt₀ hxgt)
      (inv_ne_zero hx0)).comp x (hasDerivAt_inv hx0)).const_sub (Real.pi ^ 2 / 3)
    refine (hd_sub.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx_pos] with t ht
      simp only [Function.comp_def]; linarith [rogersDilog_add_inv_of_pos ht]
    · simp only [Real.log_abs]
      rw [Real.log_inv, show 1 - x⁻¹ = -(1 - x) / x by field_simp [hx0]; ring,
        Real.log_div (neg_ne_zero.mpr h1x_ne) hx0, Real.log_neg_eq_log]
      field_simp [hx0, h1x_ne]; ring

private lemma hasDerivAt_rogersDilog_comp {u : ℝ → ℝ} {u' x : ℝ}
    (hu : HasDerivAt u u' x) (hu0 : u x ≠ 0) (h1u : 1 - u x ≠ 0) :
    HasDerivAt (fun t ↦ Real.rogersDilog (u t))
      (-(Real.log (1 - u x) * (u' / u x) + Real.log (u x) * (u' / (1 - u x))) / 2) x := by
  have hu1 : u x ≠ 1 := fun h ↦ h1u (sub_eq_zero.mpr h.symm)
  refine ((hasDerivAt_rogersDilog_ne hu0 hu1).comp x hu).congr_deriv ?_
  simp only [Real.log_abs]; ring

private lemma hasDerivAt_const_mul_rogersDilog_div {P Q : ℝ → ℝ} {c P' Q' x LP LQ LR N D : ℝ}
    (hP : HasDerivAt P P' x) (hQ : HasDerivAt Q Q' x)
    (hPx : P x ≠ 0) (hQx : Q x ≠ 0) (hRx : Q x - P x ≠ 0) (hD : D ≠ 0)
    (hLP : Real.log (P x) = LP) (hLQ : Real.log (Q x) = LQ) (hLR : Real.log (Q x - P x) = LR)
    (hN : -(c * (P' * Q x - P x * Q') * (P x * LP - Q x * LQ + (Q x - P x) * LR)) * D =
      2 * P x * Q x * (Q x - P x) * N) :
    HasDerivAt (fun t ↦ c * Real.rogersDilog (P t / Q t)) (N / D) x := by
  have hu : HasDerivAt (fun t ↦ P t / Q t) ((P' * Q x - P x * Q') / Q x ^ 2) x := hP.div hQ hQx
  have hu0 : P x / Q x ≠ 0 := div_ne_zero hPx hQx
  have h1u_eq : 1 - P x / Q x = (Q x - P x) / Q x := by
    rw [sub_eq_iff_eq_add, ← add_div, sub_add_cancel, div_self hQx]
  have h1u0 : 1 - P x / Q x ≠ 0 := by rw [h1u_eq]; exact div_ne_zero hRx hQx
  refine ((hasDerivAt_rogersDilog_comp hu hu0 h1u0).const_mul c).congr_deriv ?_
  rw [h1u_eq, Real.log_div hRx hQx, Real.log_div hPx hQx, hLP, hLQ, hLR, eq_div_iff hD]
  have hden : 2 * P x * Q x * (Q x - P x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hPx) hQx) hRx
  calc
    c * (-((LR - LQ) * ((P' * Q x - P x * Q') / Q x ^ 2 / (P x / Q x)) +
           (LP - LQ) * ((P' * Q x - P x * Q') / Q x ^ 2 / ((Q x - P x) / Q x))) / 2) * D
      = (-(c * (P' * Q x - P x * Q') * (P x * LP - Q x * LQ + (Q x - P x) * LR)) * D) /
          (2 * P x * Q x * (Q x - P x)) := by field_simp [hPx, hQx, hRx]; ring
    _ = N := by rw [hN, mul_div_cancel_left₀ N hden]

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero_off_finset (E : Finset ℝ) {f : ℝ → ℝ} :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ z ∈ Ioo a b, z ∉ E → HasDerivAt f 0 z) → f a = f b := by
  induction E using Finset.induction_on with
  | empty =>
    intro a b hab hf_cont hf_deriv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hf_cont
        (fun z hz ↦ hf_deriv z hz (Finset.notMem_empty z))
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  | @insert c s _ ih =>
    intro a b hab hf_cont hf_deriv
    by_cases hc : c ∈ Ioo a b
    · have h1 : f a = f c := ih hc.1.le (hf_cont.mono (Icc_subset_Icc_right hc.2.le))
        fun z hz hz_not ↦ hf_deriv z ⟨hz.1, hz.2.trans hc.2⟩
          (by simp [Finset.mem_insert, hz.2.ne, hz_not])
      have h2 : f c = f b := ih hc.2.le (hf_cont.mono (Icc_subset_Icc_left hc.1.le))
        fun z hz hz_not ↦ hf_deriv z ⟨hc.1.trans hz.1, hz.2⟩
          (by simp [Finset.mem_insert, hz.1.ne', hz_not])
      exact h1.trans h2
    · exact ih hab hf_cont fun z hz hz_not ↦
        hf_deriv z hz (by simp [Finset.mem_insert, show z ≠ c from fun h ↦ hc (h ▸ hz), hz_not])

/-- If $s \subseteq \mathbb{R}$ is order-connected (for example any interval or ray), $f$ is
continuous on $s$, and $f'(x) = 0$ at all points of $s$ outside a finite exceptional set $E$,
then $f$ is constant on $s$. -/
theorem eq_of_ordConnected_of_hasDerivAt_zero_off_finset {s : Set ℝ} [hs : s.OrdConnected]
    {f : ℝ → ℝ} (E : Finset ℝ) (hf_cont : ContinuousOn f s)
    (hf_deriv : ∀ x ∈ s, x ∉ E → HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  rcases le_total x y with hxy | hyx
  · exact eq_of_continuousOn_Icc_of_hasDerivAt_zero_off_finset E hxy
      (hf_cont.mono (hs.out hx hy)) (fun z hz ↦ hf_deriv z (hs.out hx hy ⟨hz.1.le, hz.2.le⟩))
  · exact (eq_of_continuousOn_Icc_of_hasDerivAt_zero_off_finset E hyx
      (hf_cont.mono (hs.out hy hx)) (fun z hz ↦ hf_deriv z (hs.out hy hx ⟨hz.1.le, hz.2.le⟩))).symm

/-! ### Reflection, Duplication, and Special Values of $L_{\mathbb{R}}$ -/

/-- Exact reflection identity for the real Rogers dilogarithm on all of $\mathbb{R}$:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(1 - x) = \pi^2 / 6$. -/
theorem rogersDilog_add_one_sub_univ (x : ℝ) :
    Real.rogersDilog x + Real.rogersDilog (1 - x) = Real.pi ^ 2 / 6 := by
  let g : ℝ → ℝ := fun t ↦ Real.rogersDilog t + Real.rogersDilog (1 - t)
  have hg_cont : ContinuousOn g univ :=
    (continuous_rogersDilog.add
      (continuous_rogersDilog.comp (continuous_const.sub continuous_id))).continuousOn
  have hg_deriv : ∀ t ∈ (univ : Set ℝ), t ∉ ({0, 1} : Finset ℝ) → HasDerivAt g 0 t := by
    intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rcases ht with ⟨ht0, ht1⟩
    have h1t0 : 1 - t ≠ 0 := fun h ↦ ht1 (by linarith)
    have h1 := hasDerivAt_rogersDilog_comp (hasDerivAt_id' t) ht0 h1t0
    have h2 :=
      hasDerivAt_rogersDilog_comp ((hasDerivAt_id' t).const_sub 1) h1t0 (by simpa using ht0)
    exact (h1.add h2).congr_deriv (by rw [show 1 - (1 - t) = t by ring]; ring)
  simpa [g, Real.rogersDilog_zero, Real.rogersDilog_one] using
    eq_of_ordConnected_of_hasDerivAt_zero_off_finset {0, 1} hg_cont hg_deriv
      (mem_univ x) (mem_univ (0 : ℝ))

/-- Exact duplication identity for the real Rogers dilogarithm on all of $\mathbb{R}$:
$L_{\mathbb{R}}(x) + L_{\mathbb{R}}(-x) = \frac{1}{2} L_{\mathbb{R}}(x^2)$. -/
theorem rogersDilog_add_neg_univ (x : ℝ) :
    Real.rogersDilog x + Real.rogersDilog (-x) = (1 / 2 : ℝ) * Real.rogersDilog (x ^ 2) := by
  let g : ℝ → ℝ :=
    fun t ↦ Real.rogersDilog t + Real.rogersDilog (-t) - (1 / 2 : ℝ) * Real.rogersDilog (t ^ 2)
  have hg_cont : ContinuousOn g univ :=
    ((continuous_rogersDilog.add (continuous_rogersDilog.comp continuous_neg)).sub
      (continuous_const.mul (continuous_rogersDilog.comp (continuous_pow 2)))).continuousOn
  have hg_deriv : ∀ t ∈ (univ : Set ℝ), t ∉ ({0, 1, -1} : Finset ℝ) → HasDerivAt g 0 t := by
    intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rcases ht with ⟨ht0, ht1, htn1⟩
    have h1mt : 1 - t ≠ 0 := fun h ↦ ht1 (by linarith)
    have h1pt : 1 + t ≠ 0 := fun h ↦ htn1 (by linarith)
    have h1sq : 1 - t ^ 2 ≠ 0 := by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; exact mul_ne_zero h1mt h1pt
    have h1 := hasDerivAt_rogersDilog_comp (hasDerivAt_id' t) ht0 h1mt
    have h2 := hasDerivAt_rogersDilog_comp (hasDerivAt_neg t) (neg_ne_zero.mpr ht0)
      (by simpa [sub_neg_eq_add] using h1pt)
    have h3 := (hasDerivAt_rogersDilog_comp (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0) h1sq).const_mul
      (1 / 2 : ℝ)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [show 1 - -t = 1 + t by ring, Real.log_neg_eq_log, Real.log_pow, Nat.cast_ofNat,
      show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_mul h1mt h1pt]
    field_simp [ht0, h1mt, h1pt]; ring
  have hconst := eq_of_ordConnected_of_hasDerivAt_zero_off_finset {0, 1, -1} hg_cont hg_deriv
    (mem_univ x) (mem_univ (0 : ℝ))
  rw [show g 0 = 0 by simp [g, Real.rogersDilog_zero]] at hconst
  dsimp only [g] at hconst; linarith

/-- Evaluation of the real Rogers dilogarithm at $2$: $L_{\mathbb{R}}(2) = \pi^2 / 4$. -/
theorem rogersDilog_two : Real.rogersDilog 2 = Real.pi ^ 2 / 4 := by
  have h := rogersDilog_add_one_sub_univ 2
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rogersDilog_neg_one] at h; linarith

/-! ### Rogers' Five-Term Relation and Lichtenbaum's Sign Formula -/

/-- The Rogers five-term combination
$\mathcal{A}(x, y) = L_{\mathbb{R}}(x) + L_{\mathbb{R}}(y) - L_{\mathbb{R}}(xy) -
L_{\mathbb{R}}\!\left(\frac{x(1 - y)}{1 - xy}\right) -
L_{\mathbb{R}}\!\left(\frac{y(1 - x)}{1 - xy}\right)$. -/
noncomputable def rogersFiveTerm (x y : ℝ) : ℝ :=
  Real.rogersDilog x + Real.rogersDilog y - Real.rogersDilog (x * y) -
    Real.rogersDilog (x * (1 - y) / (1 - x * y)) - Real.rogersDilog (y * (1 - x) / (1 - x * y))

/-- Definitional unfolding of `rogersFiveTerm`. -/
theorem rogersFiveTerm_def (x y : ℝ) :
    rogersFiveTerm x y =
      Real.rogersDilog x + Real.rogersDilog y - Real.rogersDilog (x * y) -
        Real.rogersDilog (x * (1 - y) / (1 - x * y)) -
        Real.rogersDilog (y * (1 - x) / (1 - x * y)) := by rfl

/-- Symmetry of the Rogers five-term combination in its two arguments. -/
theorem rogersFiveTerm_symm (x y : ℝ) : rogersFiveTerm x y = rogersFiveTerm y x := by
  rw [rogersFiveTerm_def, rogersFiveTerm_def, mul_comm x y]; ring

private lemma hasDerivAt_rogersFiveTerm_zero {x y : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : 1 - x * y ≠ 0) :
    HasDerivAt (fun t ↦ rogersFiveTerm t y) 0 x := by
  have h1x : 1 - x ≠ 0 := fun h ↦ hx1 (by linarith)
  have h1y : 1 - y ≠ 0 := fun h ↦ hy1 (by linarith)
  have hd_u4 : HasDerivAt (fun t ↦ t * (1 - y) / (1 - t * y)) ((1 - y) / (1 - x * y) ^ 2) x :=
    (((hasDerivAt_id' x).mul_const (1 - y)).div
      (((hasDerivAt_id' x).mul_const y).const_sub 1) hxy).congr_deriv (by ring)
  have hd_u5 :
      HasDerivAt (fun t ↦ y * (1 - t) / (1 - t * y)) (-y * (1 - y) / (1 - x * y) ^ 2) x :=
    ((((hasDerivAt_id' x).const_sub 1).const_mul y).div
      (((hasDerivAt_id' x).mul_const y).const_sub 1) hxy).congr_deriv (by ring)
  have h1u4_eq : 1 - x * (1 - y) / (1 - x * y) = (1 - x) / (1 - x * y) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hxy]; ring
  have h1u5_eq : 1 - y * (1 - x) / (1 - x * y) = (1 - y) / (1 - x * y) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hxy]; ring
  have h1 := hasDerivAt_rogersDilog_comp (hasDerivAt_id' x) hx0 h1x
  have h2 : HasDerivAt (fun _ : ℝ ↦ Real.rogersDilog y) 0 x :=
    hasDerivAt_const x (Real.rogersDilog y)
  have h3 := hasDerivAt_rogersDilog_comp (((hasDerivAt_id' x).mul_const y).congr_deriv (by ring))
    (mul_ne_zero hx0 hy0) hxy
  have h4 := hasDerivAt_rogersDilog_comp hd_u4 (div_ne_zero (mul_ne_zero hx0 h1y) hxy)
    (by rw [h1u4_eq]; exact div_ne_zero h1x hxy)
  have h5 := hasDerivAt_rogersDilog_comp hd_u5 (div_ne_zero (mul_ne_zero hy0 h1x) hxy)
    (by rw [h1u5_eq]; exact div_ne_zero h1y hxy)
  rw [funext fun t ↦ rogersFiveTerm_def t y]
  refine ((((h1.add h2).sub h3).sub h4).sub h5).congr_deriv ?_
  rw [h1u4_eq, h1u5_eq, Real.log_mul hx0 hy0,
    Real.log_div (mul_ne_zero hx0 h1y) hxy, Real.log_mul hx0 h1y,
    Real.log_div h1x hxy, Real.log_div (mul_ne_zero hy0 h1x) hxy, Real.log_mul hy0 h1x,
    Real.log_div h1y hxy]
  have hyx : 1 - y * x ≠ 0 := by rwa [mul_comm]
  field_simp [hx0, h1x, hy0, h1y, hxy, hyx]; ring

private lemma continuousOn_rogersFiveTerm_fst {y : ℝ} {s : Set ℝ}
    (hs : ∀ x ∈ s, 1 - x * y ≠ 0) :
    ContinuousOn (fun x ↦ rogersFiveTerm x y) s := by
  have hc4 : ContinuousOn (fun x ↦ Real.rogersDilog (x * (1 - y) / (1 - x * y))) s :=
    continuous_rogersDilog.comp_continuousOn ((continuousOn_id.mul continuousOn_const).div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) hs)
  have hc5 : ContinuousOn (fun x ↦ Real.rogersDilog (y * (1 - x) / (1 - x * y))) s :=
    continuous_rogersDilog.comp_continuousOn
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) hs)
  exact ((((continuous_rogersDilog.continuousOn).add continuousOn_const).sub
    (continuous_rogersDilog.comp (continuous_id.mul continuous_const)).continuousOn).sub hc4).sub
    hc5

private lemma rogersFiveTerm_eq_zero_of_one_lt_right {x y : ℝ} (hy : 1 < y) (hxy : 1 < x * y) :
    rogersFiveTerm x y = 0 := by
  have hy0 : y ≠ 0 := (zero_lt_one.trans hy).ne'
  have hy1 : y ≠ 1 := hy.ne'
  let s : Set ℝ := {t : ℝ | 1 < t * y}
  have hs_ord : s.OrdConnected := ⟨fun a ha _ _ z hz ↦ by
    have ha' : 1 < a * y := ha; change 1 < z * y; nlinarith [hz.1, zero_lt_one.trans hy]⟩
  have hconst := eq_of_ordConnected_of_hasDerivAt_zero_off_finset (s := s) {0, 1}
    (continuousOn_rogersFiveTerm_fst (y := y) fun t ht ↦ by have ht' : 1 < t * y := ht; linarith)
    (fun t ht htE ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
      have ht' : 1 < t * y := ht
      exact hasDerivAt_rogersFiveTerm_zero htE.1 htE.2 hy0 hy1 (by linarith))
    hxy (show (1 : ℝ) ∈ s from by change 1 < 1 * y; linarith)
  rw [hconst, rogersFiveTerm_def, one_mul, one_mul, sub_self, mul_zero, zero_div,
    div_self (sub_ne_zero.mpr hy1.symm), Real.rogersDilog_zero]; ring

/-- Rogers' five-term relation with Lichtenbaum's sign formula: for all $x, y \in \mathbb{R}$
with $1 - xy \ne 0$, $\mathcal{A}(x, y) = -\pi^2$ if $x < 0$, $y < 0$, and $xy > 1$, and
$\mathcal{A}(x, y) = 0$ otherwise. -/
theorem rogersFiveTerm_eq {x y : ℝ} (hxy : 1 - x * y ≠ 0) :
    rogersFiveTerm x y = if x < 0 ∧ y < 0 ∧ 1 < x * y then -(Real.pi ^ 2) else 0 := by
  by_cases hy0 : y = 0
  · subst hy0; simp [rogersFiveTerm_def, Real.rogersDilog_zero]
  by_cases hy1 : y = 1
  · subst hy1
    simp [rogersFiveTerm_def, div_self (show 1 - x ≠ 0 by simpa using hxy),
      Real.rogersDilog_zero, Real.rogersDilog_one]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hxy_gt : 1 < x * y := by linarith
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · have hx_neg : x < 0 := by nlinarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_neg, hy_neg, hxy_gt⟩ h]
      let s : Set ℝ := {t : ℝ | 1 < t * y}
      have hs_ord : s.OrdConnected := ⟨fun _ _ b hb z hz ↦ by
        have hb' : 1 < b * y := hb; change 1 < z * y; nlinarith [hz.2]⟩
      have hconst : ∀ t ∈ s, rogersFiveTerm t y = rogersFiveTerm x y := fun t ht ↦
        eq_of_ordConnected_of_hasDerivAt_zero_off_finset (s := s) {0, 1}
          (continuousOn_rogersFiveTerm_fst (y := y)
            fun u hu ↦ by have hu' : 1 < u * y := hu; linarith)
          (fun u hu huE ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huE
            have hu' : 1 < u * y := hu
            exact hasDerivAt_rogersFiveTerm_zero huE.1 huE.2 hy0 hy1 (by linarith))
          ht hxy_gt
      have ht_ev : ∀ᶠ t : ℝ in atBot, t < 0 ∧ 1 < t * y ∧ 1 - t * y ≠ 0 ∧ t⁻¹ - y ≠ 0 := by
        filter_upwards [eventually_lt_atBot y⁻¹] with t ht
        have ht0 : t < 0 := ht.trans (inv_lt_zero.mpr hy_neg)
        have hty : 1 < t * y := by
          simpa [inv_mul_cancel₀ hy0] using mul_lt_mul_of_neg_right ht hy_neg
        exact ⟨ht0, hty, by linarith, fun h ↦ by
          linarith [show t * y = 1 by rw [← sub_eq_zero.mp h, mul_inv_cancel₀ ht0.ne]]⟩
      have hlim_const : Tendsto (fun t : ℝ ↦ rogersFiveTerm t y) atBot
          (𝓝 (rogersFiveTerm x y)) :=
        tendsto_const_nhds.congr' (ht_ev.mono fun t ht ↦ (hconst t ht.2.1).symm)
      have hlim_diff : Tendsto (fun t : ℝ ↦ Real.rogersDilog t - Real.rogersDilog (t * y)) atBot
          (𝓝 (-Real.pi ^ 2 / 2)) := by
        have h1 : Tendsto
            (fun t : ℝ ↦ -Real.pi ^ 2 / 2 - Real.rogersDilog t⁻¹ + Real.rogersDilog (t⁻¹ * y⁻¹))
            atBot (𝓝 (-Real.pi ^ 2 / 2 - Real.rogersDilog 0 + Real.rogersDilog (0 * y⁻¹))) :=
          (tendsto_const_nhds.sub (continuous_rogersDilog.continuousAt.tendsto.comp
            tendsto_inv_atBot_zero)).add (continuous_rogersDilog.continuousAt.tendsto.comp
              (tendsto_inv_atBot_zero.mul_const y⁻¹))
        simp only [Real.rogersDilog_zero, zero_mul, sub_zero, add_zero] at h1
        refine h1.congr' (ht_ev.mono fun t ⟨ht0, _, _, _⟩ ↦ ?_)
        have hr2 := rogersDilog_add_inv_of_pos (mul_pos_of_neg_of_neg ht0 hy_neg)
        rw [mul_inv] at hr2; linarith [rogersDilog_add_inv_of_neg ht0]
      have hlim_u4 : Tendsto (fun t : ℝ ↦ Real.rogersDilog (t * (1 - y) / (1 - t * y))) atBot
          (𝓝 (Real.rogersDilog (1 - y⁻¹))) := by
        have hrat : Tendsto (fun t : ℝ ↦ (1 - y) / (t⁻¹ - y)) atBot (𝓝 ((1 - y) / (0 - y))) :=
          tendsto_const_nhds.div (tendsto_inv_atBot_zero.sub tendsto_const_nhds) (by linarith)
        rw [show (1 - y) / (0 - y) = 1 - y⁻¹ by field_simp [hy0]; ring] at hrat
        refine (continuous_rogersDilog.continuousAt.tendsto.comp hrat).congr'
          (ht_ev.mono fun t ⟨ht0, _, h1ty, htinv⟩ ↦ ?_)
        dsimp only [Function.comp_def]; congr 1; rw [div_eq_div_iff htinv h1ty]
        linear_combination -(1 - y) * mul_inv_cancel₀ ht0.ne
      have hlim_u5 : Tendsto (fun t : ℝ ↦ Real.rogersDilog (y * (1 - t) / (1 - t * y))) atBot
          (𝓝 (Real.rogersDilog 1)) := by
        have hrat : Tendsto (fun t : ℝ ↦ y * (t⁻¹ - 1) / (t⁻¹ - y)) atBot
            (𝓝 (y * (0 - 1) / (0 - y))) :=
          (tendsto_const_nhds.mul (tendsto_inv_atBot_zero.sub tendsto_const_nhds)).div
            (tendsto_inv_atBot_zero.sub tendsto_const_nhds) (by linarith)
        rw [show y * (0 - 1) / (0 - y) = 1 by field_simp [hy0]; ring] at hrat
        refine (continuous_rogersDilog.continuousAt.tendsto.comp hrat).congr'
          (ht_ev.mono fun t ⟨ht0, _, h1ty, htinv⟩ ↦ ?_)
        dsimp only [Function.comp_def]; congr 1; rw [div_eq_div_iff htinv h1ty]
        linear_combination y * (y - 1) * (mul_inv_cancel₀ ht0.ne).symm
      have hlim_total : Tendsto (fun t : ℝ ↦ rogersFiveTerm t y) atBot
          (𝓝 (-Real.pi ^ 2 / 2 + Real.rogersDilog y -
            Real.rogersDilog (1 - y⁻¹) - Real.rogersDilog 1)) :=
        (((hlim_diff.add (tendsto_const_nhds (x := Real.rogersDilog y))).sub hlim_u4).sub
          hlim_u5).congr fun t ↦ by rw [rogersFiveTerm_def]; ring
      have heq := tendsto_nhds_unique hlim_const hlim_total
      rw [Real.rogersDilog_one] at heq
      linarith [rogersDilog_add_inv_of_neg hy_neg, rogersDilog_add_one_sub_univ y⁻¹]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hy_pos (not_lt.mpr h.2.1.le)]
      rcases lt_or_gt_of_ne hy1 with hy_lt1 | hy_gt1
      · rw [rogersFiveTerm_symm]
        exact rogersFiveTerm_eq_zero_of_one_lt_right (by nlinarith) (by rwa [mul_comm])
      · exact rogersFiveTerm_eq_zero_of_one_lt_right hy_gt1 hxy_gt
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2.2]]
    let s : Set ℝ := {t : ℝ | 0 < 1 - t * y}
    have hs_ord : s.OrdConnected := ⟨fun a ha b hb z hz ↦ by
      have ha' : 0 < 1 - a * y := ha; have hb' : 0 < 1 - b * y := hb
      change 0 < 1 - z * y
      rcases lt_or_gt_of_ne hy0 with _ | _ <;> nlinarith [hz.1, hz.2]⟩
    have hconst := eq_of_ordConnected_of_hasDerivAt_zero_off_finset (s := s) {0, 1}
      (continuousOn_rogersFiveTerm_fst (y := y)
        fun t ht ↦ by have ht' : 0 < 1 - t * y := ht; exact ht'.ne')
      (fun t ht htE ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
        have ht' : 0 < 1 - t * y := ht
        exact hasDerivAt_rogersFiveTerm_zero htE.1 htE.2 hy0 hy1 ht'.ne')
      hgt (show (0 : ℝ) ∈ s from by change 0 < 1 - 0 * y; norm_num)
    rw [hconst, rogersFiveTerm_def]; simp [Real.rogersDilog_zero]

/-! ### Congruence Modulo $\pi^2 \mathbb{Q}$ and Six-Fold Orbit Identities -/

/-- Congruence of real numbers modulo $\pi^2 \mathbb{Q}$: `ModPiSqRat a b` holds when
$a - b = q \pi^2$ for some $q \in \mathbb{Q}$. -/
def ModPiSqRat (a b : ℝ) : Prop :=
  ∃ q : ℚ, a - b = (q : ℝ) * Real.pi ^ 2

/-- Unfolding characterization of `ModPiSqRat`. -/
theorem modPiSqRat_iff {a b : ℝ} :
    ModPiSqRat a b ↔ ∃ q : ℚ, a - b = (q : ℝ) * Real.pi ^ 2 := by rfl

/-- Reflexivity of congruence modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.refl (a : ℝ) : ModPiSqRat a a := ⟨0, by simp⟩

/-- Symmetry of congruence modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.symm {a b : ℝ} : ModPiSqRat a b → ModPiSqRat b a :=
  fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩

/-- Transitivity of congruence modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.trans {a b c : ℝ} : ModPiSqRat a b → ModPiSqRat b c → ModPiSqRat a c :=
  fun ⟨q1, hq1⟩ ⟨q2, hq2⟩ ↦ ⟨q1 + q2, by push_cast; linarith⟩

/-- Addition of congruences modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.add {a b c d : ℝ} :
    ModPiSqRat a b → ModPiSqRat c d → ModPiSqRat (a + c) (b + d) :=
  fun ⟨q1, hq1⟩ ⟨q2, hq2⟩ ↦ ⟨q1 + q2, by push_cast; linarith⟩

/-- Subtraction of congruences modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.sub {a b c d : ℝ} :
    ModPiSqRat a b → ModPiSqRat c d → ModPiSqRat (a - c) (b - d) :=
  fun ⟨q1, hq1⟩ ⟨q2, hq2⟩ ↦ ⟨q1 - q2, by push_cast; linarith⟩

/-- Negation of a congruence modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.neg {a b : ℝ} : ModPiSqRat a b → ModPiSqRat (-a) (-b) :=
  fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩

/-- Rational scalar multiplication preserves congruence modulo $\pi^2 \mathbb{Q}$. -/
theorem ModPiSqRat.ratCast_mul {a b : ℝ} (r : ℚ) :
    ModPiSqRat a b → ModPiSqRat ((r : ℝ) * a) ((r : ℝ) * b) :=
  fun ⟨q, hq⟩ ↦ ⟨r * q, by push_cast; linear_combination (r : ℝ) * hq⟩

/-- Every rational multiple of $\pi^2$ is congruent to $0$ modulo $\pi^2 \mathbb{Q}$. -/
theorem modPiSqRat_zero_of_rat_mul_pi_sq (q : ℚ) : ModPiSqRat ((q : ℝ) * Real.pi ^ 2) 0 :=
  ⟨q, by ring⟩

/-- Inversion congruence modulo $\pi^2 \mathbb{Q}$:
$L_{\mathbb{R}}(x) \equiv -L_{\mathbb{R}}(x^{-1}) \pmod{\pi^2 \mathbb{Q}}$ for $x \ne 0$. -/
theorem modPiSqRat_rogersDilog_neg_inv {x : ℝ} (hx : x ≠ 0) :
    ModPiSqRat (Real.rogersDilog x) (-Real.rogersDilog x⁻¹) := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact ⟨-1 / 6, by push_cast; linarith [rogersDilog_add_inv_of_neg hxlt]⟩
  · exact ⟨1 / 3, by push_cast; linarith [rogersDilog_add_inv_of_pos hxgt]⟩

/-- Inversion congruence written with $1 / x$:
$L_{\mathbb{R}}(1 / x) \equiv -L_{\mathbb{R}}(x) \pmod{\pi^2 \mathbb{Q}}$ for $x \ne 0$. -/
theorem modPiSqRat_rogersDilog_one_div {x : ℝ} (hx : x ≠ 0) :
    ModPiSqRat (Real.rogersDilog (1 / x)) (-Real.rogersDilog x) := by
  simpa only [one_div, neg_neg] using (modPiSqRat_rogersDilog_neg_inv hx).symm.neg

/-- Reflection congruence modulo $\pi^2 \mathbb{Q}$:
$L_{\mathbb{R}}(x) \equiv -L_{\mathbb{R}}(1 - x) \pmod{\pi^2 \mathbb{Q}}$. -/
theorem modPiSqRat_rogersDilog_neg_one_sub (x : ℝ) :
    ModPiSqRat (Real.rogersDilog x) (-Real.rogersDilog (1 - x)) :=
  ⟨1 / 6, by push_cast; linarith [rogersDilog_add_one_sub_univ x]⟩

/-- Duplication congruence modulo $\pi^2 \mathbb{Q}$:
$L_{\mathbb{R}}(x^2) \equiv 2 L_{\mathbb{R}}(x) + 2 L_{\mathbb{R}}(-x) \pmod{\pi^2 \mathbb{Q}}$. -/
theorem modPiSqRat_rogersDilog_sq (x : ℝ) :
    ModPiSqRat (Real.rogersDilog (x ^ 2))
      (2 * Real.rogersDilog x + 2 * Real.rogersDilog (-x)) :=
  ⟨0, by push_cast; linarith [rogersDilog_add_neg_univ x]⟩

/-- Rogers' five-term congruence modulo $\pi^2 \mathbb{Q}$:
$\mathcal{A}(x, y) \equiv 0 \pmod{\pi^2 \mathbb{Q}}$ whenever $1 - xy \ne 0$. -/
theorem modPiSqRat_rogersFiveTerm {x y : ℝ} (hxy : 1 - x * y ≠ 0) :
    ModPiSqRat (rogersFiveTerm x y) 0 := by
  rw [rogersFiveTerm_eq hxy]; split_ifs
  · exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by simp⟩

/-- Anharmonic orbit congruence $L_{\mathbb{R}}(1 / (1 - x)) \equiv L_{\mathbb{R}}(x)
\pmod{\pi^2 \mathbb{Q}}$ for $x \ne 1$. -/
theorem modPiSqRat_rogersDilog_one_div_one_sub {x : ℝ} (hx1 : x ≠ 1) :
    ModPiSqRat (Real.rogersDilog (1 / (1 - x))) (Real.rogersDilog x) :=
  (modPiSqRat_rogersDilog_one_div (sub_ne_zero.mpr hx1.symm)).trans
    (modPiSqRat_rogersDilog_neg_one_sub x).symm

/-- Anharmonic orbit congruence $L_{\mathbb{R}}((x - 1) / x) \equiv L_{\mathbb{R}}(x)
\pmod{\pi^2 \mathbb{Q}}$ for $x \ne 0$. -/
theorem modPiSqRat_rogersDilog_sub_one_div {x : ℝ} (hx0 : x ≠ 0) :
    ModPiSqRat (Real.rogersDilog ((x - 1) / x)) (Real.rogersDilog x) := by
  rw [show (x - 1) / x = 1 - x⁻¹ by field_simp [hx0]]
  simpa only [neg_neg] using
    (modPiSqRat_rogersDilog_neg_one_sub x⁻¹).symm.neg.trans
      (modPiSqRat_rogersDilog_neg_inv hx0).symm

/-- Anharmonic orbit congruence $L_{\mathbb{R}}(x / (x - 1)) \equiv -L_{\mathbb{R}}(x)
\pmod{\pi^2 \mathbb{Q}}$ for $x \ne 1$. -/
theorem modPiSqRat_rogersDilog_div_sub_one {x : ℝ} (hx1 : x ≠ 1) :
    ModPiSqRat (Real.rogersDilog (x / (x - 1))) (-Real.rogersDilog x) := by
  rw [show x / (x - 1) = 1 - 1 / (1 - x) by
    field_simp [sub_ne_zero.mpr hx1.symm, sub_ne_zero.mpr hx1]; ring]
  simpa only [neg_neg] using
    (modPiSqRat_rogersDilog_neg_one_sub (1 / (1 - x))).symm.neg.trans
      (modPiSqRat_rogersDilog_one_div_one_sub hx1).neg

/-! ### Literature Comparison Identities: Lima and Kirillov--Lewin -/

/-- Lima's three-term one-variable dilogarithm identity: for every $z < 2$,
$L_{\mathbb{R}}(z) = L_{\mathbb{R}}\!\left(\frac{1}{2 - z}\right) +
\frac{1}{2} L_{\mathbb{R}}(2z - z^2) - \frac{\pi^2}{12}$. -/
theorem lima_identity {z : ℝ} (hz : z < 2) :
    Real.rogersDilog z =
      Real.rogersDilog (1 / (2 - z)) +
        (1 / 2 : ℝ) * Real.rogersDilog (2 * z - z ^ 2) - Real.pi ^ 2 / 12 := by
  let g : ℝ → ℝ := fun t ↦
    Real.rogersDilog t - Real.rogersDilog (1 / (2 - t)) -
      (1 / 2 : ℝ) * Real.rogersDilog (2 * t - t ^ 2)
  have hg_cont : ContinuousOn g (Iio 2) :=
    (continuous_rogersDilog.continuousOn.sub (continuous_rogersDilog.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun _ ht ↦ sub_ne_zero.mpr (mem_Iio.mp ht).ne'))).sub
      (continuousOn_const.mul (continuous_rogersDilog.comp
        ((continuous_const.mul continuous_id).sub (continuous_pow 2))).continuousOn)
  have hg_deriv : ∀ t ∈ Iio (2 : ℝ), t ∉ ({0, 1} : Finset ℝ) → HasDerivAt g 0 t := by
    intro t ht htE
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htE
    rcases htE with ⟨ht0, ht1⟩
    have h2t : 2 - t ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp ht).ne'
    have h1t : 1 - t ≠ 0 := fun h ↦ ht1 (by linarith)
    have hd_u2 : HasDerivAt (fun s ↦ 1 / (2 - s)) (1 / (2 - t) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_sub 2) h2t).congr_deriv
        (by ring)
    have hd_u3 : HasDerivAt (fun s ↦ 2 * s - s ^ 2) (2 * (1 - t)) t :=
      (((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_pow 2 t)).congr_deriv (by simp; ring)
    have h1u2_eq : 1 - 1 / (2 - t) = (1 - t) / (2 - t) := by field_simp [h2t]; ring
    have hu3_eq : 2 * t - t ^ 2 = t * (2 - t) := by ring
    have h1u3_eq : 1 - (2 * t - t ^ 2) = (1 - t) ^ 2 := by ring
    have h1 := hasDerivAt_rogersDilog_comp (hasDerivAt_id' t) ht0 h1t
    have h2 := hasDerivAt_rogersDilog_comp hd_u2 (one_div_ne_zero h2t)
      (by rw [h1u2_eq]; exact div_ne_zero h1t h2t)
    have h3 := (hasDerivAt_rogersDilog_comp hd_u3 (by rw [hu3_eq]; exact mul_ne_zero ht0 h2t)
      (by rw [h1u3_eq]; exact pow_ne_zero 2 h1t)).const_mul (1 / 2 : ℝ)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    rw [h1u2_eq, h1u3_eq, hu3_eq, Real.log_div one_ne_zero h2t, Real.log_one, Real.log_div h1t h2t,
      Real.log_mul ht0 h2t, Real.log_pow, Nat.cast_ofNat]
    field_simp [ht0, h1t, h2t]; ring
  have hconst := eq_of_ordConnected_of_hasDerivAt_zero_off_finset (s := Iio 2) {0, 1}
    hg_cont hg_deriv hz (by norm_num : (0 : ℝ) ∈ Iio 2)
  rw [show g 0 = -(Real.pi ^ 2 / 12) by
    simp only [g, sub_zero, mul_zero, sq, Real.rogersDilog_zero, Real.rogersDilog_one_half]
    ring] at hconst
  dsimp only [g] at hconst; linarith

/-- Complex Rogers dilogarithm form of Lima's identity on the open unit interval $(0, 1)$:
$L(z) = L\!\left(\frac{1}{2 - z}\right) + \frac{1}{2} L(2z - z^2) - \frac{\pi^2}{12}$. -/
theorem lima_identity_rogersL {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    rogersL (z : ℂ) =
      rogersL (1 / (2 - (z : ℂ))) +
        (1 / 2 : ℂ) * rogersL (2 * (z : ℂ) - (z : ℂ) ^ 2) - (Real.pi ^ 2 / 12 : ℂ) := by
  have hc1 := rogersL_ofReal_eq_rogersDilog hz0 hz1
  have hc2 := rogersL_ofReal_eq_rogersDilog (div_pos zero_lt_one (by linarith : 0 < 2 - z))
    ((div_lt_one (by linarith)).mpr (by linarith))
  have hc3 := rogersL_ofReal_eq_rogersDilog (by nlinarith : 0 < 2 * z - z ^ 2)
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz1.ne')] : 2 * z - z ^ 2 < 1)
  rw [show ((1 / (2 - z) : ℝ) : ℂ) = 1 / (2 - (z : ℂ)) by push_cast; rfl] at hc2
  rw [show ((2 * z - z ^ 2 : ℝ) : ℂ) = 2 * (z : ℂ) - (z : ℂ) ^ 2 by push_cast; rfl] at hc3
  rw [hc1, hc2, hc3, lima_identity (by linarith : z < 2)]; push_cast; ring

private lemma cubic_factor_unique_root {r₁ r₂ : ℝ} (h1 : r₁ < 1) (h2 : r₂ < 1)
    (hr1 : 1 - r₁ ^ 2 + r₁ ^ 3 = 0) (hr2 : 1 - r₂ ^ 2 + r₂ ^ 3 = 0) : r₁ = r₂ := by
  have hr1_neg : r₁ < 0 := by
    by_contra h; push Not at h
    linarith [show r₁ ^ 2 < 1 by nlinarith, show 0 ≤ r₁ ^ 3 by positivity]
  have hr2_neg : r₂ < 0 := by
    by_contra h; push Not at h
    linarith [show r₂ ^ 2 < 1 by nlinarith, show 0 ≤ r₂ ^ 3 by positivity]
  have hdiff : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - r₁ - r₂) = 0 := by
    linear_combination hr1 - hr2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by nlinarith :
    0 < r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - r₁ - r₂).ne')

/-- The nine-term one-variable dilogarithm identity of Kirillov and Lewin on $(-1, 1)$:
$L_{\mathbb{R}}\!\left(\frac{-z^7(1 - z)}{1 + z}\right) =
2 L_{\mathbb{R}}\bigl(z^2(1 - z)\bigr) + L_{\mathbb{R}}\!\left(\frac{-z^3}{1 - z^2}\right) +
2 L_{\mathbb{R}}\!\left(\frac{z^3}{1 + z}\right) + L_{\mathbb{R}}\bigl(-z(1 - z^2)\bigr) +
\frac{7}{4} L_{\mathbb{R}}(z^4) - \frac{9}{4} L_{\mathbb{R}}(z^2) +
\frac{1}{2} L_{\mathbb{R}}\!\left(\frac{z(1 - z)}{1 + z}\right) -
\frac{1}{2} L_{\mathbb{R}}\!\left(\frac{-z(1 + z)}{1 - z}\right)$. -/
theorem kirillov_lewin_identity {z : ℝ} (hz : |z| < 1) :
    Real.rogersDilog (-z ^ 7 * (1 - z) / (1 + z)) =
      2 * Real.rogersDilog (z ^ 2 * (1 - z)) + Real.rogersDilog (-z ^ 3 / (1 - z ^ 2)) +
        2 * Real.rogersDilog (z ^ 3 / (1 + z)) + Real.rogersDilog (-z * (1 - z ^ 2)) +
        (7 / 4 : ℝ) * Real.rogersDilog (z ^ 4) - (9 / 4 : ℝ) * Real.rogersDilog (z ^ 2) +
        (1 / 2 : ℝ) * Real.rogersDilog (z * (1 - z) / (1 + z)) -
        (1 / 2 : ℝ) * Real.rogersDilog (-z * (1 + z) / (1 - z)) := by
  classical
  let E : Finset ℝ :=
    if h : ∃ r ∈ Ioo (-1 : ℝ) 1, 1 - r ^ 2 + r ^ 3 = 0 then {0, h.choose} else {0}
  let g : ℝ → ℝ := fun t ↦
    1 * Real.rogersDilog (-t ^ 7 * (1 - t) / (1 + t)) -
      (2 * Real.rogersDilog (t ^ 2 * (1 - t)) + 1 * Real.rogersDilog (-t ^ 3 / (1 - t ^ 2)) +
        2 * Real.rogersDilog (t ^ 3 / (1 + t)) + 1 * Real.rogersDilog (-t * (1 - t ^ 2)) +
        (7 / 4 : ℝ) * Real.rogersDilog (t ^ 4) - (9 / 4 : ℝ) * Real.rogersDilog (t ^ 2) +
        (1 / 2 : ℝ) * Real.rogersDilog (t * (1 - t) / (1 + t)) -
        (1 / 2 : ℝ) * Real.rogersDilog (-t * (1 + t) / (1 - t)))
  have hg_cont : ContinuousOn g (Ioo (-1) 1) := by
    have h1p : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 + t ≠ 0 := fun _ ht ↦ by linarith [ht.1]
    have h1m : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - t ≠ 0 := fun _ ht ↦ by linarith [ht.2]
    have h1sq : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 ≠ 0 := fun t ht ↦ by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; exact mul_ne_zero (h1m t ht) (h1p t ht)
    let cr {f : ℝ → ℝ} (c : ℝ) (hf : ContinuousOn f (Ioo (-1) 1)) :
        ContinuousOn (fun t ↦ c * Real.rogersDilog (f t)) (Ioo (-1) 1) :=
      continuousOn_const.mul (continuous_rogersDilog.comp_continuousOn hf)
    have cid := continuousOn_id (s := Ioo (-1 : ℝ) 1)
    exact (cr 1 (((cid.pow 7).neg.mul (continuousOn_const.sub cid)).div
      (continuousOn_const.add cid) h1p)).sub ((((((((cr 2 ((cid.pow 2).mul
      (continuousOn_const.sub cid))).add (cr 1 (((cid.pow 3).neg).div
      (continuousOn_const.sub (cid.pow 2)) h1sq))).add (cr 2 ((cid.pow 3).div
      (continuousOn_const.add cid) h1p))).add (cr 1 (cid.neg.mul
      (continuousOn_const.sub (cid.pow 2))))).add (cr (7 / 4) (cid.pow 4))).sub
      (cr (9 / 4) (cid.pow 2))).add (cr (1 / 2) ((cid.mul (continuousOn_const.sub cid)).div
      (continuousOn_const.add cid) h1p))).sub (cr (1 / 2) ((cid.neg.mul
      (continuousOn_const.add cid)).div (continuousOn_const.sub cid) h1m)))
  have hg_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, t ∉ E → HasDerivAt g 0 t := by
    intro t ht htE
    have ht0 : t ≠ 0 := fun h0 ↦ htE <| by
      by_cases hex : ∃ r ∈ Ioo (-1 : ℝ) 1, 1 - r ^ 2 + r ^ 3 = 0
      · simp [show E = {0, hex.choose} from dite_eq_left_of_eq_true (eq_true hex), h0]
      · simp [show E = {0} from dite_eq_right_of_eq_false (eq_false hex), h0]
    have hA : 1 - t ^ 2 + t ^ 3 ≠ 0 := fun h0 ↦ htE <| by
      have hex : ∃ r ∈ Ioo (-1 : ℝ) 1, 1 - r ^ 2 + r ^ 3 = 0 := ⟨t, ht, h0⟩
      simp [show E = {0, hex.choose} from dite_eq_left_of_eq_true (eq_true hex),
        cubic_factor_unique_root ht.2 hex.choose_spec.1.2 h0 hex.choose_spec.2]
    have hB : 1 + t - t ^ 3 ≠ 0 := by
      have hpos : 0 < (1 - t) * (1 + t) ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg
        (mul_pos (by linarith [ht.2]) (sq_pos_of_pos (by linarith [ht.1]))) (sq_nonneg t)
      linarith [show 1 + t - t ^ 3 = (1 - t) * (1 + t) ^ 2 + t ^ 2 by ring]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1sq : 1 + t ^ 2 ≠ 0 := by positivity
    have h1msq : 1 - t ^ 2 ≠ 0 := by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; exact mul_ne_zero h1m h1p
    let A : ℝ := 1 - t ^ 2 + t ^ 3
    let B : ℝ := 1 + t - t ^ 3
    let D : ℝ := 8 * t * (1 - t) * (1 + t) * (1 + t ^ 2) * A * B
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) ht0) h1m) h1p) h1sq) hA) hB
    let Lz := Real.log t; let L1m := Real.log (1 - t); let L1p := Real.log (1 + t)
    let Lsq := Real.log (1 + t ^ 2); let LA := Real.log A; let LB := Real.log B
    have hd_one : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hp1 : HasDerivAt (fun s ↦ -s ^ 7 * (1 - s)) (-7 * t ^ 6 * (1 - t) + t ^ 7) t :=
      (((hasDerivAt_pow 7 t).neg.mul ((hasDerivAt_id' t).const_sub 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun s ↦ 1 * Real.rogersDilog (-s ^ 7 * (1 - s) / (1 + s)))
        ((-4 * (7 - 2 * t - 7 * t ^ 2) * (-t ^ 7 * (1 - t) * (7 * Lz + L1m) - (1 + t) * L1p +
           (1 + t ^ 2) * A * B * (Lsq + LA + LB))) / D) t :=
      hasDerivAt_const_mul_rogersDilog_div (c := 1) hp1 ((hasDerivAt_id' t).const_add 1)
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 7 ht0)) h1m) h1p
        (by rw [show 1 + t - -t ^ 7 * (1 - t) = (1 + t ^ 2) * A * B by dsimp [A, B]; ring]
            exact mul_ne_zero (mul_ne_zero h1sq hA) hB) hD
        (by rw [Real.log_mul (neg_ne_zero.mpr (pow_ne_zero 7 ht0)) h1m, Real.log_neg_eq_log,
              Real.log_pow, Nat.cast_ofNat]) rfl
        (by rw [show 1 + t - -t ^ 7 * (1 - t) = (1 + t ^ 2) * A * B by dsimp [A, B]; ring,
              Real.log_mul (mul_ne_zero h1sq hA) hB, Real.log_mul h1sq hA])
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    have hp2 : HasDerivAt (fun s ↦ s ^ 2 * (1 - s)) (t * (2 - 3 * t)) t :=
      (((hasDerivAt_pow 2 t).mul ((hasDerivAt_id' t).const_sub 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun s ↦ 2 * Real.rogersDilog (s ^ 2 * (1 - s)))
        ((-8 * (2 - 3 * t) * (1 + t) * (1 + t ^ 2) * B *
          (t ^ 2 * (1 - t) * (2 * Lz + L1m) + A * LA)) / D) t := by
      simpa only [div_one] using hasDerivAt_const_mul_rogersDilog_div (c := 2) hp2 hd_one
        (mul_ne_zero (pow_ne_zero 2 ht0) h1m) one_ne_zero
        (by rw [show 1 - t ^ 2 * (1 - t) = A by dsimp [A]; ring]; exact hA) hD
        (by rw [Real.log_mul (pow_ne_zero 2 ht0) h1m, Real.log_pow, Nat.cast_ofNat])
        Real.log_one (congrArg Real.log (by dsimp [A]; ring : 1 - t ^ 2 * (1 - t) = A))
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    have hp3 : HasDerivAt (fun s ↦ -s ^ 3) (-3 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).neg).congr_deriv (by simp)
    have hq3 : HasDerivAt (fun s ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by simp)
    have hd3 : HasDerivAt (fun s ↦ 1 * Real.rogersDilog (-s ^ 3 / (1 - s ^ 2)))
        ((-4 * (3 - t ^ 2) * (1 + t ^ 2) * B *
          (-t ^ 3 * (3 * Lz) - (1 - t) * (1 + t) * (L1m + L1p) + A * LA)) / D) t :=
      hasDerivAt_const_mul_rogersDilog_div (c := 1) hp3 hq3
        (neg_ne_zero.mpr (pow_ne_zero 3 ht0)) h1msq
        (by rw [show 1 - t ^ 2 - -t ^ 3 = A by dsimp [A]; ring]; exact hA) hD
        (by rw [Real.log_neg_eq_log, Real.log_pow, Nat.cast_ofNat])
        (by rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_mul h1m h1p])
        (congrArg Real.log (by dsimp [A]; ring : 1 - t ^ 2 - -t ^ 3 = A))
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    have hd4 : HasDerivAt (fun s ↦ 2 * Real.rogersDilog (s ^ 3 / (1 + s)))
        ((-8 * (3 + 2 * t) * (1 - t) * (1 + t ^ 2) * A *
          (t ^ 3 * (3 * Lz) - (1 + t) * L1p + B * LB)) / D) t :=
      hasDerivAt_const_mul_rogersDilog_div (c := 2)
        (hasDerivAt_pow 3 t) ((hasDerivAt_id' t).const_add 1)
        (pow_ne_zero 3 ht0) h1p hB hD (by rw [Real.log_pow, Nat.cast_ofNat]) rfl rfl
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; push_cast; ring)
    have hp5 : HasDerivAt (fun s ↦ -s * (1 - s ^ 2)) (-(1 - 3 * t ^ 2)) t :=
      (((hasDerivAt_neg t).mul hq3).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd5 : HasDerivAt (fun s ↦ 1 * Real.rogersDilog (-s * (1 - s ^ 2)))
        ((-4 * (1 - 3 * t ^ 2) * (1 + t ^ 2) * A *
          (-t * (1 - t) * (1 + t) * (Lz + L1m + L1p) + B * LB)) / D) t := by
      simpa only [div_one] using hasDerivAt_const_mul_rogersDilog_div (c := 1) hp5 hd_one
        (mul_ne_zero (neg_ne_zero.mpr ht0) h1msq) one_ne_zero
        (by rw [show 1 - -t * (1 - t ^ 2) = B by dsimp [B]; ring]; exact hB) hD
        (by rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
              Real.log_mul (neg_ne_zero.mpr ht0) (mul_ne_zero h1m h1p),
              Real.log_neg_eq_log, Real.log_mul h1m h1p])
        Real.log_one (congrArg Real.log (by dsimp [B]; ring : 1 - -t * (1 - t ^ 2) = B))
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    have hd6 : HasDerivAt (fun s ↦ (7 / 4 : ℝ) * Real.rogersDilog (s ^ 4))
        ((-28 * A * B *
          (t ^ 4 * (4 * Lz) + (1 - t) * (1 + t) * (1 + t ^ 2) * (L1m + L1p + Lsq))) / D) t := by
      simpa only [div_one] using hasDerivAt_const_mul_rogersDilog_div (c := 7 / 4)
        (hasDerivAt_pow 4 t) hd_one (pow_ne_zero 4 ht0) one_ne_zero
        (by rw [show 1 - t ^ 4 = (1 - t) * (1 + t) * (1 + t ^ 2) by ring]
            exact mul_ne_zero (mul_ne_zero h1m h1p) h1sq) hD
        (by rw [Real.log_pow, Nat.cast_ofNat]) Real.log_one
        (by rw [show 1 - t ^ 4 = (1 - t) * (1 + t) * (1 + t ^ 2) by ring,
              Real.log_mul (mul_ne_zero h1m h1p) h1sq, Real.log_mul h1m h1p])
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; push_cast; ring)
    have hd7 : HasDerivAt (fun s ↦ (9 / 4 : ℝ) * Real.rogersDilog (s ^ 2))
        ((-18 * (1 + t ^ 2) * A * B *
          (t ^ 2 * (2 * Lz) + (1 - t) * (1 + t) * (L1m + L1p))) / D) t := by
      simpa only [div_one] using hasDerivAt_const_mul_rogersDilog_div (c := 9 / 4)
        (hasDerivAt_pow 2 t) hd_one (pow_ne_zero 2 ht0) one_ne_zero h1msq hD
        (by rw [Real.log_pow, Nat.cast_ofNat]) Real.log_one
        (by rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_mul h1m h1p])
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; push_cast; ring)
    have hp8 : HasDerivAt (fun s ↦ s * (1 - s)) (1 - 2 * t) t :=
      (((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd8 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.rogersDilog (s * (1 - s) / (1 + s)))
        ((-2 * (1 - 2 * t - t ^ 2) * A * B *
          (t * (1 - t) * (Lz + L1m) - (1 + t) * L1p + (1 + t ^ 2) * Lsq)) / D) t :=
      hasDerivAt_const_mul_rogersDilog_div (c := 1 / 2) hp8 ((hasDerivAt_id' t).const_add 1)
        (mul_ne_zero ht0 h1m) h1p (by rw [show 1 + t - t * (1 - t) = 1 + t ^ 2 by ring]; exact h1sq)
        hD (Real.log_mul ht0 h1m) rfl
        (congrArg Real.log (by ring : 1 + t - t * (1 - t) = 1 + t ^ 2))
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    have hp9 : HasDerivAt (fun s ↦ -s * (1 + s)) (-(1 + 2 * t)) t :=
      (((hasDerivAt_neg t).mul ((hasDerivAt_id' t).const_add 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd9 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.rogersDilog (-s * (1 + s) / (1 - s)))
        ((-2 * (1 + 2 * t - t ^ 2) * A * B *
          (-t * (1 + t) * (Lz + L1p) - (1 - t) * L1m + (1 + t ^ 2) * Lsq)) / D) t :=
      hasDerivAt_const_mul_rogersDilog_div (c := 1 / 2) hp9 ((hasDerivAt_id' t).const_sub 1)
        (mul_ne_zero (neg_ne_zero.mpr ht0) h1p) h1m
        (by rw [show 1 - t - -t * (1 + t) = 1 + t ^ 2 by ring]; exact h1sq) hD
        (by rw [Real.log_mul (neg_ne_zero.mpr ht0) h1p, Real.log_neg_eq_log]) rfl
        (congrArg Real.log (by ring : 1 - t - -t * (1 + t) = 1 + t ^ 2))
        (by dsimp only [Lz, L1m, L1p, Lsq, LA, LB, A, B, D]; ring)
    refine ((hd1.sub (((((((hd2.add hd3).add hd4).add hd5).add hd6).sub hd7).add hd8).sub
      hd9)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [← add_div, ← sub_div, div_eq_zero_iff]
    left; dsimp only [A, B]; ring
  have hconst := eq_of_ordConnected_of_hasDerivAt_zero_off_finset (s := Ioo (-1) 1) (y := 0) E
    hg_cont hg_deriv (abs_lt.mp hz) ⟨by norm_num, by norm_num⟩
  rw [show g 0 = 0 by simp [g, Real.rogersDilog_zero]] at hconst
  dsimp only [g] at hconst; linarith

end Papers.arxiv_2608_23792
