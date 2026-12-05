module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Characteristic Symbol Bounds and Weighted $L^1 \cap L^2$ Estimates

This module establishes the elementary algebraic and analytic bounds for the fourth-order
drift-diffusion symbol $\lambda_{a,b}(p) = p^2 + p^4 - a - i b p$ ($a \ge 0$, $b \in \mathbb{R}
\setminus \{0\}$) and proves that functions $f \in L^2(\mathbb{R}; \mathbb{C})$ with
$x f(x) \in L^1(\mathbb{R}; \mathbb{C})$ are integrable on $\mathbb{R}$, with zero-mean
orthogonality $(f, 1)_{L^2(\mathbb{R})} = 0$ preserved under simultaneous $L^2(\mathbb{R})$ and
weighted $L^1(\mathbb{R})$ convergence.

## Main declarations

- `Papers.arxiv_2606_31922.symbol`: the characteristic symbol
  $\lambda_{a,b}(p) = p^2 + p^4 - a - i b p$.
- `Papers.arxiv_2606_31922.exists_pos_lower_bound_symbol`: uniform positive coercivity
  $c \le \|\lambda_{a,b}(p)\|^2$ for $a > 0$ and $b \ne 0$.
- `Papers.arxiv_2606_31922.integrable_of_memLp_two_of_integrable_mul_id`: integrability and
  integral bound for $f \in L^2(\mathbb{R}; \mathbb{C})$ with $x f \in L^1(\mathbb{R}; \mathbb{C})$.
- `Papers.arxiv_2606_31922.integral_eq_zero_of_tendsto_L2_weighted_L1`: preservation of
  $\int_{\mathbb{R}} f(x)\,dx = 0$ under $f_m \to f$ in $L^2(\mathbb{R})$ and
  $x f_m \to x f$ in $L^1(\mathbb{R})$.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- Characteristic symbol $\lambda_{a,b}(p)$: `seqdrnbif.tex`, Section 1 (unnumbered display after
  `\label{ft}`) and Section 3 (unnumbered display after `\label{labi}`).
- Multiplier estimates for $a > 0$ and $a = 0$: `seqdrnbif.tex`, Sections 2–3.
- Well-definedness and limit preservation of $(f, 1)_{L^2(\mathbb{R})} = 0$: `seqdrnbif.tex`,
  Theorem 1.1(b) and Theorem 1.2(b).

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_31922

open scoped ENNReal Topology
open Filter MeasureTheory Set

/-- The characteristic symbol $\lambda_{a,b}(p) = p^2 + p^4 - a - i b p$ of the fourth-order
operator $-\partial_x^2 + \partial_x^4 - b\partial_x - a$ for $a, b, p \in \mathbb{R}$. -/
@[expose] def symbol (a b p : ℝ) : ℂ :=
  ((p ^ 2 + p ^ 4 - a : ℝ) : ℂ) - ((b * p : ℝ) : ℂ) * Complex.I

theorem symbol_def (a b p : ℝ) :
    symbol a b p = ((p ^ 2 + p ^ 4 - a : ℝ) : ℂ) - ((b * p : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp]
theorem symbol_re (a b p : ℝ) : (symbol a b p).re = p ^ 2 + p ^ 4 - a := by
  rw [symbol, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem symbol_im (a b p : ℝ) : (symbol a b p).im = -(b * p) := by
  rw [symbol, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem symbol_zero_freq (a b : ℝ) : symbol a b 0 = ((-a : ℝ) : ℂ) := by
  simp [symbol]

/-- Squared modulus of the symbol: $|\lambda_{a,b}(p)|^2 = (p^2 + p^4 - a)^2 + b^2 p^2$. -/
theorem normSq_symbol (a b p : ℝ) :
    Complex.normSq (symbol a b p) = (p ^ 2 + p ^ 4 - a) ^ 2 + b ^ 2 * p ^ 2 := by
  rw [Complex.normSq_apply, symbol_re, symbol_im]
  ring

/-- Factorization of $|\lambda_{0,b}(p)|^2 = p^2 (p^2 (1 + p^2)^2 + b^2)$ when $a = 0$. -/
theorem normSq_symbol_zero (b p : ℝ) :
    Complex.normSq (symbol 0 b p) = p ^ 2 * (p ^ 2 * (1 + p ^ 2) ^ 2 + b ^ 2) := by
  rw [normSq_symbol]
  ring

/-- Nonvanishing of $\lambda_{a,b}(p)$ when $b \ne 0$ and either $a > 0$ or $p \ne 0$. -/
theorem symbol_ne_zero {a b : ℝ} (hb : b ≠ 0) {p : ℝ} (hab : 0 < a ∨ p ≠ 0) :
    symbol a b p ≠ 0 := by
  intro h
  have hsq : Complex.normSq (symbol a b p) = 0 := by simp [h]
  rw [normSq_symbol] at hsq
  have h1 : (p ^ 2 + p ^ 4 - a) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (b * p)]) (sq_nonneg _)
  have h2 : b ^ 2 * p ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (p ^ 2 + p ^ 4 - a)]) (by positivity)
  have hp : p = 0 := by
    rcases mul_eq_zero.mp h2 with hb2 | hp2
    · exact False.elim (hb (sq_eq_zero_iff.mp hb2))
    · exact sq_eq_zero_iff.mp hp2
  rcases hab with ha_pos | hp_ne
  · subst hp
    have ha0 : (-a) ^ 2 = 0 := by simpa using h1
    exact ha_pos.ne' (neg_eq_zero.mp (sq_eq_zero_iff.mp ha0))
  · exact hp_ne hp

/-- Explicit positive lower bound for $|\lambda_{a,b}(p)|^2$ when $a > 0$ and $b \ne 0$. -/
theorem exists_pos_lower_bound_symbol {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ c > 0, ∀ p : ℝ, c ≤ Complex.normSq (symbol a b p) := by
  let δ := min (a / 4) (Real.sqrt (a / 4))
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨min (a ^ 2 / 4) (b ^ 2 * δ), lt_min (by positivity) (by positivity), fun p ↦ ?_⟩
  rw [normSq_symbol]
  by_cases hp : p ^ 2 ≤ δ
  · have hp2 : p ^ 2 ≤ a / 4 := hp.trans (min_le_left _ _)
    have hp_sqrt : p ^ 2 ≤ Real.sqrt (a / 4) := hp.trans (min_le_right _ _)
    have hp4 : p ^ 4 ≤ a / 4 := by
      calc p ^ 4 = (p ^ 2) ^ 2 := by ring
        _ ≤ (Real.sqrt (a / 4)) ^ 2 := by gcongr
        _ = a / 4 := Real.sq_sqrt (by positivity)
    have hdiff : a / 2 ≤ a - (p ^ 2 + p ^ 4) := by linarith
    have hsq : a ^ 2 / 4 ≤ (p ^ 2 + p ^ 4 - a) ^ 2 := by
      calc a ^ 2 / 4 = (a / 2) ^ 2 := by ring
        _ ≤ (a - (p ^ 2 + p ^ 4)) ^ 2 := by gcongr
        _ = (p ^ 2 + p ^ 4 - a) ^ 2 := by ring
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg hsq (by positivity))
  · push Not at hp
    have hbp : b ^ 2 * δ ≤ b ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hp.le (sq_nonneg b)
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (sq_nonneg _) hbp)

/-- Uniform upper bound on $\|\lambda_{a,b}(p)^{-1}\|$ when $a > 0$ and $b \ne 0$. -/
theorem norm_inv_symbol_le_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ C > 0, ∀ p : ℝ, ‖(symbol a b p)⁻¹‖ ≤ C := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_symbol ha hb
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc), fun p ↦ ?_⟩
  rw [norm_inv]
  refine inv_anti₀ (Real.sqrt_pos.mpr hc) ?_
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  exact Real.sqrt_le_sqrt (hbound p)

/-- Lower bound $\|\lambda_{a,b}(p)\| \ge |b| |p|$ when $a = 0$. -/
theorem norm_symbol_zero_ge_mul_abs (b p : ℝ) :
    |b| * |p| ≤ ‖symbol 0 b p‖ := by
  have hsq : (|b| * |p|) ^ 2 ≤ ‖symbol 0 b p‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_symbol]
    calc (|b| * |p|) ^ 2 = b ^ 2 * p ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
      _ ≤ (p ^ 2 + p ^ 4 - 0) ^ 2 + b ^ 2 * p ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (symbol 0 b p), abs_nonneg b, abs_nonneg p]

/-- High-frequency bound $\|\lambda_{0,b}(p)^{-1}\| \le |b|^{-1}$ for $|p| \ge 1$ and $b \ne 0$. -/
theorem norm_inv_symbol_zero_le_of_one_le {b : ℝ} (hb : b ≠ 0) {p : ℝ} (hp : 1 ≤ |p|) :
    ‖(symbol 0 b p)⁻¹‖ ≤ |b|⁻¹ := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  rw [norm_inv]
  refine inv_anti₀ hb_pos ?_
  calc |b| = |b| * 1 := (mul_one _).symm
    _ ≤ |b| * |p| := mul_le_mul_of_nonneg_left hp hb_pos.le
    _ ≤ ‖symbol 0 b p‖ := norm_symbol_zero_ge_mul_abs b p

/-- Fourth-derivative multiplier bound $|p|^4 / \|\lambda_{0,b}(p)\| \le 1$ when $a = 0$ and
$b \ne 0$. -/
theorem norm_fourth_div_symbol_zero_le {b : ℝ} (hb : b ≠ 0) (p : ℝ) :
    |p| ^ 4 / ‖symbol 0 b p‖ ≤ 1 := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hsym_pos : 0 < ‖symbol 0 b p‖ := norm_pos_iff.mpr (symbol_ne_zero hb (Or.inr hp))
    rw [div_le_one hsym_pos]
    have hsq : (|p| ^ 4) ^ 2 ≤ ‖symbol 0 b p‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_symbol]
      have h8 : (|p| ^ 4) ^ 2 = p ^ 8 := by
        calc (|p| ^ 4) ^ 2 = (|p| ^ 2) ^ 4 := by ring
          _ = (p ^ 2) ^ 4 := by rw [sq_abs]
          _ = p ^ 8 := by ring
      rw [h8]
      nlinarith [sq_nonneg (p ^ 2), sq_nonneg (b * p)]
    nlinarith [norm_nonneg (symbol 0 b p), pow_nonneg (abs_nonneg p) 4]

/-- Fourth-derivative multiplier bound $|p|^4 / \|\lambda_{a,b}(p)\| \le C$ for all
$p \in \mathbb{R}$ when $a > 0$ and $b \ne 0$. -/
theorem norm_fourth_div_symbol_le_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ C > 0, ∀ p : ℝ, |p| ^ 4 / ‖symbol a b p‖ ≤ C := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_symbol ha hb
  let R := max 1 (Real.sqrt (2 * a))
  let M := max (R ^ 4 / Real.sqrt c) 2
  refine ⟨M, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p ↦ ?_⟩
  have hsym_pos : 0 < ‖symbol a b p‖ := norm_pos_iff.mpr (symbol_ne_zero hb (Or.inl ha))
  by_cases hp : |p| ≤ R
  · have hden : Real.sqrt c ≤ ‖symbol a b p‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
      exact Real.sqrt_le_sqrt (hbound p)
    calc |p| ^ 4 / ‖symbol a b p‖ ≤ R ^ 4 / Real.sqrt c :=
          div_le_div₀ (by positivity) (by gcongr) (Real.sqrt_pos.mpr hc) hden
      _ ≤ M := le_max_left _ _
  · push Not at hp
    have hp1 : 1 ≤ p ^ 2 := by
      have h1 : 1 ≤ |p| := (le_max_left _ _).trans hp.le
      calc 1 = 1 ^ 2 := by norm_num
        _ ≤ |p| ^ 2 := by gcongr
        _ = p ^ 2 := sq_abs p
    have hp2 : 2 * a ≤ p ^ 2 := by
      have h2 : Real.sqrt (2 * a) ≤ |p| := (le_max_right _ _).trans hp.le
      calc 2 * a = (Real.sqrt (2 * a)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ |p| ^ 2 := by gcongr
        _ = p ^ 2 := sq_abs p
    have hp4_half : p ^ 4 / 2 ≤ p ^ 2 + p ^ 4 - a := by
      have hp4_ge : 2 * a ≤ p ^ 4 := by
        nlinarith [sq_nonneg (p ^ 2 - 1)]
      linarith
    have hnorm_ge : p ^ 4 / 2 ≤ ‖symbol a b p‖ := by
      have hsq : (p ^ 4 / 2) ^ 2 ≤ ‖symbol a b p‖ ^ 2 := by
        rw [Complex.sq_norm, normSq_symbol]
        calc (p ^ 4 / 2) ^ 2 ≤ (p ^ 2 + p ^ 4 - a) ^ 2 := by gcongr
          _ ≤ (p ^ 2 + p ^ 4 - a) ^ 2 + b ^ 2 * p ^ 2 := le_add_of_nonneg_right (by positivity)
      nlinarith [norm_nonneg (symbol a b p), sq_nonneg (p ^ 2)]
    have hp4_eq : |p| ^ 4 = p ^ 4 := by
      calc |p| ^ 4 = (|p| ^ 2) ^ 2 := by ring
        _ = (p ^ 2) ^ 2 := by rw [sq_abs]
        _ = p ^ 4 := by ring
    rw [hp4_eq, div_le_iff₀ hsym_pos]
    calc p ^ 4 = 2 * (p ^ 4 / 2) := by ring
      _ ≤ 2 * ‖symbol a b p‖ := by gcongr
      _ ≤ M * ‖symbol a b p‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsym_pos.le

/-- Any $f \in L^2(\mathbb{R}; \mathbb{C})$ with $x f(x) \in L^1(\mathbb{R}; \mathbb{C})$ is
integrable on $\mathbb{R}$, with $\|f\|_{L^1(\mathbb{R})} \le \sqrt{2}\|f\|_{L^2(\mathbb{R})} +
\|x f\|_{L^1(\mathbb{R})}$. -/
theorem integrable_of_memLp_two_of_integrable_mul_id {f : ℝ → ℂ}
    (hf2 : MemLp f 2 volume) (hxf1 : Integrable (fun x : ℝ ↦ (x : ℂ) * f x) volume) :
    Integrable f volume ∧
      ∫ x : ℝ, ‖f x‖ ≤ Real.sqrt 2 * (eLpNorm f 2 volume).toReal +
        ∫ x : ℝ, ‖(x : ℂ) * f x‖ := by
  let S : Set ℝ := Icc (-1) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hS_vol : volume S = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]
    norm_num
  have hS_fin : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS_vol]⟩
  have hf_on_S : IntegrableOn f S volume := by
    have hmem : MemLp f 2 (volume.restrict S) := hf2.restrict S
    exact memLp_one_iff_integrable.mp (hmem.mono_exponent (by norm_num))
  have hf_off_S : IntegrableOn f Sᶜ volume := by
    have hxf_on : Integrable (fun x : ℝ ↦ (x : ℂ) * f x) (volume.restrict Sᶜ) := hxf1.integrableOn
    refine hxf_on.norm.mono' hf2.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas.compl] with x hx
    have hx1 : 1 ≤ |x| := by
      simp only [S, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hgt.le)
    calc ‖f x‖ = 1 * ‖f x‖ := (one_mul _).symm
      _ ≤ |x| * ‖f x‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ = ‖(x : ℂ) * f x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hf_int : Integrable f volume := by
    rw [← integrableOn_univ, ← union_compl_self S]
    exact hf_on_S.union hf_off_S
  have hsq_int_S : IntegrableOn (fun x : ℝ ↦ ‖f x‖ ^ 2) S volume := by
    unfold IntegrableOn
    simpa using (hf2.restrict S).integrable_norm_rpow (by norm_num) (by norm_num)
  have hsq_le : ∫ x in S, ‖f x‖ ^ 2 ≤ ((eLpNorm f 2 volume).toReal) ^ 2 := by
    have hmemS : MemLp f 2 (volume.restrict S) := hf2.restrict S
    have hnormS : ∫ x in S, ‖f x‖ ^ 2 = (eLpNorm f 2 (volume.restrict S)).toReal ^ 2 := by
      rw [hmemS.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have hnonneg : 0 ≤ ∫ x in S, ‖f x‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
      have hrpow : ((∫ x in S, ‖f x‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)) ^ 2 = ∫ x in S, ‖f x‖ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
        norm_num
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact hrpow.symm
    rw [hnormS]
    have hmono : (eLpNorm f 2 (volume.restrict S)).toReal ≤ (eLpNorm f 2 volume).toReal :=
      ENNReal.toReal_mono hf2.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hmono 2
  have hbound_S : ∫ x in S, ‖f x‖ ≤ Real.sqrt 2 * (eLpNorm f 2 volume).toReal := by
    set L := (eLpNorm f 2 volume).toReal
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
    · have hsq0 : ∫ x in S, ‖f x‖ ^ 2 = 0 :=
        le_antisymm (hsq_le.trans (by simp [← hL0])) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae0 : ∀ᵐ x ∂volume.restrict S, ‖f x‖ = 0 := by
        have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int_S).mp hsq0
        filter_upwards [h] with x hx
        exact sq_eq_zero_iff.mp hx
      have h0 : ∫ x in S, ‖f x‖ = 0 := integral_eq_zero_of_ae hae0
      simp [← hL0, h0]
    · set c := Real.sqrt 2 / L
      have hc : 0 < c := by positivity
      have hamgm : ∫ x in S, ‖f x‖ ≤
          ∫ x in S, ((1 / (2 * c)) * (1 : ℝ) + (c / 2) * ‖f x‖ ^ 2) := by
        refine setIntegral_mono_on hf_int.norm.integrableOn
          ((integrableOn_const (by simp [hS_vol])).const_mul _ |>.add (hsq_int_S.const_mul _))
          hS_meas fun x _ ↦ ?_
        have hsq_nonneg : 0 ≤ (1 - c * ‖f x‖) ^ 2 := sq_nonneg _
        have h1 : 2 * c * ‖f x‖ ≤ 1 + c ^ 2 * ‖f x‖ ^ 2 := by nlinarith
        have h2c : 0 < 2 * c := by positivity
        calc ‖f x‖ = (2 * c * ‖f x‖) / (2 * c) := by field_simp [hc.ne']
          _ ≤ (1 + c ^ 2 * ‖f x‖ ^ 2) / (2 * c) := div_le_div_of_nonneg_right h1 h2c.le
          _ = (1 / (2 * c)) * 1 + (c / 2) * ‖f x‖ ^ 2 := by field_simp [hc.ne']
      rw [integral_add ((integrableOn_const (by simp [hS_vol])).const_mul _)
        (hsq_int_S.const_mul _), integral_const_mul, integral_const_mul] at hamgm
      have hone : ∫ x in S, (1 : ℝ) = 2 := by
        simp [Measure.real, hS_vol]
      rw [hone] at hamgm
      calc ∫ x in S, ‖f x‖ ≤ (1 / (2 * c)) * 2 + (c / 2) * ∫ x in S, ‖f x‖ ^ 2 := hamgm
        _ ≤ (1 / (2 * c)) * 2 + (c / 2) * L ^ 2 := by gcongr
        _ = Real.sqrt 2 * L := by
            simp only [c]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp [hL_pos.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
            linarith
  have hbound_off_S : ∫ x in Sᶜ, ‖f x‖ ≤ ∫ x : ℝ, ‖(x : ℂ) * f x‖ := by
    calc ∫ x in Sᶜ, ‖f x‖ ≤ ∫ x in Sᶜ, ‖(x : ℂ) * f x‖ := by
          refine setIntegral_mono_on hf_int.norm.integrableOn hxf1.norm.integrableOn
            hS_meas.compl fun x hx ↦ ?_
          have hx1 : 1 ≤ |x| := by
            simp only [S, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
            rcases hx with hlt | hgt
            · exact le_abs.mpr (Or.inr (by linarith))
            · exact le_abs.mpr (Or.inl hgt.le)
          calc ‖f x‖ = 1 * ‖f x‖ := (one_mul _).symm
            _ ≤ |x| * ‖f x‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
            _ = ‖(x : ℂ) * f x‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∫ x : ℝ, ‖(x : ℂ) * f x‖ :=
          setIntegral_le_integral hxf1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  refine ⟨hf_int, ?_⟩
  have hsplit : ∫ x : ℝ, ‖f x‖ = (∫ x in S, ‖f x‖) + ∫ x in Sᶜ, ‖f x‖ :=
    (MeasureTheory.integral_add_compl hS_meas hf_int.norm).symm
  linarith

/-- Preservation of $(f, 1)_{L^2(\mathbb{R})} = \int_{\mathbb{R}} f(x)\,dx = 0$ under simultaneous
convergence $f_m \to f$ in $L^2(\mathbb{R})$ and $x f_m \to x f$ in $L^1(\mathbb{R})$. -/
theorem integral_eq_zero_of_tendsto_L2_weighted_L1
    {f : Lp ℂ 2 (volume : Measure ℝ)} {f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    (hf2 : Tendsto f_m atTop (𝓝 f))
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume)
    (hxf_m : ∀ m : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) volume)
    (hxf_tendsto : Tendsto
      (fun m : ℕ ↦ ∫ x : ℝ, ‖(x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖)
      atTop (𝓝 0))
    (horth : ∀ m : ℕ, ∫ x : ℝ, (f_m m : ℝ → ℂ) x = 0) :
    ∫ x : ℝ, (f : ℝ → ℂ) x = 0 := by
  have hf_int : Integrable (f : ℝ → ℂ) volume :=
    (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  have hdiff_tendsto : Tendsto (fun _ : ℕ ↦ ‖∫ x : ℝ, (f : ℝ → ℂ) x‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun m : ℕ ↦ Real.sqrt 2 * ‖f_m m - f‖ +
        ∫ x : ℝ, ‖(x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖)
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · have hfm_int : Integrable (f_m m : ℝ → ℂ) volume :=
        (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp (f_m m)) (hxf_m m)).1
      have hdiff2 : MemLp (fun x : ℝ ↦ (f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x) 2 volume :=
        (Lp.memLp (f_m m)).sub (Lp.memLp f)
      have hdiffx1 :
          Integrable (fun x : ℝ ↦ (x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)) volume := by
        convert (hxf_m m).sub hxf using 1
        ext x
        simp [mul_sub]
      obtain ⟨_, hdiff_bound⟩ :=
        integrable_of_memLp_two_of_integrable_mul_id hdiff2 hdiffx1
      have heq : ∫ x : ℝ, (f : ℝ → ℂ) x =
          -∫ x : ℝ, ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x) := by
        rw [integral_sub hfm_int hf_int, horth m, zero_sub, neg_neg]
      have hnorm_lp : (eLpNorm (fun x : ℝ ↦ (f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x) 2 volume).toReal =
          ‖f_m m - f‖ := by
        rw [Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae (Lp.coeFn_sub (f_m m) f).symm
      calc ‖∫ x : ℝ, (f : ℝ → ℂ) x‖
          = ‖∫ x : ℝ, ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖ := by rw [heq, norm_neg]
        _ ≤ ∫ x : ℝ, ‖(f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x‖ := norm_integral_le_integral_norm _
        _ ≤ Real.sqrt 2 *
              (eLpNorm (fun x : ℝ ↦ (f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x) 2 volume).toReal +
              ∫ x : ℝ, ‖(x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖ := hdiff_bound
        _ = Real.sqrt 2 * ‖f_m m - f‖ +
              ∫ x : ℝ, ‖(x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖ := by rw [hnorm_lp]
    · have h1 : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * ‖f_m m - f‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hf2).const_mul (Real.sqrt 2)
      simpa using h1.add hxf_tendsto
  exact norm_eq_zero.mp (tendsto_const_nhds_iff.mp hdiff_tendsto)

/-- If $x f_m \in L^1(\mathbb{R})$ for every $m$ and $\|x f_m - x f\|_{L^1(\mathbb{R})} \to 0$ in
extended $L^1$ seminorm for $f \in L^2(\mathbb{R})$, then $x f \in L^1(\mathbb{R})$ and the
Bochner $L^1$ norm $\int_{\mathbb{R}} \|x(f_m(x) - f(x))\|\,dx$ tends to $0$. -/
theorem integrable_mul_id_of_eLpNorm_tendsto
    {f : Lp ℂ 2 (volume : Measure ℝ)}
    {hxf_m_fn : ℕ → ℝ → ℂ}
    (hxf_m : ∀ m : ℕ, Integrable (hxf_m_fn m) volume)
    (hxf_tendsto : Tendsto
      (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ hxf_m_fn m x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume)
      atTop (𝓝 0)) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume ∧
      Tendsto (fun m : ℕ ↦ ∫ x : ℝ, ‖hxf_m_fn m x - (x : ℂ) * (f : ℝ → ℂ) x‖) atTop (𝓝 0) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      eLpNorm (fun x : ℝ ↦ hxf_m_fn m x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume < 1 :=
    hxf_tendsto.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨M, hM⟩ := hev.exists
  have hmeas_xf : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    (Complex.continuous_ofReal.aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
  have hmeas_M : AEStronglyMeasurable
      (fun x : ℝ ↦ hxf_m_fn M x - (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    (hxf_m M).aestronglyMeasurable.sub hmeas_xf
  have hdiff_M : Integrable (fun x : ℝ ↦ hxf_m_fn M x - (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    ⟨hmeas_M, by
      rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hmeas_M]
      exact hM.trans ENNReal.one_lt_top⟩
  have hxf_int : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume := by
    convert (hxf_m M).sub hdiff_M using 1
    ext x; simp only [Pi.sub_apply]; ring
  refine ⟨hxf_int, ?_⟩
  have htoReal : Tendsto
      (fun m : ℕ ↦ (eLpNorm (fun x : ℝ ↦ hxf_m_fn m x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hxf_tendsto
  refine htoReal.congr fun m ↦ ?_
  have hint_m : Integrable (fun x : ℝ ↦ hxf_m_fn m x - (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    (hxf_m m).sub hxf_int
  rw [eLpNorm_one_eq_lintegral_eNorm hint_m.aestronglyMeasurable]
  exact (integral_norm_eq_lintegral_eNorm hint_m.aestronglyMeasurable).symm

end Papers.arxiv_2606_31922
