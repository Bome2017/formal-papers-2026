module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13864.SumSystemAbscissa

import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Real Zeta Derivatives, Vertical-Line Non-Attainment, and Parenthesis Abscissae

This module establishes the reality and strict negativity of $\zeta'(k)$ for real $k > 1$, proves
that $\zeta(s) \neq \zeta(k)$ for all $s \neq k$ in the closed half-plane $\mathrm{Re}(s) \ge k$,
and constructs the unique parenthesis-level abscissa $k_r > 1$ solving $\zeta(k_r) = 1 + 1 / r$ for
$r > 0$ (identifying $k_r = r_{r + 1}$ for natural $r \ge 1$), supporting Remark 3.6
(`\label{corcom}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt, *On
Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under standard Lean
axioms.

## Main declarations

* `deriv_riemannZeta_ofReal_eq_re`, `deriv_riemannZeta_ofReal_re_lt_zero`: reality and strict
  negativity of $\zeta'(k)$ on $(1, \infty)$.
* `riemannZeta_re_lt_of_im_ne_zero`, `riemannZeta_ne_of_le_re_of_ne`: strict real-part drop off the
  real axis on $\mathrm{Re}(s) > 1$ and uniqueness of $\zeta(k)$ on $\mathrm{Re}(s) \ge k$.
* `existsUnique_riemannZeta_eq_one_add_inv`, `parenthesisAbscissa`,
  `riemannZeta_parenthesisAbscissa`, `parenthesisAbscissa_natCast`: unique real root $k_r > 1$ of
  $\zeta(k_r) = 1 + 1 / r$ and identification $k_r = r_{r + 1}$ for natural $r \ge 1$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 3
  (`\label{sec:dfp}`), Remark 3.6 (`\label{corcom}`, lines 579–585):
  `deriv_riemannZeta_ofReal_eq_re`, `deriv_riemannZeta_ofReal_re_lt_zero`,
  `riemannZeta_re_lt_of_im_ne_zero`, `riemannZeta_ne_of_le_re_of_ne`,
  `existsUnique_riemannZeta_eq_one_add_inv`, `parenthesisAbscissa`, `one_lt_parenthesisAbscissa`,
  `riemannZeta_parenthesisAbscissa`, `riemannZeta_parenthesisAbscissa_re`,
  `eq_parenthesisAbscissa_of_riemannZeta_eq`, `parenthesisAbscissa_natCast`.
-/

public section

namespace Papers.arxiv_2610_13864

open Complex Filter Nat
open scoped Topology

/-! ### 1. Real derivative and vertical-line bounds of the Riemann zeta function -/

section ZetaDerivativeAndBoundary

private lemma deriv_riemannZeta_eq_neg_LSeries_logMul {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s = -LSeries (LSeries.logMul 1) s := by
  have heq : riemannZeta =ᶠ[𝓝 s] LSeries 1 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs,
      fun _ hz ↦ (LSeries_one_eq_riemannZeta hz).symm⟩
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
  rw [heq.deriv_eq, LSeries_deriv habs]

private lemma term_logMul_one_ofReal {k : ℝ} (n : ℕ) :
    LSeries.term (LSeries.logMul 1) (k : ℂ) n =
      if n = 0 then 0 else ((Real.log n / (n : ℝ) ^ k : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right hn0, LSeries.term_of_ne_zero hn0, LSeries.logMul, Pi.one_apply, mul_one,
      ← Complex.natCast_log, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div]

/-- For real $k > 1$, the complex derivative $\zeta'(k)$ equals its real part coerced to
$\mathbb{C}$. -/
theorem deriv_riemannZeta_ofReal_eq_re {k : ℝ} (hk : 1 < k) :
    deriv riemannZeta (k : ℂ) = ((deriv riemannZeta (k : ℂ)).re : ℂ) := by
  have hk' : 1 < (k : ℂ).re := by simpa using hk
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (k : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hk'
  have hsum := (LSeriesSummable_logMul_of_lt_re habs).hasSum
  have him : (LSeries (LSeries.logMul 1) (k : ℂ)).im = 0 := by
    refine (Complex.imCLM.hasSum hsum).unique (hasSum_zero.congr_fun fun n ↦ ?_)
    change (LSeries.term (LSeries.logMul 1) (k : ℂ) n).im = 0
    rw [term_logMul_one_ofReal]
    split_ifs
    · exact zero_im
    · exact ofReal_im _
  have h0 : (deriv riemannZeta (k : ℂ)).im = 0 := by
    rw [deriv_riemannZeta_eq_neg_LSeries_logMul hk', neg_im, him, neg_zero]
  exact Complex.ext (ofReal_re _).symm (h0.trans (ofReal_im _).symm)

/-- For real $k > 1$, $\mathrm{Re}\,\zeta'(k) < 0$. -/
theorem deriv_riemannZeta_ofReal_re_lt_zero {k : ℝ} (hk : 1 < k) :
    (deriv riemannZeta (k : ℂ)).re < 0 := by
  have hk' : 1 < (k : ℂ).re := by simpa using hk
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (k : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hk'
  have hsum : HasSum (fun n ↦ (LSeries.term (LSeries.logMul 1) (k : ℂ) n).re)
      (LSeries (LSeries.logMul 1) (k : ℂ)).re :=
    Complex.reCLM.hasSum (LSeriesSummable_logMul_of_lt_re habs).hasSum
  have hnonneg : ∀ n : ℕ, 0 ≤ (LSeries.term (LSeries.logMul 1) (k : ℂ) n).re := fun n ↦ by
    rw [term_logMul_one_ofReal]
    split_ifs with hn0
    · simp
    · rw [ofReal_re]
      exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) k)
  have hterm2 : 0 < (LSeries.term (LSeries.logMul 1) (k : ℂ) 2).re := by
    rw [term_logMul_one_ofReal, ite_eq_right (by decide), ofReal_re]
    exact div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) k)
  have hpos : 0 < (LSeries (LSeries.logMul 1) (k : ℂ)).re :=
    lt_of_lt_of_le hterm2 (hsum.tsum_eq ▸ hsum.summable.le_tsum 2 fun n _ ↦ hnonneg n)
  rw [deriv_riemannZeta_eq_neg_LSeries_logMul hk', neg_re]
  linarith

private lemma nat_cpow_neg_im_zero_imp_exp {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hre : ((p : ℂ) ^ (-s)).re = (p : ℝ) ^ (-s.re)) :
    Complex.exp (-(s.im : ℂ) * Real.log p * I) = 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
  have him0 : ((p : ℂ) ^ (-s)).im = 0 := by
    have hsq : ((p : ℂ) ^ (-s)).re ^ 2 + ((p : ℂ) ^ (-s)).im ^ 2 = ‖(p : ℂ) ^ (-s)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm, hre] at hsq
    nlinarith [sq_nonneg ((p : ℂ) ^ (-s)).im]
  have hz_eq : (p : ℂ) ^ (-s) = (((p : ℝ) ^ (-s.re) : ℝ) : ℂ) :=
    Complex.ext (hre.trans (ofReal_re _).symm) (him0.trans (ofReal_im _).symm)
  have hs_split : -s = (-s.re : ℂ) + -(s.im : ℂ) * I := by
    conv_lhs => rw [← re_add_im s]
    ring
  have hdecomp : (p : ℂ) ^ (-s) =
      (((p : ℝ) ^ (-s.re) : ℝ) : ℂ) * Complex.exp (-(s.im : ℂ) * Real.log p * I) := by
    rw [cpow_def_of_ne_zero hp_ne, ← ofReal_natCast, ← ofReal_log hp_pos.le,
      Real.rpow_def_of_pos hp_pos, ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hs_split]
    push_cast
    ring
  have hpos_ne : (((p : ℝ) ^ (-s.re) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp_pos _).ne'
  exact mul_left_cancel₀ hpos_ne (by rw [← hdecomp, hz_eq, mul_one])

private lemma not_both_two_three_phase_aligned {t : ℝ} (ht : t ≠ 0) :
    ¬ (((2 : ℂ) ^ (-(t * I))).re = 1 ∧ ((3 : ℂ) ^ (-(t * I))).re = 1) := by
  rintro ⟨h2, h3⟩
  have hs_re : (t * I : ℂ).re = 0 := by simp
  have hs_im : (t * I : ℂ).im = t := by simp
  have hexp2 : Complex.exp (-(t : ℂ) * Real.log (2 : ℕ) * I) = 1 := by
    have h := nat_cpow_neg_im_zero_imp_exp (p := 2) (by decide) (s := t * I)
      (by simpa [hs_re] using h2)
    simpa [hs_im] using h
  have hexp3 : Complex.exp (-(t : ℂ) * Real.log (3 : ℕ) * I) = 1 := by
    have h := nat_cpow_neg_im_zero_imp_exp (p := 3) (by decide) (s := t * I)
      (by simpa [hs_re] using h3)
    simpa [hs_im] using h
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hexp2
  obtain ⟨b, hb⟩ := Complex.exp_eq_one_iff.mp hexp3
  have ha_re : -t * Real.log 2 = a * (2 * Real.pi) := by
    have hI : ((-t * Real.log 2 : ℝ) : ℂ) * I = ((a * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast
      simpa [mul_assoc] using ha
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero hI)
  have hb_re : -t * Real.log 3 = b * (2 * Real.pi) := by
    have hI : ((-t * Real.log 3 : ℝ) : ℂ) * I = ((b * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast
      simpa [mul_assoc] using hb
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero hI)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul] at ha_re
    have : t = 0 ∨ Real.log 2 = 0 := mul_eq_zero.mp (by linarith)
    exact this.elim ht (Real.log_pos one_lt_two).ne'
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hrel : (b : ℝ) * Real.log 2 = (a : ℝ) * Real.log 3 := by
    have hmul : (-t * Real.log 3) * Real.log 2 = (-t * Real.log 2) * Real.log 3 := by ring
    rw [ha_re, hb_re] at hmul
    exact mul_right_cancel₀ hpi (by linarith)
  have habs_rel : (b.natAbs : ℝ) * Real.log 2 = (a.natAbs : ℝ) * Real.log 3 := by
    have hsign : 0 < (-t * Real.log 2) * (-t * Real.log 3) := by
      have h1 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      nlinarith [mul_pos (mul_pos h1 h2) h3]
    rw [ha_re, hb_re] at hsign
    have hab_pos : 0 < (a : ℝ) * (b : ℝ) := by
      have hsq : 0 < (2 * Real.pi) ^ 2 := by positivity
      nlinarith
    have hcast_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z ↦ by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hcast_abs b, hcast_abs a]
    rcases lt_or_gt_of_ne (by exact_mod_cast ha0 : (a : ℝ) ≠ 0) with haneg | hapos
    · have hbneg : (b : ℝ) < 0 := by nlinarith
      rw [abs_of_neg haneg, abs_of_neg hbneg]; linarith
    · have hbpos : 0 < (b : ℝ) := by nlinarith
      rw [abs_of_pos hapos, abs_of_pos hbpos]; linarith
  have hpow_real : (2 : ℝ) ^ b.natAbs = (3 : ℝ) ^ a.natAbs := by
    have hlog_eq : Real.log ((2 : ℝ) ^ b.natAbs) = Real.log ((3 : ℝ) ^ a.natAbs) := by
      rw [Real.log_pow, Real.log_pow, habs_rel]
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  have hpow_nat : 2 ^ b.natAbs = 3 ^ a.natAbs := by exact_mod_cast hpow_real
  have hb_pos : 0 < b.natAbs := by
    by_contra hb0
    simp only [not_lt, Nat.le_zero] at hb0
    rw [hb0, Nat.cast_zero, zero_mul] at habs_rel
    have : (a.natAbs : ℝ) = 0 :=
      (mul_eq_zero.mp habs_rel.symm).resolve_right (Real.log_pos (by norm_num)).ne'
    exact ha0 (Int.natAbs_eq_zero.mp (by exact_mod_cast this))
  have hdvd : 2 ∣ 3 ^ a.natAbs := by
    rw [← hpow_nat]
    exact dvd_pow_self 2 hb_pos.ne'
  have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
  omega

/-- On $\mathrm{Re}(s) > 1$ with $\mathrm{Im}(s) \neq 0$,
$\mathrm{Re}\,\zeta(s) < \mathrm{Re}\,\zeta(\mathrm{Re}(s))$. -/
theorem riemannZeta_re_lt_of_im_ne_zero {s : ℂ} (hs : 1 < s.re) (him : s.im ≠ 0) :
    (riemannZeta s).re < (riemannZeta (s.re : ℂ)).re := by
  have hs_re : 1 < (s.re : ℂ).re := by simpa using hs
  have habs_s : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
  have habs_re : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (s.re : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs_re
  have hsum_s : HasSum (fun n ↦ (LSeries.term 1 s n).re) (riemannZeta s).re := by
    have h1 : LSeriesHasSum 1 s (riemannZeta s) :=
      LSeries_one_eq_riemannZeta hs ▸
        (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_s).LSeriesHasSum
    exact Complex.reCLM.hasSum h1
  have hsum_re : HasSum (fun n ↦ (LSeries.term 1 (s.re : ℂ) n).re)
      (riemannZeta (s.re : ℂ)).re := by
    have h1 : LSeriesHasSum 1 (s.re : ℂ) (riemannZeta (s.re : ℂ)) :=
      LSeries_one_eq_riemannZeta hs_re ▸
        (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_re).LSeriesHasSum
    exact Complex.reCLM.hasSum h1
  have hdiff := hsum_re.sub hsum_s
  have hterm_re_real : ∀ n : ℕ, n ≠ 0 →
      (LSeries.term 1 (s.re : ℂ) n).re = (n : ℝ) ^ (-s.re) := fun n hn0 ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, one_div, ← cpow_neg, ← ofReal_natCast,
      ← ofReal_neg, ← ofReal_cpow hn_pos.le, ofReal_re]
  have hterm_s : ∀ n : ℕ, n ≠ 0 →
      (LSeries.term 1 s n).re = (n : ℝ) ^ (-s.re) * ((n : ℂ) ^ (-(s.im * I))).re := fun n hn0 ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hs_split : -s = (-s.re : ℂ) + -(s.im * I) := by
      conv_lhs => rw [← re_add_im s]
      ring
    have hsplit : LSeries.term 1 s n =
        (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * ((n : ℂ) ^ (-(s.im * I))) := by
      rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, one_div, ← cpow_neg, hs_split,
        cpow_add _ _ hn_ne]
      congr 1
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow hn_pos.le]
    rw [hsplit, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ (LSeries.term 1 (s.re : ℂ) n).re - (LSeries.term 1 s n).re := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hle : (LSeries.term 1 s n).re ≤ ‖LSeries.term 1 s n‖ := Complex.re_le_norm _
      have hnorm : ‖LSeries.term 1 s n‖ = (n : ℝ) ^ (-s.re) := by
        rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, one_div, ← cpow_neg, ← ofReal_natCast,
          norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      rw [hterm_re_real n hn0]
      linarith
  by_contra hnot_lt
  have hle : (riemannZeta (s.re : ℂ)).re - (riemannZeta s).re ≤ 0 := by linarith
  have h2_zero : (LSeries.term 1 (s.re : ℂ) 2).re - (LSeries.term 1 s 2).re = 0 := by
    have hge := hdiff.tsum_eq ▸ hdiff.summable.le_tsum 2 fun k _ ↦ hterm_nonneg k
    linarith [hterm_nonneg 2]
  have h3_zero : (LSeries.term 1 (s.re : ℂ) 3).re - (LSeries.term 1 s 3).re = 0 := by
    have hge := hdiff.tsum_eq ▸ hdiff.summable.le_tsum 3 fun k _ ↦ hterm_nonneg k
    linarith [hterm_nonneg 3]
  have hp2 : ((2 : ℂ) ^ (-(s.im * I))).re = 1 := by
    rw [hterm_re_real 2 (by decide), hterm_s 2 (by decide)] at h2_zero
    norm_num at h2_zero
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-s.re) := by positivity
    nlinarith
  have hp3 : ((3 : ℂ) ^ (-(s.im * I))).re = 1 := by
    rw [hterm_re_real 3 (by decide), hterm_s 3 (by decide)] at h3_zero
    norm_num at h3_zero
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (-s.re) := by positivity
    nlinarith
  exact not_both_two_three_phase_aligned him ⟨hp2, hp3⟩

/-- For real $k > 1$ and any $s \in \mathbb{C}$ with $\mathrm{Re}(s) \ge k$ and $s \neq k$,
$\zeta(s) \neq \zeta(k)$. -/
theorem riemannZeta_ne_of_le_re_of_ne {k : ℝ} (hk : 1 < k) {s : ℂ} (hre : k ≤ s.re)
    (hne : s ≠ (k : ℂ)) : riemannZeta s ≠ riemannZeta (k : ℂ) := by
  intro heq
  have hs1 : 1 < s.re := lt_of_lt_of_le hk hre
  have hre_eq : (riemannZeta s).re = (riemannZeta (k : ℂ)).re := congrArg Complex.re heq
  rcases eq_or_lt_of_le hre with hrek | hlt
  · have him : s.im ≠ 0 := fun him0 ↦ hne (Complex.ext (by simpa using hrek.symm) (by simp [him0]))
    have := riemannZeta_re_lt_of_im_ne_zero hs1 him
    rw [← hrek, hre_eq] at this
    exact lt_irrefl _ this
  · have hstrict : (riemannZeta (s.re : ℂ)).re < (riemannZeta (k : ℂ)).re :=
      strictAntiOn_riemannZeta_re_Ioi hk hs1 hlt
    rcases eq_or_ne s.im 0 with him0 | him
    · have hs_real : s = (s.re : ℂ) := Complex.ext rfl (him0.trans (ofReal_im _).symm)
      rw [hs_real] at hre_eq
      linarith
    · linarith [riemannZeta_re_lt_of_im_ne_zero hs1 him]

end ZetaDerivativeAndBoundary

/-! ### 2. Parenthesis-level abscissa $k_r > 1$ solving $\zeta(k_r) = 1 + 1 / r$ -/

section ParenthesisAbscissa

/-- For every real $r > 0$, there exists a unique real number $k > 1$ satisfying
$\zeta(k) = 1 + 1 / r$. -/
theorem existsUnique_riemannZeta_eq_one_add_inv {r : ℝ} (hr : 0 < r) :
    ∃! k : ℝ, 1 < k ∧ riemannZeta (k : ℂ) = 1 + 1 / (r : ℂ) := by
  set y : ℝ := 1 + 1 / r
  have hy1 : 1 < y := by dsimp only [y]; linarith [one_div_pos.mpr hr]
  obtain ⟨a, ha1, hay⟩ : ∃ a : ℝ, 1 < a ∧ y < (riemannZeta (a : ℂ)).re := by
    rcases (tendsto_riemannZeta_re_nhdsWithin_one_right.eventually_gt_atTop y
      |>.and self_mem_nhdsWithin).exists with ⟨a, hay, ha1⟩
    exact ⟨a, Set.mem_Ioi.mp ha1, hay⟩
  obtain ⟨b, hab, hby⟩ : ∃ b : ℝ, a ≤ b ∧ (riemannZeta (b : ℂ)).re < y := by
    rcases (tendsto_riemannZeta_re_atTop.eventually (gt_mem_nhds hy1)
      |>.and (eventually_ge_atTop a)).exists with ⟨b, hby, hab⟩
    exact ⟨b, hab, hby⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ (riemannZeta (x : ℂ)).re) (Set.Icc a b) :=
    continuousOn_riemannZeta_re_Ioi.mono fun x hx ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha1 hx.1)
  obtain ⟨k, hk_ab, hky⟩ := intermediate_value_Icc' hab hcont ⟨hby.le, hay.le⟩
  have hk1 : 1 < k := lt_of_lt_of_le ha1 hk_ab.1
  have hkζ : riemannZeta (k : ℂ) = 1 + 1 / (r : ℂ) := by
    change (riemannZeta (k : ℂ)).re = y at hky
    rw [riemannZeta_ofReal_eq_re hk1, hky]
    simp [y]
  refine ⟨k, ⟨hk1, hkζ⟩, fun k' ⟨hk'1, hk'ζ⟩ ↦ ?_⟩
  exact strictAntiOn_riemannZeta_re_Ioi.injOn hk'1 hk1
    ((congrArg Complex.re hk'ζ).trans (congrArg Complex.re hkζ).symm)

/-- The unique real pole $k_r > 1$ solving $\zeta(k_r) = 1 + 1 / r$ for $r > 0$, defaulting to $1$
for $r \le 0$. -/
noncomputable def parenthesisAbscissa (r : ℝ) : ℝ :=
  if hr : 0 < r then (existsUnique_riemannZeta_eq_one_add_inv hr).choose else 1

/-- Definitional unfolding of `parenthesisAbscissa`. -/
theorem parenthesisAbscissa_def (r : ℝ) :
    parenthesisAbscissa r =
      if hr : 0 < r then (existsUnique_riemannZeta_eq_one_add_inv hr).choose else 1 := by rfl

@[simp]
theorem parenthesisAbscissa_of_nonpos {r : ℝ} (hr : r ≤ 0) : parenthesisAbscissa r = 1 :=
  dite_eq_right_iff.mpr fun h ↦ absurd hr (not_le.mpr h)

/-- For every real $r > 0$, $1 < k_r$. -/
theorem one_lt_parenthesisAbscissa {r : ℝ} (hr : 0 < r) : 1 < parenthesisAbscissa r := by
  rw [parenthesisAbscissa_def, dite_eq_left hr]
  exact (existsUnique_riemannZeta_eq_one_add_inv hr).choose_spec.1.1

/-- For every real $r > 0$, $\zeta(k_r) = 1 + 1 / r$ in $\mathbb{C}$. -/
theorem riemannZeta_parenthesisAbscissa {r : ℝ} (hr : 0 < r) :
    riemannZeta (parenthesisAbscissa r : ℂ) = 1 + 1 / (r : ℂ) := by
  rw [parenthesisAbscissa_def, dite_eq_left hr]
  exact (existsUnique_riemannZeta_eq_one_add_inv hr).choose_spec.1.2

/-- For every real $r > 0$, $\mathrm{Re}\,\zeta(k_r) = 1 + 1 / r$ in $\mathbb{R}$. -/
theorem riemannZeta_parenthesisAbscissa_re {r : ℝ} (hr : 0 < r) :
    (riemannZeta (parenthesisAbscissa r : ℂ)).re = 1 + 1 / r := by
  have h := congrArg Complex.re (riemannZeta_parenthesisAbscissa hr)
  rwa [show (1 + 1 / (r : ℂ)).re = 1 + 1 / r by simp] at h

/-- Uniqueness of `parenthesisAbscissa`: any real $k > 1$ with $\zeta(k) = 1 + 1 / r$ ($r > 0$)
equals $k_r$. -/
theorem eq_parenthesisAbscissa_of_riemannZeta_eq {r : ℝ} (hr : 0 < r) {k : ℝ} (hk : 1 < k)
    (hζ : riemannZeta (k : ℂ) = 1 + 1 / (r : ℂ)) : k = parenthesisAbscissa r := by
  rw [parenthesisAbscissa_def, dite_eq_left hr]
  exact (existsUnique_riemannZeta_eq_one_add_inv hr).choose_spec.2 k ⟨hk, hζ⟩

/-- For every natural number $r \ge 1$, the parenthesis-level abscissa $k_r$ coincides with the
$(r + 1)$-part sum-system abscissa $r_{r + 1}$ (`sumSystemAbscissa (r + 1)`). -/
@[simp]
theorem parenthesisAbscissa_natCast {r : ℕ} (hr : 1 ≤ r) :
    parenthesisAbscissa (r : ℝ) = sumSystemAbscissa (r + 1) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hm : 2 ≤ r + 1 := by omega
  symm
  refine eq_parenthesisAbscissa_of_riemannZeta_eq hr_pos (one_lt_sumSystemAbscissa hm) ?_
  rw [riemannZeta_sumSystemAbscissa hm]
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  push_cast
  field_simp [hr_ne]
  ring

end ParenthesisAbscissa

end Papers.arxiv_2610_13864
