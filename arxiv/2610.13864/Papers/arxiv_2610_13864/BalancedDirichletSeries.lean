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

public import Papers.arxiv_2610_13864.SumSystemDirichletSeries

import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Alternative Balanced Dirichlet Series and Majorant Convergence Criterion

This module formalizes the positive convergence theory of the alternative balanced Stirling
expansion in Remark 5.5 of Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt,
*On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), establishing the
exact radius $|w| < 1 / m$, absolute convergence on $\mathrm{Re}(s) > r_m$ under
$|1 - 1 / \zeta(s)| < 1 / m$, unconditional convergence along the real ray $r > r_m$, and the
exact majorant criterion $\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) < (m + 1) / m$, under
standard Lean axioms.

## Main declarations

* `summable_norm_stirlingSecond_mul_pow_iff`, `summable_stirlingSecond_mul_pow_iff`: exact
  convergence disk $|w| < 1 / m$ of $\sum_{L=1}^\infty m!\,S(L, m)\,w^L$.
* `summable_norm_altSeries_sumSystemCount`, `hasSum_altSeries_LSeries_sumSystemCount`,
  `LSeries_sumSystemCount_eq_tsum_altSeries`: repaired alternative balanced Dirichlet series on
  $\mathrm{Re}(s) > r_m$ with $|1 - 1 / \zeta(s)| < 1 / m$.
* `norm_one_sub_one_div_riemannZeta_ofReal_lt`,
  `summable_norm_altSeries_sumSystemCount_ofReal`,
  `hasSum_altSeries_LSeries_sumSystemCount_ofReal`,
  `LSeries_sumSystemCount_ofReal_eq_tsum_altSeries`: unconditional convergence on the real ray
  $r > r_m$.
* `summable_majorant_altSeries_iff`, `norm_one_sub_one_div_riemannZeta_lt_of_majorant`,
  `sumSystemAbscissa_lt_re_of_majorant`, `hasSum_altSeries_of_majorant`: majorant characterization
  and sufficiency.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 5
  (`\label{sec:DN}`), Remark 5.5: `summable_norm_stirlingSecond_mul_pow_iff`,
  `summable_stirlingSecond_mul_pow_iff`, `summable_norm_altSeries_sumSystemCount`,
  `hasSum_altSeries_LSeries_sumSystemCount`, `LSeries_sumSystemCount_eq_tsum_altSeries`,
  `norm_one_sub_one_div_riemannZeta_ofReal_lt`, `summable_norm_altSeries_sumSystemCount_ofReal`,
  `hasSum_altSeries_LSeries_sumSystemCount_ofReal`,
  `LSeries_sumSystemCount_ofReal_eq_tsum_altSeries`, `summable_majorant_altSeries_iff`,
  `norm_one_sub_one_div_riemannZeta_lt_of_majorant`, `sumSystemAbscissa_lt_re_of_majorant`,
  `hasSum_altSeries_of_majorant`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Filter Nat
open scoped Topology LSeries.notation

private def equivSubtypeOneLe : ℕ ≃ {j : ℕ // 1 ≤ j} where
  toFun k := ⟨k + 1, Nat.le_add_left 1 k⟩
  invFun j := j.1 - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.2)

private lemma norm_term_nonTrivialDivisor_eq_re (j : ℕ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term ↗(nonTrivialDivisor j) s n‖ =
      (LSeries.term ↗(nonTrivialDivisor j) (s.re : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.norm_natCast,
      show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma riemannZeta_re_gt_one {r : ℝ} (hr : 1 < r) : 1 < (riemannZeta (r : ℂ)).re := by
  have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr
  have hsum2 : ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) ^ (-r) ≤ (riemannZeta (r : ℂ)).re := by
    rw [← hsr.tsum_eq]
    exact hsr.summable.sum_le_tsum (Finset.range 2) fun k _ ↦ by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, CharP.cast_eq_zero, zero_add,
    Real.one_rpow, Nat.cast_one] at hsum2
  have hpos : (0 : ℝ) < ((1 : ℝ) + 1) ^ (-r) := by positivity
  linarith

/-! ### Alternative balanced Dirichlet series and majorant criterion -/

section AlternativeSeriesAndCounterexample

private lemma norm_lt_inv_of_tendsto_stirlingSecond_zero {m : ℕ} (hm : 1 ≤ m) {w : ℂ}
    (htend0 : Tendsto (fun k : ℕ ↦ ‖(m.factorial * (k + 1).stirlingSecond m : ℂ) * w ^ (k + 1)‖)
      atTop (𝓝 0)) :
    ‖w‖ < 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  by_contra! hge
  have hmw : 1 ≤ (m : ℝ) * ‖w‖ := by rw [mul_comm]; exact (div_le_iff₀ hm_pos).mp hge
  have hratio_lt : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 :=
    (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : m - 1 < m))
  have htend_pow : Tendsto (fun k : ℕ ↦
      (2 : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ m)
  have hev_ge : ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ‖(m.factorial * (k + 1).stirlingSecond m : ℂ) * w ^ (k + 1)‖ := by
    filter_upwards [htend_pow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have halt := congrArg (Int.cast : ℤ → ℝ) (factorial_mul_stirlingSecond_eq_sum (k + 1) m)
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
      one_mul] at halt
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_sum] at halt
    have hrest_le : |∑ i ∈ Finset.range m,
        (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * (i : ℝ) ^ (k + 1)| ≤
          (2 : ℝ) ^ m * ((m - 1 : ℕ) : ℝ) ^ (k + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun i ↦ (m.choose i : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (k + 1))
          fun i hi ↦ ?_).trans ?_
      · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
        have hi_le : (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
          by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ m - 1)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hi_le _)
          (Nat.cast_nonneg _)
      · rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub := Finset.sum_le_sum_of_subset (f := fun i ↦ m.choose i)
          (Finset.range_mono (Nat.le_succ m))
        rw [Nat.sum_range_choose] at hsub
        exact_mod_cast hsub
    have hlb_stirl : (1 / 2 : ℝ) * (m : ℝ) ^ (k + 1) ≤
        (m.factorial : ℝ) * ((k + 1).stirlingSecond m : ℝ) := by
      have hm_pow_pos : 0 < (m : ℝ) ^ (k + 1) := pow_pos hm_pos (k + 1)
      have h2 := mul_lt_mul_of_pos_right hk hm_pow_pos
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hm_pow_pos.ne'] at h2
      have hneg := neg_abs_le (∑ i ∈ Finset.range m,
        (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * (i : ℝ) ^ (k + 1))
      linarith
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc
      (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) * ‖w‖) ^ (k + 1) := by
        simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hmw (k + 1))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = ((1 / 2 : ℝ) * (m : ℝ) ^ (k + 1)) * ‖w‖ ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ (m.factorial : ℝ) * ((k + 1).stirlingSecond m : ℝ) * ‖w‖ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hlb_stirl (by positivity)
  obtain ⟨k, hk1, hk2⟩ :=
    (hev_ge.and (htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  linarith

/-- For every integer $m \ge 1$ and $w \in \mathbb{C}$, the series
$\sum_{L=1}^\infty m!\,S(L, m)\,w^L$ converges absolutely if and only if
$\lVert w \rVert < 1 / m$. -/
theorem summable_norm_stirlingSecond_mul_pow_iff {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    Summable (fun j : {j : ℕ // 1 ≤ j} ↦ ‖(m.factorial * j.1.stirlingSecond m : ℂ) * w ^ j.1‖) ↔
      ‖w‖ < 1 / (m : ℝ) := by
  refine ⟨fun hsum ↦ norm_lt_inv_of_tendsto_stirlingSecond_zero hm
    (equivSubtypeOneLe.summable_iff.mpr hsum).tendsto_atTop_zero, fun hlt ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmw : (m : ℝ) * ‖w‖ < 1 :=
    (mul_lt_mul_of_pos_left hlt hm_pos).trans_eq (mul_one_div_cancel hm_pos.ne')
  rw [← equivSubtypeOneLe.summable_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hmw).comp_injective (add_left_injective 1))
  simp only [equivSubtypeOneLe, Equiv.coe_fn_mk, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast factorial_mul_stirlingSecond_le_pow (k + 1) m) (by positivity)

/-- For every integer $m \ge 1$ and $w \in \mathbb{C}$, the series
$\sum_{L=1}^\infty m!\,S(L, m)\,w^L$ is summable in $\mathbb{C}$ if and only if
$\lVert w \rVert < 1 / m$. -/
theorem summable_stirlingSecond_mul_pow_iff {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    Summable (fun j : {j : ℕ // 1 ≤ j} ↦ (m.factorial * j.1.stirlingSecond m : ℂ) * w ^ j.1) ↔
      ‖w‖ < 1 / (m : ℝ) :=
  ⟨fun hsum ↦ norm_lt_inv_of_tendsto_stirlingSecond_zero hm
    (tendsto_zero_iff_norm_tendsto_zero.mp
      (equivSubtypeOneLe.summable_iff.mpr hsum).tendsto_atTop_zero),
    fun hlt ↦ .of_norm ((summable_norm_stirlingSecond_mul_pow_iff hm w).mpr hlt)⟩

/-- On $\mathrm{Re}(s) > r_m$ with $\lVert 1 - 1 / \zeta(s) \rVert < 1 / m$, the alternative
balanced Stirling series for $L(\mathcal{N}_m, s)$ converges absolutely. -/
theorem summable_norm_altSeries_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (_hs : sumSystemAbscissa m < s.re) (hw : ‖1 - 1 / riemannZeta s‖ < 1 / (m : ℝ)) :
    Summable (fun j : {j : ℕ // 1 ≤ j} ↦
      ‖(m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta s) ^ j.1‖) :=
  (summable_norm_stirlingSecond_mul_pow_iff (by omega) _).mpr hw

private lemma hasSum_stirlingSecond_rational {m : ℕ} (hm : 1 ≤ m) {w : ℂ}
    (hw : ‖w‖ < 1 / (m : ℝ)) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦ (m.factorial * j.1.stirlingSecond m : ℂ) * w ^ j.1)
      (∑ i ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (m - i) * (m.choose i : ℂ) * ((i : ℂ) * w / (1 - (i : ℂ) * w))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [← equivSubtypeOneLe.hasSum_iff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (m - i) * (m.choose i : ℂ) * ((i : ℂ) * w) ^ (k + 1))
        ((-1 : ℂ) ^ (m - i) * (m.choose i : ℂ) * ((i : ℂ) * w / (1 - (i : ℂ) * w))) := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hnorm : ‖(i : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast]
      calc
        (i : ℝ) * ‖w‖ ≤ (m : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hi_le (norm_nonneg w)
        _ < (m : ℝ) * (1 / (m : ℝ)) := mul_lt_mul_of_pos_left hw hm_pos
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    have hg := ((hasSum_geometric_of_norm_lt_one hnorm).mul_left ((i : ℂ) * w)).mul_left
      ((-1 : ℂ) ^ (m - i) * (m.choose i : ℂ))
    simpa only [_root_.pow_succ', div_eq_mul_inv] using hg
  refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
  simp only [equivSubtypeOneLe, Equiv.coe_fn_mk, Function.comp_apply]
  have halt := congrArg (Int.cast : ℤ → ℂ) (factorial_mul_stirlingSecond_eq_sum (k + 1) m)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at halt
  rw [halt, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring

private lemma hasSum_stirlingSecond_shift_rational {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ‖z‖ < 1 / ((m : ℝ) - 1)) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * z ^ j.1)
      (∑ i ∈ Finset.range m,
        (m : ℂ) * (-1 : ℂ) ^ (m - 1 - i) * ((m - 1).choose i : ℂ) *
          (z / (1 - (i : ℂ) * z))) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  rw [← equivSubtypeOneLe.hasSum_iff]
  have hterm : ∀ i ∈ Finset.range m,
      HasSum (fun k : ℕ ↦ (m : ℂ) * (-1 : ℂ) ^ (m - 1 - i) * ((m - 1).choose i : ℂ) *
        (z * ((i : ℂ) * z) ^ k))
        ((m : ℂ) * (-1 : ℂ) ^ (m - 1 - i) * ((m - 1).choose i : ℂ) *
          (z / (1 - (i : ℂ) * z))) := by
    intro i hi
    have hi_le : (i : ℝ) ≤ (m : ℝ) - 1 := by
      have : i ≤ m - 1 := by have := Finset.mem_range.mp hi; omega
      have hcast : (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
    have hnorm : ‖(i : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast]
      calc
        (i : ℝ) * ‖z‖ ≤ ((m : ℝ) - 1) * ‖z‖ := mul_le_mul_of_nonneg_right hi_le (norm_nonneg z)
        _ < ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) := mul_lt_mul_of_pos_left hz hm1_pos
        _ = 1 := mul_one_div_cancel hm1_pos.ne'
    have hg := ((hasSum_geometric_of_norm_lt_one hnorm).mul_left z).mul_left
      ((m : ℂ) * (-1 : ℂ) ^ (m - 1 - i) * ((m - 1).choose i : ℂ))
    simpa only [div_eq_mul_inv] using hg
  refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
  simp only [equivSubtypeOneLe, Equiv.coe_fn_mk, Function.comp_apply, Nat.add_sub_cancel]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  simp only [Nat.add_sub_cancel]
  have halt := congrArg (Int.cast : ℤ → ℂ) (factorial_mul_stirlingSecond_eq_sum k m')
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at halt
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc ((m' + 1 : ℕ) : ℂ), halt,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.pow_succ', mul_pow]; push_cast; ring

/-- **Repaired alternative Dirichlet series**: for $m \ge 2$ and complex $s$ satisfying
$\mathrm{Re}(s) > r_m$ and $\lVert 1 - 1 / \zeta(s) \rVert < 1 / m$, the balanced Stirling series
$\sum_{L=1}^\infty m!\,S(L, m)\,(1 - 1 / \zeta(s))^L$ converges to $L(\mathcal{N}_m, s)$. -/
theorem hasSum_altSeries_LSeries_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : sumSystemAbscissa m < s.re) (hw : ‖1 - 1 / riemannZeta s‖ < 1 / (m : ℝ)) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta s) ^ j.1)
      (LSeries ↗(sumSystemCount m) s) := by
  have hs1 : 1 < s.re := lt_trans (one_lt_sumSystemAbscissa hm) hs
  have hζ_lt : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1) :=
    (riemannZeta_re_lt_div_iff hm hs1).mpr hs
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs1
  have hz_norm : ‖riemannZeta s - 1‖ < 1 / ((m : ℝ) - 1) := by
    have h1 := LSeriesHasSum_nonTrivialDivisor 1 hs1
    have h2 := LSeriesHasSum_nonTrivialDivisor 1 hs'
    simp only [pow_one] at h1 h2
    rw [riemannZeta_ofReal_eq_re hs1] at h2
    have hre : HasSum (fun n ↦ ‖LSeries.term ↗(nonTrivialDivisor 1) s n‖)
        ((riemannZeta (s.re : ℂ)).re - 1) := by
      have h := Complex.reCLM.hasSum h2
      have hval : Complex.reCLM (((riemannZeta (s.re : ℂ)).re : ℂ) - 1) =
          (riemannZeta (s.re : ℂ)).re - 1 := by norm_cast
      exact (hval ▸ h).congr_fun fun n ↦ norm_term_nonTrivialDivisor_eq_re 1 s n
    have hle : ‖riemannZeta s - 1‖ ≤ (riemannZeta (s.re : ℂ)).re - 1 := by
      rw [← h1.tsum_eq, ← hre.tsum_eq]
      exact norm_tsum_le_tsum_norm hre.summable
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    have hdiv : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by field_simp [hm1_ne]; ring
    linarith
  have hL_main := hasSum_LSeries_sumSystemCount hm hs
  have hL_rat := hasSum_stirlingSecond_shift_rational hm hz_norm
  have halt_rat := hasSum_stirlingSecond_rational (by omega : 1 ≤ m) hw
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have hrat_eq :
      (∑ i ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (m - i) * (m.choose i : ℂ) *
          ((i : ℂ) * (1 - 1 / riemannZeta s) / (1 - (i : ℂ) * (1 - 1 / riemannZeta s)))) =
      ∑ i ∈ Finset.range m,
        (m : ℂ) * (-1 : ℂ) ^ (m - 1 - i) * ((m - 1).choose i : ℂ) *
          ((riemannZeta s - 1) / (1 - (i : ℂ) * (riemannZeta s - 1))) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [Finset.sum_range_succ' _ (m' + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have habs : ((m' + 1).choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ) =
        ((m' + 1 : ℕ) : ℂ) * (m'.choose i : ℂ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m' i).symm
    have hden1 : 1 - (i : ℂ) * (riemannZeta s - 1) ≠ 0 := by
      intro h0
      have hi_le : (i : ℝ) ≤ (m' : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hlt1 : ‖(i : ℂ) * (riemannZeta s - 1)‖ < 1 := by
        rw [norm_mul, Complex.norm_natCast]
        have hz' : ‖riemannZeta s - 1‖ < 1 / (m' : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hz_norm
        calc
          (i : ℝ) * ‖riemannZeta s - 1‖ ≤ (m' : ℝ) * ‖riemannZeta s - 1‖ :=
            mul_le_mul_of_nonneg_right hi_le (norm_nonneg _)
          _ < (m' : ℝ) * (1 / (m' : ℝ)) := mul_lt_mul_of_pos_left hz' hm'_pos
          _ = 1 := mul_one_div_cancel hm'_pos.ne'
      have heq1 : (i : ℂ) * (riemannZeta s - 1) = 1 := by linear_combination -h0
      rw [heq1, norm_one] at hlt1
      exact lt_irrefl 1 hlt1
    have hden2 : 1 - ((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s) ≠ 0 := by
      have hrel : 1 - ((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s) =
          (1 - (i : ℂ) * (riemannZeta s - 1)) / riemannZeta s := by
        push_cast; field_simp [hζ_ne]; ring
      rw [hrel]
      exact div_ne_zero hden1 hζ_ne
    have hfrac : (1 - 1 / riemannZeta s) /
        (1 - ((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s)) =
        (riemannZeta s - 1) / (1 - (i : ℂ) * (riemannZeta s - 1)) := by
      push_cast at hden2 ⊢
      field_simp [hζ_ne, hden1, hden2]
      ring
    rw [Nat.succ_sub_succ_eq_sub]
    calc
      (-1 : ℂ) ^ (m' - i) * ((m' + 1).choose (i + 1) : ℂ) *
          (((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s) /
            (1 - ((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s)))
        = (-1 : ℂ) ^ (m' - i) * (((m' + 1).choose (i + 1) : ℂ) * ((i + 1 : ℕ) : ℂ)) *
            ((1 - 1 / riemannZeta s) /
              (1 - ((i + 1 : ℕ) : ℂ) * (1 - 1 / riemannZeta s))) := by ring
      _ = (-1 : ℂ) ^ (m' - i) * (((m' + 1 : ℕ) : ℂ) * (m'.choose i : ℂ)) *
            ((riemannZeta s - 1) / (1 - (i : ℂ) * (riemannZeta s - 1))) := by rw [habs, hfrac]
      _ = ((m' + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ (m' - i) * (m'.choose i : ℂ) *
            ((riemannZeta s - 1) / (1 - (i : ℂ) * (riemannZeta s - 1))) := by ring
  rw [hL_main.unique hL_rat, ← hrat_eq]
  exact halt_rat

/-- Under $\mathrm{Re}(s) > r_m$ and $\lVert 1 - 1 / \zeta(s) \rVert < 1 / m$ ($m \ge 2$),
$L(\mathcal{N}_m, s) = \sum_{L=1}^\infty m!\,S(L, m)\,(1 - 1 / \zeta(s))^L$. -/
theorem LSeries_sumSystemCount_eq_tsum_altSeries {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : sumSystemAbscissa m < s.re) (hw : ‖1 - 1 / riemannZeta s‖ < 1 / (m : ℝ)) :
    LSeries ↗(sumSystemCount m) s =
      ∑' j : {j : ℕ // 1 ≤ j},
        (m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta s) ^ j.1 :=
  (hasSum_altSeries_LSeries_sumSystemCount hm hs hw).tsum_eq.symm

/-- On the real ray $r > r_m$ ($m \ge 2$), $\lVert 1 - 1 / \zeta(r) \rVert < 1 / m$ holds
unconditionally. -/
theorem norm_one_sub_one_div_riemannZeta_ofReal_lt {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : sumSystemAbscissa m < r) :
    ‖1 - 1 / riemannZeta (r : ℂ)‖ < 1 / (m : ℝ) := by
  have hr1 : 1 < r := lt_trans (one_lt_sumSystemAbscissa hm) hr
  have hζ_gt : 1 < (riemannZeta (r : ℂ)).re := riemannZeta_re_gt_one hr1
  have hζ_lt : (riemannZeta (r : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1) :=
    (riemannZeta_re_lt_div_iff hm hr1).mpr hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  rw [riemannZeta_ofReal_eq_re hr1,
    show (1 : ℂ) - 1 / ((riemannZeta (r : ℂ)).re : ℂ) =
      ((1 - 1 / (riemannZeta (r : ℂ)).re : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg]
  · have hinv : ((m : ℝ) - 1) / (m : ℝ) < 1 / (riemannZeta (r : ℂ)).re := by
      have h := inv_strictAnti₀ (by linarith : 0 < (riemannZeta (r : ℂ)).re) hζ_lt
      rwa [inv_div, ← one_div] at h
    have h1 : 1 - ((m : ℝ) - 1) / (m : ℝ) = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    linarith
  · have : 1 / (riemannZeta (r : ℂ)).re < 1 := (div_lt_one (by linarith)).mpr hζ_gt
    linarith

/-- On the real ray $r > r_m$ ($m \ge 2$), the alternative balanced Stirling series converges
absolutely. -/
theorem summable_norm_altSeries_sumSystemCount_ofReal {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : sumSystemAbscissa m < r) :
    Summable (fun j : {j : ℕ // 1 ≤ j} ↦
      ‖(m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta (r : ℂ)) ^ j.1‖) :=
  summable_norm_altSeries_sumSystemCount hm (by simpa using hr)
    (norm_one_sub_one_div_riemannZeta_ofReal_lt hm hr)

/-- On the real ray $r > r_m$ ($m \ge 2$), the alternative balanced Stirling series converges to
$L(\mathcal{N}_m, r)$. -/
theorem hasSum_altSeries_LSeries_sumSystemCount_ofReal {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : sumSystemAbscissa m < r) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta (r : ℂ)) ^ j.1)
      (LSeries ↗(sumSystemCount m) (r : ℂ)) :=
  hasSum_altSeries_LSeries_sumSystemCount hm (by simpa using hr)
    (norm_one_sub_one_div_riemannZeta_ofReal_lt hm hr)

/-- On the real ray $r > r_m$ ($m \ge 2$),
$L(\mathcal{N}_m, r) = \sum_{L=1}^\infty m!\,S(L, m)\,(1 - 1 / \zeta(r))^L$. -/
theorem LSeries_sumSystemCount_ofReal_eq_tsum_altSeries {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : sumSystemAbscissa m < r) :
    LSeries ↗(sumSystemCount m) (r : ℂ) =
      ∑' j : {j : ℕ // 1 ≤ j},
        (m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta (r : ℂ)) ^ j.1 :=
  (hasSum_altSeries_LSeries_sumSystemCount_ofReal hm hr).tsum_eq.symm

private lemma norm_one_sub_one_div_riemannZeta_le_sqfree_ratio {s : ℂ} (hs : 1 < s.re) :
    ‖1 - 1 / riemannZeta s‖ ≤
      (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 ∧
    0 < (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 := by
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have h2s : 1 < (2 * s.re : ℝ) := by linarith
  have hbal := LSeriesHasSum_balancedDivisor 1 hs
  have hsq := LSeriesHasSum_sqfreeNonTrivialDivisor 1 hs'
  simp only [pow_one] at hbal hsq
  have hrat_eq : riemannZeta (s.re : ℂ) / riemannZeta (2 * (s.re : ℂ)) - 1 =
      (((riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (s.re : ℂ) = ((2 * s.re : ℝ) : ℂ) by push_cast; rfl,
      riemannZeta_ofReal_eq_re hs, riemannZeta_ofReal_eq_re h2s]
    push_cast; rfl
  rw [hrat_eq] at hsq
  have hre_sq : HasSum (fun n ↦ ‖LSeries.term ↗(balancedDivisor 1) s n‖)
      ((riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1) := by
    have h := Complex.reCLM.hasSum hsq
    have hval : Complex.reCLM
        (((riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 : ℝ) : ℂ) =
        (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 := Complex.ofReal_re _
    refine (hval ▸ h).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.norm_intCast,
        ← Int.cast_abs, ← sqfreeNonTrivialDivisor_apply,
        show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp,
        ← Complex.ofReal_intCast, ← Complex.ofReal_div]
      exact (Complex.ofReal_re _).symm
  have hle : ‖1 - 1 / riemannZeta s‖ ≤
      (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1 := by
    rw [← hbal.tsum_eq, ← hre_sq.tsum_eq]
    exact norm_tsum_le_tsum_norm hre_sq.summable
  have hterm2 : 0 < ‖LSeries.term ↗(balancedDivisor 1) s 2‖ := by
    rw [LSeries.term_of_ne_zero (by omega), norm_div,
      Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_intCast, ← Int.cast_abs,
      ← sqfreeNonTrivialDivisor_apply,
      sqfreeNonTrivialDivisor_apply_of_squarefree Nat.prime_two.squarefree 1,
      cardDistinctFactors_apply_prime Nat.prime_two, Nat.stirlingSecond_self]
    have h2pos : 0 < ((2 : ℕ) : ℝ) ^ s.re := Real.rpow_pos_of_pos (by norm_num) _
    norm_num at h2pos ⊢
    exact h2pos
  have hpos := lt_of_lt_of_le hterm2
    (hre_sq.tsum_eq ▸ hre_sq.summable.le_tsum 2 fun _ _ ↦ norm_nonneg _)
  exact ⟨hle, hpos⟩

/-- For $m \ge 1$ and $\mathrm{Re}(s) > 1$, the majorant series
$\sum_{L=1}^\infty m!\,S(L, m)\,(\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) - 1)^L$ is
summable if and only if $\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) < (m + 1) / m$. -/
theorem summable_majorant_altSeries_iff {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * j.1.stirlingSecond m : ℝ) *
        ((riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1) ^ j.1) ↔
      (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re < ((m : ℝ) + 1) / (m : ℝ) := by
  set u : ℝ := (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re - 1
  have hu_pos : 0 < u := (norm_one_sub_one_div_riemannZeta_le_sqfree_ratio hs).2
  have hiff := summable_norm_stirlingSecond_mul_pow_iff hm (u : ℂ)
  have hnorm_u : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  have hcongr : (fun j : {j : ℕ // 1 ≤ j} ↦
      ‖(m.factorial * j.1.stirlingSecond m : ℂ) * (u : ℂ) ^ j.1‖) =
      fun j : {j : ℕ // 1 ≤ j} ↦ (m.factorial * j.1.stirlingSecond m : ℝ) * u ^ j.1 := by
    ext j
    rw [norm_mul, norm_pow, hnorm_u, ← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul]
  rw [← hcongr, hiff, hnorm_u]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp [hm_ne]
  dsimp [u]
  constructor <;> intro h <;> linarith

/-- Under the majorant condition
$\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) < (m + 1) / m$ ($m \ge 1$, $\mathrm{Re}(s) > 1$),
one has $\lVert 1 - 1 / \zeta(s) \rVert < 1 / m$. -/
theorem norm_one_sub_one_div_riemannZeta_lt_of_majorant {m : ℕ} (hm : 1 ≤ m) {s : ℂ}
    (hs : 1 < s.re)
    (hmaj : (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re <
      ((m : ℝ) + 1) / (m : ℝ)) :
    ‖1 - 1 / riemannZeta s‖ < 1 / (m : ℝ) := by
  have hle := (norm_one_sub_one_div_riemannZeta_le_sqfree_ratio hs).1
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp [hm_ne]
  linarith

/-- Under the majorant condition
$\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) < (m + 1) / m$ ($m \ge 2$, $\mathrm{Re}(s) > 1$),
one automatically has $r_m < \mathrm{Re}(s)$. -/
theorem sumSystemAbscissa_lt_re_of_majorant {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : 1 < s.re)
    (hmaj : (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re <
      ((m : ℝ) + 1) / (m : ℝ)) :
    sumSystemAbscissa m < s.re := by
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have hmaj' : (riemannZeta ((s.re : ℂ).re : ℂ)).re /
      (riemannZeta (2 * (s.re : ℂ).re : ℂ)).re < ((m : ℝ) + 1) / (m : ℝ) := by
    simpa using hmaj
  have hnorm := norm_one_sub_one_div_riemannZeta_lt_of_majorant (by omega : 1 ≤ m) hs' hmaj'
  have hζ_gt : 1 < (riemannZeta (s.re : ℂ)).re := riemannZeta_re_gt_one hs
  have hsub_pos : 0 < 1 - 1 / (riemannZeta (s.re : ℂ)).re := by
    have : 1 / (riemannZeta (s.re : ℂ)).re < 1 := (div_lt_one (by linarith)).mpr hζ_gt
    linarith
  rw [riemannZeta_ofReal_eq_re hs,
    show (1 : ℂ) - 1 / ((riemannZeta (s.re : ℂ)).re : ℂ) =
      ((1 - 1 / (riemannZeta (s.re : ℂ)).re : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg hsub_pos.le] at hnorm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hinv_gt : ((m : ℝ) - 1) / (m : ℝ) < 1 / (riemannZeta (s.re : ℂ)).re := by
    have : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hζ_lt : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1) := by
    have h := inv_strictAnti₀ (div_pos hm1_pos hm_pos) hinv_gt
    simpa [inv_div, one_div] using h
  exact (riemannZeta_re_lt_div_iff hm hs).mp hζ_lt

/-- Under the majorant condition
$\zeta(\mathrm{Re}(s)) / \zeta(2\,\mathrm{Re}(s)) < (m + 1) / m$ ($m \ge 2$, $\mathrm{Re}(s) > 1$),
the alternative balanced Stirling series converges to $L(\mathcal{N}_m, s)$. -/
theorem hasSum_altSeries_of_majorant {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : 1 < s.re)
    (hmaj : (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * s.re : ℂ)).re <
      ((m : ℝ) + 1) / (m : ℝ)) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * j.1.stirlingSecond m : ℂ) * (1 - 1 / riemannZeta s) ^ j.1)
      (LSeries ↗(sumSystemCount m) s) :=
  hasSum_altSeries_LSeries_sumSystemCount hm
    (sumSystemAbscissa_lt_re_of_majorant hm hs hmaj)
    (norm_one_sub_one_div_riemannZeta_lt_of_majorant (by omega) hs hmaj)


end AlternativeSeriesAndCounterexample

end Papers.arxiv_2610_13864
