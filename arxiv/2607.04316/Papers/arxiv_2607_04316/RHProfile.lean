module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04316.ConditionalLocalization

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaEulerMaclaurin

/-!
# RH-Conditional Full Local Profile and Unconditional Critical-Line Zero Witness

This module formalizes Section 7 (`thm:rh-full-local-profile`) and Appendix A2 of Netzer Moriya,
*"A Gaussian–Perron Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann
Zeta Function"* (`arXiv:2607.04316`), together with an unconditional existence proof of simple
critical-line zeros of `riemannZeta` (via certified Hardy-$Z$ sign changes and
`Complex.zetaZeroCount_671`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04316.IsNontrivialZero.re_eq_half_of_RH`,
  `Papers.arxiv_2607_04316.exists_nearest_neighbor_gap_of_RH`: critical-line alignment and
  positive nearest-neighbor ordinate gap for non-trivial zeros under `RiemannHypothesis`.
- `Papers.arxiv_2607_04316.rh_zero_localization`: Lemma `lem:rh-zero-localization` —
  exponential decay of the full non-selected zero sum under RH.
- `Papers.arxiv_2607_04316.rh_pole_and_trivial_zero_bounds`: Lemma `lem:rh-pole-trivial` —
  exponential decay of the pole term and vanishing of trivial zeros under the RH-local hypotheses.
- `Papers.arxiv_2607_04316.rh_shifted_line_logDeriv_bound`,
  `Papers.arxiv_2607_04316.rh_shifted_contour_decay`: Lemma `lem:rh-contour-decay` — uniform
  $\log^2(3 + |\mathrm{Im}\,w|)$ control on $\zeta'/\zeta$ and exponential decay of the shifted
  contour integral $R_{X,\alpha,d}(s)$ under RH.
- `Papers.arxiv_2607_04316.rh_full_remainder_bound`,
  `Papers.arxiv_2607_04316.rh_full_local_profile`,
  `Papers.arxiv_2607_04316.rh_full_local_profile_rpow`,
  `Papers.arxiv_2607_04316.tendstoUniformlyOn_primeForceDefect_of_RH`: Theorem
  `thm:rh-full-local-profile` — exponential remainder localization and the full local profile law
  for $\Delta_{X,\alpha}(\rho_0 + \lambda / \log X)$ under RH.
- `Papers.arxiv_2607_04316.rh_implies_conditional_localization_hypotheses`: verification that RH
  and the pole-damping condition supply all four hypotheses of `full_remainder_localization`.
- `Papers.arxiv_2607_04316.exists_simple_criticalLine_zero_gt_fourteen`,
  `Papers.arxiv_2607_04316.exists_rh_local_profile_witness`: unconditional existence of a simple
  critical-line zero $\rho_0 = \frac{1}{2} + i\gamma_0$ with $14 < \gamma_0 < 671$, verifying
  non-vacuity of the main theorem hypotheses on a genuine zero of $\zeta$.

## Source correspondence

- `nRHD_8.tex`:
  - Section 7, `\eqref{eq:rh-pole-damping}`,
    `\eqref{eq:rh-remainder-bound}`, `\eqref{eq:rh-full-profile}`: `rh_full_remainder_bound`,
    `rh_full_local_profile`, `rh_full_local_profile_rpow`,
    `tendstoUniformlyOn_primeForceDefect_of_RH`, `rh_implies_conditional_localization_hypotheses`
  - Appendix A2, `\label{lem:rh-contour-decay}`: `rh_zero_localization`,
    `rh_pole_and_trivial_zero_bounds`, `rh_shifted_line_logDeriv_bound`, `rh_shifted_contour_decay`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

open Complex Real Filter Topology Set MeasureTheory

/-! ### 1. Critical-line alignment and nearest-neighbor gap under RH -/

private lemma exists_pos_norm_le_compact_rh {K : Set ℂ} (hK : IsCompact K) :
    ∃ R > 0, ∀ lam ∈ K, ‖lam‖ ≤ R := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun lam hlam ↦ ?_⟩
  have hmem : lam ∈ Metric.closedBall (0 : ℂ) R := hR hlam
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 1)

private lemma exp_le_props_rh {Y₀ X : ℝ} (hY₀ : 0 < Y₀) (hX : Real.exp Y₀ ≤ X) :
    1 < X ∧ 0 < X ∧ Y₀ ≤ Real.log X := by
  have hX1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hY₀) hX
  have hlog : Y₀ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos Y₀) hX
    rwa [Real.log_exp] at this
  exact ⟨hX1, zero_lt_one.trans hX1, hlog⟩

/-- Under `RiemannHypothesis`, every non-trivial zero of `riemannZeta` has real part `1 / 2`. -/
theorem IsNontrivialZero.re_eq_half_of_RH (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : IsNontrivialZero ρ) : ρ.re = 1 / 2 := by
  have hnt := (isNontrivialZero_iff ρ).mp hρ
  refine hRH ρ hnt.1 ?_ hρ.ne_one
  rintro ⟨n, hn⟩
  have hre : ρ.re = -2 * ((n : ℝ) + 1) := by
    rw [hn]
    simp
  linarith [hnt.2.1, Nat.cast_nonneg (α := ℝ) n]

/-- Under `RiemannHypothesis`, any point $\rho_0$ on the critical line $\mathrm{Re}(\rho_0) =
\frac{1}{2}$ has a strictly positive nearest-neighbor vertical gap
$g_0 = \inf_{\rho' \neq \rho_0} |\mathrm{Im}(\rho') - \mathrm{Im}(\rho_0)| > 0$ from all other
non-trivial zeros. -/
theorem exists_nearest_neighbor_gap_of_RH (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀_re : ρ₀.re = 1 / 2) :
    ∃ g₀ > 0, ∀ ρ' : ℂ, IsNontrivialZero ρ' → ρ' ≠ ρ₀ → g₀ ≤ |ρ'.im - ρ₀.im| := by
  classical
  let S₁ : Finset ℂ := (finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).toFinset.erase ρ₀
  by_cases hne : S₁.Nonempty
  · let m : ℝ := S₁.inf' hne fun ρ' ↦ |ρ'.im - ρ₀.im|
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro ρ' hρ'
      have hne_ρ₀ : ρ' ≠ ρ₀ := (Finset.mem_erase.mp hρ').1
      have hnt : IsNontrivialZero ρ' :=
        ((finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).mem_toFinset.mp
          (Finset.mem_erase.mp hρ').2).1
      have hre : ρ'.re = ρ₀.re := by rw [hnt.re_eq_half_of_RH hRH, hρ₀_re]
      have him_ne : ρ'.im ≠ ρ₀.im := fun him ↦ hne_ρ₀ (Complex.ext hre him)
      exact abs_pos.mpr (sub_ne_zero.mpr him_ne)
    refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun ρ' hnt hne' ↦ ?_⟩
    by_cases him : |ρ'.im - ρ₀.im| ≤ 1
    · have hmem : ρ' ∈ S₁ := Finset.mem_erase.mpr
        ⟨hne', (finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).mem_toFinset.mpr ⟨hnt, him⟩⟩
      exact (min_le_right 1 m).trans (Finset.inf'_le (fun z ↦ |z.im - ρ₀.im|) hmem)
    · exact (min_le_left 1 m).trans (le_of_not_ge him)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun ρ' hnt hne' ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : ρ' ∈ S₁ := Finset.mem_erase.mpr
      ⟨hne', (finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).mem_toFinset.mpr ⟨hnt, hlt.le⟩⟩
    rw [hne] at hmem
    exact Finset.notMem_empty ρ' hmem

/-! ### 2. Gaussian localization of non-selected zeros under RH (`lem:rh-zero-localization`) -/

/-- **Gaussian localization of the non-selected zeros under RH**: assuming `RiemannHypothesis`,
for a fixed simple zero $\rho_0$, compact $K \subset \mathbb{C}$, and $\alpha > 0$, the full
non-selected zero sum is absolutely summable and decays exponentially in $Y = \log X$, uniformly
for $\lambda \in K$:
$$\sum_{\rho' \neq \rho_0}
  \frac{m_{\rho'} |H_{X,\alpha}(\rho' - s)|}{|\rho' - s|} \le C_K e^{-c_K Y}.$$ -/
theorem rh_zero_localization (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) {K : Set ℂ} (hK : IsCompact K) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ c_K > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      let S : Set ℂ := {ρ' : ℂ | IsNontrivialZero ρ' ∧ ρ' ≠ ρ₀}
      Summable (Set.indicator S (fun ρ' ↦ ‖zeroTerm X α (ρ₀ + lam / (Real.log X : ℂ)) ρ'‖)) ∧
      ∑' ρ' : ℂ, Set.indicator S (fun ρ' ↦ ‖zeroTerm X α (ρ₀ + lam / (Real.log X : ℂ)) ρ'‖) ρ' ≤
        C * Real.exp (-c_K * Real.log X) := by
  classical
  have hρ₀_nt : IsNontrivialZero ρ₀ := (isSimpleNontrivialZero_iff ρ₀).mp hρ₀ |>.1
  have hρ₀_re : ρ₀.re = 1 / 2 := hρ₀_nt.re_eq_half_of_RH hRH
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  obtain ⟨g₀, hg₀_pos, hg₀⟩ := exists_nearest_neighbor_gap_of_RH hRH hρ₀_re
  let S₁ : Finset ℂ := (finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).toFinset.erase ρ₀
  have hρ₀_notS₁ : ρ₀ ∉ S₁ := Finset.notMem_erase ρ₀ _
  set κ : ℝ := α ^ 2 * g₀ ^ 2
  have hκ_pos : 0 < κ := by positivity
  have hS₁_damp : ∀ ρ' ∈ S₁, gaussianDamping α ρ' ρ₀ ≤ -κ := by
    intro ρ' hρ'
    have hne : ρ' ≠ ρ₀ := (Finset.mem_erase.mp hρ').1
    have hnt : IsNontrivialZero ρ' :=
      ((finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).mem_toFinset.mp
        (Finset.mem_erase.mp hρ').2).1
    have hre : ρ'.re = ρ₀.re := by rw [hnt.re_eq_half_of_RH hRH, hρ₀_re]
    rw [gaussianDamping_of_re_eq α hre]
    have hgap : g₀ ^ 2 ≤ (ρ'.im - ρ₀.im) ^ 2 := by
      have := pow_le_pow_left₀ hg₀_pos.le (hg₀ ρ' hnt hne) 2
      rwa [sq_abs] at this
    have hmul := mul_le_mul_of_nonneg_left hgap (sq_nonneg α)
    dsimp only [κ]
    linarith
  obtain ⟨C_win, hCwin_pos, Y_win, hYwin_pos, hwin⟩ :=
    finite_window_damping_of_margin hK α ρ₀ S₁ hρ₀_notS₁ zeroMult hκ_pos hS₁_damp
  have hctail_pos : 0 < α ^ 2 / 4 := by positivity
  obtain ⟨C_tail, hCtail_pos, hshell⟩ := exists_tail_zero_sum_const ρ₀.im hctail_pos
  set A₀ : ℝ := 2 * Real.exp (R + α ^ 2 * R ^ 2)
  have hA₀_pos : 0 < A₀ := by positivity
  set c_K : ℝ := min (κ / 2) (α ^ 2 / 8)
  have hcK_pos : 0 < c_K := lt_min (by positivity) (by positivity)
  set Y₀ : ℝ := max Y_win (max 1 (2 * R))
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYwin_pos (le_max_left _ _)
  refine ⟨C_win + C_tail * A₀, by positivity, c_K, hcK_pos, Y₀, hY₀_pos, fun X hX lam hlam ↦ ?_⟩
  have hX_win : Real.exp Y_win ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, hXpos, hlog_ge⟩ := exp_le_props_rh hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_ge
  have hY2R : 2 * R ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_ge
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  set s : ℂ := ρ₀ + lam / (Y : ℂ)
  let S_all : Set ℂ := {ρ' : ℂ | IsNontrivialZero ρ' ∧ ρ' ≠ ρ₀}
  let S_win : Set ℂ := {ρ' : ℂ | IsNontrivialZero ρ' ∧ ρ' ≠ ρ₀ ∧ |ρ'.im - ρ₀.im| ≤ 1}
  let S_tail : Set ℂ := {ρ' : ℂ | IsNontrivialZero ρ' ∧ ρ' ≠ ρ₀ ∧ 1 < |ρ'.im - ρ₀.im|}
  have hlamR : ‖lam‖ ≤ R := hR lam hlam
  have hlam_re : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) hlamR
  have hlam_im : |lam.im| ≤ R := le_trans (Complex.abs_im_le_norm lam) hlamR
  have htail_pt : ∀ ρ' ∈ S_tail, 0 ≤ ‖zeroTerm X α s ρ'‖ ∧
      ‖zeroTerm X α s ρ'‖ ≤
        A₀ * (zeroMult ρ' : ℝ) * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2) := by
    intro ρ' hρ'
    refine ⟨norm_nonneg _, ?_⟩
    have hρ'_re : ρ'.re = 1 / 2 := hρ'.1.re_eq_half_of_RH hRH
    set x : ℝ := -lam.re / Y
    set y : ℝ := (ρ'.im - ρ₀.im) - lam.im / Y
    have hdiff_eq : ρ' - s = (x : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [s, x, y, Complex.sub_re, Complex.add_re, Complex.div_ofReal_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero, hρ'_re, hρ₀_re]
        ring
      · simp only [s, x, y, Complex.sub_im, Complex.add_im, Complex.div_ofReal_im,
          Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re,
          Complex.I_im, mul_one, zero_add]
        ring
    have hlam_im_div : |lam.im / Y| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
      linarith
    have hy_ge : |ρ'.im - ρ₀.im| / 2 ≤ |y| := by
      have htri := abs_sub_abs_le_abs_sub (ρ'.im - ρ₀.im) (lam.im / Y)
      have h1 : (1 : ℝ) < |ρ'.im - ρ₀.im| := hρ'.2.2
      dsimp only [y]
      linarith
    have hy_sq : (ρ'.im - ρ₀.im) ^ 2 / 4 ≤ y ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hy_ge 2
      rw [sq_abs, div_pow, sq_abs] at h
      linarith
    have hdenom : (1 / 2 : ℝ) ≤ ‖ρ' - s‖ := by
      have him_eq : (ρ' - s).im = y := by rw [hdiff_eq]; simp
      have him : |y| ≤ ‖ρ' - s‖ := him_eq ▸ Complex.abs_im_le_norm (ρ' - s)
      linarith [hρ'.2.2]
    have hkern : ‖gaussianPerronKernel X α (ρ' - s)‖ ≤
        Real.exp (R + α ^ 2 * R ^ 2) * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2) := by
      rw [hdiff_eq, norm_gaussianPerronKernel_add_mul_I hXpos α x y,
        Real.rpow_def_of_pos hXpos, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hYx : Y * x = -lam.re := by
        dsimp only [x]
        field_simp [hY_pos.ne']
      have hYx2 : α ^ 2 * Y * x ^ 2 ≤ α ^ 2 * R ^ 2 := by
        have hx2 : Y * x ^ 2 = lam.re ^ 2 / Y := by
          dsimp only [x]
          field_simp [hY_pos.ne']
        have hre2 : lam.re ^ 2 ≤ R ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hlam_re 2
          rwa [sq_abs] at this
        have hdiv : lam.re ^ 2 / Y ≤ R ^ 2 := (div_le_self (sq_nonneg _) hY1).trans hre2
        calc α ^ 2 * Y * x ^ 2 = α ^ 2 * (Y * x ^ 2) := by ring
          _ = α ^ 2 * (lam.re ^ 2 / Y) := by rw [hx2]
          _ ≤ α ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hdiv (sq_nonneg α)
      have hneg_re : -lam.re ≤ R := (neg_le_abs _).trans hlam_re
      have hy_term : α ^ 2 * Y * ((ρ'.im - ρ₀.im) ^ 2 / 4) ≤ α ^ 2 * Y * y ^ 2 :=
        mul_le_mul_of_nonneg_left hy_sq (by positivity)
      have hlog_eq : Real.log X = Y := rfl
      rw [hlog_eq]
      nlinarith
    rw [zeroTerm_def, norm_mul, norm_div, Complex.norm_natCast]
    have hdiv : ‖gaussianPerronKernel X α (ρ' - s)‖ / ‖ρ' - s‖ ≤
        A₀ * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2) := by
      calc ‖gaussianPerronKernel X α (ρ' - s)‖ / ‖ρ' - s‖
          ≤ (Real.exp (R + α ^ 2 * R ^ 2) * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2)) /
              (1 / 2) :=
            div_le_div₀ (by positivity) hkern (by norm_num) hdenom
        _ = A₀ * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2) := by dsimp only [A₀]; ring
    calc (zeroMult ρ' : ℝ) * (‖gaussianPerronKernel X α (ρ' - s)‖ / ‖ρ' - s‖)
        ≤ (zeroMult ρ' : ℝ) * (A₀ * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      _ = A₀ * (zeroMult ρ' : ℝ) * Real.exp (-(α ^ 2 / 4) * Y * (ρ'.im - ρ₀.im) ^ 2) := by ring
  obtain ⟨hsum_tail, htail_bd⟩ := hshell 1 A₀ Y le_rfl hA₀_pos.le hY1 S_tail
    (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) (fun ρ' hρ' ↦ ⟨hρ'.1, hρ'.2.2.le⟩) htail_pt
  have hsub_S₁ : ∀ ρ' : ℂ, ρ' ∈ S_win → ρ' ∈ S₁ := fun ρ' ⟨hnt, hne, him⟩ ↦
    Finset.mem_erase.mpr
      ⟨hne, (finite_nontrivialZeros_abs_im_sub_le ρ₀.im 1).mem_toFinset.mpr ⟨hnt, him⟩⟩
  have hsum_win : Summable (Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖)) :=
    summable_of_ne_finset_zero (s := S₁) fun ρ' hρ' ↦
      Set.indicator_of_notMem (fun h ↦ hρ' (hsub_S₁ ρ' h)) _
  have hwin_le : ∑' ρ' : ℂ, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' ≤
      C_win * Real.exp (-c_K * Y) := by
    have htsum_eq : ∑' ρ' : ℂ, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' =
        ∑ ρ' ∈ S₁, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' :=
      tsum_eq_sum fun ρ' hρ' ↦ Set.indicator_of_notMem (fun h ↦ hρ' (hsub_S₁ ρ' h)) _
    have hsum_le : ∑ ρ' ∈ S₁, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' ≤
        ∑ ρ' ∈ S₁, ‖(zeroMult ρ' : ℂ) * gaussianPerronKernel X α (ρ' - s) / (ρ' - s)‖ := by
      refine Finset.sum_le_sum fun ρ' _ ↦ ?_
      have heq : ‖zeroTerm X α s ρ'‖ =
          ‖(zeroMult ρ' : ℂ) * gaussianPerronKernel X α (ρ' - s) / (ρ' - s)‖ := by
        rw [zeroTerm_def, mul_div_assoc]
      rw [← heq]
      by_cases h : ρ' ∈ S_win
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        exact norm_nonneg _
    have hexp_le : Real.exp (-κ * Y / 2) ≤ Real.exp (-c_K * Y) := by
      apply Real.exp_le_exp.mpr
      have h1 : c_K ≤ κ / 2 := min_le_left _ _
      nlinarith
    calc ∑' ρ' : ℂ, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ'
        = ∑ ρ' ∈ S₁, Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' := htsum_eq
      _ ≤ ∑ ρ' ∈ S₁, ‖(zeroMult ρ' : ℂ) * gaussianPerronKernel X α (ρ' - s) / (ρ' - s)‖ := hsum_le
      _ ≤ C_win * Real.exp (-κ * Y / 2) := hwin X hX_win lam hlam
      _ ≤ C_win * Real.exp (-c_K * Y) := mul_le_mul_of_nonneg_left hexp_le hCwin_pos.le
  have htail_le : ∑' ρ' : ℂ, Set.indicator S_tail (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' ≤
      C_tail * A₀ * Real.exp (-c_K * Y) := by
    have hexp_le : Real.exp (-(α ^ 2 / 4 / 2) * (1 : ℝ) ^ 2 * Y) ≤ Real.exp (-c_K * Y) := by
      apply Real.exp_le_exp.mpr
      have h2 : c_K ≤ α ^ 2 / 8 := min_le_right _ _
      nlinarith
    exact htail_bd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hsplit : (fun ρ' : ℂ ↦ Set.indicator S_all (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ') =
      (fun ρ' : ℂ ↦ Set.indicator S_win (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ' +
        Set.indicator S_tail (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ') := by
    ext ρ'
    by_cases hall : ρ' ∈ S_all
    · by_cases him : |ρ'.im - ρ₀.im| ≤ 1
      · have hw : ρ' ∈ S_win := ⟨hall.1, hall.2, him⟩
        have ht : ρ' ∉ S_tail := fun h ↦ not_lt.mpr him h.2.2
        rw [Set.indicator_of_mem hall, Set.indicator_of_mem hw, Set.indicator_of_notMem ht,
          add_zero]
      · have hw : ρ' ∉ S_win := fun h ↦ him h.2.2
        have ht : ρ' ∈ S_tail := ⟨hall.1, hall.2, lt_of_not_ge him⟩
        rw [Set.indicator_of_mem hall, Set.indicator_of_notMem hw, Set.indicator_of_mem ht,
          zero_add]
    · have hw : ρ' ∉ S_win := fun h ↦ hall ⟨h.1, h.2.1⟩
      have ht : ρ' ∉ S_tail := fun h ↦ hall ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem hall, Set.indicator_of_notMem hw, Set.indicator_of_notMem ht,
        add_zero]
  refine ⟨?_, ?_⟩
  · rw [show Set.indicator S_all (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) = _ from hsplit]
    exact hsum_win.add hsum_tail
  · rw [show (fun ρ' : ℂ ↦ Set.indicator S_all (fun ρ' ↦ ‖zeroTerm X α s ρ'‖) ρ') = _ from hsplit,
      hsum_win.tsum_add hsum_tail]
    linarith

/-! ### 3. Pole and trivial-zero bounds (`lem:rh-pole-trivial`) -/

/-- **Pole and trivial-zero bounds under the RH-local hypotheses**: for $\mathrm{Re}(\rho_0) =
\frac{1}{2}$, compact $K \subset \mathbb{C}$, smoothing parameter $\alpha$ satisfying
$\frac{1}{2} + \alpha^2(\frac{1}{4} - \mathrm{Im}(\rho_0)^2) < 0$, and contour shift
$0 < d < \frac{1}{2}$, the pole contribution decays exponentially in $\log X$ and the trivial-zero
contribution vanishes identically for all sufficiently large $X$, uniformly for $\lambda \in K$. -/
theorem rh_pole_and_trivial_zero_bounds {ρ₀ : ℂ} (hρ₀_re : ρ₀.re = 1 / 2)
    {K : Set ℂ} (hK : IsCompact K) {α d : ℝ}
    (hsuff : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0) (hd_half : d < 1 / 2) :
    ∃ C > 0, ∃ c_p > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K, ∀ c : ℝ,
      ‖poleContribution X α c d (ρ₀ + lam / (Real.log X : ℂ))‖ ≤
        C * Real.exp (-c_p * Real.log X) ∧
      trivialZeroContribution X α c d (ρ₀ + lam / (Real.log X : ℂ)) = 0 := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  obtain ⟨η, hη_pos, Y_p, hYp_pos, hpole_damp⟩ := pole_damping_of_sufficient hρ₀_re hK hsuff
  obtain ⟨C_p, hCp_pos, Y_pole, hYpole_pos, hpole_bd⟩ :=
    pole_term_bound hρ₀_re hK α η ⟨Y_p, hYp_pos, hpole_damp⟩
  set Y₀ : ℝ := max Y_pole R
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYpole_pos (le_max_left _ _)
  refine ⟨C_p, hCp_pos, η, hη_pos, Y₀, hY₀_pos, fun X hX lam hlam c ↦ ?_⟩
  have hX_pole : Real.exp Y_pole ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY_pos : 0 < Y := lt_of_lt_of_le hY₀_pos hlog_ge
  have hRY : R ≤ Y := le_trans (le_max_right _ _) hlog_ge
  have htriv : trivialZeroContribution X α c d (ρ₀ + lam / (Y : ℂ)) = 0 := by
    apply trivialZeroContribution_eq_zero_of_lt
    have hs_re : (ρ₀ + lam / (Y : ℂ)).re = 1 / 2 + lam.re / Y := by
      simp only [Complex.add_re, Complex.div_ofReal_re, hρ₀_re]
    have hlam_re : |lam.re / Y| ≤ 1 := by
      rw [abs_div, abs_of_pos hY_pos, div_le_one hY_pos]
      exact (le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)).trans hRY
    rw [hs_re]
    linarith [(abs_le.mp hlam_re).1]
  exact ⟨hpole_bd X hX_pole lam hlam c d, htriv⟩

/-! ### 4. Shifted-contour decay under RH (`lem:rh-contour-decay`) -/

/-- Under `RiemannHypothesis`, for $\mathrm{Re}(\rho_0) = \frac{1}{2}$, compact
$K \subset \mathbb{C}$, and $0 < d < \frac{1}{2}$, the shifted vertical line
$w = \rho_0 + \lambda / \log X - d + iv$ stays in a fixed compact substrip of $(0, 1/2)$
uniformly separated from $1$ and all zeros of $\zeta$, giving
$\lVert (\zeta'/\zeta)(w) \rVert \le C \log^2(3 + |\mathrm{Im}\,w|)$ uniformly for $\lambda \in K$
and $v \in \mathbb{R}$. -/
theorem rh_shifted_line_logDeriv_bound (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀_re : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K) {d : ℝ}
    (hd_pos : 0 < d) (hd_half : d < 1 / 2) :
    ∃ C_ζ > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (3 + |w.im|)) ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  set δ : ℝ := min d (1 / 2 - d) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < min d (1 / 2 - d) := lt_min hd_pos (by linarith)
    positivity
  have hAB : δ < 1 / 2 - δ := by
    have h1 : 2 * δ ≤ d := by dsimp only [δ]; linarith [min_le_left d (1 / 2 - d)]
    have h2 : 2 * δ ≤ 1 / 2 - d := by dsimp only [δ]; linarith [min_le_right d (1 / 2 - d)]
    linarith
  obtain ⟨C_ζ, hCζ_pos, hsep⟩ := norm_logDeriv_riemannZeta_le_of_separated hAB hδ_pos
  set Y₀ : ℝ := max 1 (R / δ)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_ζ, hCζ_pos, Y₀, hY₀_pos, fun X hX lam hlam v ↦ ?_⟩
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY_pos : 0 < Y := lt_of_lt_of_le hY₀_pos hlog_ge
  set w : ℂ := (ρ₀ + lam / (Y : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
  have hw_re : w.re = 1 / 2 - d + lam.re / Y := by
    simp only [w, Complex.add_re, Complex.div_ofReal_re, Complex.neg_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero, hρ₀_re]
    ring
  have hlam_div : |lam.re / Y| ≤ δ := by
    rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
    have h1 : R ≤ Y * δ := (div_le_iff₀ hδ_pos).mp (le_trans (le_max_right _ _) hlog_ge)
    have h2 : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)
    linarith
  have hδ_le_d : 2 * δ ≤ d := by dsimp only [δ]; linarith [min_le_left d (1 / 2 - d)]
  have hδ_le_hd : 2 * δ ≤ 1 / 2 - d := by dsimp only [δ]; linarith [min_le_right d (1 / 2 - d)]
  have hw_lo : δ ≤ w.re := by rw [hw_re]; linarith [(abs_le.mp hlam_div).1]
  have hw_hi : w.re ≤ 1 / 2 - δ := by rw [hw_re]; linarith [(abs_le.mp hlam_div).2]
  have hlog_ge1 : 1 ≤ Real.log (3 + |w.im|) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 + |w.im|) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg w.im])
  have hδ_div_le : δ / Real.log (3 + |w.im|) ≤ δ := div_le_self hδ_pos.le hlog_ge1
  have hw_ne1 : w ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.one_re] at hre
    linarith
  have hsep1 : δ / Real.log (3 + |w.im|) ≤ ‖w - 1‖ := by
    have hre : 1 / 2 + δ ≤ |(w - 1).re| := by
      rw [Complex.sub_re, Complex.one_re, abs_of_neg (by linarith)]
      linarith
    exact hδ_div_le.trans ((by linarith : δ ≤ |(w - 1).re|).trans (Complex.abs_re_le_norm (w - 1)))
  have hsep0 : ∀ ρ : ℂ, riemannZeta ρ = 0 → δ / Real.log (3 + |w.im|) ≤ ‖w - ρ‖ := by
    intro ρ hρ
    by_cases hρ1 : ρ = 1
    · rwa [hρ1]
    · rcases (riemannZeta_eq_zero_iff_nontrivial_or_trivial hρ1).mp hρ with hnt | ⟨m, hm1, rfl⟩
      · have hρ_re : ρ.re = 1 / 2 := hnt.re_eq_half_of_RH hRH
        have hre : δ ≤ |(w - ρ).re| := by
          rw [Complex.sub_re, hρ_re, abs_of_neg (by linarith)]
          linarith
        exact hδ_div_le.trans (hre.trans (Complex.abs_re_le_norm (w - ρ)))
      · have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hre : δ ≤ |(w - -(2 * (m : ℂ))).re| := by
          have hsub : (w - -(2 * (m : ℂ))).re = w.re + 2 * (m : ℝ) := by simp
          rw [hsub, abs_of_pos (by linarith)]
          linarith
        exact hδ_div_le.trans (hre.trans (Complex.abs_re_le_norm _))
  have hw_ζne : riemannZeta w ≠ 0 := by
    intro h0
    have h := hsep0 w h0
    simp only [sub_self, norm_zero] at h
    have hpos : 0 < δ / Real.log (3 + |w.im|) := div_pos hδ_pos (by linarith)
    linarith
  exact ⟨hw_ne1, hw_ζne, hsep w hw_lo hw_hi hsep1 hsep0⟩

/-- **Shifted-contour decay under RH**: assuming `RiemannHypothesis`, for
$\mathrm{Re}(\rho_0) = \frac{1}{2}$, compact $K \subset \mathbb{C}$, $\alpha > 0$, and
$0 < d < \min(\frac{1}{2}, \frac{1}{\alpha^2})$, the shifted-contour integrand avoids poles, is
vertically integrable along $\mathrm{Re}(z) = -d$, and satisfies
$$\left\lVert R_{X,\alpha,d}\!\left(\rho_0 + \frac{\lambda}{\log X}\right) \right\rVert
  \le C e^{-c_R \log X}$$
uniformly for $\lambda \in K$. -/
theorem rh_shifted_contour_decay (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀_re : ρ₀.re = 1 / 2) {K : Set ℂ} (hK : IsCompact K) {α d : ℝ}
    (hα : 0 < α) (hd_pos : 0 < d) (hd_half : d < 1 / 2) (hd_inv : d < 1 / α ^ 2) :
    ∃ C > 0, ∃ c_R > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      let s : ℂ := ρ₀ + lam / (Real.log X : ℂ)
      (∀ v : ℝ, s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
        riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0) ∧
      Complex.VerticalIntegrable (defectIntegrand X α s) (-d) ∧
      ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖ ≤
        C * Real.exp (-c_R * Real.log X) ∧
      ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
        ‖shiftedContourLimit X α d T s‖ ≤ C * Real.exp (-c_R * Real.log X) := by
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  obtain ⟨C_ζ, hCζ_pos, Y_c, hYc_pos, hYc⟩ :=
    rh_shifted_line_logDeriv_bound hRH hρ₀_re hK hd_pos hd_half
  set B₀ : ℝ := 3 + |ρ₀.im| + R
  have hB₀ : 2 ≤ B₀ := by dsimp only [B₀]; linarith [abs_nonneg ρ₀.im]
  set c_R : ℝ := d - α ^ 2 * d ^ 2
  have hcR_pos : 0 < c_R := by
    have hmul := (lt_div_iff₀ (sq_pos_of_pos hα)).mp hd_inv
    dsimp only [c_R]
    nlinarith
  set C_R : ℝ :=
    C_ζ * (Real.log (B₀ + 1)) ^ (2 : ℝ) * Real.exp ((2 : ℝ) ^ 2 / 2) * Real.sqrt (2 * Real.pi) /
      (2 * Real.pi * d * α)
  have hCR_pos : 0 < C_R := by
    have hlog_pos : 0 < Real.log (B₀ + 1) := Real.log_pos (by linarith)
    positivity
  set Y₀ : ℝ := max Y_c (max 1 (1 / α ^ 2))
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYc_pos (le_max_left _ _)
  refine ⟨C_R, hCR_pos, c_R, hcR_pos, Y₀, hY₀_pos, fun X hX lam hlam ↦ ?_⟩
  have hX_c : Real.exp Y_c ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨hX1, _, hlog_ge⟩ := exp_le_props_rh hY₀_pos hX
  set Y : ℝ := Real.log X
  have hY_ge_inv : max 1 (1 / α ^ 2) ≤ Y := le_trans (le_max_right _ _) hlog_ge
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY_ge_inv
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  set s : ℂ := ρ₀ + lam / (Y : ℂ)
  have havoid : ∀ v : ℝ,
      s + ((-d : ℂ) + (v : ℂ) * Complex.I) ≠ 1 ∧
      riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I)) ≠ 0 :=
    fun v ↦ ⟨(hYc X hX_c lam hlam v).1, (hYc X hX_c lam hlam v).2.1⟩
  have hbd : ∀ v : ℝ,
      ‖logDeriv riemannZeta (s + ((-d : ℂ) + (v : ℂ) * Complex.I))‖ ≤
        C_ζ * (Real.log (B₀ + |v|)) ^ (2 : ℝ) := by
    intro v
    have h := (hYc X hX_c lam hlam v).2.2
    set w : ℂ := s + ((-d : ℂ) + (v : ℂ) * Complex.I)
    have hw_im : |w.im| ≤ |ρ₀.im| + R + |v| := by
      have him_eq : w.im = ρ₀.im + lam.im / Y + v := by
        simp only [w, s, Complex.add_im, Complex.div_ofReal_im, Complex.neg_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
          zero_add, neg_zero]
        ring
      have hlam_div : |lam.im / Y| ≤ R := by
        rw [abs_div, abs_of_pos hY_pos]
        exact (div_le_self (abs_nonneg _) hY1).trans
          (le_trans (Complex.abs_im_le_norm lam) (hR lam hlam))
      rw [him_eq]
      have htri := (abs_add_le (ρ₀.im + lam.im / Y) v).trans
        (add_le_add (abs_add_le ρ₀.im (lam.im / Y)) le_rfl)
      linarith
    have hlog_le : Real.log (3 + |w.im|) ≤ Real.log (B₀ + |v|) :=
      Real.log_le_log (by linarith [abs_nonneg w.im]) (by dsimp only [B₀]; linarith)
    have hlog_nn : 0 ≤ Real.log (3 + |w.im|) := Real.log_nonneg (by linarith [abs_nonneg w.im])
    have hsq : (Real.log (3 + |w.im|)) ^ 2 ≤ (Real.log (B₀ + |v|)) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    exact h.trans (mul_le_mul_of_nonneg_left hsq hCζ_pos.le)
  obtain ⟨hint, hR_bd⟩ := shifted_contour_verticalIntegrable_and_bound
    hX1 hα hd_pos hY_ge_inv hCζ_pos (by norm_num : (0 : ℝ) < 2) hB₀ havoid hbd
  have hsqrt_inv : (Real.sqrt Y)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY1)
  have hvi_bd : ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖ ≤
      C_R * Real.exp (-c_R * Y) := by
    have hneg : -Y * (d - α ^ 2 * d ^ 2) = -c_R * Y := by dsimp only [c_R]; ring
    rw [hneg] at hR_bd
    calc ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖
        ≤ C_R * (Real.sqrt Y)⁻¹ * Real.exp (-c_R * Y) := hR_bd
      _ ≤ C_R * 1 * Real.exp (-c_R * Y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_inv hCR_pos.le)
            (Real.exp_nonneg _)
      _ = C_R * Real.exp (-c_R * Y) := by ring
  refine ⟨havoid, hint, hvi_bd, fun T hT ↦ ?_⟩
  rwa [shiftedContourLimit_eq_verticalLineIntegral hT hint]

/-! ### 5. RH-conditional full local profile (`thm:rh-full-local-profile`) -/

/-- **RH-conditional exponential remainder localization**: assuming `RiemannHypothesis`, for a
fixed simple non-trivial zero $\rho_0$, compact $K \subset \mathbb{C} \setminus \{0\}$,
$\alpha > 0$ satisfying $\frac{1}{2} + \alpha^2(\frac{1}{4} - \mathrm{Im}(\rho_0)^2) < 0$, and
$c > \frac{1}{2}$, $0 < d < \min(\frac{1}{2}, \frac{1}{\alpha^2})$, the nonlocal remainder
satisfies
$$|\mathcal{E}_{\rho_0,X,\alpha}(\rho_0 + \lambda / \log X)| \le C e^{-c_K \log X}$$
uniformly for $\lambda \in K$. -/
theorem rh_full_remainder_bound (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d : ℝ} (hα : 0 < α)
    (hpole_cond : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0)
    (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_half : d < 1 / 2) (hd_inv : d < 1 / α ^ 2) :
    ∃ C > 0, ∃ c_K > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))| ≤
        C * Real.exp (-c_K * Real.log X) := by
  have hρ₀_nt : IsNontrivialZero ρ₀ := (isSimpleNontrivialZero_iff ρ₀).mp hρ₀ |>.1
  have hρ₀_re : ρ₀.re = 1 / 2 := hρ₀_nt.re_eq_half_of_RH hRH
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  obtain ⟨Y_nz, hYnz_pos, hnz⟩ := exists_ne_one_and_riemannZeta_ne_zero_near_zero hρ₀_nt hK hK0
  obtain ⟨C_z, hCz_pos, c_z, hcz_pos, Y_z, hYz_pos, hzero_bd⟩ :=
    rh_zero_localization hRH hρ₀ hK hα
  obtain ⟨C_p, hCp_pos, c_p, hcp_pos, Y_p, hYp_pos, hpole_triv⟩ :=
    rh_pole_and_trivial_zero_bounds hρ₀_re hK hpole_cond hd_half
  obtain ⟨C_R, hCR_pos, c_R, hcR_pos, Y_R, hYR_pos, hcont_bd⟩ :=
    rh_shifted_contour_decay hRH hρ₀_re hK hα hd_pos hd_half hd_inv
  set c_K : ℝ := min c_z (min c_p c_R)
  have hcK_pos : 0 < c_K := lt_min hcz_pos (lt_min hcp_pos hcR_pos)
  set Y_geom : ℝ := max 1 (max (2 * R / d) (max (2 * R / c) (2 * R / (c - 1 / 2))))
  set Y₀ : ℝ := max (max Y_nz Y_z) (max (max Y_p Y_R) Y_geom)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le hYnz_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨R * (C_z + C_p + C_R), by positivity, c_K, hcK_pos, Y₀, hY₀_pos, fun X hX lam hlam ↦ ?_⟩
  have hle_exp : ∀ Y' : ℝ, Y' ≤ Y₀ → Real.exp Y' ≤ X := fun Y' hY' ↦
    le_trans (Real.exp_le_exp.mpr hY') hX
  have hX_nz : Real.exp Y_nz ≤ X := hle_exp _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hX_z : Real.exp Y_z ≤ X := hle_exp _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_p : Real.exp Y_p ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
  have hX_R : Real.exp Y_R ≤ X :=
    hle_exp _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  have hYgeom_le : Y_geom ≤ Y₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hX1, _, hlog_ge⟩ := exp_le_props_rh hY₀_pos hX
  set Y : ℝ := Real.log X
  have hYgeom : Y_geom ≤ Y := le_trans hYgeom_le hlog_ge
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hYgeom
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  set s : ℂ := ρ₀ + lam / (Y : ℂ)
  have hs_re : s.re = 1 / 2 + lam.re / Y := by
    simp only [s, Complex.add_re, Complex.div_ofReal_re, hρ₀_re]
  have hlam_re_abs : |lam.re| ≤ R := le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)
  have hs_shift_le : |s.re - 1 / 2| ≤ R := by
    rw [hs_re, show 1 / 2 + lam.re / Y - 1 / 2 = lam.re / Y by ring, abs_div, abs_of_pos hY_pos]
    exact (div_le_self (abs_nonneg _) hY1).trans hlam_re_abs
  have hlam_div_lt_d : |lam.re / Y| < d := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / d ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYgeom
    have h2 : 2 * R ≤ Y * d := (div_le_iff₀ hd_pos).mp h1
    linarith
  have hlam_div_lt_c : |lam.re / Y| < c := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / c ≤ Y :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hYgeom
    have h2 : 2 * R ≤ Y * c := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hlam_div_lt_ch : |lam.re / Y| < c - 1 / 2 := by
    rw [abs_div, abs_of_pos hY_pos, div_lt_iff₀ hY_pos]
    have h1 : 2 * R / (c - 1 / 2) ≤ Y :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hYgeom
    have h2 : 2 * R ≤ Y * (c - 1 / 2) := (div_le_iff₀ (by linarith)).mp h1
    linarith
  have hlo : -d < (ρ₀ - s).re := by
    have h : (ρ₀ - s).re = -(lam.re / Y) := by simp [hs_re, hρ₀_re]
    rw [h]
    linarith [(abs_lt.mp hlam_div_lt_d).2]
  have hhi : (ρ₀ - s).re < c := by
    have h : (ρ₀ - s).re = -(lam.re / Y) := by simp [hs_re, hρ₀_re]
    rw [h]
    linarith [(abs_lt.mp hlam_div_lt_c).1]
  have hc_max : max 0 (1 - s.re) < c := by
    rw [max_lt_iff]
    refine ⟨by linarith, ?_⟩
    rw [hs_re]
    linarith [(abs_lt.mp hlam_div_lt_ch).1]
  obtain ⟨hs1, hsζ⟩ := hnz X hX_nz lam hlam
  obtain ⟨havoid, hint, hR_bd, _⟩ := hcont_bd X hX_R lam hlam
  obtain ⟨hpole_bd, htriv⟩ := hpole_triv X hX_p lam hlam c
  have hns_eq :
      {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c} =
        {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀} := by
    ext ρ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hre : (ρ - s).re = -(lam.re / Y) := by
        simp [Complex.sub_re, h1.re_eq_half_of_RH hRH, hs_re]
      rw [hre]
      exact ⟨h1, h2, by linarith [(abs_lt.mp hlam_div_lt_d).2],
        by linarith [(abs_lt.mp hlam_div_lt_c).1]⟩
  have hns_norm : ‖nonSelectedZeroSum ρ₀ X α c d s‖ ≤ C_z * Real.exp (-c_K * Y) := by
    let S_ns : Set ℂ :=
      {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀ ∧ -d < (ρ - s).re ∧ (ρ - s).re < c}
    have hsum_ns : Summable (fun ρ : ℂ ↦ Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) :=
      summable_norm_nonSelectedZeroTerm ρ₀ hX1 hα hsζ c d
    have hpt_eq : (fun ρ : ℂ ↦ ‖Set.indicator S_ns (zeroTerm X α s) ρ‖) =
        (fun ρ : ℂ ↦ Set.indicator S_ns (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ) := by
      ext ρ
      by_cases h : ρ ∈ S_ns
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
    have htsum : ‖nonSelectedZeroSum ρ₀ X α c d s‖ ≤
        ∑' ρ : ℂ, Set.indicator {ρ : ℂ | IsNontrivialZero ρ ∧ ρ ≠ ρ₀}
          (fun ρ ↦ ‖zeroTerm X α s ρ‖) ρ := by
      rw [nonSelectedZeroSum_def, ← hns_eq]
      have h := norm_tsum_le_tsum_norm (f := fun ρ ↦ Set.indicator S_ns (zeroTerm X α s) ρ)
        (by rwa [hpt_eq])
      rwa [hpt_eq] at h
    have hexp_le : Real.exp (-c_z * Y) ≤ Real.exp (-c_K * Y) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hY_pos.le)
    exact (htsum.trans (hzero_bd X hX_z lam hlam).2).trans
      (mul_le_mul_of_nonneg_left hexp_le hCz_pos.le)
  have hpole_exp : ‖poleContribution X α c d s‖ ≤ C_p * Real.exp (-c_K * Y) := by
    have hexp_le : Real.exp (-c_p * Y) ≤ Real.exp (-c_K * Y) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg
        (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) hY_pos.le)
    exact hpole_bd.trans (mul_le_mul_of_nonneg_left hexp_le hCp_pos.le)
  have hR_exp : ‖verticalLineIntegral (-d) (defectIntegrand X α s)‖ ≤
      C_R * Real.exp (-c_K * Y) := by
    have hexp_le : Real.exp (-c_R * Y) ≤ Real.exp (-c_K * Y) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg
        (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hY_pos.le)
    exact hR_bd.trans (mul_le_mul_of_nonneg_left hexp_le hCR_pos.le)
  rw [explicit_nonlocal_remainder_of_verticalIntegrable hX1 hα hs1 hsζ hc_max hd_pos havoid hint
    hρ₀ hlo hhi, htriv, Complex.zero_re, mul_zero, add_zero]
  have hfactor :
      (s.re - 1 / 2) * (nonSelectedZeroSum ρ₀ X α c d s).re +
          (s.re - 1 / 2) * (poleContribution X α c d s).re +
          (s.re - 1 / 2) * (verticalLineIntegral (-d) (defectIntegrand X α s)).re =
        (s.re - 1 / 2) *
          ((nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
            (verticalLineIntegral (-d) (defectIntegrand X α s)).re) := by
    ring
  rw [hfactor, abs_mul]
  have hsum_re :
      |(nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
          (verticalLineIntegral (-d) (defectIntegrand X α s)).re| ≤
        (C_z + C_p + C_R) * Real.exp (-c_K * Y) := by
    have h1 := (Complex.abs_re_le_norm (nonSelectedZeroSum ρ₀ X α c d s)).trans hns_norm
    have h2 := (Complex.abs_re_le_norm (poleContribution X α c d s)).trans hpole_exp
    have h3 :=
      (Complex.abs_re_le_norm (verticalLineIntegral (-d) (defectIntegrand X α s))).trans hR_exp
    have htri1 := abs_add_le
      ((nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re)
      (verticalLineIntegral (-d) (defectIntegrand X α s)).re
    have htri2 := abs_add_le (nonSelectedZeroSum ρ₀ X α c d s).re (poleContribution X α c d s).re
    linarith
  calc |s.re - 1 / 2| *
        |(nonSelectedZeroSum ρ₀ X α c d s).re + (poleContribution X α c d s).re +
          (verticalLineIntegral (-d) (defectIntegrand X α s)).re|
      ≤ R * ((C_z + C_p + C_R) * Real.exp (-c_K * Y)) :=
        mul_le_mul hs_shift_le hsum_re (abs_nonneg _) hRpos.le
    _ = R * (C_z + C_p + C_R) * Real.exp (-c_K * Y) := by ring

/-- **RH-conditional full local profile**: assuming `RiemannHypothesis`, for a fixed simple
non-trivial zero $\rho_0$, compact $K \subset \mathbb{C} \setminus \{0\}$, $\alpha > 0$
satisfying $\frac{1}{2} + \alpha^2(\frac{1}{4} - \mathrm{Im}(\rho_0)^2) < 0$, and $c > \frac{1}{2}$,
$0 < d < \min(\frac{1}{2}, \frac{1}{\alpha^2})$,
$$\left|\Delta_{X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  - \left(-a\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right)\right)\right|
  \le C \left(\frac{1}{\log X} + e^{-c_K \log X}\right)$$
uniformly for $\lambda \in K$. -/
theorem rh_full_local_profile (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d : ℝ} (hα : 0 < α)
    (hpole_cond : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0)
    (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_half : d < 1 / 2) (hd_inv : d < 1 / α ^ 2) :
    ∃ C > 0, ∃ c_K > 0, ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| ≤
        C * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := by
  have hρ₀_re : ρ₀.re = 1 / 2 := ((isSimpleNontrivialZero_iff ρ₀).mp hρ₀).1.re_eq_half_of_RH hRH
  obtain ⟨C₁, hC₁, Y₁, hY₁, hloc⟩ := singleZeroLocal_critical_asymp hK hK0 α hρ₀_re
  obtain ⟨C₂, hC₂, c_K, hcK, Y₂, hY₂, hrem⟩ :=
    rh_full_remainder_bound hRH hρ₀ hK hK0 hα hpole_cond hc hd_pos hd_half hd_inv
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), c_K, hcK, max Y₁ Y₂,
    lt_of_lt_of_le hY₁ (le_max_left _ _), fun X hX lam hlam ↦ ?_⟩
  have hX₁ : Real.exp Y₁ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  have hX₂ : Real.exp Y₂ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_right _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh (lt_of_lt_of_le hY₁ (le_max_left _ _)) hX
  have hY_pos : 0 < Real.log X := lt_of_lt_of_le (lt_of_lt_of_le hY₁ (le_max_left _ _)) hlog_ge
  rw [primeForceDefect_eq_local_add_remainder ρ₀,
    show singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) +
        nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam =
      (singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam) +
        nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) by ring]
  calc |(singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam) +
          nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))|
      ≤ |singleZeroLocal ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| +
          |nonlocalRemainder ρ₀ X α (ρ₀ + lam / (Real.log X : ℂ))| := abs_add_le _ _
    _ ≤ C₁ / Real.log X + C₂ * Real.exp (-c_K * Real.log X) :=
        add_le_add (hloc X hX₁ lam hlam) (hrem X hX₂ lam hlam)
    _ ≤ max C₁ C₂ * (1 / Real.log X) + max C₁ C₂ * Real.exp (-c_K * Real.log X) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
        rw [show C₁ / Real.log X = C₁ * (1 / Real.log X) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C₁ C₂ * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := by ring

/-- **RH-conditional full local profile in $X^{-c_K}$ form**:
$$\left|\Delta_{X,\alpha}\!\left(\rho_0 + \frac{\lambda}{\log X}\right)
  - \left(-a\,\mathrm{Re}\!\left(\frac{e^{-\lambda}}{\lambda}\right)\right)\right|
  \le C \left(\frac{1}{\log X} + X^{-c_K}\right)$$
uniformly for $\lambda \in K$. -/
theorem rh_full_local_profile_rpow (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α c d : ℝ} (hα : 0 < α)
    (hpole_cond : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0)
    (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_half : d < 1 / 2) (hd_inv : d < 1 / α ^ 2) :
    ∃ C > 0, ∃ c_K : ℝ, 0 < c_K ∧ ∃ Y₀ > 0, ∀ X : ℝ, Real.exp Y₀ ≤ X → ∀ lam ∈ K,
      |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| ≤
        C * (1 / Real.log X + X ^ (-c_K)) := by
  obtain ⟨C, hC, c_K, hcK, Y₀, hY₀, hbd⟩ :=
    rh_full_local_profile hRH hρ₀ hK hK0 hα hpole_cond hc hd_pos hd_half hd_inv
  refine ⟨C, hC, c_K, hcK, Y₀, hY₀, fun X hX lam hlam ↦ ?_⟩
  obtain ⟨_, hXpos, _⟩ := exp_le_props_rh hY₀ hX
  have hrpow : X ^ (-c_K) = Real.exp (-c_K * Real.log X) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm]
  rw [hrpow]
  exact hbd X hX lam hlam

/-- Uniform convergence of the full prime-force defect $\Delta_{X,\alpha}(\rho_0 + \lambda /
\log X)$ to `criticalLineProfile` on compact subsets $K \subset \mathbb{C} \setminus \{0\}$ under
`RiemannHypothesis` and the pole-damping condition. -/
theorem tendstoUniformlyOn_primeForceDefect_of_RH (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {α : ℝ} (hα : 0 < α)
    (hpole_cond : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0) :
    TendstoUniformlyOn
      (fun X lam ↦ primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)))
      criticalLineProfile atTop K := by
  set d : ℝ := min (1 / 4) (1 / (2 * α ^ 2))
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_half : d < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd_inv : d < 1 / α ^ 2 := by
    have hle : d ≤ 1 / (2 * α ^ 2) := min_le_right _ _
    have hlt : 1 / (2 * α ^ 2) < 1 / α ^ 2 := by
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
      rw [div_lt_div_iff₀ (by positivity) hα2]
      linarith
    exact lt_of_le_of_lt hle hlt
  obtain ⟨C, hC, c_K, hcK, Y₀, hY₀, hbd⟩ := rh_full_local_profile hRH hρ₀ hK hK0 hα hpole_cond
    (c := 1) (by norm_num) hd_pos hd_half hd_inv
  set C' : ℝ := C * (1 + 1 / c_K)
  have hC' : 0 < C' := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [eventually_atTop]
  have hM_pos : 0 < max Y₀ (C' / ε + 1) := lt_of_lt_of_le hY₀ (le_max_left _ _)
  refine ⟨Real.exp (max Y₀ (C' / ε + 1)), fun X hX lam hlam ↦ ?_⟩
  have hY₀_le : Real.exp Y₀ ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
  obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh hM_pos hX
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le hM_pos hlog_ge
  have hexp_le : Real.exp (-c_K * Real.log X) ≤ 1 / (c_K * Real.log X) := by
    rw [show -c_K * Real.log X = -(c_K * Real.log X) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (mul_pos hcK hlog_pos)
      (by linarith [Real.add_one_le_exp (c_K * Real.log X)])
  have hC'_bd : |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam| ≤
      C' / Real.log X := by
    calc |primeForceDefect X α (ρ₀ + lam / (Real.log X : ℂ)) - criticalLineProfile lam|
        ≤ C * (1 / Real.log X + Real.exp (-c_K * Real.log X)) := hbd X hY₀_le lam hlam
      _ ≤ C * (1 / Real.log X + 1 / (c_K * Real.log X)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_le) hC.le
      _ = C' / Real.log X := by dsimp only [C']; field_simp [hcK.ne', hlog_pos.ne']
  have hC_div_lt : C' / ε < Real.log X :=
    lt_of_lt_of_le (lt_add_one (C' / ε)) (le_trans (le_max_right _ _) hlog_ge)
  have hdiv_lt : C' / Real.log X < ε := by
    rw [div_lt_iff₀ hlog_pos]
    linarith [(div_lt_iff₀ hε).mp hC_div_lt]
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt hC'_bd hdiv_lt

/-- Bridge from `RiemannHypothesis` to conditional localization: assuming `RiemannHypothesis`,
the pole-damping condition $\frac{1}{2} + \alpha^2(\frac{1}{4} - \gamma_0^2) < 0$
($\gamma_0 > 0$), and $c > \frac{1}{2}$, $0 < d < \min(\frac{1}{2}, \frac{1}{\alpha^2})$
automatically supply all four hypotheses (i)–(iv) of `full_remainder_localization`. -/
theorem rh_implies_conditional_localization_hypotheses (hRH : RiemannHypothesis) {ρ₀ : ℂ}
    (hρ₀ : IsSimpleNontrivialZero ρ₀) (hγ₀ : 0 < ρ₀.im)
    {K : Set ℂ} (hK : IsCompact K) {α c d : ℝ}
    (hα : 0 < α) (hpole_cond : 1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0)
    (hc : 1 / 2 < c) (hd_pos : 0 < d) (hd_half : d < 1 / 2) (hd_inv : d < 1 / α ^ 2) :
    (∃ M κ : ℝ, largeHeightThreshold α ≤ M ∧ 0 < κ ∧
      ∃ Y_d > 0, ∀ X : ℝ, Real.exp Y_d ≤ X → ∀ lam ∈ K, ∀ ρ' : ℂ,
        IsNontrivialZero ρ' → ρ' ≠ ρ₀ → |ρ'.im - ρ₀.im| ≤ M →
        -d < (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re →
        (ρ' - (ρ₀ + lam / (Real.log X : ℂ))).re < c →
        gaussianDamping α ρ' ρ₀ ≤ -κ) ∧
    (∃ η_pole > 0, ∃ Y_p > 0, ∀ X : ℝ, Real.exp Y_p ≤ X → ∀ lam ∈ K,
      gaussianDamping α 1 (ρ₀ + lam / (Real.log X : ℂ)) ≤ -η_pole) ∧
    (1 / 2 < c ∧ 0 < d ∧ d < 1 / α ^ 2 ∧
      ∃ Y_t > 0, ∀ X : ℝ, Real.exp Y_t ≤ X → ∀ lam ∈ K,
        d < 2 + (ρ₀ + lam / (Real.log X : ℂ)).re) ∧
    (∃ A : ℝ, 0 < A ∧ ∃ C_ζ > 0, ∃ Y_c > 0, ∀ X : ℝ, Real.exp Y_c ≤ X → ∀ lam ∈ K, ∀ v : ℝ,
      let w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ C_ζ * (Real.log (2 + |v| + ρ₀.im)) ^ A) := by
  have hρ₀_re : ρ₀.re = 1 / 2 := ((isSimpleNontrivialZero_iff ρ₀).mp hρ₀).1.re_eq_half_of_RH hRH
  obtain ⟨R, hRpos, hR⟩ := exists_pos_norm_le_compact_rh hK
  obtain ⟨g₀, hg₀_pos, hg₀⟩ := exists_nearest_neighbor_gap_of_RH hRH hρ₀_re
  obtain ⟨η, hη_pos, Y_p, hYp_pos, hpole⟩ := pole_damping_of_sufficient hρ₀_re hK hpole_cond
  obtain ⟨C_ζ, hCζ_pos, Y_c, hYc_pos, hYc⟩ :=
    rh_shifted_line_logDeriv_bound hRH hρ₀_re hK hd_pos hd_half
  refine ⟨?_, ⟨η, hη_pos, Y_p, hYp_pos, hpole⟩, ⟨hc, hd_pos, hd_inv, ?_⟩, ?_⟩
  · refine ⟨largeHeightThreshold α, α ^ 2 * g₀ ^ 2, le_rfl, by positivity, 1, zero_lt_one,
      fun _ _ _ _ ρ' hnt hne _ _ _ ↦ ?_⟩
    have hre : ρ'.re = ρ₀.re := by rw [hnt.re_eq_half_of_RH hRH, hρ₀_re]
    rw [gaussianDamping_of_re_eq α hre]
    have hgap : g₀ ^ 2 ≤ (ρ'.im - ρ₀.im) ^ 2 := by
      have := pow_le_pow_left₀ hg₀_pos.le (hg₀ ρ' hnt hne) 2
      rwa [sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg α)]
  · refine ⟨R, hRpos, fun X hX lam hlam ↦ ?_⟩
    obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh hRpos hX
    have hY_pos : 0 < Real.log X := lt_of_lt_of_le hRpos hlog_ge
    have hs_re : (ρ₀ + lam / (Real.log X : ℂ)).re = 1 / 2 + lam.re / Real.log X := by
      simp only [Complex.add_re, Complex.div_ofReal_re, hρ₀_re]
    have hlam_re : |lam.re / Real.log X| ≤ 1 := by
      rw [abs_div, abs_of_pos hY_pos, div_le_one hY_pos]
      exact (le_trans (Complex.abs_re_le_norm lam) (hR lam hlam)).trans hlog_ge
    rw [hs_re]
    linarith [(abs_le.mp hlam_re).1]
  · set K_mul : ℝ := 2 + R
    have hKmul_ge2 : 2 ≤ K_mul := by dsimp only [K_mul]; linarith
    refine ⟨(2 : ℝ), by norm_num, C_ζ * (1 + Real.log K_mul / Real.log 2) ^ 2, ?_, max Y_c 1,
      lt_of_lt_of_le hYc_pos (le_max_left _ _), fun X hX lam hlam v ↦ ?_⟩
    · have h1 : 0 ≤ Real.log K_mul := Real.log_nonneg (by linarith)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    · have hX_c : Real.exp Y_c ≤ X := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hX
      obtain ⟨_, _, hlog_ge⟩ := exp_le_props_rh (lt_of_lt_of_le hYc_pos (le_max_left _ _)) hX
      have hY1 : 1 ≤ Real.log X := le_trans (le_max_right _ _) hlog_ge
      have hY_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hY1
      obtain ⟨hne1, hζne, hbd⟩ := hYc X hX_c lam hlam v
      refine ⟨hne1, hζne, hbd.trans ?_⟩
      set w : ℂ := (ρ₀ + lam / (Real.log X : ℂ)) + ((-d : ℂ) + (v : ℂ) * Complex.I)
      have hw_im : |w.im| ≤ ρ₀.im + R + |v| := by
        have him_eq : w.im = ρ₀.im + lam.im / Real.log X + v := by
          simp only [w, Complex.add_im, Complex.div_ofReal_im, Complex.neg_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
            zero_add, neg_zero]
          ring
        have hlam_div : |lam.im / Real.log X| ≤ R := by
          rw [abs_div, abs_of_pos hY_pos]
          exact (div_le_self (abs_nonneg _) hY1).trans
            (le_trans (Complex.abs_im_le_norm lam) (hR lam hlam))
        rw [him_eq]
        have htri := (abs_add_le (ρ₀.im + lam.im / Real.log X) v).trans
          (add_le_add (abs_add_le ρ₀.im (lam.im / Real.log X)) le_rfl)
        rw [abs_of_pos hγ₀] at htri
        linarith
      have harg_le : 3 + |w.im| ≤ K_mul * (2 + |v| + ρ₀.im) := by
        dsimp only [K_mul]
        nlinarith [abs_nonneg v]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_ge_log2 : Real.log 2 ≤ Real.log (2 + |v| + ρ₀.im) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg v])
      have hlog_le : Real.log (3 + |w.im|) ≤
          (1 + Real.log K_mul / Real.log 2) * Real.log (2 + |v| + ρ₀.im) := by
        have h1 : Real.log (3 + |w.im|) ≤ Real.log K_mul + Real.log (2 + |v| + ρ₀.im) := by
          calc Real.log (3 + |w.im|) ≤ Real.log (K_mul * (2 + |v| + ρ₀.im)) :=
                Real.log_le_log (by linarith [abs_nonneg w.im]) harg_le
            _ = Real.log K_mul + Real.log (2 + |v| + ρ₀.im) :=
                Real.log_mul (by linarith) (by linarith [abs_nonneg v])
        have h2 : Real.log K_mul ≤ (Real.log K_mul / Real.log 2) * Real.log (2 + |v| + ρ₀.im) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          exact mul_le_mul_of_nonneg_left hlog_ge_log2 (Real.log_nonneg (by linarith))
        linarith
      have hsq : (Real.log (3 + |w.im|)) ^ 2 ≤
          (1 + Real.log K_mul / Real.log 2) ^ 2 * (Real.log (2 + |v| + ρ₀.im)) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg w.im])) hlog_le 2
      calc C_ζ * (Real.log (3 + |w.im|)) ^ 2
          ≤ C_ζ * ((1 + Real.log K_mul / Real.log 2) ^ 2 *
              (Real.log (2 + |v| + ρ₀.im)) ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq hCζ_pos.le
        _ = C_ζ * (1 + Real.log K_mul / Real.log 2) ^ 2 *
              (Real.log (2 + |v| + ρ₀.im)) ^ (2 : ℝ) := by ring

/-! ### 6. Unconditional simple critical-line zero witness and joint non-vacuity -/

/-- Unconditional existence of a simple non-trivial zero of `riemannZeta` on the critical line
$\mathrm{Re}(\rho_0) = \frac{1}{2}$ with $14 < \mathrm{Im}(\rho_0) < 671$. Proved directly from
the 393 certified Hardy-$Z$ sign changes on $(14, 671)$ (`Complex.turingPts`) and the exact
multiplicity-weighted zero count `Complex.zetaZeroCount_671 : zetaZeroCount 671 = 393`, under
standard Lean axioms. -/
theorem exists_simple_criticalLine_zero_gt_fourteen :
    ∃ ρ₀ : ℂ, IsSimpleNontrivialZero ρ₀ ∧ ρ₀.re = 1 / 2 ∧ 14 < ρ₀.im ∧ ρ₀.im < 671 := by
  classical
  have hlen := Complex.turingPts_length
  let tG : Fin 394 → ℝ := fun k ↦
    ((Complex.turingPts[k.1]'(by omega)).1 : ℝ) / ((Complex.turingPts[k.1]'(by omega)).2.1 : ℝ)
  let pG : Fin 394 → Bool := fun k ↦ (Complex.turingPts[k.1]'(by omega)).2.2.2.2
  have htG_lt : ∀ k : Fin 393, tG ⟨k.1, by omega⟩ < tG ⟨k.1 + 1, by omega⟩ :=
    fun k ↦ (Complex.turingPts_step k.1 (by omega)).2.2.2.1
  have hpG_ne : ∀ k : Fin 393, pG ⟨k.1, by omega⟩ ≠ pG ⟨k.1 + 1, by omega⟩ :=
    fun k ↦ (Complex.turingPts_step k.1 (by omega)).2.2.2.2
  have htG_strict : StrictMono tG := Fin.strictMono_iff_lt_succ.mpr fun k ↦ htG_lt k
  have htG_zero : tG ⟨0, by omega⟩ = 14 := by
    have hh := Complex.turingPts_head
    simp only [tG, hh.1, hh.2]
    norm_num
  have htG_last : tG ⟨393, by omega⟩ = 671 := by
    have hl := Complex.turingPts_last
    simp only [tG, hl.1, hl.2]
    norm_num
  have hsignG : ∀ k : Fin 394,
      if pG k then 0 < Complex.hardyZ (tG k) else Complex.hardyZ (tG k) < 0 := fun k ↦
    Complex.turingPts_signs (Complex.turingPts[k.1]'(by omega)) (List.getElem_mem _)
  have hex_each : ∀ k : Fin 393, ∃ s : Complex.ZetaZeroSupport,
      (s : ℂ).re = 1 / 2 ∧
      tG ⟨k.1, by omega⟩ < (s : ℂ).im ∧
      (s : ℂ).im < tG ⟨k.1 + 1, by omega⟩ := by
    intro k
    set u : ℝ := tG ⟨k.1, by omega⟩
    set v : ℝ := tG ⟨k.1 + 1, by omega⟩
    have huv : u < v := htG_lt k
    have hu14 : 14 ≤ u := by
      have := htG_strict.monotone (show (⟨0, by omega⟩ : Fin 394) ≤ ⟨k.1, by omega⟩ from
        Fin.zero_le _)
      linarith [htG_zero]
    have hcont : ContinuousOn Complex.hardyZ (Set.Icc u v) :=
      Complex.continuousOn_hardyZ_Ioi.mono fun x hx ↦ by change (0 : ℝ) < x; linarith [hx.1]
    have hsu := hsignG ⟨k.1, by omega⟩
    have hsv := hsignG ⟨k.1 + 1, by omega⟩
    have hne := hpG_ne k
    have hzero : ∃ γ ∈ Set.Ioo u v, Complex.hardyZ γ = 0 := by
      cases hu_p : pG ⟨k.1, by omega⟩ <;> cases hv_p : pG ⟨k.1 + 1, by omega⟩
      · exact absurd (hu_p.trans hv_p.symm) hne
      · simp only [hu_p, Bool.false_eq_true, ↓reduceIte] at hsu
        simp only [hv_p, ↓reduceIte] at hsv
        obtain ⟨γ, hγ_mem, hγ0⟩ :=
          intermediate_value_Icc huv.le hcont ⟨hsu.le, hsv.le⟩
        refine ⟨γ, ⟨lt_of_le_of_ne hγ_mem.1 (fun h ↦ by subst h; linarith),
          lt_of_le_of_ne hγ_mem.2 (fun h ↦ by subst h; linarith)⟩, hγ0⟩
      · simp only [hu_p, ↓reduceIte] at hsu
        simp only [hv_p, Bool.false_eq_true, ↓reduceIte] at hsv
        obtain ⟨γ, hγ_mem, hγ0⟩ :=
          intermediate_value_Icc' huv.le hcont ⟨hsv.le, hsu.le⟩
        refine ⟨γ, ⟨lt_of_le_of_ne hγ_mem.1 (fun h ↦ by subst h; linarith),
          lt_of_le_of_ne hγ_mem.2 (fun h ↦ by subst h; linarith)⟩, hγ0⟩
      · exact absurd (hu_p.trans hv_p.symm) hne
    obtain ⟨γ, hγ_ioo, hγ0⟩ := hzero
    have hγ_pos : 0 < γ := by linarith [hγ_ioo.1]
    have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 :=
      (Complex.hardyZ_eq_zero_iff hγ_pos).mp hγ0
    let s : Complex.ZetaZeroSupport :=
      ⟨(1 / 2 : ℂ) + (γ : ℂ) * Complex.I,
        (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr hξ0⟩
    refine ⟨s, ?_, ?_, ?_⟩
    · simp [s]
    · simpa [s] using hγ_ioo.1
    · simpa [s] using hγ_ioo.2
  choose supp hsupp_re hsupp_lo hsupp_hi using hex_each
  let idx : Fin 393 → Complex.ZetaZeroIdx := fun k ↦
    ⟨supp k, ⟨0, Complex.zetaZeroMult_pos (supp k)⟩⟩
  have hidx_im : ∀ k : Fin 393,
      14 < (Complex.zetaZeroVal (idx k)).im ∧ (Complex.zetaZeroVal (idx k)).im < 671 := by
    intro k
    have h1 : 14 ≤ tG ⟨k.1, by omega⟩ := by
      have := htG_strict.monotone (show (⟨0, by omega⟩ : Fin 394) ≤ ⟨k.1, by omega⟩ from
        Fin.zero_le _)
      linarith [htG_zero]
    have h2 : tG ⟨k.1 + 1, by omega⟩ ≤ 671 := by
      have := htG_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin 394) ≤ ⟨393, by omega⟩ by
        simp [Fin.le_def])
      linarith [htG_last]
    have hval : Complex.zetaZeroVal (idx k) = (supp k : ℂ) := Complex.zetaZeroVal_def (idx k)
    rw [hval]
    exact ⟨by linarith [hsupp_lo k], by linarith [hsupp_hi k]⟩
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ heq
    by_contra hne
    have hval := congrArg (fun i ↦ (Complex.zetaZeroVal i).im) heq
    simp only [idx, Complex.zetaZeroVal_def] at hval
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : tG ⟨k₁.1 + 1, by omega⟩ ≤ tG ⟨k₂.1, by omega⟩ :=
        htG_strict.monotone (show (⟨k₁.1 + 1, by omega⟩ : Fin 394) ≤ ⟨k₂.1, by omega⟩ from hlt)
      linarith [hsupp_hi k₁, hsupp_lo k₂]
    · have hmono : tG ⟨k₂.1 + 1, by omega⟩ ≤ tG ⟨k₁.1, by omega⟩ :=
        htG_strict.monotone (show (⟨k₂.1 + 1, by omega⟩ : Fin 394) ≤ ⟨k₁.1, by omega⟩ from hgt)
      linarith [hsupp_hi k₂, hsupp_lo k₁]
  let F : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset
  have hsub : Finset.univ.image idx ⊆ F := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    simp only [F, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨by linarith [(hidx_im k).1], (hidx_im k).2⟩
  have hcard_img : (Finset.univ.image idx).card = 393 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  have hcard_F : F.card = 393 := by
    rw [← Complex.zetaZeroCount_eq_card, Complex.zetaZeroCount_671]
  have hfeq : Finset.univ.image idx = F := Finset.eq_of_subset_of_card_le hsub (by omega)
  let s₀ : Complex.ZetaZeroSupport := supp ⟨0, by omega⟩
  have hmult1 : Complex.zetaZeroMult s₀ = 1 := by
    have hpos := Complex.zetaZeroMult_pos s₀
    by_contra hne1
    have hge2 : 1 < Complex.zetaZeroMult s₀ := by omega
    let i₁ : Complex.ZetaZeroIdx := ⟨s₀, ⟨1, hge2⟩⟩
    have hi₁_F : i₁ ∈ F := by
      simp only [F, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
      have hval : Complex.zetaZeroVal i₁ = (s₀ : ℂ) := Complex.zetaZeroVal_def i₁
      have him0 := hidx_im ⟨0, by omega⟩
      have hval0 : Complex.zetaZeroVal (idx ⟨0, by omega⟩) = (s₀ : ℂ) :=
        Complex.zetaZeroVal_def _
      rw [hval, ← hval0]
      exact ⟨by linarith [him0.1], him0.2⟩
    rw [← hfeq, Finset.mem_image] at hi₁_F
    obtain ⟨k, _, hk⟩ := hi₁_F
    have hfin_eq : (idx k).2.1 = i₁.2.1 := by
      have := congrArg (fun j : Complex.ZetaZeroIdx ↦ j.2.1) hk
      exact this
    simp [idx, i₁] at hfin_eq
  refine ⟨(s₀ : ℂ), ?_, hsupp_re ⟨0, by omega⟩, ?_⟩
  · rw [isSimpleNontrivialZero_iff, zeroMult_eq_zetaZeroMult s₀]
    refine ⟨(isNontrivialZero_iff_exists_zetaZeroIdx _).mpr
      ⟨idx ⟨0, by omega⟩, Complex.zetaZeroVal_def _⟩, hmult1⟩
  · have him0 := hidx_im ⟨0, by omega⟩
    have hval0 : Complex.zetaZeroVal (idx ⟨0, by omega⟩) = (s₀ : ℂ) := Complex.zetaZeroVal_def _
    rw [hval0] at him0
    exact him0

/-- Joint non-vacuity witness for the main theorems: unconditionally constructs a genuine simple
critical-line zero $\rho_0$ of `riemannZeta`, a nonempty compact set
$K \subset \mathbb{C} \setminus \{0\}$, and explicit parameters $\alpha = 1$, $c = 1$,
$d = \frac{1}{4}$ satisfying all side conditions of `rh_full_local_profile` (and, under RH,
all hypotheses of `full_remainder_localization`). -/
theorem exists_rh_local_profile_witness :
    ∃ (ρ₀ : ℂ) (K : Set ℂ) (α c d : ℝ),
      IsSimpleNontrivialZero ρ₀ ∧
      ρ₀.re = 1 / 2 ∧
      0 < ρ₀.im ∧
      IsCompact K ∧
      (0 : ℂ) ∉ K ∧
      K.Nonempty ∧
      0 < α ∧
      1 / 2 + α ^ 2 * (1 / 4 - ρ₀.im ^ 2) < 0 ∧
      1 / 2 < c ∧
      0 < d ∧
      d < 1 / 2 ∧
      d < 1 / α ^ 2 := by
  obtain ⟨ρ₀, hsimple, hre, h14, _⟩ := exists_simple_criticalLine_zero_gt_fourteen
  refine ⟨ρ₀, {(1 : ℂ)}, 1, 1, 1 / 4, hsimple, hre, by linarith, isCompact_singleton, ?_,
    Set.singleton_nonempty 1, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp
  · exact sufficient_pole_damping_of_one_le le_rfl (by nlinarith)

end Papers.arxiv_2607_04316
