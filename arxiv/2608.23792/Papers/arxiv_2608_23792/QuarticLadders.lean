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

public import Papers.arxiv_2608_23792.CubeRootCollapse

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Totally Real Quartic Dilogarithm Ladders over $\mathbb{Q}(\sqrt{33})$

This module formalizes the upper-half-plane boundary limit and the analytic derivation of both
totally real $D_4$ quartic dilogarithm ladders over $\mathbb{Q}(\sqrt{33})$ in Lean under standard
Lean axioms (building on the cube-root collapse and conjugate-pair evaluations in
`CubeRootCollapse`):
* the upper-half-plane boundary limit $u + i 0^+$ of the smooth recombination identity
  `blockM_add_recombLogJC_add_recombLogHD_eq_blockK` for $u > 2 / \sqrt{3}$;
* the logarithmic quadratic collapse using principal complex logarithms and the cubic phase
  identity for $\rho^4 \pm \rho^3 - 6\rho^2 \pm \rho + 1 = 0$;
* both $\mathbb{Q}(\sqrt{33})$ quartic ladders for `ladderRadiusRho1` and `ladderRadiusRho2` in
  `TauCeti.Polylog.polylog 2`, `MultipleZeta.polylog 2`, and `Real.rogersDilog` forms.

## Main declarations

* `Papers.arxiv_2608_23792.supercritical_block_limit`,
  `Papers.arxiv_2608_23792.ladder_identity_rho1`,
  `Papers.arxiv_2608_23792.ladder_identity_rho1_real`,
  `Papers.arxiv_2608_23792.ladder_identity_rho1_rogersDilog`,
  `Papers.arxiv_2608_23792.ladder_identity_rho2`,
  `Papers.arxiv_2608_23792.ladder_identity_rho2_real`,
  `Papers.arxiv_2608_23792.ladder_identity_rho2_rogersDilog`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
, Subsection 8.3 (lines 1012--1087): Displays `\eqref{eq:ladquartic}`,
`\eqref{eq:rho1}`, `\eqref{eq:ladder1}`, `\eqref{eq:rho2}`, and `\eqref{eq:ladder2}` (building on
Subsection 8.2 and the conjugate-pair collapse in `CubeRootCollapse`).

## Formalization notes

See `CubeRootCollapse` for the radius-sign note on Lemma
(`cube_radius_sign_counterexample`); Subsection 8.3 uses the corrected sign
$\rho_1 = -2(u_1^2 - 2) / (-(u_1 + 1)u_1) > 0$, so both $\mathbb{Q}(\sqrt{33})$ ladders hold
verbatim.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter Set TauCeti.Polylog
open scoped Real Topology

/-! ### Upper-Half-Plane Limit of the Seven-Block Recombination -/

/-- Upper-half-plane boundary limit $u + i0^+$ of the recombined seven-block identity
`blockM_add_recombLogJC_add_recombLogHD_eq_blockK` for every supercritical real parameter
$u > 2 / \sqrt{3}$, with limiting radical $r_0 = -i\sqrt{3u^2 - 4}$ and lower-half-plane boundary
determination $\log\bigl(\frac{1 - (u + i0^+)}{2}\bigr) = \log\bigl(\frac{u - 1}{2}\bigr) -
\pi i$. -/
theorem supercritical_block_limit {u : ℝ} (hu : 2 / Real.sqrt 3 < u) :
    let R₀ : ℝ := Real.sqrt (3 * u ^ 2 - 4); let r₀ : ℂ := -Complex.I * ((R₀ : ℝ) : ℂ)
    let U : ℂ := (u : ℂ)
    let l₁ : ℂ := ((Real.log ((u - 1) / 2) : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I
    let l₂ : ℂ := ((Real.log ((u + 1) / 2) : ℝ) : ℂ)
    (-polylog 2 ((r₀ - U + 2) / 4) - polylog 2 ((-r₀ - U + 2) / 4)) +
        ((1 / 4 : ℂ) * Complex.log ((r₀ + U + 2) / 4) ^ 2 -
          (1 / 4 : ℂ) * Complex.log ((r₀ + U - 2) / 4) ^ 2 -
          (1 / 2 : ℂ) * Complex.log ((r₀ + U + 2) / 4) * Complex.log ((r₀ + U - 2) / 4) +
          (1 / 4 : ℂ) * Complex.log ((-r₀ + U + 2) / 4) ^ 2 -
          (1 / 4 : ℂ) * Complex.log ((-r₀ + U - 2) / 4) ^ 2 -
          (1 / 2 : ℂ) * Complex.log ((-r₀ + U + 2) / 4) * Complex.log ((-r₀ + U - 2) / 4) -
          (Real.pi ^ 2 / 3 : ℂ)) +
        (polylog 2 ((1 - U) / 2) +
          (1 / 4 : ℂ) * l₁ ^ 2 - (1 / 4 : ℂ) * l₂ ^ 2 + (1 / 2 : ℂ) * l₁ * l₂ +
          ((Real.pi : ℂ) * Complex.I / 2) * (l₁ + l₂) - (Real.pi ^ 2 / 12 : ℂ)) =
      (1 / 2 : ℂ) * polylog 2 (2 / (-r₀ + U)) - (1 / 2 : ℂ) * polylog 2 (2 / (r₀ - U)) -
        (1 / 2 : ℂ) * polylog 2 (-2 / (r₀ + U)) + (1 / 2 : ℂ) * polylog 2 (2 / (r₀ + U)) +
        (1 / 2 : ℂ) * polylog 2 (-1 / U) - (1 / 2 : ℂ) * polylog 2 (1 / U) := by
  intro R₀ r₀ U l₁ l₂
  obtain ⟨hu_pos, hu_gt1, hdisc_pos⟩ := supercritical_bounds hu
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hdisc_pos
  let z : ℝ → ℂ := fun ε ↦ U + Complex.I * (ε : ℂ)
  let tc (c : ℂ) : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 U) := by
    have hc : Continuous z := by dsimp [z]; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr_lim := tendsto_radR_of_two_div_sqrt_three_lt hu
  have hr₀_im : r₀.im = -R₀ := by simp [r₀]
  have hU_im : U.im = 0 := by simp [U]
  have hm1 := tendsto_polylog_two_of_slit (((hr_lim.sub hz_lim).add (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have hm2 := tendsto_polylog_two_of_slit (((hr_lim.neg.sub hz_lim).add (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have tM : Tendsto (fun ε : ℝ ↦ blockM (z ε)) (𝓝[>] 0)
      (𝓝 (-polylog 2 ((r₀ - U + 2) / 4) - polylog 2 ((-r₀ - U + 2) / 4))) := by
    rw [funext fun ε ↦ blockM_def (z ε)]; exact hm1.neg.sub hm2
  have hl_wp := tendsto_clog_of_slit (((hr_lim.add hz_lim).add (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have hl_nwm := tendsto_clog_of_slit (((hr_lim.add hz_lim).sub (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have hl_vp := tendsto_clog_of_slit (((hr_lim.neg.add hz_lim).add (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have hl_nvm := tendsto_clog_of_slit (((hr_lim.neg.add hz_lim).sub (tc 2)).div_const 4)
    (Or.inr (by simp [Complex.div_ofNat_im, hU_im]; linarith))
  have tJC : Tendsto (fun ε : ℝ ↦ recombLogJC (z ε)) (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℂ) * Complex.log ((r₀ + U + 2) / 4) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((r₀ + U - 2) / 4) ^ 2 -
        (1 / 2 : ℂ) * Complex.log ((r₀ + U + 2) / 4) * Complex.log ((r₀ + U - 2) / 4) +
        (1 / 4 : ℂ) * Complex.log ((-r₀ + U + 2) / 4) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((-r₀ + U - 2) / 4) ^ 2 -
        (1 / 2 : ℂ) * Complex.log ((-r₀ + U + 2) / 4) * Complex.log ((-r₀ + U - 2) / 4) -
        (Real.pi ^ 2 / 3 : ℂ))) := by
    rw [funext fun ε ↦ recombLogJC_def (z ε)]
    exact (((((((hl_wp.pow 2).const_mul (1 / 4 : ℂ)).sub
      ((hl_nwm.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hl_wp.const_mul (1 / 2 : ℂ)).mul hl_nwm)).add
      ((hl_vp.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hl_nvm.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hl_vp.const_mul (1 / 2 : ℂ)).mul hl_nvm)).sub (tc (Real.pi ^ 2 / 3))
  have hd_li := tendsto_polylog_two_of_slit (((tc 1).sub hz_lim).div_const 2)
    (Or.inl (by
      rw [show 1 - (1 - U) / 2 = (((u + 1) / 2 : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
        Complex.ofReal_re]; linarith))
  have hl1 : Tendsto (fun ε : ℝ ↦ Complex.log ((1 - z ε) / 2)) (𝓝[>] 0) (𝓝 l₁) := by
    have hpos : Tendsto (fun ε : ℝ ↦ Complex.log ((z ε - 1) / 2)) (𝓝[>] 0)
        (𝓝 ((Real.log ((u - 1) / 2) : ℝ) : ℂ)) := by
      have h := tendsto_clog_of_slit ((hz_lim.sub (tc 1)).div_const 2)
        (Or.inl (by
          rw [show (U - 1) / 2 = (((u - 1) / 2 : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
            Complex.ofReal_re]; linarith))
      rwa [show (U - 1) / 2 = (((u - 1) / 2 : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
        ← Complex.ofReal_log (by linarith)] at h
    refine (hpos.sub (tc ((Real.pi : ℂ) * Complex.I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    rw [show (1 - z ε) / 2 = -((z ε - 1) / 2) by ring,
      log_neg_of_im_pos (by simp [z, U, Complex.div_ofNat_im]; linarith)]
  have hl2 : Tendsto (fun ε : ℝ ↦ Complex.log ((z ε + 1) / 2)) (𝓝[>] 0) (𝓝 l₂) := by
    have h := tendsto_clog_of_slit ((hz_lim.add (tc 1)).div_const 2)
      (Or.inl (by
        rw [show (U + 1) / 2 = (((u + 1) / 2 : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
          Complex.ofReal_re]; linarith))
    rwa [show (U + 1) / 2 = (((u + 1) / 2 : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
      ← Complex.ofReal_log (by linarith)] at h
  have tHD : Tendsto (fun ε : ℝ ↦ recombLogHD (z ε)) (𝓝[>] 0)
      (𝓝 (polylog 2 ((1 - U) / 2) + (1 / 4 : ℂ) * l₁ ^ 2 - (1 / 4 : ℂ) * l₂ ^ 2 +
        (1 / 2 : ℂ) * l₁ * l₂ + ((Real.pi : ℂ) * Complex.I / 2) * (l₁ + l₂) -
        (Real.pi ^ 2 / 12 : ℂ))) := by
    rw [funext fun ε ↦ recombLogHD_def (z ε)]
    exact (((((hd_li.add ((hl1.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hl2.pow 2).const_mul (1 / 4 : ℂ))).add
      ((hl1.const_mul (1 / 2 : ℂ)).mul hl2)).add
      ((hl1.add hl2).const_mul ((Real.pi : ℂ) * Complex.I / 2))).sub (tc (Real.pi ^ 2 / 12)))
  have hnru_ne : -r₀ + U ≠ 0 := fun h ↦
    hR₀_pos.ne' (by simpa [hr₀_im, hU_im] using congrArg Complex.im h)
  have hrsu_ne : r₀ - U ≠ 0 := fun h ↦ hnru_ne (by linear_combination -h)
  have hrpu_ne : r₀ + U ≠ 0 := fun h ↦
    hR₀_pos.ne' (by simpa [hr₀_im, hU_im] using congrArg Complex.im (neg_eq_zero.mpr h))
  have hU_ne : U ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hk_im1 : (2 / (-r₀ + U)).im ≠ 0 := by
    rw [Complex.div_im, ← sub_div, show (2 : ℂ).im * (-r₀ + U).re - (2 : ℂ).re * (-r₀ + U).im =
      -2 * R₀ by simp [hr₀_im, hU_im]]
    exact div_ne_zero (mul_ne_zero (by norm_num) hR₀_pos.ne') (Complex.normSq_pos.mpr hnru_ne).ne'
  have hk_im2 : (2 / (r₀ + U)).im ≠ 0 := by
    rw [Complex.div_im, ← sub_div, show (2 : ℂ).im * (r₀ + U).re - (2 : ℂ).re * (r₀ + U).im =
      2 * R₀ by simp [hr₀_im, hU_im]]
    exact div_ne_zero (mul_ne_zero two_ne_zero hR₀_pos.ne') (Complex.normSq_pos.mpr hrpu_ne).ne'
  have hk1 := tendsto_polylog_two_of_slit ((tc 2).div (hr_lim.neg.add hz_lim) hnru_ne)
    (Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]
                simpa [r₀, R₀] using hk_im1))
  have hk2 := tendsto_polylog_two_of_slit ((tc 2).div (hr_lim.sub hz_lim) hrsu_ne)
    (Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero,
                  show (2 : ℂ) / (-Complex.I * ((Real.sqrt (3 * u ^ 2 - 4) : ℝ) : ℂ) - U) =
                    -(2 / (-r₀ + U)) by dsimp [r₀, R₀]; rw [← div_neg]; congr 1; ring,
                  Complex.neg_im, neg_ne_zero]
                exact hk_im1))
  have hk3 := tendsto_polylog_two_of_slit ((tc (-2)).div (hr_lim.add hz_lim) hrpu_ne)
    (Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero, neg_div,
                  Complex.neg_im, neg_ne_zero]
                simpa [r₀, R₀] using hk_im2))
  have hk4 := tendsto_polylog_two_of_slit ((tc 2).div (hr_lim.add hz_lim) hrpu_ne)
    (Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]
                simpa [r₀, R₀] using hk_im2))
  have hk5 := tendsto_polylog_two_of_slit ((tc (-1)).div hz_lim hU_ne)
    (Or.inl (by
      rw [show 1 - (-1 : ℂ) / U = ((1 + 1 / u : ℝ) : ℂ) by dsimp [U]; push_cast; ring,
        Complex.ofReal_re]; positivity))
  have hk6 := tendsto_polylog_two_of_slit ((tc 1).div hz_lim hU_ne)
    (Or.inl (by
      rw [show 1 - (1 : ℂ) / U = (((u - 1) / u : ℝ) : ℂ) by
        dsimp [U]; push_cast; field_simp [hu_pos.ne'], Complex.ofReal_re]
      exact div_pos (by linarith) hu_pos))
  have tK : Tendsto (fun ε : ℝ ↦ blockK (z ε)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * polylog 2 (2 / (-r₀ + U)) - (1 / 2 : ℂ) * polylog 2 (2 / (r₀ - U)) -
        (1 / 2 : ℂ) * polylog 2 (-2 / (r₀ + U)) + (1 / 2 : ℂ) * polylog 2 (2 / (r₀ + U)) +
        (1 / 2 : ℂ) * polylog 2 (-1 / U) - (1 / 2 : ℂ) * polylog 2 (1 / U))) := by
    rw [funext fun ε ↦ blockK_def (z ε)]
    exact (((((hk1.const_mul (1 / 2 : ℂ)).sub (hk2.const_mul (1 / 2 : ℂ))).sub
      (hk3.const_mul (1 / 2 : ℂ))).add (hk4.const_mul (1 / 2 : ℂ))).add
      (hk5.const_mul (1 / 2 : ℂ))).sub (hk6.const_mul (1 / 2 : ℂ))
  refine tendsto_nhds_unique ((tM.add tJC).add tHD) (tK.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  exact (blockM_add_recombLogJC_add_recombLogHD_eq_blockK
    (mem_blockDomain_iff.mpr ⟨by simp [z, U, hε_pos], by simp [z, U, hu_pos.le]⟩)).symm

/-! ### Logarithm Collapse and the Two $\mathbb{Q}(\sqrt{33})$ Quartic Ladders -/

private lemma eq_zero_of_exp_eq_one_im {w : ℂ} (hexp : Complex.exp w = 1)
    (h1 : -2 * Real.pi < w.im) (h2 : w.im < 2 * Real.pi) : w = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : w.im = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using
      congrArg Complex.im hn
  have hn0 : n = 0 := by
    have hlt : n < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos, him, h2] : (n : ℝ) < 1)
    have hgt : -1 < n := by
      exact_mod_cast (by nlinarith [Real.pi_pos, him, h1] : (-1 : ℝ) < (n : ℝ))
    omega
  subst hn0; simpa using hn

private lemma log_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb.ne' (by simp [h])
  have ha_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hb_arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  exact Complex.log_mul ha0 hb0 ⟨by linarith, by linarith⟩

private lemma log_mul_of_im_neg_neg {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0)
    (hab : (a * b).im < 0) : Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ ha.ne (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb.ne (by simp [h])
  have hw : Complex.log (a * b) - Complex.log a - Complex.log b = 0 :=
    eq_zero_of_exp_eq_one_im
      (by rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (mul_ne_zero ha0 hb0),
            Complex.exp_log ha0, Complex.exp_log hb0, div_div, div_self (mul_ne_zero ha0 hb0)])
      (by simp only [Complex.sub_im, Complex.log_im]
          linarith [Complex.neg_pi_lt_arg (a * b), Complex.arg_neg_iff.mpr ha,
            Complex.arg_neg_iff.mpr hb, Real.pi_pos])
      (by simp only [Complex.sub_im, Complex.log_im]
          linarith [Complex.arg_neg_iff.mpr hab, Complex.neg_pi_lt_arg a, Complex.neg_pi_lt_arg b])
  linear_combination hw

private lemma log_mul_of_im_pos_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (hab : 0 < (a * b).im) : Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb.ne' (by simp [h])
  have ha_lt : a.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi a) fun h ↦ ha.ne' (Complex.arg_eq_pi_iff.mp h).2
  have hb_lt : b.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi b) fun h ↦ hb.ne' (Complex.arg_eq_pi_iff.mp h).2
  have hw : Complex.log (a * b) - Complex.log a - Complex.log b = 0 :=
    eq_zero_of_exp_eq_one_im
      (by rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (mul_ne_zero ha0 hb0),
            Complex.exp_log ha0, Complex.exp_log hb0, div_div, div_self (mul_ne_zero ha0 hb0)])
      (by simp only [Complex.sub_im, Complex.log_im]
          linarith [Complex.arg_nonneg_iff.mpr hab.le, ha_lt, hb_lt])
      (by simp only [Complex.sub_im, Complex.log_im]
          linarith [Complex.arg_le_pi (a * b), Complex.arg_nonneg_iff.mpr ha.le,
            Complex.arg_nonneg_iff.mpr hb.le, Real.pi_pos])
  linear_combination hw

private lemma two_div_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < ((2 : ℂ) / z).re := by
  have hne : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  rw [Complex.div_re, ← add_div, show (2 : ℂ).re * z.re + (2 : ℂ).im * z.im = 2 * z.re by simp]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hne)

private lemma log_one_sub_div_add_eq {q X : ℂ} (hX_q : (1 - X) / (1 + X) = q)
    (h1pX : 1 + X ≠ 0) (h1mq_re : 0 < (1 - q).re) (h1pq_re : 0 < (1 + q).re) :
    Complex.log X = Complex.log (1 - q) - Complex.log (1 + q) := by
  have h1pq_ne : 1 + q ≠ 0 := fun h ↦ h1pq_re.ne' (by simp [h])
  have hinv_re : 0 < ((1 + q)⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos h1pq_re (Complex.normSq_pos.mpr h1pq_ne)
  rw [show X = (1 - q) * (1 + q)⁻¹ by rw [← hX_q]; field_simp [h1pX, h1pq_ne]; ring,
    log_mul_of_re_pos h1mq_re hinv_re,
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (Or.inl h1pq_re))]; ring

private lemma supercritical_dilog_log_collapse {u ρ : ℝ} (hu : 2 / Real.sqrt 3 < u)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hsq_ρ : ρ ^ 2 = (u - 1) / (u + 1)) :
    let R₀ : ℝ := Real.sqrt (3 * u ^ 2 - 4); let r₀ : ℂ := -Complex.I * ((R₀ : ℝ) : ℂ)
    let U : ℂ := (u : ℂ)
    let p_pos : ℂ := (U ^ 2 + r₀ - 2) / (-(U + 1) * U)
    let p_neg : ℂ := (U ^ 2 - r₀ - 2) / (-(U + 1) * U)
    let q_pos : ℂ := (U ^ 2 + r₀ - 2) / ((U + 1) * U)
    let q_neg : ℂ := (U ^ 2 - r₀ - 2) / ((U + 1) * U)
    let L : ℂ := ((Real.log ρ : ℝ) : ℂ); let M₁ : ℂ := ((Real.log (1 - ρ ^ 2) : ℝ) : ℂ)
    let M₂ : ℂ := ((Real.log (1 + ρ ^ 2) : ℝ) : ℂ)
    let A_pos : ℂ := Complex.log q_pos; let A_neg : ℂ := Complex.log q_neg
    let B_pos : ℂ := Complex.log (1 - q_pos); let B_neg : ℂ := Complex.log (1 - q_neg)
    let C_pos : ℂ := Complex.log (1 + q_pos); let C_neg : ℂ := Complex.log (1 + q_neg)
    (0 < (1 - q_pos).re ∧ 0 < (1 - q_neg).re ∧ 0 < (1 + q_pos).re ∧ 0 < (1 + q_neg).re ∧
      0 < (1 - q_pos).im ∧ (1 - q_neg).im < 0 ∧ (1 + q_pos).im < 0 ∧ 0 < (1 + q_neg).im) ∧
    (3 / 2 : ℂ) * (polylog 2 q_pos + polylog 2 q_neg) -
        (1 / 2 : ℂ) * (polylog 2 p_pos + polylog 2 p_neg) -
        (3 / 2 : ℂ) * polylog 2 ((ρ ^ 2 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * polylog 2 ((-(ρ ^ 2) : ℝ) : ℂ) +
        ((3 / 2 : ℂ) * A_pos * B_pos - (1 / 2 : ℂ) * A_pos * C_pos +
          (3 / 2 : ℂ) * A_neg * B_neg - (1 / 2 : ℂ) * A_neg * C_neg -
          (1 / 4 : ℂ) * (A_pos ^ 2 + A_neg ^ 2) + L ^ 2 - 3 * L * M₁ + L * M₂ -
          (7 * (Real.pi : ℂ) ^ 2 / 24)) = 0 := by
  intro R₀ r₀ U p_pos p_neg q_pos q_neg L M₁ M₂ A_pos A_neg B_pos B_neg C_pos C_neg
  obtain ⟨hu_pos, hu_gt1, hdisc_pos⟩ := supercritical_bounds hu
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hdisc_pos
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1pρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have hu_eq : u = (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    have hmul := (eq_div_iff (by linarith : u + 1 ≠ 0)).mp hsq_ρ
    rw [eq_div_iff h1mρ2.ne']; linear_combination -hmul
  have hr₀_sq : r₀ ^ 2 = 4 - 3 * U ^ 2 := by
    dsimp [r₀, R₀, U]
    rw [mul_pow, neg_sq, Complex.I_sq, show (((Real.sqrt (3 * u ^ 2 - 4) : ℝ) : ℂ)) ^ 2 =
      ((3 * u ^ 2 - 4 : ℝ) : ℂ) by exact_mod_cast Real.sq_sqrt hdisc_pos.le]; push_cast; ring
  have hr₀_re : r₀.re = 0 := by simp [r₀]
  have hr₀_im : r₀.im = -R₀ := by simp [r₀]
  have hU_re : U.re = u := by simp [U]
  have hU_im : U.im = 0 := by simp [U]
  have hh_pos_ne : (U + 1) * U ≠ 0 := by
    dsimp [U]; exact mul_ne_zero (by exact_mod_cast (by linarith : u + 1 ≠ 0))
      (Complex.ofReal_ne_zero.mpr hu_pos.ne')
  let wp₀ : ℂ := (r₀ + U + 2) / 4; let vp₀ : ℂ := (-r₀ + U + 2) / 4
  let nwm₀ : ℂ := (r₀ + U - 2) / 4; let nvm₀ : ℂ := (-r₀ + U - 2) / 4
  let zM1₀ : ℂ := (r₀ - U + 2) / 4; let zM2₀ : ℂ := (-r₀ - U + 2) / 4
  let X₁ : ℂ := 2 / (-r₀ + U); let Y₂ : ℂ := 2 / (r₀ + U)
  have hwp_im : wp₀.im < 0 := by simp [wp₀, Complex.div_ofNat_im, hr₀_im, hU_im]; linarith
  have hvp_im : 0 < vp₀.im := by simp [vp₀, Complex.div_ofNat_im, hr₀_im, hU_im]; linarith
  have hnwm_im : nwm₀.im < 0 := by simp [nwm₀, Complex.div_ofNat_im, hr₀_im, hU_im]; linarith
  have hnvm_im : 0 < nvm₀.im := by simp [nvm₀, Complex.div_ofNat_im, hr₀_im, hU_im]; linarith
  have hwp_re : 0 < wp₀.re := by simp [wp₀, Complex.div_ofNat_re, hr₀_re, hU_re]; linarith
  have hvp_re : 0 < vp₀.re := by simp [vp₀, Complex.div_ofNat_re, hr₀_re, hU_re]; linarith
  have hwp_ne : wp₀ ≠ 0 := fun h ↦ hwp_im.ne (by simp [h])
  have hvp_ne : vp₀ ≠ 0 := fun h ↦ hvp_im.ne' (by simp [h])
  have hq_pos_im : q_pos.im < 0 := by
    rw [show q_pos = ((u ^ 2 - 2 : ℝ) : ℂ) / (((u + 1) * u : ℝ) : ℂ) -
        Complex.I * (((R₀ / ((u + 1) * u)) : ℝ) : ℂ) by dsimp [q_pos, U, r₀]; push_cast; ring,
      ← Complex.ofReal_div]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_lt_zero]
    exact div_pos hR₀_pos (by positivity)
  have hq_neg_im : 0 < q_neg.im := by
    rw [show q_neg = ((u ^ 2 - 2 : ℝ) : ℂ) / (((u + 1) * u : ℝ) : ℂ) +
        Complex.I * (((R₀ / ((u + 1) * u)) : ℝ) : ℂ) by dsimp [q_neg, U, r₀]; push_cast; ring,
      ← Complex.ofReal_div]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact div_pos hR₀_pos (by positivity)
  have hrel_m2 : zM2₀ / (zM2₀ - 1) = q_pos := by
    rw [show zM2₀ - 1 = -wp₀ by dsimp [zM2₀, wp₀]; ring,
      div_eq_div_iff (neg_ne_zero.mpr hwp_ne) hh_pos_ne]
    dsimp [zM2₀, wp₀, q_pos]; linear_combination hr₀_sq / 4
  have hrel_m1 : zM1₀ / (zM1₀ - 1) = q_neg := by
    rw [show zM1₀ - 1 = -vp₀ by dsimp [zM1₀, vp₀]; ring,
      div_eq_div_iff (neg_ne_zero.mpr hvp_ne) hh_pos_ne]
    dsimp [zM1₀, vp₀, q_neg]; linear_combination hr₀_sq / 4
  have h1mq_pos : 1 - q_pos = wp₀⁻¹ := by
    rw [← hrel_m2, show zM2₀ = 1 - wp₀ by dsimp [zM2₀, wp₀]; ring]; field_simp [hwp_ne]; ring
  have h1mq_neg : 1 - q_neg = vp₀⁻¹ := by
    rw [← hrel_m1, show zM1₀ = 1 - vp₀ by dsimp [zM1₀, vp₀]; ring]; field_simp [hvp_ne]; ring
  have h1mq_pos_re : 0 < (1 - q_pos).re := by
    rw [h1mq_pos, Complex.inv_re]; exact div_pos hwp_re (Complex.normSq_pos.mpr hwp_ne)
  have h1mq_neg_re : 0 < (1 - q_neg).re := by
    rw [h1mq_neg, Complex.inv_re]; exact div_pos hvp_re (Complex.normSq_pos.mpr hvp_ne)
  have h1mq_pos_im : 0 < (1 - q_pos).im := by simp [hq_pos_im]
  have h1mq_neg_im : (1 - q_neg).im < 0 := by simp [hq_neg_im]
  have hnwm_eq : nwm₀ = q_pos * wp₀ := by
    dsimp only [nwm₀, wp₀, q_pos]
    rw [div_mul_div_comm, div_eq_div_iff (by norm_num) (mul_ne_zero hh_pos_ne (by norm_num))]
    linear_combination -4 * hr₀_sq
  have hnvm_eq : nvm₀ = q_neg * vp₀ := by
    dsimp only [nvm₀, vp₀, q_neg]
    rw [div_mul_div_comm, div_eq_div_iff (by norm_num) (mul_ne_zero hh_pos_ne (by norm_num))]
    linear_combination -4 * hr₀_sq
  have hlog_wp : Complex.log wp₀ = -B_pos := by
    dsimp [B_pos]; rw [show wp₀ = (1 - q_pos)⁻¹ by rw [h1mq_pos, inv_inv],
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (Or.inr h1mq_pos_im.ne'))]
  have hlog_vp : Complex.log vp₀ = -B_neg := by
    dsimp [B_neg]; rw [show vp₀ = (1 - q_neg)⁻¹ by rw [h1mq_neg, inv_inv],
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (Or.inr h1mq_neg_im.ne))]
  have hlog_nwm : Complex.log nwm₀ = A_pos - B_pos := by
    have hmul := log_mul_of_im_neg_neg hq_pos_im hwp_im (hnwm_eq ▸ hnwm_im)
    rw [← hnwm_eq, hlog_wp] at hmul; dsimp [A_pos]; linear_combination hmul
  have hlog_nvm : Complex.log nvm₀ = A_neg - B_neg := by
    have hmul := log_mul_of_im_pos_pos hq_neg_im hvp_im (hnvm_eq ▸ hnvm_im)
    rw [← hnvm_eq, hlog_vp] at hmul; dsimp [A_neg]; linear_combination hmul
  have hrpu_ne : r₀ + U ≠ 0 := fun h ↦
    hR₀_pos.ne' (by simpa [hr₀_im, hU_im] using congrArg Complex.im (neg_eq_zero.mpr h))
  have hnru_ne : -r₀ + U ≠ 0 := fun h ↦
    hR₀_pos.ne' (by simpa [hr₀_im, hU_im] using congrArg Complex.im h)
  have hY2_re : 0 < Y₂.re := two_div_re_pos (by simp [hr₀_re, hU_re, hu_pos])
  have hX1_re : 0 < X₁.re := two_div_re_pos (by simp [hr₀_re, hU_re, hu_pos])
  have hY2_im : 0 < Y₂.im := by
    rw [show Y₂ = (2 : ℂ) / (r₀ + U) from rfl, Complex.div_im, ← sub_div,
      show (2 : ℂ).im * (r₀ + U).re - (2 : ℂ).re * (r₀ + U).im = 2 * R₀ by simp [hr₀_im, hU_im]]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hrpu_ne)
  have hX1_im : X₁.im < 0 := by
    rw [show X₁ = (2 : ℂ) / (-r₀ + U) from rfl, Complex.div_im, ← sub_div,
      show (2 : ℂ).im * (-r₀ + U).re - (2 : ℂ).re * (-r₀ + U).im = -2 * R₀ by simp [hr₀_im, hU_im]]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hnru_ne)
  have h1pY2_ne : 1 + Y₂ ≠ 0 := fun h ↦
    (by linarith [hY2_re] : (1 : ℝ) + Y₂.re ≠ 0) (by simpa using congrArg Complex.re h)
  have h1pX1_ne : 1 + X₁ ≠ 0 := fun h ↦
    (by linarith [hX1_re] : (1 : ℝ) + X₁.re ≠ 0) (by simpa using congrArg Complex.re h)
  have hY2_q : (1 - Y₂) / (1 + Y₂) = q_pos := by
    rw [show 1 - Y₂ = 4 * nwm₀ / (r₀ + U) by
        dsimp only [Y₂, nwm₀]; rw [one_sub_div hrpu_ne]; congr 1; ring,
      show 1 + Y₂ = 4 * wp₀ / (r₀ + U) by
        dsimp only [Y₂, wp₀]; rw [one_add_div hrpu_ne]; congr 1; ring, hnwm_eq]
    field_simp [hrpu_ne, hwp_ne]
  have hX1_q : (1 - X₁) / (1 + X₁) = q_neg := by
    rw [show 1 - X₁ = 4 * nvm₀ / (-r₀ + U) by
        dsimp only [X₁, nvm₀]; rw [one_sub_div hnru_ne]; congr 1; ring,
      show 1 + X₁ = 4 * vp₀ / (-r₀ + U) by
        dsimp only [X₁, vp₀]; rw [one_add_div hnru_ne]; congr 1; ring, hnvm_eq]
    field_simp [hnru_ne, hvp_ne]
  have h1pq_pos_re : 0 < (1 + q_pos).re := by
    rw [show 1 + q_pos = (2 : ℂ) / (1 + Y₂) by rw [← hY2_q]; field_simp [h1pY2_ne]; ring]
    exact two_div_re_pos (by simp; linarith)
  have h1pq_neg_re : 0 < (1 + q_neg).re := by
    rw [show 1 + q_neg = (2 : ℂ) / (1 + X₁) by rw [← hX1_q]; field_simp [h1pX1_ne]; ring]
    exact two_div_re_pos (by simp; linarith)
  have h1pq_pos_im : (1 + q_pos).im < 0 := by simp [hq_pos_im]
  have h1pq_neg_im : 0 < (1 + q_neg).im := by simp [hq_neg_im]
  refine ⟨⟨h1mq_pos_re, h1mq_neg_re, h1pq_pos_re, h1pq_neg_re,
    h1mq_pos_im, h1mq_neg_im, h1pq_pos_im, h1pq_neg_im⟩, ?_⟩
  have hlog_Y2 := log_one_sub_div_add_eq hY2_q h1pY2_ne h1mq_pos_re h1pq_pos_re
  have hlog_X1 := log_one_sub_div_add_eq hX1_q h1pX1_ne h1mq_neg_re h1pq_neg_re
  have hft1 := polylog_two_four_term (x := X₁) (Or.inr hX1_im.ne) (Or.inr (by simp [hX1_im.ne]))
  rw [show -X₁ = 2 / (r₀ - U) by dsimp [X₁]; rw [← neg_div, div_eq_div_iff hnru_ne
      (fun h ↦ hnru_ne (by linear_combination -h))]; ring,
    hX1_q, show (X₁ - 1) / (1 + X₁) = p_neg by
      rw [show (X₁ - 1) / (1 + X₁) = -((1 - X₁) / (1 + X₁)) by ring, hX1_q]
      dsimp [p_neg, q_neg]; rw [neg_mul, div_neg],
    show (1 + X₁) / (1 - X₁) = q_neg⁻¹ by rw [← hX1_q, inv_div],
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (Or.inr hq_neg_im.ne')), hlog_X1] at hft1
  have hft2 := polylog_two_four_term (x := Y₂) (Or.inr hY2_im.ne') (Or.inr (by simp [hY2_im.ne']))
  rw [show -Y₂ = -2 / (r₀ + U) by dsimp [Y₂]; ring,
    hY2_q, show (Y₂ - 1) / (1 + Y₂) = p_pos by
      rw [show (Y₂ - 1) / (1 + Y₂) = -((1 - Y₂) / (1 + Y₂)) by ring, hY2_q]
      dsimp [p_pos, q_pos]; rw [neg_mul, div_neg],
    show (1 + Y₂) / (1 - Y₂) = q_pos⁻¹ by rw [← hY2_q, inv_div],
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (Or.inr hq_pos_im.ne)), hlog_Y2] at hft2
  let x₃ : ℂ := ((ρ ^ 2 : ℝ) : ℂ)
  have hx3_slit : x₃ ∈ Complex.slitPlane := Or.inl (by dsimp [x₃]; positivity)
  have h1mx3_slit : 1 - x₃ ∈ Complex.slitPlane := Or.inl (by
    rw [show 1 - x₃ = ((1 - ρ ^ 2 : ℝ) : ℂ) by dsimp [x₃]; push_cast; ring, Complex.ofReal_re]
    exact h1mρ2)
  have hft3 := polylog_two_four_term hx3_slit h1mx3_slit
  have hx3_inv : (1 - x₃) / (1 + x₃) = 1 / U := by
    have hreal : (1 - ρ ^ 2) / (1 + ρ ^ 2) = 1 / u := by
      rw [hu_eq]; field_simp [h1mρ2.ne', h1pρ2.ne']
    rw [show (1 - x₃) / (1 + x₃) = (((1 - ρ ^ 2) / (1 + ρ ^ 2) : ℝ) : ℂ) by
      dsimp [x₃]; push_cast; rfl, hreal]; dsimp [U]; push_cast; rfl
  have hx3_neg : (x₃ - 1) / (1 + x₃) = -1 / U := by
    rw [show (x₃ - 1) / (1 + x₃) = -((1 - x₃) / (1 + x₃)) by ring, hx3_inv, neg_div]
  rw [show -x₃ = ((-(ρ ^ 2) : ℝ) : ℂ) by dsimp [x₃]; push_cast; ring, hx3_inv, hx3_neg,
    show Complex.log x₃ = 2 * L by
      dsimp [x₃, L]; rw [← Complex.ofReal_log (sq_nonneg ρ), Real.log_pow]; push_cast; ring,
    show Complex.log ((1 + x₃) / (1 - x₃)) = M₂ - M₁ by
      rw [show (1 + x₃) / (1 - x₃) = (((1 + ρ ^ 2) / (1 - ρ ^ 2) : ℝ) : ℂ) by
          dsimp [x₃]; push_cast; rfl,
        ← Complex.ofReal_log (div_nonneg h1pρ2.le h1mρ2.le), Real.log_div h1pρ2.ne' h1mρ2.ne']
      dsimp [M₁, M₂]; push_cast; ring] at hft3
  have hlan1 := polylog_two_add_polylog_two_div_sub_one (w := zM1₀)
    (by rw [show 1 - zM1₀ = vp₀ by dsimp [zM1₀, vp₀]; ring]; exact Or.inr hvp_im.ne')
  rw [hrel_m1, show 1 - zM1₀ = vp₀ by dsimp [zM1₀, vp₀]; ring, hlog_vp] at hlan1
  have hlan2 := polylog_two_add_polylog_two_div_sub_one (w := zM2₀)
    (by rw [show 1 - zM2₀ = wp₀ by dsimp [zM2₀, wp₀]; ring]; exact Or.inr hwp_im.ne)
  rw [hrel_m2, show 1 - zM2₀ = wp₀ by dsimp [zM2₀, wp₀]; ring, hlog_wp] at hlan2
  have hlan3 := polylog_two_add_polylog_two_div_sub_one (w := x₃) h1mx3_slit
  have hx3_div : x₃ / (x₃ - 1) = (1 - U) / 2 := by
    have hr : ρ ^ 2 / (ρ ^ 2 - 1) = (1 - u) / 2 := by
      have hne : ρ ^ 2 - 1 ≠ 0 := by linarith
      rw [hu_eq]; field_simp [h1mρ2.ne', hne]; ring
    rw [show x₃ / (x₃ - 1) = ((ρ ^ 2 / (ρ ^ 2 - 1) : ℝ) : ℂ) by dsimp [x₃]; push_cast; rfl, hr]
    dsimp [U]; push_cast; rfl
  rw [hx3_div, show Complex.log (1 - x₃) = M₁ by
      rw [show 1 - x₃ = ((1 - ρ ^ 2 : ℝ) : ℂ) by dsimp [x₃]; push_cast; ring,
        ← Complex.ofReal_log h1mρ2.le]] at hlan3
  have hlim := supercritical_block_limit hu
  dsimp only at hlim
  have hl1_eq : ((Real.log ((u - 1) / 2) : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I =
      2 * L - M₁ - (Real.pi : ℂ) * Complex.I := by
    rw [show (u - 1) / 2 = ρ ^ 2 / (1 - ρ ^ 2) by rw [hu_eq]; field_simp [h1mρ2.ne']; ring,
      Real.log_div (pow_ne_zero 2 hρ0.ne') h1mρ2.ne', Real.log_pow]
    dsimp [L, M₁]; push_cast; ring
  have hl2_eq : ((Real.log ((u + 1) / 2) : ℝ) : ℂ) = -M₁ := by
    rw [show (u + 1) / 2 = (1 - ρ ^ 2)⁻¹ by rw [hu_eq]; field_simp [h1mρ2.ne']; ring,
      Real.log_inv]; dsimp [M₁]; push_cast; ring
  dsimp only [wp₀, vp₀, nwm₀, nvm₀, zM1₀, zM2₀, X₁, Y₂, x₃, R₀, r₀, U, A_pos, A_neg, B_pos,
    B_neg, C_pos, C_neg] at hlog_wp hlog_vp hlog_nwm hlog_nvm hlan1 hlan2 hlan3 hft1 hft2 hft3 ⊢
  rw [hlog_wp, hlog_vp, hlog_nwm, hlog_nvm, hl1_eq, hl2_eq] at hlim
  linear_combination hlim + hlan1 + hlan2 - hlan3 +
    (1 / 2 : ℂ) * hft1 + (1 / 2 : ℂ) * hft2 - (1 / 2 : ℂ) * hft3 +
    (1 / 4 : ℂ) * (Real.pi : ℂ) ^ 2 * Complex.I_sq

private lemma supercritical_log_quad_collapse {ρ α β r_real : ℝ} {q_pos q_neg : ℂ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hα_pi : α < Real.pi)
    (hβ0 : 0 < β) (hβ_pi : β < Real.pi) (hr_pos : 0 < r_real)
    (hq_pos_exp : q_pos = (ρ : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)))
    (hq_neg_exp : q_neg = (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hre : 0 < (1 - q_pos).re ∧ 0 < (1 - q_neg).re ∧ 0 < (1 + q_pos).re ∧ 0 < (1 + q_neg).re)
    (him : 0 < (1 - q_pos).im ∧ (1 - q_neg).im < 0 ∧ (1 + q_pos).im < 0 ∧ 0 < (1 + q_neg).im)
    (hprod_m : (1 - q_pos) * (1 - q_neg) = ((2 * (1 - ρ ^ 2) ^ 2 / (1 + ρ ^ 2) : ℝ) : ℂ))
    (hprod_p : (1 + q_pos) * (1 + q_neg) = ((8 * ρ ^ 2 / (1 + ρ ^ 2) : ℝ) : ℂ))
    (hpow1 : (1 - q_pos) ^ 3 * (1 + q_neg) = ((r_real : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
    (hpow2 : (1 - q_neg) ^ 3 * (1 + q_pos) =
      ((r_real : ℝ) : ℂ) * Complex.exp (-((β : ℂ) * Complex.I))) :
    let L : ℂ := ((Real.log ρ : ℝ) : ℂ); let M₁ : ℂ := ((Real.log (1 - ρ ^ 2) : ℝ) : ℂ)
    let M₂ : ℂ := ((Real.log (1 + ρ ^ 2) : ℝ) : ℂ)
    let A_pos : ℂ := Complex.log q_pos; let A_neg : ℂ := Complex.log q_neg
    let B_pos : ℂ := Complex.log (1 - q_pos); let B_neg : ℂ := Complex.log (1 - q_neg)
    let C_pos : ℂ := Complex.log (1 + q_pos); let C_neg : ℂ := Complex.log (1 + q_neg)
    (3 / 2 : ℂ) * A_pos * B_pos - (1 / 2 : ℂ) * A_pos * C_pos +
        (3 / 2 : ℂ) * A_neg * B_neg - (1 / 2 : ℂ) * A_neg * C_neg -
        (1 / 4 : ℂ) * (A_pos ^ 2 + A_neg ^ 2) + L ^ 2 - 3 * L * M₁ + L * M₂ =
      -(1 / 2 : ℂ) * L ^ 2 + ((α * β + α ^ 2 / 2 : ℝ) : ℂ) := by
  intro L M₁ M₂ A_pos A_neg B_pos B_neg C_pos C_neg
  obtain ⟨h1mq_pos_re, h1mq_neg_re, h1pq_pos_re, h1pq_neg_re⟩ := hre
  obtain ⟨h1mq_pos_im, h1mq_neg_im, h1pq_pos_im, h1pq_neg_im⟩ := him
  have hA_pos : A_pos = L - (α : ℂ) * Complex.I := by
    dsimp only [A_pos, L]
    rw [hq_pos_exp, Complex.log_ofReal_mul hρ0 (Complex.exp_ne_zero _),
      show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.log_exp (by simp; linarith) (by simp; linarith)]; push_cast; ring
  have hA_neg : A_neg = L + (α : ℂ) * Complex.I := by
    dsimp only [A_neg, L]
    rw [hq_neg_exp, Complex.log_ofReal_mul hρ0 (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith)]
  set L2 : ℂ := ((Real.log 2 : ℝ) : ℂ)
  have h1pρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hB_sum : B_pos + B_neg = L2 + 2 * M₁ - M₂ := by
    dsimp only [B_pos, B_neg, L2, M₁, M₂]
    rw [← log_mul_of_re_pos h1mq_pos_re h1mq_neg_re, hprod_m, ← Complex.ofReal_log (by positivity),
      Real.log_div (by positivity) h1pρ2.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 h1mρ2.ne'), Real.log_pow]; push_cast; ring
  have hC_sum : C_pos + C_neg = 3 * L2 + 2 * L - M₂ := by
    dsimp only [C_pos, C_neg, L2, L, M₂]
    rw [← log_mul_of_re_pos h1pq_pos_re h1pq_neg_re, hprod_p, ← Complex.ofReal_log (by positivity),
      Real.log_div (by positivity) h1pρ2.ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 hρ0.ne'),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
  have hZ1 : 3 * B_pos + C_neg - ((Real.log r_real : ℝ) : ℂ) - (β : ℂ) * Complex.I = 0 := by
    dsimp only [B_pos, C_neg]
    have hb1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1mq_pos_re))
    have hc1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1pq_neg_re))
    have hb0 := Complex.arg_nonneg_iff.mpr h1mq_pos_im.le
    have hc0 := Complex.arg_nonneg_iff.mpr h1pq_neg_im.le
    refine eq_zero_of_exp_eq_one_im ?_ ?_ ?_
    · rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
        show (3 : ℂ) * Complex.log (1 - q_pos) = (3 : ℕ) * Complex.log (1 - q_pos) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log (fun h ↦ h1mq_pos_re.ne' (by simp [h])),
        Complex.exp_log (fun h ↦ h1pq_neg_re.ne' (by simp [h])), ← Complex.ofReal_exp,
        Real.exp_log hr_pos, hpow1]
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.exp_ne_zero _]
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.log_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num; linarith [Real.pi_pos]
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.log_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num; linarith
  have hZ2 : 3 * B_neg + C_pos - ((Real.log r_real : ℝ) : ℂ) + (β : ℂ) * Complex.I = 0 := by
    dsimp only [B_neg, C_pos]
    have hb1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1mq_neg_re))
    have hc1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1pq_pos_re))
    have hb0 := Complex.arg_neg_iff.mpr h1mq_neg_im
    have hc0 := Complex.arg_neg_iff.mpr h1pq_pos_im
    refine eq_zero_of_exp_eq_one_im ?_ ?_ ?_
    · rw [Complex.exp_add, Complex.exp_sub, Complex.exp_add,
        show (3 : ℂ) * Complex.log (1 - q_neg) = (3 : ℕ) * Complex.log (1 - q_neg) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log (fun h ↦ h1mq_neg_re.ne' (by simp [h])),
        Complex.exp_log (fun h ↦ h1pq_pos_re.ne' (by simp [h])), ← Complex.ofReal_exp,
        Real.exp_log hr_pos, hpow2, Complex.exp_neg]
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.exp_ne_zero _]
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.log_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num; linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.log_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num; linarith [Real.pi_pos]
  have hBC_diff : 3 * (B_pos - B_neg) - (C_pos - C_neg) = 2 * (β : ℂ) * Complex.I := by
    linear_combination hZ1 - hZ2
  rw [hA_pos, hA_neg]; push_cast
  linear_combination (3 / 2 : ℂ) * L * hB_sum - (1 / 2 : ℂ) * L * hC_sum -
    ((1 / 2 : ℂ) * (α : ℂ) * Complex.I) * hBC_diff -
    ((α : ℂ) * (β : ℂ) + (1 / 2 : ℂ) * (α : ℂ) ^ 2) * Complex.I_sq

private lemma cubic_phase_poly {ρ w₁ w₂ : ℂ}
    (hsum : w₁ + w₂ = -1) (hmul : w₁ * w₂ = 1) (hsq : w₁ ^ 2 = w₂) (hcub : w₁ ^ 3 = 1) :
    (1 + ρ * w₁) ^ 3 * (1 - ρ * w₂) - (ρ ^ 4 + ρ ^ 3 - 6 * ρ ^ 2 + ρ + 1) =
      ρ * (4 - 3 * ρ - 3 * ρ ^ 2 + ρ ^ 3) * w₁ := by
  linear_combination (3 * ρ ^ 2) * hsq + (ρ ^ 3 - ρ ^ 4 * w₂) * hcub -
    (3 * ρ ^ 2 + 3 * ρ ^ 3 * w₁) * hmul + (-ρ + 3 * ρ ^ 2 - ρ ^ 4) * hsum

private lemma polylog_two_duplication_triple {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (polylog 2 (ρ : ℂ) + polylog 2 (-(ρ : ℂ)) = (1 / 2 : ℂ) * polylog 2 ((ρ : ℂ) ^ 2)) ∧
      (polylog 2 ((ρ : ℂ) ^ 2) + polylog 2 (-((ρ : ℂ) ^ 2)) =
        (1 / 2 : ℂ) * polylog 2 ((ρ : ℂ) ^ 4)) ∧
      (polylog 2 ((ρ : ℂ) ^ 3) + polylog 2 (-((ρ : ℂ) ^ 3)) =
        (1 / 2 : ℂ) * polylog 2 ((ρ : ℂ) ^ 6)) := by
  have hn : ‖(ρ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1.le
  refine ⟨polylog_two_add_polylog_two_neg hn, ?_, ?_⟩
  · rw [show (ρ : ℂ) ^ 4 = ((ρ : ℂ) ^ 2) ^ 2 by ring]
    exact polylog_two_add_polylog_two_neg (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn)
  · rw [show (ρ : ℂ) ^ 6 = ((ρ : ℂ) ^ 3) ^ 2 by ring]
    exact polylog_two_add_polylog_two_neg (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn)

private lemma ladderRadiusRho1_lt_three_fifths : ladderRadiusRho1 < 3 / 5 := by
  have hs33_lt : Real.sqrt 33 < 29 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw_gt : 12 / 5 < Real.sqrt (2 * (9 - Real.sqrt 33)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [ladderRadiusRho1_def]; linarith

/-- First totally real $\mathbb{Q}(\sqrt{33})$ quartic dilogarithm ladder for `ladderRadiusRho1`,
root of $\rho^4 + \rho^3 - 6\rho^2 + \rho + 1 = 0$:
$3\mathrm{Li}_2(\rho_1^6) + 3\mathrm{Li}_2(\rho_1^4) - 8\mathrm{Li}_2(\rho_1^3) -
33\mathrm{Li}_2(\rho_1^2) + 24\mathrm{Li}_2(\rho_1) = 6\log^2\rho_1 + \frac{\pi^2}{6}$. -/
theorem ladder_identity_rho1 :
    3 * polylog 2 (ladderRadiusRho1 ^ 6 : ℂ) + 3 * polylog 2 (ladderRadiusRho1 ^ 4 : ℂ) -
        8 * polylog 2 (ladderRadiusRho1 ^ 3 : ℂ) - 33 * polylog 2 (ladderRadiusRho1 ^ 2 : ℂ) +
        24 * polylog 2 (ladderRadiusRho1 : ℂ) =
      6 * Complex.log (ladderRadiusRho1 : ℂ) ^ 2 + (Real.pi ^ 2 / 6 : ℂ) := by
  have hρ := ladderRadiusRho1_mem_Ioo
  obtain ⟨_, hQ, hA, hB, _, _, _⟩ := ladder1_alg
  obtain ⟨hre_im, hcol⟩ := supercritical_dilog_log_collapse two_div_sqrt_three_lt_ladderParamU1
    hρ.1 hρ.2 sq_ladderRadiusRho1
  obtain ⟨hdup1, hdup2, hdup3⟩ := polylog_two_duplication_triple hρ.1 hρ.2
  let r₁ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU1 ^ 2 - 4) : ℝ) : ℂ)
  let U₁ : ℂ := (ladderParamU1 : ℂ)
  let p_pos : ℂ := (U₁ ^ 2 + r₁ - 2) / (-(U₁ + 1) * U₁)
  let p_neg : ℂ := (U₁ ^ 2 - r₁ - 2) / (-(U₁ + 1) * U₁)
  let q_pos : ℂ := (U₁ ^ 2 + r₁ - 2) / ((U₁ + 1) * U₁)
  let q_neg : ℂ := (U₁ ^ 2 - r₁ - 2) / ((U₁ + 1) * U₁)
  obtain ⟨_, _, hq_neg_val, hq_pos_val⟩ := ladder1_cube_root_args
  have hpair_p : polylog 2 p_pos + polylog 2 p_neg =
      -polylog 2 (ladderRadiusRho1 : ℂ) +
        (1 / 3 : ℂ) * polylog 2 ((ladderRadiusRho1 : ℂ) ^ 3) := by
    simpa [p_pos, p_neg, U₁, r₁, add_comm] using ladderParamU1_conjugate_pair_neg
  have hpair_q : polylog 2 q_pos + polylog 2 q_neg =
      -polylog 2 (-(ladderRadiusRho1 : ℂ)) +
        (1 / 3 : ℂ) * polylog 2 (-(ladderRadiusRho1 : ℂ) ^ 3) := by
    simpa [q_pos, q_neg, U₁, r₁, add_comm] using ladderParamU1_conjugate_pair_pos
  rw [show ((ladderRadiusRho1 ^ 2 : ℝ) : ℂ) = (ladderRadiusRho1 : ℂ) ^ 2 by push_cast; rfl,
    show ((-(ladderRadiusRho1 ^ 2) : ℝ) : ℂ) = -((ladderRadiusRho1 : ℂ) ^ 2) by
      push_cast; rfl] at hcol
  have hq_pos_exp : q_pos =
      (ladderRadiusRho1 : ℂ) * Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [q_pos, U₁, r₁]; rw [hq_pos_val, exp_pi_div_three.2]; ring
  have hq_neg_exp : q_neg =
      (ladderRadiusRho1 : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [q_neg, U₁, r₁]; rw [hq_neg_val, exp_pi_div_three.1]; ring
  have h1pρ2_pos : 0 < 1 + ladderRadiusRho1 ^ 2 := by positivity
  have hsum_q : q_pos + q_neg = (ladderRadiusRho1 : ℂ) := by
    dsimp only [q_pos, q_neg, U₁, r₁]
    rw [hq_pos_val, hq_neg_val]; linear_combination -(ladderRadiusRho1 : ℂ) * omega_alg.1
  have hmul_q : q_pos * q_neg = (ladderRadiusRho1 : ℂ) ^ 2 := by
    dsimp only [q_pos, q_neg, U₁, r₁]
    rw [hq_pos_val, hq_neg_val]; linear_combination (ladderRadiusRho1 : ℂ) ^ 2 * omega_alg.2.2.1
  have hprod_m : (1 - q_pos) * (1 - q_neg) =
      ((2 * (1 - ladderRadiusRho1 ^ 2) ^ 2 / (1 + ladderRadiusRho1 ^ 2) : ℝ) : ℂ) := by
    rw [show (1 - q_pos) * (1 - q_neg) = 1 - (q_pos + q_neg) + q_pos * q_neg by ring,
      hsum_q, hmul_q, ← (eq_div_iff h1pρ2_pos.ne').mpr (by linarith [hA] :
        (1 - ladderRadiusRho1 + ladderRadiusRho1 ^ 2) * (1 + ladderRadiusRho1 ^ 2) = _)]
    push_cast; ring
  have hprod_p : (1 + q_pos) * (1 + q_neg) =
      ((8 * ladderRadiusRho1 ^ 2 / (1 + ladderRadiusRho1 ^ 2) : ℝ) : ℂ) := by
    rw [show (1 + q_pos) * (1 + q_neg) = 1 + (q_pos + q_neg) + q_pos * q_neg by ring,
      hsum_q, hmul_q, ← (eq_div_iff h1pρ2_pos.ne').mpr (by linarith [hB] :
        (1 + ladderRadiusRho1 + ladderRadiusRho1 ^ 2) * (1 + ladderRadiusRho1 ^ 2) = _)]
    push_cast; ring
  let r_real : ℝ :=
    ladderRadiusRho1 * (4 - 3 * ladderRadiusRho1 - 3 * ladderRadiusRho1 ^ 2 + ladderRadiusRho1 ^ 3)
  have hr_pos : 0 < r_real := by
    have hlt := ladderRadiusRho1_lt_three_fifths; exact mul_pos hρ.1 (by nlinarith [pow_pos hρ.1 3])
  have hQ_C : (ladderRadiusRho1 : ℂ) ^ 4 + (ladderRadiusRho1 : ℂ) ^ 3 -
      6 * (ladderRadiusRho1 : ℂ) ^ 2 + (ladderRadiusRho1 : ℂ) + 1 = 0 := by exact_mod_cast hQ
  have hpow1 : (1 - q_pos) ^ 3 * (1 + q_neg) =
      ((r_real : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [q_pos, q_neg, U₁, r₁, r_real]; rw [hq_pos_val, hq_neg_val]
    have hpoly := cubic_phase_poly (ρ := (ladderRadiusRho1 : ℂ))
      omega_alg.1 omega_alg.2.2.1 omega_alg.2.2.2.1 omega_alg.2.2.2.2.2.1
    rw [show ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I / 3 by
      push_cast; ring, ← omegaPos_def]; push_cast
    linear_combination hpoly + hQ_C
  have hpow2 : (1 - q_neg) ^ 3 * (1 + q_pos) =
      ((r_real : ℝ) : ℂ) * Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [q_pos, q_neg, U₁, r₁, r_real]; rw [hq_pos_val, hq_neg_val]
    have hpoly := cubic_phase_poly (ρ := (ladderRadiusRho1 : ℂ))
      (by rw [add_comm]; exact omega_alg.1) (by rw [mul_comm]; exact omega_alg.2.2.1)
      omega_alg.2.2.2.2.1 omega_alg.2.2.2.2.2.2
    rw [show -(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = -2 * (Real.pi : ℂ) * Complex.I / 3 by
      push_cast; ring, ← omegaNeg_def]; push_cast
    linear_combination hpoly + hQ_C
  have hlog_col := supercritical_log_quad_collapse hρ.1 hρ.2
    (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos]) hr_pos
    hq_pos_exp hq_neg_exp ⟨hre_im.1, hre_im.2.1, hre_im.2.2.1, hre_im.2.2.2.1⟩
    ⟨hre_im.2.2.2.2.1, hre_im.2.2.2.2.2.1, hre_im.2.2.2.2.2.2.1, hre_im.2.2.2.2.2.2.2⟩
    hprod_m hprod_p hpow1 hpow2
  dsimp only [q_pos, q_neg, U₁, r₁] at hlog_col hpair_q
  dsimp only [p_pos, p_neg, U₁, r₁] at hpair_p
  push_cast at hlog_col; rw [hpair_p, hpair_q] at hcol; rw [← Complex.ofReal_log hρ.1.le]
  linear_combination 12 * hcol - 12 * hlog_col + 18 * hdup1 - 6 * hdup2 - 6 * hdup3

/-- Real power-series dilogarithm version of the first $\mathbb{Q}(\sqrt{33})$ quartic ladder:
$3\mathrm{Li}_2(\rho_1^6) + 3\mathrm{Li}_2(\rho_1^4) - 8\mathrm{Li}_2(\rho_1^3) -
33\mathrm{Li}_2(\rho_1^2) + 24\mathrm{Li}_2(\rho_1) = 6\log^2\rho_1 + \frac{\pi^2}{6}$. -/
theorem ladder_identity_rho1_real :
    3 * MultipleZeta.polylog 2 (ladderRadiusRho1 ^ 6) +
        3 * MultipleZeta.polylog 2 (ladderRadiusRho1 ^ 4) -
        8 * MultipleZeta.polylog 2 (ladderRadiusRho1 ^ 3) -
        33 * MultipleZeta.polylog 2 (ladderRadiusRho1 ^ 2) +
        24 * MultipleZeta.polylog 2 ladderRadiusRho1 =
      6 * Real.log ladderRadiusRho1 ^ 2 + Real.pi ^ 2 / 6 := by
  have hρ := ladderRadiusRho1_mem_Ioo
  have hli : ∀ k : ℕ, polylog 2 ((ladderRadiusRho1 : ℂ) ^ k) =
      (MultipleZeta.polylog 2 (ladderRadiusRho1 ^ k) : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_pow, ofReal_multipleZeta_polylog_two_eq
      (by rw [abs_of_nonneg (pow_nonneg hρ.1.le k)]; exact pow_le_one₀ hρ.1.le hρ.2.le)]
  have hc := ladder_identity_rho1
  rw [hli 6, hli 4, hli 3, hli 2, (by simpa using hli 1 :
      polylog 2 (ladderRadiusRho1 : ℂ) = _), ← Complex.ofReal_log hρ.1.le] at hc
  apply Complex.ofReal_injective; push_cast; exact hc

private lemma rogersDilog_pow_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k : ℕ} (hk : k ≠ 0) :
    Real.rogersDilog (ρ ^ k) = MultipleZeta.polylog 2 (ρ ^ k) +
      ((k : ℝ) / 2) * Real.log ρ * Real.log (1 - ρ ^ k) := by
  have hp_pos : 0 < ρ ^ k := pow_pos hρ0 k
  have hp_lt : ρ ^ k < 1 := pow_lt_one₀ hρ0.le hρ1 hk
  rw [rogersDilog_eq_polylog_add_half_log (abs_le.mpr ⟨by linarith, hp_lt.le⟩),
    abs_of_pos hp_pos, abs_of_pos (sub_pos.mpr hp_lt), Real.log_pow]; ring

/-- Real Rogers dilogarithm version of the first $\mathbb{Q}(\sqrt{33})$ quartic ladder:
$3L_{\mathbb{R}}(\rho_1^6) + 3L_{\mathbb{R}}(\rho_1^4) - 8L_{\mathbb{R}}(\rho_1^3) -
33L_{\mathbb{R}}(\rho_1^2) + 24L_{\mathbb{R}}(\rho_1) = \frac{\pi^2}{6}$. -/
theorem ladder_identity_rho1_rogersDilog :
    3 * Real.rogersDilog (ladderRadiusRho1 ^ 6) + 3 * Real.rogersDilog (ladderRadiusRho1 ^ 4) -
        8 * Real.rogersDilog (ladderRadiusRho1 ^ 3) -
        33 * Real.rogersDilog (ladderRadiusRho1 ^ 2) +
        24 * Real.rogersDilog ladderRadiusRho1 = Real.pi ^ 2 / 6 := by
  set ρ : ℝ := ladderRadiusRho1
  have hρ := ladderRadiusRho1_mem_Ioo
  obtain ⟨_, _, hA, hB, _, _, _⟩ := ladder1_alg
  have h1 : Real.rogersDilog ρ = MultipleZeta.polylog 2 ρ +
      (1 / 2 : ℝ) * Real.log ρ * Real.log (1 - ρ) := by
    simpa using rogersDilog_pow_eq hρ.1 hρ.2 (k := 1) one_ne_zero
  rw [rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 6 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 4 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 3 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 2 ≠ 0), h1]
  have hpoly : ρ ^ 2 * (1 - ρ ^ 6) ^ 3 * (1 - ρ ^ 4) ^ 2 * (1 - ρ) ^ 4 =
      (1 - ρ ^ 3) ^ 4 * (1 - ρ ^ 2) ^ 11 := by
    refine mul_left_cancel₀ (by positivity : (1 + ρ ^ 2 : ℝ) ≠ 0) ?_
    calc (1 + ρ ^ 2) * (ρ ^ 2 * (1 - ρ ^ 6) ^ 3 * (1 - ρ ^ 4) ^ 2 * (1 - ρ) ^ 4)
        = (1 - ρ) ^ 9 * (1 + ρ) ^ 5 * (1 + ρ + ρ ^ 2) ^ 3 * ρ ^ 2 *
            ((1 + ρ ^ 2) * (1 - ρ + ρ ^ 2)) ^ 3 := by ring
      _ = (1 - ρ) ^ 9 * (1 + ρ) ^ 5 * (1 + ρ + ρ ^ 2) ^ 3 * (8 * ρ ^ 2) *
            (1 - ρ ^ 2) ^ 6 := by rw [hA]; ring
      _ = (1 - ρ) ^ 9 * (1 + ρ) ^ 5 * (1 + ρ + ρ ^ 2) ^ 3 *
            ((1 + ρ ^ 2) * (1 + ρ + ρ ^ 2)) * (1 - ρ ^ 2) ^ 6 := by rw [← hB]
      _ = (1 + ρ ^ 2) * ((1 - ρ ^ 3) ^ 4 * (1 - ρ ^ 2) ^ 11) := by ring
  have hp_pos : ∀ k : ℕ, k ≠ 0 → 0 < 1 - ρ ^ k :=
    fun k hk ↦ sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 hk)
  have hlog_rel := congrArg Real.log hpoly
  rw [Real.log_mul (mul_pos (mul_pos (pow_pos hρ.1 2) (pow_pos (hp_pos 6 (by decide)) 3))
        (pow_pos (hp_pos 4 (by decide)) 2)).ne' (pow_pos (sub_pos.mpr hρ.2) 4).ne',
    Real.log_mul (mul_pos (pow_pos hρ.1 2) (pow_pos (hp_pos 6 (by decide)) 3)).ne'
      (pow_pos (hp_pos 4 (by decide)) 2).ne',
    Real.log_mul (pow_pos hρ.1 2).ne' (pow_pos (hp_pos 6 (by decide)) 3).ne',
    Real.log_mul (pow_pos (hp_pos 3 (by decide)) 4).ne' (pow_pos (hp_pos 2 (by decide)) 11).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_rel
  push_cast at hlog_rel ⊢
  linear_combination ladder_identity_rho1_real + 3 * Real.log ρ * hlog_rel

/-- Second totally real $\mathbb{Q}(\sqrt{33})$ quartic dilogarithm ladder for `ladderRadiusRho2`,
root of $\rho_2^4 - \rho_2^3 - 6\rho_2^2 - \rho_2 + 1 = 0$:
$\mathrm{Li}_2(\rho_2^6) - 3\mathrm{Li}_2(\rho_2^4) - 8\mathrm{Li}_2(\rho_2^3) +
21\mathrm{Li}_2(\rho_2^2) + 24\mathrm{Li}_2(\rho_2) = -6\log^2\rho_2 + \frac{11\pi^2}{6}$. -/
theorem ladder_identity_rho2 :
    polylog 2 (ladderRadiusRho2 ^ 6 : ℂ) - 3 * polylog 2 (ladderRadiusRho2 ^ 4 : ℂ) -
        8 * polylog 2 (ladderRadiusRho2 ^ 3 : ℂ) + 21 * polylog 2 (ladderRadiusRho2 ^ 2 : ℂ) +
        24 * polylog 2 (ladderRadiusRho2 : ℂ) =
      -6 * Complex.log (ladderRadiusRho2 : ℂ) ^ 2 + (11 * Real.pi ^ 2 / 6 : ℂ) := by
  have hρ := ladderRadiusRho2_mem_Ioo
  obtain ⟨_, hQ, hA, hB, _, _, _⟩ := ladder2_alg
  obtain ⟨hre_im, hcol⟩ := supercritical_dilog_log_collapse two_div_sqrt_three_lt_ladderParamU2
    hρ.1 hρ.2 sq_ladderRadiusRho2
  obtain ⟨hdup1, hdup2, hdup3⟩ := polylog_two_duplication_triple hρ.1 hρ.2
  let r₂ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU2 ^ 2 - 4) : ℝ) : ℂ)
  let U₂ : ℂ := (ladderParamU2 : ℂ)
  let p_pos : ℂ := (U₂ ^ 2 + r₂ - 2) / (-(U₂ + 1) * U₂)
  let p_neg : ℂ := (U₂ ^ 2 - r₂ - 2) / (-(U₂ + 1) * U₂)
  let q_pos : ℂ := (U₂ ^ 2 + r₂ - 2) / ((U₂ + 1) * U₂)
  let q_neg : ℂ := (U₂ ^ 2 - r₂ - 2) / ((U₂ + 1) * U₂)
  obtain ⟨_, _, hq_neg_val, hq_pos_val⟩ := ladder2_cube_root_args
  have hpair_p : polylog 2 p_pos + polylog 2 p_neg =
      -polylog 2 (-(ladderRadiusRho2 : ℂ)) +
        (1 / 3 : ℂ) * polylog 2 (-(ladderRadiusRho2 : ℂ) ^ 3) := by
    simpa [p_pos, p_neg, U₂, r₂, add_comm] using ladderParamU2_conjugate_pair_neg
  have hpair_q : polylog 2 q_pos + polylog 2 q_neg =
      -polylog 2 (ladderRadiusRho2 : ℂ) +
        (1 / 3 : ℂ) * polylog 2 ((ladderRadiusRho2 : ℂ) ^ 3) := by
    simpa [q_pos, q_neg, U₂, r₂, add_comm] using ladderParamU2_conjugate_pair_pos
  rw [show ((ladderRadiusRho2 ^ 2 : ℝ) : ℂ) = (ladderRadiusRho2 : ℂ) ^ 2 by push_cast; rfl,
    show ((-(ladderRadiusRho2 ^ 2) : ℝ) : ℂ) = -((ladderRadiusRho2 : ℂ) ^ 2) by
      push_cast; rfl] at hcol
  have hq_pos_exp : q_pos =
      (ladderRadiusRho2 : ℂ) * Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [q_pos, U₂, r₂]
    rw [hq_pos_val, omegaNeg_def, show -(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      -2 * (Real.pi : ℂ) * Complex.I / 3 by push_cast; ring]
  have hq_neg_exp : q_neg =
      (ladderRadiusRho2 : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [q_neg, U₂, r₂]
    rw [hq_neg_val, omegaPos_def, show ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I / 3 by push_cast; ring]
  have h1pρ2_pos : 0 < 1 + ladderRadiusRho2 ^ 2 := by positivity
  have hsum_q : q_pos + q_neg = -(ladderRadiusRho2 : ℂ) := by
    dsimp only [q_pos, q_neg, U₂, r₂]
    rw [hq_pos_val, hq_neg_val]; linear_combination (ladderRadiusRho2 : ℂ) * omega_alg.1
  have hmul_q : q_pos * q_neg = (ladderRadiusRho2 : ℂ) ^ 2 := by
    dsimp only [q_pos, q_neg, U₂, r₂]
    rw [hq_pos_val, hq_neg_val]; linear_combination (ladderRadiusRho2 : ℂ) ^ 2 * omega_alg.2.2.1
  have hprod_m : (1 - q_pos) * (1 - q_neg) =
      ((2 * (1 - ladderRadiusRho2 ^ 2) ^ 2 / (1 + ladderRadiusRho2 ^ 2) : ℝ) : ℂ) := by
    rw [show (1 - q_pos) * (1 - q_neg) = 1 - (q_pos + q_neg) + q_pos * q_neg by ring,
      hsum_q, hmul_q, ← (eq_div_iff h1pρ2_pos.ne').mpr (by linarith [hA] :
        (1 + ladderRadiusRho2 + ladderRadiusRho2 ^ 2) * (1 + ladderRadiusRho2 ^ 2) = _)]
    push_cast; ring
  have hprod_p : (1 + q_pos) * (1 + q_neg) =
      ((8 * ladderRadiusRho2 ^ 2 / (1 + ladderRadiusRho2 ^ 2) : ℝ) : ℂ) := by
    rw [show (1 + q_pos) * (1 + q_neg) = 1 + (q_pos + q_neg) + q_pos * q_neg by ring,
      hsum_q, hmul_q, ← (eq_div_iff h1pρ2_pos.ne').mpr (by linarith [hB] :
        (1 - ladderRadiusRho2 + ladderRadiusRho2 ^ 2) * (1 + ladderRadiusRho2 ^ 2) = _)]
    push_cast; ring
  let r_real : ℝ :=
    ladderRadiusRho2 * (4 + 3 * ladderRadiusRho2 - 3 * ladderRadiusRho2 ^ 2 - ladderRadiusRho2 ^ 3)
  have hr_pos : 0 < r_real := mul_pos hρ.1 (by nlinarith [hρ.1, hρ.2, pow_pos hρ.1 2])
  have hQ_C : (ladderRadiusRho2 : ℂ) ^ 4 - (ladderRadiusRho2 : ℂ) ^ 3 -
      6 * (ladderRadiusRho2 : ℂ) ^ 2 - (ladderRadiusRho2 : ℂ) + 1 = 0 := by exact_mod_cast hQ
  have hpow1 : (1 - q_pos) ^ 3 * (1 + q_neg) =
      ((r_real : ℝ) : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [q_pos, q_neg, U₂, r₂, r_real]; rw [hq_pos_val, hq_neg_val, exp_pi_div_three.1]
    have hpoly := cubic_phase_poly (ρ := -(ladderRadiusRho2 : ℂ))
      (by rw [add_comm]; exact omega_alg.1) (by rw [mul_comm]; exact omega_alg.2.2.1)
      omega_alg.2.2.2.2.1 omega_alg.2.2.2.2.2.2
    push_cast; linear_combination hpoly + hQ_C
  have hpow2 : (1 - q_neg) ^ 3 * (1 + q_pos) =
      ((r_real : ℝ) : ℂ) * Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    dsimp only [q_pos, q_neg, U₂, r₂, r_real]; rw [hq_pos_val, hq_neg_val, exp_pi_div_three.2]
    have hpoly := cubic_phase_poly (ρ := -(ladderRadiusRho2 : ℂ))
      omega_alg.1 omega_alg.2.2.1 omega_alg.2.2.2.1 omega_alg.2.2.2.2.2.1
    push_cast; linear_combination hpoly + hQ_C
  have hlog_col := supercritical_log_quad_collapse hρ.1 hρ.2
    (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos]) hr_pos
    hq_pos_exp hq_neg_exp ⟨hre_im.1, hre_im.2.1, hre_im.2.2.1, hre_im.2.2.2.1⟩
    ⟨hre_im.2.2.2.2.1, hre_im.2.2.2.2.2.1, hre_im.2.2.2.2.2.2.1, hre_im.2.2.2.2.2.2.2⟩
    hprod_m hprod_p hpow1 hpow2
  dsimp only [q_pos, q_neg, U₂, r₂] at hlog_col hpair_q
  dsimp only [p_pos, p_neg, U₂, r₂] at hpair_p
  push_cast at hlog_col; rw [hpair_p, hpair_q] at hcol; rw [← Complex.ofReal_log hρ.1.le]
  linear_combination -12 * hcol + 12 * hlog_col + 6 * hdup1 + 6 * hdup2 - 2 * hdup3

/-- Real power-series dilogarithm version of the second $\mathbb{Q}(\sqrt{33})$ quartic ladder:
$\mathrm{Li}_2(\rho_2^6) - 3\mathrm{Li}_2(\rho_2^4) - 8\mathrm{Li}_2(\rho_2^3) +
21\mathrm{Li}_2(\rho_2^2) + 24\mathrm{Li}_2(\rho_2) = -6\log^2\rho_2 + \frac{11\pi^2}{6}$. -/
theorem ladder_identity_rho2_real :
    MultipleZeta.polylog 2 (ladderRadiusRho2 ^ 6) -
        3 * MultipleZeta.polylog 2 (ladderRadiusRho2 ^ 4) -
        8 * MultipleZeta.polylog 2 (ladderRadiusRho2 ^ 3) +
        21 * MultipleZeta.polylog 2 (ladderRadiusRho2 ^ 2) +
        24 * MultipleZeta.polylog 2 ladderRadiusRho2 =
      -6 * Real.log ladderRadiusRho2 ^ 2 + 11 * Real.pi ^ 2 / 6 := by
  have hρ := ladderRadiusRho2_mem_Ioo
  have hli : ∀ k : ℕ, polylog 2 ((ladderRadiusRho2 : ℂ) ^ k) =
      (MultipleZeta.polylog 2 (ladderRadiusRho2 ^ k) : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_pow, ofReal_multipleZeta_polylog_two_eq
      (by rw [abs_of_nonneg (pow_nonneg hρ.1.le k)]; exact pow_le_one₀ hρ.1.le hρ.2.le)]
  have hc := ladder_identity_rho2
  rw [hli 6, hli 4, hli 3, hli 2, (by simpa using hli 1 :
      polylog 2 (ladderRadiusRho2 : ℂ) = _), ← Complex.ofReal_log hρ.1.le] at hc
  apply Complex.ofReal_injective; push_cast; exact hc

/-- Real Rogers dilogarithm version of the second $\mathbb{Q}(\sqrt{33})$ quartic ladder:
$L_{\mathbb{R}}(\rho_2^6) - 3L_{\mathbb{R}}(\rho_2^4) - 8L_{\mathbb{R}}(\rho_2^3) +
21L_{\mathbb{R}}(\rho_2^2) + 24L_{\mathbb{R}}(\rho_2) = \frac{11\pi^2}{6}$. -/
theorem ladder_identity_rho2_rogersDilog :
    Real.rogersDilog (ladderRadiusRho2 ^ 6) - 3 * Real.rogersDilog (ladderRadiusRho2 ^ 4) -
        8 * Real.rogersDilog (ladderRadiusRho2 ^ 3) +
        21 * Real.rogersDilog (ladderRadiusRho2 ^ 2) +
        24 * Real.rogersDilog ladderRadiusRho2 = 11 * Real.pi ^ 2 / 6 := by
  set ρ : ℝ := ladderRadiusRho2
  have hρ := ladderRadiusRho2_mem_Ioo
  obtain ⟨_, _, hA, hB, _, _, _⟩ := ladder2_alg
  have h1 : Real.rogersDilog ρ = MultipleZeta.polylog 2 ρ +
      (1 / 2 : ℝ) * Real.log ρ * Real.log (1 - ρ) := by
    simpa using rogersDilog_pow_eq hρ.1 hρ.2 (k := 1) one_ne_zero
  rw [rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 6 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 4 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 3 ≠ 0),
    rogersDilog_pow_eq hρ.1 hρ.2 (by decide : 2 ≠ 0), h1]
  have hpoly : (1 - ρ ^ 6) * (1 - ρ ^ 2) ^ 7 * (1 - ρ) ^ 4 =
      ρ ^ 2 * (1 - ρ ^ 4) ^ 2 * (1 - ρ ^ 3) ^ 4 := by
    refine mul_left_cancel₀ (by positivity : (8 * (1 + ρ ^ 2) : ℝ) ≠ 0) ?_
    calc 8 * (1 + ρ ^ 2) * ((1 - ρ ^ 6) * (1 - ρ ^ 2) ^ 7 * (1 - ρ) ^ 4)
        = ((1 + ρ ^ 2) * (1 - ρ + ρ ^ 2)) * (2 * (1 - ρ ^ 2) ^ 2) ^ 3 *
            (1 - ρ ^ 2) ^ 2 * (1 - ρ) ^ 4 * (1 + ρ + ρ ^ 2) := by ring
      _ = (8 * ρ ^ 2) * ((1 + ρ ^ 2) * (1 + ρ + ρ ^ 2)) ^ 3 *
            (1 - ρ ^ 2) ^ 2 * (1 - ρ) ^ 4 * (1 + ρ + ρ ^ 2) := by rw [hB, ← hA]
      _ = 8 * (1 + ρ ^ 2) * (ρ ^ 2 * (1 - ρ ^ 4) ^ 2 * (1 - ρ ^ 3) ^ 4) := by ring
  have hp_pos : ∀ k : ℕ, k ≠ 0 → 0 < 1 - ρ ^ k :=
    fun k hk ↦ sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 hk)
  have hlog_rel := congrArg Real.log hpoly
  rw [Real.log_mul (mul_pos (hp_pos 6 (by decide)) (pow_pos (hp_pos 2 (by decide)) 7)).ne'
        (pow_pos (sub_pos.mpr hρ.2) 4).ne',
    Real.log_mul (hp_pos 6 (by decide)).ne' (pow_pos (hp_pos 2 (by decide)) 7).ne',
    Real.log_mul (mul_pos (pow_pos hρ.1 2) (pow_pos (hp_pos 4 (by decide)) 2)).ne'
      (pow_pos (hp_pos 3 (by decide)) 4).ne',
    Real.log_mul (pow_pos hρ.1 2).ne' (pow_pos (hp_pos 4 (by decide)) 2).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_rel
  push_cast at hlog_rel ⊢
  linear_combination ladder_identity_rho2_real + 3 * Real.log ρ * hlog_rel

end Papers.arxiv_2608_23792
