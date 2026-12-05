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

public import Papers.arxiv_2608_23792.DilogarithmBlocks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex Seven-Block Dilogarithm Recombination Identity

This module proves the complex dilogarithm block recombination identity and the normalized $w_2$
sextic integral evaluation in Lean under standard Lean axioms:
* the Landen reduction $A(u) + B(u) = M(u)$ across all of `blockDomain`;
* the smooth recombined blocks `recombLogJC` and `recombLogHD`, proving
  $\mathrm{recombLogHD}(u) = H(u) + D(u)$ on all of `blockDomain` and
  $\mathrm{recombLogJC}(u) = J(u) + C(u)$ on `blockDomain` away from the branch-cut hyperbola
  $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$;
* the paired principal-logarithm sum identities for $(\pm r(u) + u \pm 2)/4$, holomorphy and
  vanishing derivative of $M + \mathrm{recombLogJC} + \mathrm{recombLogHD} - K$ on `blockDomain`,
  asymptotic vanishing along $u = iy \to i\infty$, and the smooth recombination identity
  $M(u) + \mathrm{recombLogJC}(u) + \mathrm{recombLogHD}(u) = K(u)$ across all of `blockDomain`;
* the seven-block identity $A(u) + B(u) + J(u) + C(u) + H(u) + D(u) = K(u)$ and normalized $w_2$
  evaluation $-w_2\bigl(i / (u(1 - u^2))\bigr) / (u(1 - u^2)) = A + B + J + C + H + D$ away from
  $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$.

## Main declarations

* `Papers.arxiv_2608_23792.blockA_add_blockB_eq_blockM`
* `Papers.arxiv_2608_23792.recombLogJC`, `Papers.arxiv_2608_23792.recombLogHD`,
  `Papers.arxiv_2608_23792.recombLogHD_eq_blockH_add_blockD`,
  `Papers.arxiv_2608_23792.recombLogJC_eq_blockJ_add_blockC`
* `Papers.arxiv_2608_23792.log_wp_add_log_vp`,
  `Papers.arxiv_2608_23792.log_nwm_add_log_nvm`,
  `Papers.arxiv_2608_23792.blockM_add_recombLogJC_add_recombLogHD_eq_blockK`
* `Papers.arxiv_2608_23792.block_identity`,
  `Papers.arxiv_2608_23792.neg_sexticIntegralW2_div_eq_blocks`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
, Subsection :
* Display `\eqref{eq:Mblock}`: `blockA_add_blockB_eq_blockM`
* Proposition  and Display `\eqref{eq:blockid}`: `recombLogJC`,
  `recombLogHD`, `recombLogHD_eq_blockH_add_blockD`, `recombLogJC_eq_blockJ_add_blockC`,
  `log_wp_add_log_vp`, `log_nwm_add_log_nvm`,
  `blockM_add_recombLogJC_add_recombLogHD_eq_blockK`, `block_identity`,
  `neg_sexticIntegralW2_div_eq_blocks`

## Formalization notes

In `arXiv:2608.23792v1`, Proposition  states `\eqref{eq:blockid}` on all of
$\{u \in \mathbb{C} : \mathrm{Im}\,u > 0,\ \mathrm{Re}\,u \ge 0\}$ under the principal branch
$\arg \in (-\pi, \pi]$. While the recombined identity
`blockM_add_recombLogJC_add_recombLogHD_eq_blockK` holds on the entire half-quadrant `blockDomain`,
rewriting $\mathrm{recombLogJC}(u) = J(u) + C(u)$ requires avoiding the 1-dimensional branch-cut
hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$, where both negative-real arguments pick
up $+\pi$ rather than $\pm\pi$ (the explicit cut residual is formalized in `BlockCutResidual`).
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter Set TauCeti.Polylog
open scoped Real Topology

/-! ### Landen Reduction $A + B = M$ and Smooth Recombined Blocks -/

/-- Two-term reduction $A(u) + B(u) = M(u)$ on the entire half-quadrant `blockDomain`. -/
theorem blockA_add_blockB_eq_blockM {u : ℂ} (hu : u ∈ blockDomain) :
    blockA u + blockB u = blockM u := by
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  obtain ⟨hwp, _, hvp, _, hzB2, _, _, _, _, _, _⟩ := blockDomain_slit_basic hu
  have hu_ne : u ≠ 0 := fun h ↦ hu_im.ne' (by simp [h])
  have hu1_ne : u + 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have hum1_ne : u - 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  let zM1 : ℂ := (radR u - u + 2) / 4
  let zM2 : ℂ := (-radR u - u + 2) / 4
  let zB2 : ℂ := (radR u - u ^ 2 + 2) / (u * (u + 1))
  have h1m1 : 1 - zM1 = (-radR u + u + 2) / 4 := by dsimp [zM1]; ring
  have h1m2 : 1 - zM2 = (radR u + u + 2) / 4 := by dsimp [zM2]; ring
  have hzM1_m1_ne : zM1 - 1 ≠ 0 := fun h ↦
    Complex.slitPlane_ne_zero hvp (by rw [← h1m1]; linear_combination -h)
  have hzM2_m1_ne : zM2 - 1 ≠ 0 := fun h ↦
    Complex.slitPlane_ne_zero hwp (by rw [← h1m2]; linear_combination -h)
  have hrel1 : zM2 / (zM2 - 1) = (radR u + u ^ 2 - 2) / (u * (u + 1)) := by
    rw [div_eq_div_iff hzM2_m1_ne (mul_ne_zero hu_ne hu1_ne)]
    dsimp [zM2]
    linear_combination (radR_sq u) / 4
  have hrel2 : zM1 / (zM1 - 1) = -zB2 := by
    dsimp [zB2]
    rw [← neg_div, div_eq_div_iff hzM1_m1_ne (mul_ne_zero hu_ne hu1_ne)]
    dsimp [zM1]
    linear_combination (radR_sq u) / 4
  have hrel3 : (-zB2)⁻¹ = (radR u + u ^ 2 - 2) / ((u - 1) * u) := by
    have hzB2_neg_ne : -zB2 ≠ 0 := neg_ne_zero.mpr (Complex.slitPlane_ne_zero hzB2)
    have hprod : (-zB2) * ((radR u + u ^ 2 - 2) / ((u - 1) * u)) = 1 := by
      dsimp [zB2]; field_simp [hu_ne, hu1_ne, hum1_ne]; linear_combination -(radR_sq u)
    exact mul_left_cancel₀ hzB2_neg_ne (by rw [mul_inv_cancel₀ hzB2_neg_ne, hprod])
  have eq1 := polylog_two_add_polylog_two_div_sub_one (w := zM2) (by rwa [h1m2])
  have eq2 := polylog_two_add_polylog_two_div_sub_one (w := zM1) (by rwa [h1m1])
  have eq3 := polylog_two_add_polylog_two_inv (z := -zB2) (by simpa using hzB2)
  rw [hrel1, h1m2] at eq1
  rw [hrel2, h1m1] at eq2
  rw [hrel3, neg_neg] at eq3
  rw [blockA_def, blockB_def, blockM_def, radIR_eq_neg_radR hu, neg_neg]
  dsimp only [zM1, zM2, zB2] at eq1 eq2 eq3
  linear_combination eq1 + eq2 - eq3

/-- Smooth recombined logarithmic block equal to $J(u) + C(u)$ off the branch-cut hyperbola,
expressed via principal logarithms of $(\pm r(u) + u \pm 2) / 4$. -/
noncomputable def recombLogJC (u : ℂ) : ℂ :=
  (1 / 4 : ℂ) * Complex.log ((radR u + u + 2) / 4) ^ 2 -
    (1 / 4 : ℂ) * Complex.log ((radR u + u - 2) / 4) ^ 2 -
    (1 / 2 : ℂ) * Complex.log ((radR u + u + 2) / 4) *
      Complex.log ((radR u + u - 2) / 4) +
    (1 / 4 : ℂ) * Complex.log ((-radR u + u + 2) / 4) ^ 2 -
    (1 / 4 : ℂ) * Complex.log ((-radR u + u - 2) / 4) ^ 2 -
    (1 / 2 : ℂ) * Complex.log ((-radR u + u + 2) / 4) *
      Complex.log ((-radR u + u - 2) / 4) -
    (Real.pi ^ 2 / 3 : ℂ)

/-- Definitional unfolding of `recombLogJC`. -/
theorem recombLogJC_def (u : ℂ) :
    recombLogJC u =
      (1 / 4 : ℂ) * Complex.log ((radR u + u + 2) / 4) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((radR u + u - 2) / 4) ^ 2 -
        (1 / 2 : ℂ) * Complex.log ((radR u + u + 2) / 4) *
          Complex.log ((radR u + u - 2) / 4) +
        (1 / 4 : ℂ) * Complex.log ((-radR u + u + 2) / 4) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((-radR u + u - 2) / 4) ^ 2 -
        (1 / 2 : ℂ) * Complex.log ((-radR u + u + 2) / 4) *
          Complex.log ((-radR u + u - 2) / 4) -
        (Real.pi ^ 2 / 3 : ℂ) := by
  rfl

/-- Smooth recombined dilogarithm-logarithm block equal to $H(u) + D(u)$ across `blockDomain`,
expressed in terms of $(1 - u) / 2$ and $(u + 1) / 2$. -/
noncomputable def recombLogHD (u : ℂ) : ℂ :=
  polylog 2 ((1 - u) / 2) +
    (1 / 4 : ℂ) * Complex.log ((1 - u) / 2) ^ 2 -
    (1 / 4 : ℂ) * Complex.log ((u + 1) / 2) ^ 2 +
    (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * Complex.log ((u + 1) / 2) +
    ((Real.pi : ℂ) * Complex.I / 2) *
      (Complex.log ((1 - u) / 2) + Complex.log ((u + 1) / 2)) -
    (Real.pi ^ 2 / 12 : ℂ)

/-- Definitional unfolding of `recombLogHD`. -/
theorem recombLogHD_def (u : ℂ) :
    recombLogHD u =
      polylog 2 ((1 - u) / 2) +
        (1 / 4 : ℂ) * Complex.log ((1 - u) / 2) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((u + 1) / 2) ^ 2 +
        (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * Complex.log ((u + 1) / 2) +
        ((Real.pi : ℂ) * Complex.I / 2) *
          (Complex.log ((1 - u) / 2) + Complex.log ((u + 1) / 2)) -
        (Real.pi ^ 2 / 12 : ℂ) := by
  rfl

private noncomputable def smoothRes (u : ℂ) : ℂ :=
  blockM u + recombLogJC u + recombLogHD u - blockK u

/-! ### Principal Complex Logarithm Branch Relations -/

/-- For $\mathrm{Im}\,w > 0$, $\log(-w) = \log w - \pi i$. -/
theorem log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

/-- For $\mathrm{Im}\,w < 0$, $\log(-w) = \log w + \pi i$. -/
theorem log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

private lemma log_inv_of_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.log w⁻¹ = -Complex.log w :=
  Complex.log_inv w (Complex.slitPlane_arg_ne_pi hw)

/-- For $\mathrm{Im}\,w > 0$, $\log(-1 / w) = -\log w + \pi i$. -/
theorem log_neg_inv_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-1 / w) = -Complex.log w + (Real.pi : ℂ) * Complex.I := by
  have hinv_im : (w⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hw)
      (Complex.normSq_pos.mpr fun h ↦ hw.ne' (by simp [h]))
  rw [show (-1 : ℂ) / w = -(w⁻¹) by ring, log_neg_of_im_neg hinv_im,
    log_inv_of_slit (Or.inr hw.ne')]

/-- For $\mathrm{Im}\,w < 0$, $\log(-1 / w) = -\log w - \pi i$. -/
theorem log_neg_inv_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-1 / w) = -Complex.log w - (Real.pi : ℂ) * Complex.I := by
  have hinv_pos : 0 < (w⁻¹).im := by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr hw) (Complex.normSq_pos.mpr fun h ↦ hw.ne' (by simp [h]))
  rw [show (-1 : ℂ) / w = -(w⁻¹) by ring, log_neg_of_im_pos hinv_pos,
    log_inv_of_slit (Or.inr hw.ne)]

/-- When $\mathrm{Im}\,a > 0$ and $\mathrm{Im}\,b < 0$, the arguments of $a$ and $b$ have opposite
signs in $(-\pi, \pi)$, so $\log(ab) = \log a + \log b$. -/
theorem log_mul_of_im_pos_neg {a b : ℂ} (ha : 0 < a.im) (hb : b.im < 0) :
    Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb.ne (by simp [h])
  have ha_arg0 : 0 ≤ Complex.arg a := Complex.arg_nonneg_iff.mpr ha.le
  have ha_arg_pi : Complex.arg a < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi a) fun h ↦ ha.ne' (Complex.arg_eq_pi_iff.mp h).2
  have hb_arg_neg : Complex.arg b < 0 := Complex.arg_neg_iff.mpr hb
  have hb_arg_gt : -Real.pi < Complex.arg b := Complex.neg_pi_lt_arg b
  exact Complex.log_mul ha0 hb0 ⟨by linarith, by linarith⟩

private lemma log_mul_of_re_pos_im_zero {a b : ℂ} (ha_re : 0 < a.re) (ha_im : a.im = 0)
    (hb_re : 0 < b.re) (hb_im : b.im = 0) :
    Complex.log (a * b) = Complex.log a + Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ ha_re.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb_re.ne' (by simp [h])
  have ha_arg : Complex.arg a = 0 := Complex.arg_eq_zero_iff.mpr ⟨ha_re.le, ha_im⟩
  have hb_arg : Complex.arg b = 0 := Complex.arg_eq_zero_iff.mpr ⟨hb_re.le, hb_im⟩
  exact Complex.log_mul ha0 hb0 (by
    rw [ha_arg, hb_arg, add_zero]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)

/-- For $\mathrm{Im}\,u > 0$,
$\log\bigl(\frac{u + 1}{u - 1}\bigr) = \log\bigl(\frac{u + 1}{2}\bigr) -
\log\bigl(\frac{1 - u}{2}\bigr) - \pi i$. -/
theorem log_add_one_div_sub_one {u : ℂ} (hu : 0 < u.im) :
    Complex.log ((u + 1) / (u - 1)) =
      Complex.log ((u + 1) / 2) - Complex.log ((1 - u) / 2) - (Real.pi : ℂ) * Complex.I := by
  have hu_ne_m1 : u - 1 ≠ 0 := fun h ↦ hu.ne' (by simpa using congrArg Complex.im h)
  have h1mu : 1 - u ≠ 0 := fun h ↦ hu_ne_m1 (by linear_combination -h)
  have hl1_im : ((1 - u) / 2).im < 0 := by simp [Complex.div_ofNat_im]; linarith
  have hl2_im : 0 < ((u + 1) / 2).im := by simp [Complex.div_ofNat_im]; linarith
  have hb_im : (2 / (u - 1)).im < 0 := by
    rw [Complex.div_im, ← sub_div,
      show (2 : ℂ).im * (u - 1).re - (2 : ℂ).re * (u - 1).im = -2 * u.im by simp]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hu_ne_m1)
  have h1 : Complex.log (2 / (u - 1)) =
      -Complex.log ((1 - u) / 2) - (Real.pi : ℂ) * Complex.I := by
    rw [show (2 : ℂ) / (u - 1) = (-1) / ((1 - u) / 2) by field_simp [hu_ne_m1, h1mu]; ring,
      log_neg_inv_of_im_neg hl1_im]
  rw [show (u + 1) / (u - 1) = ((u + 1) / 2) * (2 / (u - 1)) by field_simp [hu_ne_m1],
    log_mul_of_im_pos_neg hl2_im hb_im, h1]
  ring

/-- Recombination of $H(u) + D(u)$ into `recombLogHD u` across all of `blockDomain`. -/
theorem recombLogHD_eq_blockH_add_blockD {u : ℂ} (hu : u ∈ blockDomain) :
    recombLogHD u = blockH u + blockD u := by
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  have hu_ne_m1 : u - 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have h1mu : 1 - u ≠ 0 := fun h ↦ hu_ne_m1 (by linear_combination -h)
  have hu_ne_p1 : u + 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  let l1 := Complex.log ((1 - u) / 2)
  let l2 := Complex.log ((u + 1) / 2)
  have hl1_im : ((1 - u) / 2).im < 0 := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have hl2_im : 0 < ((u + 1) / 2).im := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have h1 : Complex.log (2 / (u - 1)) = -l1 - (Real.pi : ℂ) * Complex.I := by
    rw [show (2 : ℂ) / (u - 1) = (-1) / ((1 - u) / 2) by field_simp [hu_ne_m1, h1mu]; ring,
      log_neg_inv_of_im_neg hl1_im]
  have h2 : Complex.log (-2 / (u + 1)) = -l2 + (Real.pi : ℂ) * Complex.I := by
    rw [show (-2 : ℂ) / (u + 1) = (-1) / ((u + 1) / 2) by field_simp [hu_ne_p1],
      log_neg_inv_of_im_pos hl2_im]
  have hquo_im : ((u + 1) / (u - 1)).im < 0 := by
    rw [Complex.div_im, ← sub_div,
      show (u + 1).im * (u - 1).re - (u + 1).re * (u - 1).im = -2 * u.im by simp; ring]
    exact div_neg_of_neg_of_pos (by linarith [hu_im]) (Complex.normSq_pos.mpr hu_ne_m1)
  have hquo_inv : Complex.log ((u - 1) / (u + 1)) = -Complex.log ((u + 1) / (u - 1)) := by
    rw [show (u - 1) / (u + 1) = ((u + 1) / (u - 1))⁻¹ by field_simp [hu_ne_m1, hu_ne_p1],
      log_inv_of_slit (Or.inr hquo_im.ne)]
  have hquo_split : Complex.log ((u + 1) / (u - 1)) = l2 - l1 - (Real.pi : ℂ) * Complex.I :=
    log_add_one_div_sub_one hu_im
  rw [recombLogHD_def, blockH_def, blockD_def, h1, h2, hquo_inv, hquo_split]
  dsimp only [l1, l2]
  ring

/-- Recombination of $J(u) + C(u)$ into `recombLogJC u` on `blockDomain` away from the branch-cut
hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$. -/
theorem recombLogJC_eq_blockJ_add_blockC {u : ℂ} (hu : u ∈ blockDomain)
    (hcut : 3 * u.re ^ 2 - u.im ^ 2 ≠ 1) :
    recombLogJC u = blockJ u + blockC u := by
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  have hr_im := radR_im_nonpos hu
  have hvp_im : 0 < ((-radR u + u + 2) / 4).im := by
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.neg_im]
    norm_num; linarith [hu_im]
  have hnvm_im : 0 < ((-radR u + u - 2) / 4).im := by
    simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.add_im, Complex.neg_im]
    norm_num; linarith [hu_im]
  have hru_im_ne : (radR u + u).im ≠ 0 := by
    intro h0; exact hcut (radR_add_u_cut_props hu h0).1
  let wp := (radR u + u + 2) / 4
  let nwm := (radR u + u - 2) / 4
  let vp := (-radR u + u + 2) / 4
  let nvm := (-radR u + u - 2) / 4
  have hwp_ne : wp ≠ 0 := fun h ↦
    hru_im_ne (by simpa [wp, Complex.div_ofNat_im] using congrArg Complex.im h)
  have hnwm_ne : nwm ≠ 0 := fun h ↦
    hru_im_ne (by simpa [nwm, Complex.div_ofNat_im] using congrArg Complex.im h)
  have hvp_ne : vp ≠ 0 := fun h ↦ hvp_im.ne' (by simp [vp, h])
  have hnvm_ne : nvm ≠ 0 := fun h ↦ hnvm_im.ne' (by simp [nvm, h])
  have hj2 : Complex.log (-4 / (-radR u + u + 2)) =
      -Complex.log vp + (Real.pi : ℂ) * Complex.I := by
    rw [show (-4 : ℂ) / (-radR u + u + 2) = (-1) / vp by dsimp [vp]; field_simp [hvp_ne],
      log_neg_inv_of_im_pos hvp_im]
  have hj3 : Complex.log (-4 / (radR u - u + 2)) = -Complex.log nvm := by
    have hd1 : radR u - u + 2 ≠ 0 := fun h ↦
      hnvm_ne (by dsimp [nvm]; linear_combination -h / 4)
    have hd2 : -radR u + u - 2 ≠ 0 := fun h ↦
      hnvm_ne (by dsimp [nvm]; linear_combination h / 4)
    rw [show (-4 : ℂ) / (radR u - u + 2) = nvm⁻¹ by
        dsimp [nvm]; rw [inv_div, div_eq_div_iff hd1 hd2]; ring,
      log_inv_of_slit (Or.inr hnvm_im.ne')]
  have hj4 : Complex.log (-4 / (-radR u - u + 2)) = -Complex.log nwm := by
    have hd1 : -radR u - u + 2 ≠ 0 := fun h ↦
      hnwm_ne (by dsimp [nwm]; linear_combination -h / 4)
    have hd2 : radR u + u - 2 ≠ 0 := fun h ↦
      hnwm_ne (by dsimp [nwm]; linear_combination h / 4)
    rw [show (-4 : ℂ) / (-radR u - u + 2) = nwm⁻¹ by
        dsimp [nwm]; rw [inv_div, div_eq_div_iff hd1 hd2]; ring,
      log_inv_of_slit (Or.inr (by simpa [nwm, Complex.div_ofNat_im] using hru_im_ne))]
  have hc2 : Complex.log ((radR u - u + 2) / 4) =
      Complex.log nvm - (Real.pi : ℂ) * Complex.I := by
    rw [show (radR u - u + 2) / 4 = -nvm by dsimp [nvm]; ring, log_neg_of_im_pos hnvm_im]
  rw [recombLogJC_def, blockJ_def, blockC_def, radIR_eq_neg_radR hu, neg_neg, hj2, hj3, hj4, hc2]
  have hpi2 : (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 = -((Real.pi : ℂ) ^ 2) := by
    rw [Complex.I_sq]; ring
  rcases lt_or_gt_of_ne hru_im_ne with him_neg | him_pos
  · have hwp_im : wp.im < 0 := by
      rw [show wp.im = (radR u + u).im / 4 by simp [wp, Complex.div_ofNat_im]]
      linarith
    have hnwm_im : nwm.im < 0 := by
      rw [show nwm.im = (radR u + u).im / 4 by simp [nwm, Complex.div_ofNat_im]]
      linarith
    have hj1 : Complex.log (-4 / (radR u + u + 2)) =
        -Complex.log wp - (Real.pi : ℂ) * Complex.I := by
      have hd : radR u + u + 2 ≠ 0 := fun h ↦ hwp_ne (by dsimp [wp]; linear_combination h / 4)
      rw [show (-4 : ℂ) / (radR u + u + 2) = (-1) / wp by
          dsimp [wp]; rw [div_div_eq_mul_div, div_eq_div_iff hd hd]; ring,
        log_neg_inv_of_im_neg hwp_im]
    have hc1 : Complex.log ((-radR u - u + 2) / 4) =
        Complex.log nwm + (Real.pi : ℂ) * Complex.I := by
      rw [show (-radR u - u + 2) / 4 = -nwm by dsimp [nwm]; ring, log_neg_of_im_neg hnwm_im]
    rw [hj1, hc1]; dsimp only [wp, nwm, vp, nvm]; linear_combination -(1 / 2 : ℂ) * hpi2
  · have hwp_im : 0 < wp.im := by
      rw [show wp.im = (radR u + u).im / 4 by simp [wp, Complex.div_ofNat_im]]
      linarith
    have hnwm_im : 0 < nwm.im := by
      rw [show nwm.im = (radR u + u).im / 4 by simp [nwm, Complex.div_ofNat_im]]
      linarith
    have hj1 : Complex.log (-4 / (radR u + u + 2)) =
        -Complex.log wp + (Real.pi : ℂ) * Complex.I := by
      have hd : radR u + u + 2 ≠ 0 := fun h ↦ hwp_ne (by dsimp [wp]; linear_combination h / 4)
      rw [show (-4 : ℂ) / (radR u + u + 2) = (-1) / wp by
          dsimp [wp]; rw [div_div_eq_mul_div, div_eq_div_iff hd hd]; ring,
        log_neg_inv_of_im_pos hwp_im]
    have hc1 : Complex.log ((-radR u - u + 2) / 4) =
        Complex.log nwm - (Real.pi : ℂ) * Complex.I := by
      rw [show (-radR u - u + 2) / 4 = -nwm by dsimp [nwm]; ring, log_neg_of_im_pos hnwm_im]
    rw [hj1, hc1]; dsimp only [wp, nwm, vp, nvm]; linear_combination -(1 / 2 : ℂ) * hpi2

/-! ### Paired Logarithm Identities and Derivative Vanishing on `blockDomain` -/

private lemma eq_zero_of_exp_eq_one {w : ℂ} (hexp : Complex.exp w = 1)
    (h1 : -2 * Real.pi < w.im) (h2 : w.im < 2 * Real.pi) : w = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : w.im = (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using h
  have hn_lt : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, him, h2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos, him, h1]
  have hn0 : n = 0 := by
    have hlt : n < 1 := by exact_mod_cast hn_lt
    have hgt : -1 < n := by exact_mod_cast hn_gt
    omega
  subst hn0; simpa using hn

private lemma eq_on_blockDomain_of_hasDerivAt_zero {f : ℂ → ℂ}
    (hderiv : ∀ z ∈ blockDomain, HasDerivAt f 0 z)
    {u : ℂ} (hu : u ∈ blockDomain) :
    f u = f Complex.I := by
  have hcont : ContinuousOn f blockDomain :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  let Q : Set ℂ := {z : ℂ | 0 < z.im ∧ 0 < z.re}
  have hQ_open : IsOpen Q :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hbase : 1 + Complex.I ∈ Q := ⟨by simp, by simp⟩
  have hQ_conn : IsPreconnected Q :=
    isPreconnected_of_starConvex hbase fun z hz a b ha hb hab ↦ by
      have him : (a • (1 + Complex.I) + b • z).im = a + b * z.im := by simp [Complex.real_smul]
      have hre : (a • (1 + Complex.I) + b • z).re = a + b * z.re := by simp [Complex.real_smul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hz
      · exact ⟨by rw [him]; nlinarith [hz.1], by rw [hre]; nlinarith [hz.2]⟩
  have hQ_const : ∀ z ∈ Q, f z = f (1 + Complex.I) := fun z hz ↦
    hQ_open.is_const_of_deriv_eq_zero hQ_conn
      (fun w hw ↦
        (hderiv w
          (mem_blockDomain_iff.mpr ⟨hw.1, hw.2.le⟩)).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w (mem_blockDomain_iff.mpr ⟨hw.1, hw.2.le⟩)).deriv) hz hbase
  have hall : ∀ w ∈ blockDomain, f w = f (1 + Complex.I) := by
    intro w hw
    obtain ⟨hw_im, hw_re⟩ := mem_blockDomain_iff.mp hw
    have hlim1 : Tendsto (fun t : ℝ ↦ f (w + (t : ℂ))) (𝓝[>] 0) (𝓝 (f (1 + Complex.I))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      exact (hQ_const (w + (t : ℂ)) ⟨by simp [hw_im], by simp; linarith [hw_re, ht_pos]⟩).symm
    have hlim2 : Tendsto (fun t : ℝ ↦ f (w + (t : ℂ))) (𝓝[>] 0) (𝓝 (f w)) := by
      refine (hcont w hw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have hc : ContinuousAt (fun t : ℝ ↦ w + (t : ℂ)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        exact mem_blockDomain_iff.mpr ⟨by simp [hw_im], by simp; linarith [hw_re, ht_pos]⟩
    exact tendsto_nhds_unique hlim2 hlim1
  rw [hall u hu, hall Complex.I (mem_blockDomain_iff.mpr ⟨by simp, by simp⟩)]

/-- Paired principal-logarithm identity on `blockDomain`:
$\log\bigl(\frac{r(u) + u + 2}{4}\bigr) + \log\bigl(\frac{-r(u) + u + 2}{4}\bigr) =
\log\bigl(\frac{u}{2}\bigr) + \log\bigl(\frac{u + 1}{2}\bigr)$. -/
theorem log_wp_add_log_vp {u : ℂ} (hu : u ∈ blockDomain) :
    Complex.log ((radR u + u + 2) / 4) + Complex.log ((-radR u + u + 2) / 4) =
      Complex.log (u / 2) + Complex.log ((u + 1) / 2) := by
  let f : ℂ → ℂ := fun z ↦
    Complex.log ((radR z + z + 2) / 4) + Complex.log ((-radR z + z + 2) / 4) -
      Complex.log (z / 2) - Complex.log ((z + 1) / 2)
  have hf_deriv : ∀ z ∈ blockDomain, HasDerivAt f 0 z := by
    intro z hz
    have hz_im : 0 < z.im := (mem_blockDomain_iff.mp hz).1
    obtain ⟨hwp_s, _, hvp_s, _, _, _, _, _, _, _, _⟩ := blockDomain_slit_basic hz
    have hdr := hasDerivAt_radR hz_im
    have hr_ne : radR z ≠ 0 := fun h ↦ (radR_re_pos hz_im.ne').ne' (by simp [h])
    have hz_ne : z ≠ 0 := fun h ↦ hz_im.ne' (by simp [h])
    have hzp1_ne : z + 1 ≠ 0 := fun h ↦ hz_im.ne' (by simpa using congrArg Complex.im h)
    have hwp_ne := Complex.slitPlane_ne_zero hwp_s
    have hvp_ne := Complex.slitPlane_ne_zero hvp_s
    have hp1_ne : radR z + z + 2 ≠ 0 := fun h ↦ hwp_ne (by rw [h, zero_div])
    have hp2_ne : -radR z + z + 2 ≠ 0 := fun h ↦ hvp_ne (by rw [h, zero_div])
    have hz2_im : 0 < (z / 2).im := by simp [Complex.div_ofNat_im, hz_im]
    have hzp1_im : 0 < ((z + 1) / 2).im := by simp [Complex.div_ofNat_im, hz_im]
    have hd1 : HasDerivAt (fun t : ℂ ↦ Complex.log ((radR t + t + 2) / 4))
        (((-3 * z / radR z) + 1) / 4 / ((radR z + z + 2) / 4)) z :=
      (((hdr.add (hasDerivAt_id' z)).add_const 2).div_const 4).clog hwp_s
    have hd2 : HasDerivAt (fun t : ℂ ↦ Complex.log ((-radR t + t + 2) / 4))
        ((-(-3 * z / radR z) + 1) / 4 / ((-radR z + z + 2) / 4)) z :=
      (((hdr.neg.add (hasDerivAt_id' z)).add_const 2).div_const 4).clog hvp_s
    have hd3 := ((hasDerivAt_id' z).div_const 2).clog (Or.inr hz2_im.ne')
    have hd4 := (((hasDerivAt_id' z).add_const 1).div_const 2).clog (Or.inr hzp1_im.ne')
    refine (((hd1.add hd2).sub hd3).sub hd4).congr_deriv ?_
    field_simp [hr_ne, hp1_ne, hp2_ne, hz_ne, hzp1_ne]
    have hsq : radR z ^ 2 = 4 - 3 * z ^ 2 := radR_sq z
    linear_combination ((2 * z + 1) * radR z) * hsq
  have hf_eq := eq_on_blockDomain_of_hasDerivAt_zero hf_deriv hu
  have hfI : f Complex.I = 0 := by
    have hrI : radR Complex.I = ((Real.sqrt 7 : ℝ) : ℂ) := by
      have h := radR_mul_I_ofReal (y := 1) zero_lt_one
      norm_num at h
      simpa using h
    have hs7_sq : (((Real.sqrt 7 : ℝ) : ℂ)) ^ 2 = 7 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    dsimp only [f]
    rw [hrI]
    set a1 : ℂ := (((Real.sqrt 7 : ℝ) : ℂ) + Complex.I + 2) / 4
    set a2 : ℂ := (-((Real.sqrt 7 : ℝ) : ℂ) + Complex.I + 2) / 4
    set b1 : ℂ := Complex.I / 2
    set b2 : ℂ := (Complex.I + 1) / 2
    have ha1 : 0 < a1.im := by simp [a1, Complex.div_ofNat_im]
    have ha2 : 0 < a2.im := by simp [a2, Complex.div_ofNat_im]
    have hb1 : 0 < b1.im := by simp [b1, Complex.div_ofNat_im]
    have hb2 : 0 < b2.im := by simp [b2, Complex.div_ofNat_im]
    have ha1_ne : a1 ≠ 0 := fun h ↦ ha1.ne' (by simp [h])
    have ha2_ne : a2 ≠ 0 := fun h ↦ ha2.ne' (by simp [h])
    have hb1_ne : b1 ≠ 0 := fun h ↦ hb1.ne' (by simp [h])
    have hb2_ne : b2 ≠ 0 := fun h ↦ hb2.ne' (by simp [h])
    refine eq_zero_of_exp_eq_one ?_ ?_ ?_
    · rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log ha1_ne,
        Complex.exp_log ha2_ne, Complex.exp_log hb1_ne, Complex.exp_log hb2_ne]
      rw [div_eq_one_iff_eq hb2_ne, div_eq_iff hb1_ne]
      dsimp only [a1, a2, b1, b2]
      have hnum : (((Real.sqrt 7 : ℝ) : ℂ) + Complex.I + 2) *
          (-((Real.sqrt 7 : ℝ) : ℂ) + Complex.I + 2) =
          (2 + Complex.I) ^ 2 - (((Real.sqrt 7 : ℝ) : ℂ)) ^ 2 := by ring
      rw [div_mul_div_comm, show (4 * 4 : ℂ) = 16 by norm_num, hnum, hs7_sq]
      apply Complex.ext <;> simp [sq] <;> norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.log_im]
      have h1 := Complex.arg_nonneg_iff.mpr ha1.le
      have h2 := Complex.arg_nonneg_iff.mpr ha2.le
      have h3 : Complex.arg b1 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi b1) fun h ↦ hb1.ne' (Complex.arg_eq_pi_iff.mp h).2
      have h4 : Complex.arg b2 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi b2) fun h ↦ hb2.ne' (Complex.arg_eq_pi_iff.mp h).2
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.log_im]
      have h1 : Complex.arg a1 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi a1) fun h ↦ ha1.ne' (Complex.arg_eq_pi_iff.mp h).2
      have h2 : Complex.arg a2 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi a2) fun h ↦ ha2.ne' (Complex.arg_eq_pi_iff.mp h).2
      have h3 := Complex.arg_nonneg_iff.mpr hb1.le
      have h4 := Complex.arg_nonneg_iff.mpr hb2.le
      linarith
  rw [hfI] at hf_eq
  dsimp only [f] at hf_eq
  linear_combination hf_eq

/-- Paired principal-logarithm identity on `blockDomain`:
$\log\bigl(\frac{r(u) + u - 2}{4}\bigr) + \log\bigl(\frac{-r(u) + u - 2}{4}\bigr) =
\log\bigl(\frac{u}{2}\bigr) + \log\bigl(\frac{1 - u}{2}\bigr) + \pi i$. -/
theorem log_nwm_add_log_nvm {u : ℂ} (hu : u ∈ blockDomain) :
    Complex.log ((radR u + u - 2) / 4) + Complex.log ((-radR u + u - 2) / 4) =
      Complex.log (u / 2) + Complex.log ((1 - u) / 2) + (Real.pi : ℂ) * Complex.I := by
  let f : ℂ → ℂ := fun z ↦
    Complex.log ((radR z + z - 2) / 4) + Complex.log ((-radR z + z - 2) / 4) -
      Complex.log (z / 2) - Complex.log ((1 - z) / 2) - (Real.pi : ℂ) * Complex.I
  have hf_deriv : ∀ z ∈ blockDomain, HasDerivAt f 0 z := by
    intro z hz
    have hz_im : 0 < z.im := (mem_blockDomain_iff.mp hz).1
    obtain ⟨_, hnwm_s, _, hnvm_s, _, _, _, _, _, _, _⟩ := blockDomain_slit_basic hz
    have hdr := hasDerivAt_radR hz_im
    have hr_ne : radR z ≠ 0 := fun h ↦ (radR_re_pos hz_im.ne').ne' (by simp [h])
    have hz_ne : z ≠ 0 := fun h ↦ hz_im.ne' (by simp [h])
    have hzm1_ne : z - 1 ≠ 0 := fun h ↦ hz_im.ne' (by simpa using congrArg Complex.im h)
    have h1mz_ne : 1 - z ≠ 0 := fun h ↦ hzm1_ne (by linear_combination -h)
    have hnwm_ne := Complex.slitPlane_ne_zero hnwm_s
    have hnvm_ne := Complex.slitPlane_ne_zero hnvm_s
    have hp1_ne : radR z + z - 2 ≠ 0 := fun h ↦ hnwm_ne (by rw [h, zero_div])
    have hp2_ne : -radR z + z - 2 ≠ 0 := fun h ↦ hnvm_ne (by rw [h, zero_div])
    have hz2_im : 0 < (z / 2).im := by simp [Complex.div_ofNat_im, hz_im]
    have h1mz_im : ((1 - z) / 2).im < 0 := by simp [Complex.div_ofNat_im]; linarith [hz_im]
    have hd1 : HasDerivAt (fun t : ℂ ↦ Complex.log ((radR t + t - 2) / 4))
        (((-3 * z / radR z) + 1) / 4 / ((radR z + z - 2) / 4)) z :=
      (((hdr.add (hasDerivAt_id' z)).sub_const 2).div_const 4).clog hnwm_s
    have hd2 : HasDerivAt (fun t : ℂ ↦ Complex.log ((-radR t + t - 2) / 4))
        ((-(-3 * z / radR z) + 1) / 4 / ((-radR z + z - 2) / 4)) z :=
      (((hdr.neg.add (hasDerivAt_id' z)).sub_const 2).div_const 4).clog hnvm_s
    have hd3 := ((hasDerivAt_id' z).div_const 2).clog (Or.inr hz2_im.ne')
    have hd4 := (((hasDerivAt_id' z).const_sub 1).div_const 2).clog (Or.inr h1mz_im.ne)
    refine ((((hd1.add hd2).sub hd3).sub hd4).sub_const
      ((Real.pi : ℂ) * Complex.I)).congr_deriv ?_
    field_simp [hr_ne, hp1_ne, hp2_ne, hz_ne, hzm1_ne, h1mz_ne]
    have hsq : radR z ^ 2 = 4 - 3 * z ^ 2 := radR_sq z
    linear_combination -((2 * z - 1) * radR z) * hsq
  have hf_eq := eq_on_blockDomain_of_hasDerivAt_zero hf_deriv hu
  have hfI : f Complex.I = 0 := by
    have hrI : radR Complex.I = ((Real.sqrt 7 : ℝ) : ℂ) := by
      have h := radR_mul_I_ofReal (y := 1) zero_lt_one
      norm_num at h
      simpa using h
    have hs7_sq : (((Real.sqrt 7 : ℝ) : ℂ)) ^ 2 = 7 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    dsimp only [f]
    rw [hrI]
    set a1 : ℂ := (((Real.sqrt 7 : ℝ) : ℂ) + Complex.I - 2) / 4
    set a2 : ℂ := (-((Real.sqrt 7 : ℝ) : ℂ) + Complex.I - 2) / 4
    set b1 : ℂ := Complex.I / 2
    set b2 : ℂ := (1 - Complex.I) / 2
    have ha1 : 0 < a1.im := by simp [a1, Complex.div_ofNat_im]
    have ha2 : 0 < a2.im := by simp [a2, Complex.div_ofNat_im]
    have hb1 : 0 < b1.im := by simp [b1, Complex.div_ofNat_im]
    have hb2 : b2.im < 0 := by simp [b2, Complex.div_ofNat_im]; norm_num
    have ha1_ne : a1 ≠ 0 := fun h ↦ ha1.ne' (by simp [h])
    have ha2_ne : a2 ≠ 0 := fun h ↦ ha2.ne' (by simp [h])
    have hb1_ne : b1 ≠ 0 := fun h ↦ hb1.ne' (by simp [h])
    have hb2_ne : b2 ≠ 0 := fun h ↦ hb2.ne (by simp [h])
    have hb1_arg : Complex.arg b1 = Real.pi / 2 := by
      rw [show b1 = ((1 / 2 : ℝ) : ℂ) * Complex.I by dsimp [b1]; push_cast; ring,
        Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
    refine eq_zero_of_exp_eq_one ?_ ?_ ?_
    · rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
        Complex.exp_log ha1_ne, Complex.exp_log ha2_ne, Complex.exp_log hb1_ne,
        Complex.exp_log hb2_ne, Complex.exp_pi_mul_I]
      rw [div_eq_one_iff_eq (by norm_num : (-1 : ℂ) ≠ 0), div_eq_iff hb2_ne, div_eq_iff hb1_ne]
      dsimp only [a1, a2, b1, b2]
      rw [div_mul_div_comm, show (4 * 4 : ℂ) = 16 by norm_num,
        show (((Real.sqrt 7 : ℝ) : ℂ) + Complex.I - 2) *
          (-((Real.sqrt 7 : ℝ) : ℂ) + Complex.I - 2) / 16 =
          ((-2 + Complex.I) ^ 2 - (((Real.sqrt 7 : ℝ) : ℂ)) ^ 2) / 16 by ring,
        hs7_sq]
      apply Complex.ext <;> simp [sq] <;> norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero, hb1_arg]
      have h1 := Complex.arg_nonneg_iff.mpr ha1.le
      have h2 := Complex.arg_nonneg_iff.mpr ha2.le
      have h4 := Complex.arg_neg_iff.mpr hb2
      linarith [Real.pi_pos]
    · simp only [Complex.sub_im, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero, hb1_arg]
      have h1 : Complex.arg a1 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi a1) fun h ↦ ha1.ne' (Complex.arg_eq_pi_iff.mp h).2
      have h2 : Complex.arg a2 < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi a2) fun h ↦ ha2.ne' (Complex.arg_eq_pi_iff.mp h).2
      have h4 := Complex.neg_pi_lt_arg b2
      linarith [Real.pi_pos]
  rw [hfI] at hf_eq
  dsimp only [f] at hf_eq
  linear_combination hf_eq

private lemma rad_pair_deriv_coeff {u s : ℂ} (hs2 : s ^ 2 = 4 - 3 * u ^ 2)
    (hs_ne : s ≠ 0) (hu_ne : u ≠ 0) (h1u2_ne : 1 - u ^ 2 ≠ 0) (hsu_ne : s + u ≠ 0)
    (hp_ne : (s + u + 2) / 4 ≠ 0) (hq_ne : (s + u - 2) / 4 ≠ 0) (LP LQ : ℂ) :
    let ds := -3 * u / s;
    let dp := (ds + 1) / 4;
    let p := (s + u + 2) / 4;
    let q := (s + u - 2) / 4;
    -((-LP / (1 - p)) * (-dp)) +
      ((1 / 4 : ℂ) * (2 * LP ^ 1 * (dp / p)) - (1 / 4 : ℂ) * (2 * LQ ^ 1 * (dp / q)) -
        ((1 / 2 : ℂ) * (dp / p) * LQ + (1 / 2 : ℂ) * LP * (dp / q))) +
      (1 / 2 : ℂ) * ((ds + 1) / (s + u)) * (LP - LQ) =
      ((1 - 3 * u ^ 2) / (2 * u * (1 - u ^ 2))) * (LP - LQ) := by
  dsimp only
  have hp1_ne : s + u + 2 ≠ 0 := fun h ↦ hp_ne (by rw [h, zero_div])
  have hq1_ne : s + u - 2 ≠ 0 := fun h ↦ hq_ne (by rw [h, zero_div])
  rw [show 1 - (s + u + 2) / 4 = -(s + u - 2) / 4 by ring]
  field_simp [hs_ne, hu_ne, h1u2_ne, hsu_ne, hp1_ne, hq1_ne]
  linear_combination 4 * (LP - LQ) *
    (3 * u * (s - 3 * u) * (1 - u ^ 2) + 6 * u ^ 2 * (1 - u ^ 2) -
      s * (s + 3 * u) * (1 - 3 * u ^ 2)) * hs2

private lemma hasDerivAt_recombLogHD_on_blockDomain {u : ℂ} (hu : u ∈ blockDomain) :
    HasDerivAt recombLogHD
      ((-Complex.log ((u + 1) / 2) / ((1 - u) / 2)) * (-1 / 2) +
        (1 / 4 : ℂ) * (2 * Complex.log ((1 - u) / 2) ^ 1 * (1 / (u - 1))) -
        (1 / 4 : ℂ) * (2 * Complex.log ((u + 1) / 2) ^ 1 * (1 / (u + 1))) +
        ((1 / 2 : ℂ) * (1 / (u - 1)) * Complex.log ((u + 1) / 2) +
          (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * (1 / (u + 1))) +
        ((Real.pi : ℂ) * Complex.I / 2) * (1 / (u - 1) + 1 / (u + 1))) u := by
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  have hum1_ne : u - 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have h1mu_ne : 1 - u ≠ 0 := fun h ↦ hum1_ne (by linear_combination -h)
  have hup1_ne : u + 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have hl1_im : ((1 - u) / 2).im < 0 := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have hl2_im : 0 < ((u + 1) / 2).im := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have hd_l1 : HasDerivAt (fun z ↦ Complex.log ((1 - z) / 2)) (1 / (u - 1)) u := by
    have hd := (((hasDerivAt_id' u).const_sub 1).div_const 2).clog (Or.inr hl1_im.ne)
    refine hd.congr_deriv ?_
    field_simp [hum1_ne, h1mu_ne]; ring
  have hd_l2 : HasDerivAt (fun z ↦ Complex.log ((z + 1) / 2)) (1 / (u + 1)) u := by
    have hd := (((hasDerivAt_id' u).add_const 1).div_const 2).clog (Or.inr hl2_im.ne')
    refine hd.congr_deriv ?_
    field_simp [hup1_ne]
  have hd_dli2 : HasDerivAt (fun z ↦ polylog 2 ((1 - z) / 2))
      ((-Complex.log ((u + 1) / 2) / ((1 - u) / 2)) * (-1 / 2)) u := by
    have h1d_slit : 1 - (1 - u) / 2 ∈ Complex.slitPlane := by
      rw [show 1 - (1 - u) / 2 = (u + 1) / 2 by ring]; exact Or.inr hl2_im.ne'
    have h1d_ne : (1 - u) / 2 ≠ 0 := fun h ↦ hl1_im.ne (by simp [h])
    have hlin : HasDerivAt (fun z : ℂ ↦ (1 - z) / 2) (-1 / 2) u := by
      simpa [neg_div] using ((hasDerivAt_id' u).const_sub 1).div_const (2 : ℂ)
    refine ((hasDerivAt_polylog_two h1d_slit h1d_ne).comp u hlin).congr_deriv ?_
    rw [show 1 - (1 - u) / 2 = (u + 1) / 2 by ring]
  rw [show recombLogHD = fun z ↦
      polylog 2 ((1 - z) / 2) + (1 / 4 : ℂ) * Complex.log ((1 - z) / 2) ^ 2 -
        (1 / 4 : ℂ) * Complex.log ((z + 1) / 2) ^ 2 +
        (1 / 2 : ℂ) * Complex.log ((1 - z) / 2) * Complex.log ((z + 1) / 2) +
        ((Real.pi : ℂ) * Complex.I / 2) *
          (Complex.log ((1 - z) / 2) + Complex.log ((z + 1) / 2)) -
        (Real.pi ^ 2 / 12 : ℂ) from funext recombLogHD_def]
  exact (((((hd_dli2.add ((hd_l1.pow 2).const_mul (1 / 4 : ℂ))).sub
    ((hd_l2.pow 2).const_mul (1 / 4 : ℂ))).add
    ((hd_l1.const_mul (1 / 2 : ℂ)).mul hd_l2)).add
    ((hd_l1.add hd_l2).const_mul ((Real.pi : ℂ) * Complex.I / 2))).sub_const
    (Real.pi ^ 2 / 12 : ℂ)).congr_deriv (by simp)

private lemma hasDerivAt_blockK_on_blockDomain {u : ℂ} (hu : u ∈ blockDomain) :
    let r := radR u;
    let dr := -3 * u / r;
    let wp := (r + u + 2) / 4;
    let nwm := (r + u - 2) / 4;
    let vp := (-r + u + 2) / 4;
    let nvm := (-r + u - 2) / 4;
    HasDerivAt blockK
      (-(1 / 2 : ℂ) * ((-dr + 1) / (-r + u)) * (Complex.log vp - Complex.log nvm) -
        (1 / 2 : ℂ) * ((dr + 1) / (r + u)) * (Complex.log wp - Complex.log nwm) +
        (1 / 2 : ℂ) * (1 / u) *
          (Complex.log ((u + 1) / 2) - Complex.log ((1 - u) / 2) -
            (Real.pi : ℂ) * Complex.I)) u := by
  dsimp only
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  obtain ⟨_, _, _, _, _, hk1, hk2, hk3, hk4, hk5, hk6⟩ := blockDomain_slit_basic hu
  have hu_ne : u ≠ 0 := fun h ↦ hu_im.ne' (by simp [h])
  have humr_im : 0 < (u - radR u).im := by
    simp only [Complex.sub_im]; linarith [hu_im, radR_im_nonpos hu]
  have humr_ne : u - radR u ≠ 0 := fun h ↦ humr_im.ne' (by simp [h])
  have hrmu_ne : radR u - u ≠ 0 := fun h ↦ humr_ne (by linear_combination -h)
  have h_nru_ne : -radR u + u ≠ 0 := by simpa [neg_add_eq_sub] using humr_ne
  have hrpu_ne : radR u + u ≠ 0 := by
    intro h
    obtain ⟨_, _, hre_half, hcut_eq⟩ := radR_add_u_cut_props hu (by simp [h])
    rw [h] at hcut_eq; have := congrArg Complex.re hcut_eq; simp at this; linarith
  have hdr := hasDerivAt_radR hu_im
  set r := radR u
  set dr := -3 * u / r
  set wp := (r + u + 2) / 4
  set nwm := (r + u - 2) / 4
  set vp := (-r + u + 2) / 4
  set nvm := (-r + u - 2) / 4
  have hd_k1 : HasDerivAt (fun z ↦ polylog 2 (2 / (-radR z + z)))
      (Complex.log (1 - 2 / (-r + u)) * ((1 - dr) / (-r + u))) u := by
    have harg_ne : 2 / (-r + u) ≠ 0 := div_ne_zero two_ne_zero h_nru_ne
    have hd_arg : HasDerivAt (fun z ↦ 2 / (-radR z + z)) (-2 * (1 - dr) / (-r + u) ^ 2) u := by
      refine ((hasDerivAt_const u (2 : ℂ)).div
        (hdr.neg.add (hasDerivAt_id' u)) h_nru_ne).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply, zero_mul, zero_sub, r]; ring
    refine ((hasDerivAt_polylog_two hk1 harg_ne).comp u hd_arg).congr_deriv ?_
    field_simp [h_nru_ne]
  have hd_k2 : HasDerivAt (fun z ↦ polylog 2 (2 / (radR z - z)))
      (Complex.log (1 - 2 / (r - u)) * ((1 - dr) / (-r + u))) u := by
    have harg_ne : 2 / (r - u) ≠ 0 := div_ne_zero two_ne_zero hrmu_ne
    have hd_arg : HasDerivAt (fun z ↦ 2 / (radR z - z)) (-2 * (dr - 1) / (r - u) ^ 2) u := by
      refine ((hasDerivAt_const u (2 : ℂ)).div
        (hdr.sub (hasDerivAt_id' u)) hrmu_ne).congr_deriv ?_
      simp only [Pi.sub_apply, zero_mul, zero_sub, r]; ring
    refine ((hasDerivAt_polylog_two hk2 harg_ne).comp u hd_arg).congr_deriv ?_
    field_simp [hrmu_ne, h_nru_ne]; ring
  have hd_k3 : HasDerivAt (fun z ↦ polylog 2 (-2 / (radR z + z)))
      (Complex.log (1 - -2 / (r + u)) * ((dr + 1) / (r + u))) u := by
    have harg_ne : -2 / (r + u) ≠ 0 := div_ne_zero (by norm_num) hrpu_ne
    have hd_arg : HasDerivAt (fun z ↦ -2 / (radR z + z)) (2 * (dr + 1) / (r + u) ^ 2) u := by
      refine ((hasDerivAt_const u (-2 : ℂ)).div
        (hdr.add (hasDerivAt_id' u)) hrpu_ne).congr_deriv ?_
      simp only [Pi.add_apply, zero_mul, zero_sub, r]; ring
    refine ((hasDerivAt_polylog_two hk3 harg_ne).comp u hd_arg).congr_deriv ?_
    field_simp [hrpu_ne]
  have hd_k4 : HasDerivAt (fun z ↦ polylog 2 (2 / (radR z + z)))
      (Complex.log (1 - 2 / (r + u)) * ((dr + 1) / (r + u))) u := by
    have harg_ne : 2 / (r + u) ≠ 0 := div_ne_zero two_ne_zero hrpu_ne
    have hd_arg : HasDerivAt (fun z ↦ 2 / (radR z + z)) (-2 * (dr + 1) / (r + u) ^ 2) u := by
      refine ((hasDerivAt_const u (2 : ℂ)).div
        (hdr.add (hasDerivAt_id' u)) hrpu_ne).congr_deriv ?_
      simp only [Pi.add_apply, zero_mul, zero_sub, r]; ring
    refine ((hasDerivAt_polylog_two hk4 harg_ne).comp u hd_arg).congr_deriv ?_
    field_simp [hrpu_ne]
  have hd_k5 : HasDerivAt (fun z ↦ polylog 2 (-1 / z))
      (Complex.log (1 - -1 / u) * (1 / u)) u := by
    have hd_arg : HasDerivAt (fun z ↦ -1 / z) (1 / u ^ 2) u :=
      ((hasDerivAt_const u (-1 : ℂ)).div (hasDerivAt_id' u) hu_ne).congr_deriv (by ring)
    refine ((hasDerivAt_polylog_two hk5 (div_ne_zero (by norm_num) hu_ne)).comp u
      hd_arg).congr_deriv ?_
    field_simp [hu_ne]
  have hd_k6 : HasDerivAt (fun z ↦ polylog 2 (1 / z))
      (Complex.log (1 - 1 / u) * (1 / u)) u := by
    have hd_arg : HasDerivAt (fun z ↦ 1 / z) (-1 / u ^ 2) u :=
      ((hasDerivAt_const u (1 : ℂ)).div (hasDerivAt_id' u) hu_ne).congr_deriv (by ring)
    refine ((hasDerivAt_polylog_two hk6 (div_ne_zero one_ne_zero hu_ne)).comp u
      hd_arg).congr_deriv ?_
    field_simp [hu_ne]
  have hd_K : HasDerivAt blockK
      ((1 / 2 : ℂ) * (Complex.log (1 - 2 / (-r + u)) * ((1 - dr) / (-r + u))) -
        (1 / 2 : ℂ) * (Complex.log (1 - 2 / (r - u)) * ((1 - dr) / (-r + u))) -
        (1 / 2 : ℂ) * (Complex.log (1 - -2 / (r + u)) * ((dr + 1) / (r + u))) +
        (1 / 2 : ℂ) * (Complex.log (1 - 2 / (r + u)) * ((dr + 1) / (r + u))) +
        (1 / 2 : ℂ) * (Complex.log (1 - -1 / u) * (1 / u)) -
        (1 / 2 : ℂ) * (Complex.log (1 - 1 / u) * (1 / u))) u := by
    rw [show blockK = fun z ↦
        (1 / 2 : ℂ) * polylog 2 (2 / (-radR z + z)) -
          (1 / 2 : ℂ) * polylog 2 (2 / (radR z - z)) -
          (1 / 2 : ℂ) * polylog 2 (-2 / (radR z + z)) +
          (1 / 2 : ℂ) * polylog 2 (2 / (radR z + z)) +
          (1 / 2 : ℂ) * polylog 2 (-1 / z) -
          (1 / 2 : ℂ) * polylog 2 (1 / z) from funext blockK_def]
    exact (((((hd_k1.const_mul (1 / 2 : ℂ)).sub (hd_k2.const_mul (1 / 2 : ℂ))).sub
      (hd_k3.const_mul (1 / 2 : ℂ))).add (hd_k4.const_mul (1 / 2 : ℂ))).add
      (hd_k5.const_mul (1 / 2 : ℂ))).sub (hd_k6.const_mul (1 / 2 : ℂ))
  refine hd_K.congr_deriv ?_
  have h4_nru_im : (4 / (-r + u)).im < 0 := by
    rw [Complex.div_im, ← sub_div,
      show (4 : ℂ).im * (-r + u).re - (4 : ℂ).re * (-r + u).im = -4 * (u - r).im by simp; ring]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr h_nru_ne)
  have hvp_im : 0 < vp.im := by
    rw [show vp.im = (-r.im + u.im) / 4 by dsimp [vp]; simp [Complex.div_ofNat_im]]
    linarith [hu_im, radR_im_nonpos hu]
  have hnvm_im : 0 < nvm.im := by
    rw [show nvm.im = (-r.im + u.im) / 4 by dsimp [nvm]; simp [Complex.div_ofNat_im]]
    linarith [hu_im, radR_im_nonpos hu]
  have hk12_log : Complex.log (1 - 2 / (-r + u)) - Complex.log (1 - 2 / (r - u)) =
      Complex.log nvm - Complex.log vp := by
    have e1 : 1 - 2 / (-r + u) = nvm * (4 / (-r + u)) := by dsimp [nvm]; field_simp [h_nru_ne]
    have e2 : 1 - 2 / (r - u) = vp * (4 / (-r + u)) := by
      dsimp [vp]; field_simp [hrmu_ne, h_nru_ne]; ring
    rw [e1, e2, log_mul_of_im_pos_neg hnvm_im h4_nru_im, log_mul_of_im_pos_neg hvp_im h4_nru_im]
    ring
  have hk34_log : Complex.log (1 - -2 / (r + u)) - Complex.log (1 - 2 / (r + u)) =
      Complex.log wp - Complex.log nwm := by
    have e1 : 1 - -2 / (r + u) = wp * (4 / (r + u)) := by dsimp [wp]; field_simp [hrpu_ne]; ring
    have e2 : 1 - 2 / (r + u) = nwm * (4 / (r + u)) := by dsimp [nwm]; field_simp [hrpu_ne]
    rw [e1, e2]
    rcases lt_trichotomy (r + u).im 0 with him_neg | him0 | him_pos
    · have h4_pos : 0 < (4 / (r + u)).im := by
        rw [Complex.div_im, ← sub_div,
          show (4 : ℂ).im * (r + u).re - (4 : ℂ).re * (r + u).im = -4 * (r + u).im by simp]
        exact div_pos (by linarith) (Complex.normSq_pos.mpr hrpu_ne)
      have hwp_neg : wp.im < 0 := by
        rw [show wp.im = (r + u).im / 4 by dsimp [wp]; simp [Complex.div_ofNat_im]]
        exact div_neg_of_neg_of_pos him_neg (by norm_num)
      have hnwm_neg : nwm.im < 0 := by
        rw [show nwm.im = (r + u).im / 4 by dsimp [nwm]; simp [Complex.div_ofNat_im]]
        exact div_neg_of_neg_of_pos him_neg (by norm_num)
      rw [mul_comm wp, log_mul_of_im_pos_neg h4_pos hwp_neg,
        mul_comm nwm, log_mul_of_im_pos_neg h4_pos hnwm_neg]
      ring
    · obtain ⟨_, _, hre_half, hcut_eq⟩ := radR_add_u_cut_props hu him0
      have h4_re : 0 < (4 / (r + u)).re := by
        rw [hcut_eq, show (4 : ℂ) / ((4 * u.re : ℝ) : ℂ) = ((1 / u.re : ℝ) : ℂ) by
          push_cast; field_simp [(by linarith : u.re ≠ 0)], Complex.ofReal_re]
        positivity
      have h4_im : (4 / (r + u)).im = 0 := by
        rw [hcut_eq, show (4 : ℂ) / ((4 * u.re : ℝ) : ℂ) = ((1 / u.re : ℝ) : ℂ) by
          push_cast; field_simp [(by linarith : u.re ≠ 0)], Complex.ofReal_im]
      have hwp_re : 0 < wp.re := by dsimp [wp]; rw [hcut_eq]; simp; linarith
      have hwp_im0 : wp.im = 0 := by dsimp [wp]; rw [hcut_eq]; simp
      have hnwm_re : 0 < nwm.re := by dsimp [nwm]; rw [hcut_eq]; simp; linarith
      have hnwm_im0 : nwm.im = 0 := by dsimp [nwm]; rw [hcut_eq]; simp
      rw [log_mul_of_re_pos_im_zero hwp_re hwp_im0 h4_re h4_im,
        log_mul_of_re_pos_im_zero hnwm_re hnwm_im0 h4_re h4_im]
      ring
    · have h4_neg : (4 / (r + u)).im < 0 := by
        rw [Complex.div_im, ← sub_div,
          show (4 : ℂ).im * (r + u).re - (4 : ℂ).re * (r + u).im = -4 * (r + u).im by simp]
        exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hrpu_ne)
      have hwp_pos : 0 < wp.im := by
        rw [show wp.im = (r + u).im / 4 by dsimp [wp]; simp [Complex.div_ofNat_im]]
        exact div_pos him_pos (by norm_num)
      have hnwm_pos : 0 < nwm.im := by
        rw [show nwm.im = (r + u).im / 4 by dsimp [nwm]; simp [Complex.div_ofNat_im]]
        exact div_pos him_pos (by norm_num)
      rw [log_mul_of_im_pos_neg hwp_pos h4_neg, log_mul_of_im_pos_neg hnwm_pos h4_neg]
      ring
  have hl1_im : ((1 - u) / 2).im < 0 := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have hl2_im : 0 < ((u + 1) / 2).im := by simp [Complex.div_ofNat_im]; linarith [hu_im]
  have hk56_log : Complex.log (1 - -1 / u) - Complex.log (1 - 1 / u) =
      Complex.log ((u + 1) / 2) - Complex.log ((1 - u) / 2) - (Real.pi : ℂ) * Complex.I := by
    have h2u_im : (2 / u).im < 0 := by
      rw [Complex.div_im, ← sub_div,
        show (2 : ℂ).im * u.re - (2 : ℂ).re * u.im = -2 * u.im by simp]
      exact div_neg_of_neg_of_pos (by linarith [hu_im]) (Complex.normSq_pos.mpr hu_ne)
    have e1 : 1 - -1 / u = ((u + 1) / 2) * (2 / u) := by field_simp [hu_ne]; ring
    have e2 : 1 - 1 / u = (-(2 / u)) * ((1 - u) / 2) := by field_simp [hu_ne]; ring
    rw [e1, e2, log_mul_of_im_pos_neg hl2_im h2u_im,
      log_mul_of_im_pos_neg (by simpa using h2u_im) hl1_im, log_neg_of_im_neg h2u_im]
    ring
  linear_combination (1 / 2 : ℂ) * ((1 - dr) / (-r + u)) * hk12_log -
    (1 / 2 : ℂ) * ((dr + 1) / (r + u)) * hk34_log + (1 / 2 : ℂ) * (1 / u) * hk56_log

private lemma hasDerivAt_smoothRes_zero {u : ℂ} (hu : u ∈ blockDomain) :
    HasDerivAt smoothRes 0 u := by
  have hu_im : 0 < u.im := (mem_blockDomain_iff.mp hu).1
  obtain ⟨hwp_s, hnwm_s, hvp_s, hnvm_s, _, _, _, _, _, _, _⟩ := blockDomain_slit_basic hu
  obtain ⟨hu_ne, h1u2_ne, _⟩ := blockDomain_q_ne_zero hu
  have hum1_ne : u - 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have h1mu_ne : 1 - u ≠ 0 := fun h ↦ hum1_ne (by linear_combination -h)
  have hup1_ne : u + 1 ≠ 0 := fun h ↦ hu_im.ne' (by simpa using congrArg Complex.im h)
  have humr_im : 0 < (u - radR u).im := by
    simp only [Complex.sub_im]; linarith [hu_im, radR_im_nonpos hu]
  have humr_ne : u - radR u ≠ 0 := fun h ↦ humr_im.ne' (by simp [h])
  have h_nru_ne : -radR u + u ≠ 0 := by simpa [neg_add_eq_sub] using humr_ne
  have hrpu_ne : radR u + u ≠ 0 := by
    intro h
    obtain ⟨_, _, hre_half, hcut_eq⟩ := radR_add_u_cut_props hu (by simp [h])
    rw [h] at hcut_eq; have := congrArg Complex.re hcut_eq; simp at this; linarith
  have hr_ne : radR u ≠ 0 := fun h ↦ (radR_re_pos hu_im.ne').ne' (by simp [h])
  have hdr := hasDerivAt_radR hu_im
  set r := radR u
  set dr := -3 * u / r
  set wp := (r + u + 2) / 4
  set nwm := (r + u - 2) / 4
  set vp := (-r + u + 2) / 4
  set nvm := (-r + u - 2) / 4
  set dwp := (dr + 1) / 4
  set dnwm := (dr + 1) / 4
  set dvp := (-dr + 1) / 4
  set dnvm := (-dr + 1) / 4
  have hwp_ne := Complex.slitPlane_ne_zero hwp_s
  have hnwm_ne := Complex.slitPlane_ne_zero hnwm_s
  have hvp_ne := Complex.slitPlane_ne_zero hvp_s
  have hnvm_ne := Complex.slitPlane_ne_zero hnvm_s
  have hm1_slit : 1 - (r - u + 2) / 4 ∈ Complex.slitPlane := by
    rwa [show 1 - (r - u + 2) / 4 = vp by dsimp [vp]; ring]
  have hm2_slit : 1 - (-r - u + 2) / 4 ∈ Complex.slitPlane := by
    rwa [show 1 - (-r - u + 2) / 4 = wp by dsimp [wp]; ring]
  have hm1_ne : (r - u + 2) / 4 ≠ 0 := fun h ↦
    hnvm_ne (by dsimp [nvm]; linear_combination -h)
  have hm2_ne : (-r - u + 2) / 4 ≠ 0 := fun h ↦
    hnwm_ne (by dsimp [nwm]; linear_combination -h)
  have hd_wp : HasDerivAt (fun z ↦ (radR z + z + 2) / 4) dwp u := by
    simpa [dwp] using ((hdr.add (hasDerivAt_id' u)).add_const 2).div_const 4
  have hd_nwm : HasDerivAt (fun z ↦ (radR z + z - 2) / 4) dnwm u := by
    simpa [dnwm] using ((hdr.add (hasDerivAt_id' u)).sub_const 2).div_const 4
  have hd_vp : HasDerivAt (fun z ↦ (-radR z + z + 2) / 4) dvp u := by
    simpa [dvp] using ((hdr.neg.add (hasDerivAt_id' u)).add_const 2).div_const 4
  have hd_nvm : HasDerivAt (fun z ↦ (-radR z + z - 2) / 4) dnvm u := by
    simpa [dnvm] using ((hdr.neg.add (hasDerivAt_id' u)).sub_const 2).div_const 4
  have hd_m1_arg : HasDerivAt (fun z ↦ (radR z - z + 2) / 4) (-dvp) u := by
    refine (((hdr.sub (hasDerivAt_id' u)).add_const 2).div_const 4).congr_deriv ?_
    dsimp [dvp]; ring
  have hd_m2_arg : HasDerivAt (fun z ↦ (-radR z - z + 2) / 4) (-dwp) u := by
    refine (((hdr.neg.sub (hasDerivAt_id' u)).add_const 2).div_const 4).congr_deriv ?_
    dsimp [dwp]; ring
  have hd_M : HasDerivAt blockM
      (-((-Complex.log vp / (1 - vp)) * (-dvp)) - ((-Complex.log wp / (1 - wp)) * (-dwp))) u := by
    have h1 := (hasDerivAt_polylog_two hm1_slit hm1_ne).comp u hd_m1_arg
    have h2 := (hasDerivAt_polylog_two hm2_slit hm2_ne).comp u hd_m2_arg
    have he1 : 1 - (r - u + 2) / 4 = vp := by dsimp [vp]; ring
    have he2 : 1 - (-r - u + 2) / 4 = wp := by dsimp [wp]; ring
    have he1' : (r - u + 2) / 4 = 1 - vp := by linear_combination -he1
    have he2' : (-r - u + 2) / 4 = 1 - wp := by linear_combination -he2
    rw [show blockM = fun z ↦
        -polylog 2 ((radR z - z + 2) / 4) - polylog 2 ((-radR z - z + 2) / 4) from
      funext blockM_def]
    refine (h1.neg.sub h2).congr_deriv ?_
    change -((-Complex.log (1 - (r - u + 2) / 4) / ((r - u + 2) / 4)) * (-dvp)) -
        (-Complex.log (1 - (-r - u + 2) / 4) / ((-r - u + 2) / 4)) * (-dwp) = _
    rw [he1, he2, he1', he2']
  have hd_Lwp := hd_wp.clog hwp_s
  have hd_Lnwm := hd_nwm.clog hnwm_s
  have hd_Lvp := hd_vp.clog hvp_s
  have hd_Lnvm := hd_nvm.clog hnvm_s
  have hd_JC : HasDerivAt recombLogJC
      ((1 / 4 : ℂ) * (2 * Complex.log wp ^ 1 * (dwp / wp)) -
        (1 / 4 : ℂ) * (2 * Complex.log nwm ^ 1 * (dnwm / nwm)) -
        ((1 / 2 : ℂ) * (dwp / wp) * Complex.log nwm +
          (1 / 2 : ℂ) * Complex.log wp * (dnwm / nwm)) +
        (1 / 4 : ℂ) * (2 * Complex.log vp ^ 1 * (dvp / vp)) -
        (1 / 4 : ℂ) * (2 * Complex.log nvm ^ 1 * (dnvm / nvm)) -
        ((1 / 2 : ℂ) * (dvp / vp) * Complex.log nvm +
          (1 / 2 : ℂ) * Complex.log vp * (dnvm / nvm))) u := by
    rw [show recombLogJC = fun z ↦
        (1 / 4 : ℂ) * Complex.log ((radR z + z + 2) / 4) ^ 2 -
          (1 / 4 : ℂ) * Complex.log ((radR z + z - 2) / 4) ^ 2 -
          (1 / 2 : ℂ) * Complex.log ((radR z + z + 2) / 4) *
            Complex.log ((radR z + z - 2) / 4) +
          (1 / 4 : ℂ) * Complex.log ((-radR z + z + 2) / 4) ^ 2 -
          (1 / 4 : ℂ) * Complex.log ((-radR z + z - 2) / 4) ^ 2 -
          (1 / 2 : ℂ) * Complex.log ((-radR z + z + 2) / 4) *
            Complex.log ((-radR z + z - 2) / 4) -
          (Real.pi ^ 2 / 3 : ℂ) from funext recombLogJC_def]
    refine (((((((((hd_Lwp.pow 2).const_mul (1 / 4 : ℂ)).sub
      ((hd_Lnwm.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hd_Lwp.const_mul (1 / 2 : ℂ)).mul hd_Lnwm)).add
      ((hd_Lvp.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hd_Lnvm.pow 2).const_mul (1 / 4 : ℂ))).sub
      ((hd_Lvp.const_mul (1 / 2 : ℂ)).mul hd_Lnvm)).sub_const
      (Real.pi ^ 2 / 3 : ℂ))).congr_deriv ?_
    dsimp only [r, wp, nwm, vp, nvm]
    ring
  have hd_HD := hasDerivAt_recombLogHD_on_blockDomain hu
  have hd_K := hasDerivAt_blockK_on_blockDomain hu
  dsimp only at hd_K
  refine (((hd_M.add hd_JC).add hd_HD).sub hd_K).congr_deriv ?_
  have hpair_pos := rad_pair_deriv_coeff (radR_sq u) hr_ne hu_ne h1u2_ne hrpu_ne hwp_ne hnwm_ne
    (Complex.log wp) (Complex.log nwm)
  have hpair_neg := rad_pair_deriv_coeff (s := -r) (by rw [neg_sq]; exact radR_sq u)
    (neg_ne_zero.mpr hr_ne) hu_ne h1u2_ne h_nru_ne hvp_ne hnvm_ne
    (Complex.log vp) (Complex.log nvm)
  have hdr_neg : -3 * u / -r = -dr := by dsimp [dr]; rw [div_neg]
  dsimp only at hpair_pos hpair_neg
  rw [hdr_neg] at hpair_neg
  have hlog_sum1 : Complex.log wp + Complex.log vp =
      Complex.log (u / 2) + Complex.log ((u + 1) / 2) := log_wp_add_log_vp hu
  have hlog_sum2 : Complex.log nwm + Complex.log nvm =
      Complex.log (u / 2) + Complex.log ((1 - u) / 2) + (Real.pi : ℂ) * Complex.I :=
    log_nwm_add_log_nvm hu
  have hHD_simp :
      (-Complex.log ((u + 1) / 2) / ((1 - u) / 2)) * (-1 / 2) +
        (1 / 4 : ℂ) * (2 * Complex.log ((1 - u) / 2) ^ 1 * (1 / (u - 1))) -
        (1 / 4 : ℂ) * (2 * Complex.log ((u + 1) / 2) ^ 1 * (1 / (u + 1))) +
        ((1 / 2 : ℂ) * (1 / (u - 1)) * Complex.log ((u + 1) / 2) +
          (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * (1 / (u + 1))) +
        ((Real.pi : ℂ) * Complex.I / 2) * (1 / (u - 1) + 1 / (u + 1)) -
        (1 / 2 : ℂ) * (1 / u) *
          (Complex.log ((u + 1) / 2) - Complex.log ((1 - u) / 2) - (Real.pi : ℂ) * Complex.I) +
        ((1 - 3 * u ^ 2) / (2 * u * (1 - u ^ 2))) *
          ((Complex.log ((u + 1) / 2) - Complex.log ((1 - u) / 2) - (Real.pi : ℂ) * Complex.I)) =
      0 := by
    field_simp [hu_ne, hum1_ne, h1mu_ne, hup1_ne, h1u2_ne]
    ring
  dsimp only [r, dr, wp, nwm, vp, nvm, dwp, dnwm, dvp, dnvm] at hpair_pos hpair_neg ⊢
  linear_combination hpair_pos + hpair_neg +
    ((1 - 3 * u ^ 2) / (2 * u * (1 - u ^ 2))) * (hlog_sum1 - hlog_sum2) + hHD_simp

/-! ### Asymptotic Evaluation on the Imaginary Ray and Main Block Identity -/

private lemma smoothRes_mul_I_ofReal {y : ℝ} (hy : 0 < y) :
    let R : ℂ := ((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ);
    let U : ℂ := Complex.I * (y : ℂ);
    smoothRes U =
      polylog 2 (4 / (R - U + 2)) + polylog 2 (4 / (-R - U + 2)) -
        polylog 2 (2 / (1 - U)) +
        (1 / 4 : ℂ) * Complex.log (1 + 4 / (R + U - 2)) ^ 2 +
        (1 / 4 : ℂ) * Complex.log (1 + 4 / (-R + U - 2)) ^ 2 -
        (1 / 4 : ℂ) * Complex.log (1 + 2 / (U - 1)) ^ 2 -
        blockK U := by
  dsimp only
  set R : ℂ := ((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ)
  set U : ℂ := Complex.I * (y : ℂ)
  have hr_y : radR U = R := radR_mul_I_ofReal hy
  set z1 : ℂ := (R - U + 2) / 4
  set z2 : ℂ := (-R - U + 2) / 4
  set z3 : ℂ := (1 - U) / 2
  set wp : ℂ := (R + U + 2) / 4
  set nwm : ℂ := (R + U - 2) / 4
  set vp : ℂ := (-R + U + 2) / 4
  set nvm : ℂ := (-R + U - 2) / 4
  have hwp_im : 0 < wp.im := by simp [wp, R, U, Complex.div_ofNat_im]; linarith
  have hnwm_im : 0 < nwm.im := by simp [nwm, R, U, Complex.div_ofNat_im]; linarith
  have hvp_im : 0 < vp.im := by simp [vp, R, U, Complex.div_ofNat_im]; linarith
  have hnvm_im : 0 < nvm.im := by simp [nvm, R, U, Complex.div_ofNat_im]; linarith
  have hz3_im : z3.im < 0 := by simp [z3, U, Complex.div_ofNat_im]; linarith
  have hnz1 : -z1 = nvm := by dsimp [z1, nvm]; ring
  have hnz2 : -z2 = nwm := by dsimp [z2, nwm]; ring
  have eq1 := polylog_two_add_polylog_two_inv (z := z1) (by rw [hnz1]; exact Or.inr hnvm_im.ne')
  have eq2 := polylog_two_add_polylog_two_inv (z := z2) (by rw [hnz2]; exact Or.inr hnwm_im.ne')
  have eq3 := polylog_two_add_polylog_two_inv (z := z3)
    (Or.inr (by rw [Complex.neg_im, neg_ne_zero]; exact hz3_im.ne))
  rw [hnz1, show z1⁻¹ = 4 / (R - U + 2) by dsimp [z1]; rw [inv_div]] at eq1
  rw [hnz2, show z2⁻¹ = 4 / (-R - U + 2) by dsimp [z2]; rw [inv_div]] at eq2
  rw [log_neg_of_im_neg hz3_im, show z3⁻¹ = 2 / (1 - U) by dsimp [z3]; rw [inv_div]] at eq3
  have hnwm_inv_im : (nwm⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnwm_im)
      (Complex.normSq_pos.mpr fun h ↦ hnwm_im.ne' (by simp [h]))
  have hnvm_inv_im : (nvm⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnvm_im)
      (Complex.normSq_pos.mpr fun h ↦ hnvm_im.ne' (by simp [h]))
  have hlog_wn : Complex.log (1 + 4 / (R + U - 2)) = Complex.log wp - Complex.log nwm := by
    have hnwm1_ne : R + U - 2 ≠ 0 := fun h ↦
      hnwm_im.ne' (by dsimp [nwm]; rw [h, zero_div, Complex.zero_im])
    rw [show 1 + 4 / (R + U - 2) = wp * nwm⁻¹ by
        dsimp [wp, nwm]; rw [inv_div]; field_simp [hnwm1_ne]; ring,
      log_mul_of_im_pos_neg hwp_im hnwm_inv_im, log_inv_of_slit (Or.inr hnwm_im.ne')]
    ring
  have hlog_vn : Complex.log (1 + 4 / (-R + U - 2)) = Complex.log vp - Complex.log nvm := by
    have hnvm1_ne : -R + U - 2 ≠ 0 := fun h ↦
      hnvm_im.ne' (by dsimp [nvm]; rw [h, zero_div, Complex.zero_im])
    rw [show 1 + 4 / (-R + U - 2) = vp * nvm⁻¹ by
        dsimp [vp, nvm]; rw [inv_div]; field_simp [hnvm1_ne]; ring,
      log_mul_of_im_pos_neg hvp_im hnvm_inv_im, log_inv_of_slit (Or.inr hnvm_im.ne')]
    ring
  have hlog_u : Complex.log (1 + 2 / (U - 1)) =
      Complex.log ((U + 1) / 2) - Complex.log z3 - (Real.pi : ℂ) * Complex.I := by
    have hu1_ne : U - 1 ≠ 0 := fun h ↦ hy.ne' (by simpa [U] using congrArg Complex.im h)
    rw [show 1 + 2 / (U - 1) = (U + 1) / (U - 1) by field_simp [hu1_ne]; ring]
    exact log_add_one_div_sub_one (by simp [U, hy])
  dsimp only [smoothRes]
  rw [blockM_def, recombLogJC_def, recombLogHD_def, hr_y, hlog_wn, hlog_vn, hlog_u]
  dsimp only [z1, z2, z3, wp, nwm, vp, nvm] at eq1 eq2 eq3 ⊢
  linear_combination -eq1 - eq2 + eq3 - (1 / 4 : ℂ) * (Real.pi : ℂ) ^ 2 * Complex.I_sq

private lemma tendsto_div_zero_of_im_ge {f : ℝ → ℂ} (c : ℂ)
    (him : ∀ y : ℝ, 0 < y → y ≤ |(f y).im|) :
    Tendsto (fun y : ℝ ↦ c / f y) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun y : ℝ ↦ ‖c‖ / y) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hnorm : y ≤ ‖f y‖ := (him y hy).trans (Complex.abs_im_le_norm (f y))
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg c) hy hnorm
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := ‖c‖)).mul tendsto_inv_atTop_zero

/-- Smooth block recombination identity across the entire half-quadrant `blockDomain`:
$M(u) + \mathrm{recombLogJC}(u) + \mathrm{recombLogHD}(u) = K(u)$. -/
theorem blockM_add_recombLogJC_add_recombLogHD_eq_blockK {u : ℂ} (hu : u ∈ blockDomain) :
    blockM u + recombLogJC u + recombLogHD u = blockK u := by
  suffices h0 : smoothRes u = 0 by
    dsimp only [smoothRes] at h0
    linear_combination h0
  rw [eq_on_blockDomain_of_hasDerivAt_zero (fun _ hz ↦ hasDerivAt_smoothRes_zero hz) hu]
  have hconst : ∀ y : ℝ, 0 < y → smoothRes (Complex.I * (y : ℂ)) = smoothRes Complex.I :=
    fun y hy ↦ eq_on_blockDomain_of_hasDerivAt_zero (fun _ hz ↦ hasDerivAt_smoothRes_zero hz)
      (mem_blockDomain_iff.mpr ⟨by simp [hy], by simp⟩)
  have hlim_const : Tendsto (fun y : ℝ ↦ smoothRes (Complex.I * (y : ℂ))) atTop
      (𝓝 (smoothRes Complex.I)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hconst y hy).symm
  let R : ℝ → ℂ := fun y ↦ ((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ)
  let U : ℝ → ℂ := fun y ↦ Complex.I * (y : ℂ)
  have h0_li2 : ContinuousAt (polylog 2) 0 :=
    continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have h1_log : ContinuousAt Complex.log 1 :=
    (Complex.differentiableAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt
  have mk_li2 : ∀ {g : ℝ → ℂ}, Tendsto g atTop (𝓝 0) →
      Tendsto (fun y : ℝ ↦ polylog 2 (g y)) atTop (𝓝 0) := by
    intro g hg; have h := h0_li2.tendsto.comp hg; rwa [polylog_zero] at h
  have mk_log1 : ∀ {g : ℝ → ℂ}, Tendsto g atTop (𝓝 0) →
      Tendsto (fun y : ℝ ↦ Complex.log (1 + g y) ^ 2) atTop (𝓝 0) := by
    intro g hg
    have h := h1_log.tendsto.comp (show Tendsto (fun y ↦ 1 + g y) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add hg)
    rw [Complex.log_one] at h
    simpa using h.pow 2
  have him_abs : ∀ (a : ℝ → ℝ) (s : ℝ), |s| = 1 →
      ∀ y : ℝ, 0 < y → y ≤ |(((a y : ℝ) : ℂ) + (s : ℂ) * U y).im| := by
    intro a s hs y hy
    have him : (((a y : ℝ) : ℂ) + (s : ℂ) * U y).im = s * y := by simp [U, Complex.mul_im]
    rw [him, abs_mul, hs, one_mul, abs_of_pos hy]
  have t1 := mk_li2 (tendsto_div_zero_of_im_ge 4 (f := fun y ↦ R y - U y + 2) fun y hy ↦ by
    have h := him_abs (fun y ↦ Real.sqrt (4 + 3 * y ^ 2) + 2) (-1) (by norm_num) y hy
    simpa [R, U, sub_eq_add_neg, add_assoc] using h)
  have t2 := mk_li2 (tendsto_div_zero_of_im_ge 4 (f := fun y ↦ -R y - U y + 2) fun y hy ↦ by
    have h := him_abs (fun y ↦ -Real.sqrt (4 + 3 * y ^ 2) + 2) (-1) (by norm_num) y hy
    simpa [R, U, sub_eq_add_neg, add_assoc] using h)
  have t3 := mk_li2 (tendsto_div_zero_of_im_ge 2 (f := fun y ↦ 1 - U y) fun y hy ↦ by
    have h := him_abs (fun _ ↦ 1) (-1) (by norm_num) y hy
    simpa [U, sub_eq_add_neg] using h)
  have t4 := mk_log1 (tendsto_div_zero_of_im_ge 4 (f := fun y ↦ R y + U y - 2) fun y hy ↦ by
    have h := him_abs (fun y ↦ Real.sqrt (4 + 3 * y ^ 2) - 2) 1 (by norm_num) y hy
    simpa [R, U, sub_eq_add_neg, add_assoc] using h)
  have t5 := mk_log1 (tendsto_div_zero_of_im_ge 4 (f := fun y ↦ -R y + U y - 2) fun y hy ↦ by
    have h := him_abs (fun y ↦ -Real.sqrt (4 + 3 * y ^ 2) - 2) 1 (by norm_num) y hy
    simpa [R, U, sub_eq_add_neg, add_assoc] using h)
  have t6 := mk_log1 (tendsto_div_zero_of_im_ge 2 (f := fun y ↦ U y - 1) fun y hy ↦ by
    have h := him_abs (fun _ ↦ -1) 1 (by norm_num) y hy
    simpa [U, sub_eq_add_neg, add_comm] using h)
  have tk1 := mk_li2 (g := fun y ↦ 2 / (-radR (U y) + U y))
    ((tendsto_div_zero_of_im_ge 2 (f := fun y ↦ -R y + U y) fun y hy ↦ by
      have h := him_abs (fun y ↦ -Real.sqrt (4 + 3 * y ^ 2)) 1 (by norm_num) y hy
      simpa [R, U] using h).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [radR_mul_I_ofReal hy]))
  have tk2 := mk_li2 (g := fun y ↦ 2 / (radR (U y) - U y))
    ((tendsto_div_zero_of_im_ge 2 (f := fun y ↦ R y - U y) fun y hy ↦ by
      have h := him_abs (fun y ↦ Real.sqrt (4 + 3 * y ^ 2)) (-1) (by norm_num) y hy
      simpa [R, U, sub_eq_add_neg] using h).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [radR_mul_I_ofReal hy]))
  have tk3 := mk_li2 (g := fun y ↦ -2 / (radR (U y) + U y))
    ((tendsto_div_zero_of_im_ge (-2) (f := fun y ↦ R y + U y) fun y hy ↦ by
      have h := him_abs (fun y ↦ Real.sqrt (4 + 3 * y ^ 2)) 1 (by norm_num) y hy
      simpa [R, U] using h).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [radR_mul_I_ofReal hy]))
  have tk4 := mk_li2 (g := fun y ↦ 2 / (radR (U y) + U y))
    ((tendsto_div_zero_of_im_ge 2 (f := fun y ↦ R y + U y) fun y hy ↦ by
      have h := him_abs (fun y ↦ Real.sqrt (4 + 3 * y ^ 2)) 1 (by norm_num) y hy
      simpa [R, U] using h).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [radR_mul_I_ofReal hy]))
  have tk5 := mk_li2 (tendsto_div_zero_of_im_ge (-1) (f := fun y ↦ U y) fun y hy ↦ by
    have h := him_abs (fun _ ↦ 0) 1 (by norm_num) y hy
    simpa [U] using h)
  have tk6 := mk_li2 (tendsto_div_zero_of_im_ge 1 (f := fun y ↦ U y) fun y hy ↦ by
    have h := him_abs (fun _ ↦ 0) 1 (by norm_num) y hy
    simpa [U] using h)
  have tK : Tendsto (fun y : ℝ ↦ blockK (U y)) atTop (𝓝 0) := by
    rw [show (fun y : ℝ ↦ blockK (U y)) = fun y : ℝ ↦
        (1 / 2 : ℂ) * polylog 2 (2 / (-radR (U y) + U y)) -
          (1 / 2 : ℂ) * polylog 2 (2 / (radR (U y) - U y)) -
          (1 / 2 : ℂ) * polylog 2 (-2 / (radR (U y) + U y)) +
          (1 / 2 : ℂ) * polylog 2 (2 / (radR (U y) + U y)) +
          (1 / 2 : ℂ) * polylog 2 (-1 / U y) -
          (1 / 2 : ℂ) * polylog 2 (1 / U y) from funext fun y ↦ blockK_def (U y)]
    simpa using (((((tk1.const_mul (1 / 2 : ℂ)).sub (tk2.const_mul (1 / 2 : ℂ))).sub
      (tk3.const_mul (1 / 2 : ℂ))).add (tk4.const_mul (1 / 2 : ℂ))).add
      (tk5.const_mul (1 / 2 : ℂ))).sub (tk6.const_mul (1 / 2 : ℂ))
  have hlim0 : Tendsto (fun y : ℝ ↦ smoothRes (U y)) atTop (𝓝 0) := by
    refine (?_ : Tendsto (fun y : ℝ ↦
        polylog 2 (4 / (R y - U y + 2)) + polylog 2 (4 / (-R y - U y + 2)) -
          polylog 2 (2 / (1 - U y)) +
          (1 / 4 : ℂ) * Complex.log (1 + 4 / (R y + U y - 2)) ^ 2 +
          (1 / 4 : ℂ) * Complex.log (1 + 4 / (-R y + U y - 2)) ^ 2 -
          (1 / 4 : ℂ) * Complex.log (1 + 2 / (U y - 1)) ^ 2 -
          blockK (U y)) atTop (𝓝 0)).congr' ?_
    · simpa using ((((((t1.add t2).sub t3).add (t4.const_mul (1 / 4 : ℂ))).add
        (t5.const_mul (1 / 4 : ℂ))).sub (t6.const_mul (1 / 4 : ℂ))).sub tK)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (smoothRes_mul_I_ofReal hy).symm
  exact tendsto_nhds_unique hlim_const hlim0

/-- Complex seven-block dilogarithm identity on `blockDomain` away from the branch-cut hyperbola
$3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$:
$A(u) + B(u) + J(u) + C(u) + H(u) + D(u) = K(u)$. -/
theorem block_identity {u : ℂ} (hu : u ∈ blockDomain)
    (hcut : 3 * u.re ^ 2 - u.im ^ 2 ≠ 1) :
    blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u = blockK u := by
  have hAB := blockA_add_blockB_eq_blockM hu
  have hJC := recombLogJC_eq_blockJ_add_blockC hu hcut
  have hHD := recombLogHD_eq_blockH_add_blockD hu
  have hRes := blockM_add_recombLogJC_add_recombLogHD_eq_blockK hu
  linear_combination hAB - hJC - hHD + hRes

/-- Evaluation of the normalized second sextic integral on `blockDomain` away from the branch-cut
hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$:
$-w_2\bigl(i / (u(1 - u^2))\bigr) / (u(1 - u^2)) =
A(u) + B(u) + J(u) + C(u) + H(u) + D(u)$. -/
theorem neg_sexticIntegralW2_div_eq_blocks {u : ℂ} (hu : u ∈ blockDomain)
    (hcut : 3 * u.re ^ 2 - u.im ^ 2 ≠ 1) :
    -sexticIntegralW2 (Complex.I / (u * (1 - u ^ 2))) / (u * (1 - u ^ 2)) =
      blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u := by
  have hh_omega : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0 :=
    (mem_nonsingularDomainOmega_iff_forall_ne_zero _).mp
      (div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero (mem_blockDomain_iff.mp hu).1.ne')
  rw [← sexticIntegralW1_eq_sexticIntegralW2 hh_omega, neg_sexticIntegralW1_div_eq_blockK hu,
    block_identity hu hcut]

end Papers.arxiv_2608_23792
