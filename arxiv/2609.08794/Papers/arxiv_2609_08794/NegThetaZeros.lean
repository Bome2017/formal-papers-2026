module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.NegThetaGF

import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Zeros of $g(z)$ and Simple Dominant Pole for Negative $\theta$

Formalizes Section 4.2 (Lemmas 4.7 and 4.8) of `arXiv:2609.08794` for $\theta < 0$ and
$\xi \in (0, 1)$, all under standard Lean axioms:

- `analyticAt_negG_of_notMem`, `analyticAt_negG_ofReal`,
  `analyticAt_negG_negZ0`: real points avoid `qPoleSet (-θ)`, so `negG θ ξ` is analytic along
  $\mathbb{R}$ and at $z_0 = \lambda^{-1}$.
- `negG_ne_zero_of_im_ne_zero`, `negG_negZ0`, `zeros_g_neg_theta`: Lemma 4.7
  (`zeros_g_neg_theta`), showing that $z_0$ is the unique zero of $g(z)$ in $|z| \le z_0$ (and
  in fact $g(z) \ne 0$ for all nonreal $z \in \mathbb{C}$).
- `negC`, `negC_pos`, `negC_ne_zero`, `deriv_negG_negZ0_im_zero`, `deriv_negG_negZ0_re_neg`,
  `analyticOrderAt_negG_negZ0`, `z_0_simple`: Lemma 4.8 (`z_0_simple` and
  `c_non_zero_negtheta`), proving that $z_0$ is a simple zero of $g$ ($g'(z_0) < 0$),
  establishing the analytic extension of $(z_0 - z) \mathrm{negR1Quot}_{\theta, \xi}(z)$ across
  $z_0$ with value $c = \mathrm{negC}_{\theta, \xi} > 0$, and verifying $c \ne 0$.

## Source correspondence

Corresponds to Section 4.2 (lines 1423--1473: `\label{zeros_g_neg_theta}`, `\label{z_0_simple}`,
`\label{c_non_zero_negtheta}`) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex
open scoped Topology

/-! ### 1. Real points avoid `qPoleSet` and analyticity of `negG` -/

lemma analyticAt_negG_of_notMem {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) {z : ℂ}
    (hz : -θ < 1 → (negU ξ : ℂ) * z ∉ qPoleSet (-θ)) :
    AnalyticAt ℂ (negG θ ξ) z := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (negU ξ : ℂ) * w) z :=
    analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ ↦ qCos (-θ) ((negU ξ : ℂ) * w)) z :=
    (analyticAt_qCos_of_pos hq hz).comp hlin
  have hs : AnalyticAt ℂ (fun w : ℂ ↦ qSin (-θ) ((negU ξ : ℂ) * w)) z :=
    (analyticAt_qSin_of_pos hq hz).comp hlin
  have heq : negG θ ξ = fun w : ℂ ↦
      qCos (-θ) ((negU ξ : ℂ) * w) +
        (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) ((negU ξ : ℂ) * w) :=
    funext (negG_def θ ξ)
  rw [heq]
  exact hc.add (analyticAt_const.mul hs)

lemma analyticAt_negG_ofReal {θ : ℝ} (hθ : θ < 0) (ξ x : ℝ) :
    AnalyticAt ℂ (negG θ ξ) (x : ℂ) := by
  refine analyticAt_negG_of_notMem hθ ξ fun hlt ↦ ?_
  rw [← Complex.ofReal_mul]
  exact ofReal_notMem_qPoleSet (neg_pos.mpr hθ) hlt (negU ξ * x)

lemma analyticAt_negG_negZ0 {θ : ℝ} (hθ : θ < 0) (ξ : ℝ) :
    AnalyticAt ℂ (negG θ ξ) (negZ0 θ ξ : ℂ) :=
  analyticAt_negG_ofReal hθ ξ (negZ0 θ ξ)

lemma negG_real_im_zero {θ : ℝ} (hθ : θ < 0) (ξ x : ℝ) :
    (negG θ ξ (x : ℂ)).im = 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  rw [negG_def, ← Complex.ofReal_mul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, qCos_real_im_zero hq, qSin_real_im_zero hq]
  ring

lemma negR1Quot_num_real_im_zero {θ : ℝ} (hθ : θ < 0) (ξ x : ℝ) :
    (qCos (-θ) ((negU ξ : ℂ) * (x : ℂ)) -
      ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * (x : ℂ))).im = 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, qCos_real_im_zero hq, qSin_real_im_zero hq]
  ring

/-! ### 2. Lemma 4.7 (`zeros_g_neg_theta`): zeros of $g(z)$ in $|z| \le z_0$ -/

private lemma qExp_eq_zero_at_pole_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qExp q (((1 - (q : ℂ)) * (q : ℂ) ^ n)⁻¹) = 0 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq1.ne')
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hden : (1 - (q : ℂ)) * (q : ℂ) ^ n ≠ 0 := mul_ne_zero h1q (pow_ne_zero n hqC)
  have hmul : ((1 - (q : ℂ)) * (q : ℂ) ^ n)⁻¹ * (1 - (q : ℂ)) * (q : ℂ) ^ n = 1 := by
    rw [mul_assoc]; exact inv_mul_cancel₀ hden
  have hpoch : TauCeti.qPochhammer (((1 - (q : ℂ)) * (q : ℂ) ^ n)⁻¹ * (1 - (q : ℂ)))
      (q : ℂ) (n + 1) = 0 :=
    TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, hmul⟩
  rw [qExp_of_lt_one hq1,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm _ (n + 1), hpoch, zero_mul, inv_zero]

private lemma negG_eq_comb_qExp (θ ξ : ℝ) (z : ℂ) :
    2 * negG θ ξ z =
      (1 - I * (Real.sqrt (negGamma ξ) : ℂ)) * qExp (-θ) (I * ((negU ξ : ℂ) * z)) +
        (1 + I * (Real.sqrt (negGamma ξ) : ℂ)) * qExp (-θ) (-(I * ((negU ξ : ℂ) * z))) := by
  rw [negG_def, qCos_def, qSin_def]
  have h1 : (2 : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) / (2 * I) =
      -I * (Real.sqrt (negGamma ξ) : ℂ) := by
    field_simp [Complex.I_ne_zero]
    rw [show (I : ℂ) ^ 2 = -1 from Complex.I_sq]; ring
  rw [show -I * ((negU ξ : ℂ) * z) = -(I * ((negU ξ : ℂ) * z)) by ring]
  calc 2 * ((qExp (-θ) (I * ((negU ξ : ℂ) * z)) + qExp (-θ) (-(I * ((negU ξ : ℂ) * z)))) / 2 +
        (Real.sqrt (negGamma ξ) : ℂ) *
          ((qExp (-θ) (I * ((negU ξ : ℂ) * z)) - qExp (-θ) (-(I * ((negU ξ : ℂ) * z)))) /
            (2 * I)))
      = qExp (-θ) (I * ((negU ξ : ℂ) * z)) + qExp (-θ) (-(I * ((negU ξ : ℂ) * z))) +
          ((2 : ℂ) * (Real.sqrt (negGamma ξ) : ℂ) / (2 * I)) *
            (qExp (-θ) (I * ((negU ξ : ℂ) * z)) - qExp (-θ) (-(I * ((negU ξ : ℂ) * z)))) := by
          ring
    _ = _ := by rw [h1]; ring

/-- Nonreal points are never zeros of $g(z)$ for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem negG_ne_zero_of_im_ne_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : z.im ≠ 0) :
    negG θ ξ z ≠ 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hu : negU ξ ≠ 0 := (negU_neg hξ0 hξ1).ne
  let ζ : ℂ := I * ((negU ξ : ℂ) * z)
  have hζ_re : ζ.re ≠ 0 := by
    have h : ζ.re = -(negU ξ * z.im) := by simp [ζ]
    rw [h]
    exact neg_ne_zero.mpr (mul_ne_zero hu hz)
  intro hg0
  have hcomb := negG_eq_comb_qExp θ ξ z
  rw [hg0, mul_zero] at hcomb
  let s : ℝ := Real.sqrt (negGamma ξ)
  have hnorm_c : ‖1 - I * (s : ℂ)‖ = ‖1 + I * (s : ℂ)‖ := by
    have hsq : ‖1 - I * (s : ℂ)‖ ^ 2 = ‖1 + I * (s : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp
    nlinarith [norm_nonneg (1 - I * (s : ℂ)), norm_nonneg (1 + I * (s : ℂ))]
  have hc_pos : 0 < ‖1 + I * (s : ℂ)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre := congr_arg Complex.re h0
    simp at hre
  have heq_mul : (1 - I * (s : ℂ)) * qExp (-θ) ζ =
      -((1 + I * (s : ℂ)) * qExp (-θ) (-ζ)) :=
    eq_neg_of_add_eq_zero_left hcomb.symm
  have heq_norm : ‖qExp (-θ) ζ‖ = ‖qExp (-θ) (-ζ)‖ := by
    have hn := congr_arg norm heq_mul
    rw [norm_neg, norm_mul, norm_mul, hnorm_c] at hn
    exact mul_left_cancel₀ hc_pos.ne' hn
  rcases lt_or_gt_of_ne hζ_re with hneg | hpos
  · by_cases hpole : -θ < 1 ∧ ∃ n : ℕ, -ζ = ((1 - (-θ : ℝ) : ℂ) * ((-θ : ℝ) : ℂ) ^ n)⁻¹
    · obtain ⟨hlt, n, hn⟩ := hpole
      have hz0 : qExp (-θ) (-ζ) = 0 := by
        rw [hn]; exact qExp_eq_zero_at_pole_of_lt_one hq hlt n
      have hne0 : qExp (-θ) ζ ≠ 0 :=
        qExp_ne_zero_of_lt_one hq hlt (not_qPole_of_re_le_zero hq hlt hneg.le)
      rw [hz0, norm_zero] at heq_norm
      exact hne0 (norm_eq_zero.mp heq_norm)
    · push Not at hpole
      have hlt := norm_qExp_lt_neg_of_re_neg hq hneg hpole
      linarith
  · by_cases hpole : -θ < 1 ∧ ∃ n : ℕ, ζ = ((1 - (-θ : ℝ) : ℂ) * ((-θ : ℝ) : ℂ) ^ n)⁻¹
    · obtain ⟨hlt, n, hn⟩ := hpole
      have hz0 : qExp (-θ) ζ = 0 := by
        rw [hn]; exact qExp_eq_zero_at_pole_of_lt_one hq hlt n
      have hne0 : qExp (-θ) (-ζ) ≠ 0 :=
        qExp_ne_zero_of_lt_one hq hlt
          (not_qPole_of_re_le_zero hq hlt (by rw [Complex.neg_re]; linarith))
      rw [hz0, norm_zero] at heq_norm
      exact hne0 (norm_eq_zero.mp heq_norm.symm)
    · push Not at hpole
      have hlt := norm_qExp_gt_neg_of_re_pos hq hpos hpole
      linarith

/-- Evaluating $g$ at $z_0 = \lambda^{-1}$ gives $g(z_0) = 0$. -/
@[simp]
lemma negG_negZ0 {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    negG θ ξ (negZ0 θ ξ : ℂ) = 0 := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hs : 0 < Real.sqrt (negGamma ξ) := Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)
  let a : ℝ := -negU ξ * negZ0 θ ξ
  have ha_mem : a ∈ Set.Ico 0 (qCosFirstZero (-θ)) :=
    ⟨(mul_pos (neg_pos.mpr (negU_neg hξ0 hξ1)) (negZ0_pos θ hξ0 hξ1)).le,
      neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1⟩
  have hcos_pos : 0 < (qCos (-θ) (a : ℂ)).re := qCos_ofReal_re_pos_of_mem_Ico hq ha_mem
  have htan : qTan (-θ) a = (Real.sqrt (negGamma ξ))⁻¹ := by
    dsimp only [a]
    rw [neg_negU_mul_negZ0 θ hξ0 hξ1, inv_sqrt_negGamma_eq ξ, qTan_qArctan hq]
  rw [qTan_def, div_eq_iff hcos_pos.ne'] at htan
  have hre : (negG θ ξ (negZ0 θ ξ : ℂ)).re = 0 := by
    rw [negG_eq_neg_u,
      show -(negU ξ : ℂ) * (negZ0 θ ξ : ℂ) = (a : ℂ) by dsimp only [a]; push_cast; ring,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hmul : (qSin (-θ) (a : ℂ)).re = (Real.sqrt (negGamma ξ))⁻¹ * (qCos (-θ) (a : ℂ)).re :=
      htan
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, sub_self]
  exact Complex.ext hre (negG_real_im_zero hθ ξ (negZ0 θ ξ))

/-- Lemma 4.7 (`zeros_g_neg_theta`): for $\theta < 0$ and $\xi \in (0, 1)$, the unique zero
of $g(z)$ in $|z| \le z_0$ is $z = z_0 = \lambda^{-1}$. -/
theorem zeros_g_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ negZ0 θ ξ) :
    negG θ ξ z = 0 ↔ z = (negZ0 θ ξ : ℂ) := by
  refine ⟨fun hg0 ↦ ?_, fun h ↦ h ▸ negG_negZ0 hθ hξ0 hξ1⟩
  by_cases him : z.im ≠ 0
  · exact False.elim (negG_ne_zero_of_im_ne_zero hθ hξ0 hξ1 him hg0)
  · push Not at him
    have hq : 0 < -θ := neg_pos.mpr hθ
    have hu_neg : negU ξ < 0 := negU_neg hξ0 hξ1
    have hz0_pos : 0 < negZ0 θ ξ := negZ0_pos θ hξ0 hξ1
    have hs_pos : 0 < Real.sqrt (negGamma ξ) := Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)
    let x : ℝ := z.re
    have hzx : z = (x : ℂ) := Complex.ext rfl him
    rw [hzx] at hg0 hz
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    have hax : |x| ≤ negZ0 θ ξ := hz
    rcases lt_trichotomy x 0 with hx_neg | hx0 | hx_pos
    · let w : ℝ := negU ξ * x
      have hw_pos : 0 < w := mul_pos_of_neg_of_neg hu_neg hx_neg
      have hw_le : w ≤ -negU ξ * negZ0 θ ξ := by
        have h1 : -x ≤ negZ0 θ ξ := (abs_le.mp hax).1 |> neg_le.mpr |> fun h ↦ by linarith
        nlinarith [neg_pos.mpr hu_neg]
      have hw_lt : w < qCosFirstZero (-θ) :=
        hw_le.trans_lt (neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1)
      have hcos_pos : 0 < (qCos (-θ) (w : ℂ)).re :=
        qCos_ofReal_re_pos_of_mem_Ico hq ⟨hw_pos.le, hw_lt⟩
      have hsin_pos : 0 < (qSin (-θ) (w : ℂ)).re :=
        qSin_ofReal_re_pos_of_mem_Ioo hq ⟨hw_pos, hw_lt⟩
      have hre : 0 < (negG θ ξ (x : ℂ)).re := by
        rw [negG_def, ← Complex.ofReal_mul]
        change 0 < (qCos (-θ) (w : ℂ) + (Real.sqrt (negGamma ξ) : ℂ) * qSin (-θ) (w : ℂ)).re
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        nlinarith
      exact False.elim (hre.ne' (congr_arg Complex.re hg0))
    · rw [hx0, Complex.ofReal_zero, negG_zero] at hg0
      exact False.elim (one_ne_zero hg0)
    · let w : ℝ := -negU ξ * x
      have hw_pos : 0 < w := mul_pos (neg_pos.mpr hu_neg) hx_pos
      have hw_le : w ≤ -negU ξ * negZ0 θ ξ := by
        have h1 : x ≤ negZ0 θ ξ := (abs_le.mp hax).2
        exact mul_le_mul_of_nonneg_left h1 (neg_pos.mpr hu_neg).le
      have hw_lt : w < qCosFirstZero (-θ) :=
        hw_le.trans_lt (neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1)
      have hcos_pos : 0 < (qCos (-θ) (w : ℂ)).re :=
        qCos_ofReal_re_pos_of_mem_Ico hq ⟨hw_pos.le, hw_lt⟩
      have hre : (qCos (-θ) (w : ℂ)).re -
          Real.sqrt (negGamma ξ) * (qSin (-θ) (w : ℂ)).re = 0 := by
        have hg_re := congr_arg Complex.re hg0
        rw [negG_eq_neg_u,
          show -(negU ξ : ℂ) * (x : ℂ) = (w : ℂ) by dsimp only [w]; push_cast; ring,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero] at hg_re
        exact hg_re
      have htan : qTan (-θ) w = (Real.sqrt (negGamma ξ))⁻¹ := by
        rw [qTan_def, div_eq_iff hcos_pos.ne']
        have hsin_eq : Real.sqrt (negGamma ξ) * (qSin (-θ) (w : ℂ)).re =
            (qCos (-θ) (w : ℂ)).re := by linarith
        have hsin_eq2 := congr_arg ((Real.sqrt (negGamma ξ))⁻¹ * ·) hsin_eq
        rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul] at hsin_eq2
        linarith
      have harctan : w = qArctan (-θ) ((Real.sqrt (negGamma ξ))⁻¹) := by
        rw [← qArctan_qTan hq ⟨hw_pos.le, hw_lt⟩, htan]
      rw [inv_sqrt_negGamma_eq ξ, ← neg_negU_mul_negZ0 θ hξ0 hξ1] at harctan
      have hx_eq : x = negZ0 θ ξ := mul_left_cancel₀ (neg_ne_zero.mpr hu_neg.ne) harctan
      rw [hzx, hx_eq]

/-! ### 3. Lemma 4.8 (`z_0_simple`, `negC`, `negC_ne_zero`): simple zero and positive residue -/

/-- Dominant pole numerator constant
$c = -(\cos_{-\theta}(u z_0) - \gamma^{-1/2} \sin_{-\theta}(u z_0)) / g'(z_0)$
from Lemma 4.8 (`z_0_simple` / `c_non_zero_negtheta`). -/
noncomputable def negC (θ ξ : ℝ) : ℝ :=
  -((qCos (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) -
      ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
        qSin (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)) /
    deriv (negG θ ξ) (negZ0 θ ξ)).re

lemma negC_def (θ ξ : ℝ) :
    negC θ ξ =
      -((qCos (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) -
          ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
            qSin (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)) /
        deriv (negG θ ξ) (negZ0 θ ξ)).re := by
  unfold negC; rfl

private lemma logDeriv_qExp_I_add_neg_I_all {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).im = 0 ∧
      0 < (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).re := by
  rcases eq_or_ne θ 1 with rfl | hθ1
  · have hld : ∀ w : ℂ, logDeriv (qExp 1) w = 1 := fun w ↦ by
      have hfun : qExp 1 = Complex.exp := funext qExp_one
      rw [logDeriv_apply, hfun, Complex.deriv_exp, div_self (Complex.exp_ne_zero w)]
    rw [hld, hld]
    norm_num
  · exact estimate_pos_e_prime_e hθ hθ1 x

private lemma deriv_negG_negZ0_formula {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r : ℝ, 0 < r ∧
      deriv (negG θ ξ) (negZ0 θ ξ : ℂ) =
        ((negU ξ / 2 * (1 + negGamma ξ) *
          (qSin (-θ) ((-negU ξ * negZ0 θ ξ : ℝ) : ℂ)).re * r : ℝ) : ℂ) ∧
      0 < (qSin (-θ) ((-negU ξ * negZ0 θ ξ : ℝ) : ℂ)).re := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  let z₀ : ℝ := negZ0 θ ξ
  let u : ℝ := negU ξ
  let s : ℝ := Real.sqrt (negGamma ξ)
  let a : ℝ := -u * z₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)
  have hs_sq : s ^ 2 = negGamma ξ := Real.sq_sqrt (negGamma_pos hξ0 hξ1).le
  have ha_pos : 0 < a := mul_pos (neg_pos.mpr (negU_neg hξ0 hξ1)) (negZ0_pos θ hξ0 hξ1)
  have ha_lt : a < qCosFirstZero (-θ) := neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1
  have hsin_pos : 0 < (qSin (-θ) (a : ℂ)).re :=
    qSin_ofReal_re_pos_of_mem_Ioo hq ⟨ha_pos, ha_lt⟩
  have hsin_real : qSin (-θ) (a : ℂ) = ((qSin (-θ) (a : ℂ)).re : ℂ) :=
    Complex.ext rfl (qSin_real_im_zero hq a)
  have hcos_real : qCos (-θ) (a : ℂ) = ((qCos (-θ) (a : ℂ)).re : ℂ) :=
    Complex.ext rfl (qCos_real_im_zero hq a)
  have hg0 : negG θ ξ (z₀ : ℂ) = 0 := negG_negZ0 hθ hξ0 hξ1
  have hcos_eq : qCos (-θ) (a : ℂ) = (s : ℂ) * qSin (-θ) (a : ℂ) := by
    have hg0' := hg0
    rw [negG_eq_neg_u, show -(u : ℂ) * (z₀ : ℂ) = (a : ℂ) by dsimp only [a]; push_cast; ring]
      at hg0'
    exact sub_eq_zero.mp hg0'
  have had1 : AnalyticAt ℂ (qExp (-θ)) (I * (a : ℂ)) := analyticAt_qExp_I_mul_ofReal hq a
  have had2 : AnalyticAt ℂ (qExp (-θ)) (-I * (a : ℂ)) := analyticAt_qExp_neg_I_mul_ofReal hq a
  have hne1 : qExp (-θ) (I * (a : ℂ)) ≠ 0 := qExp_I_mul_ofReal_ne_zero hq a
  have hne2 : qExp (-θ) (-I * (a : ℂ)) ≠ 0 := qExp_neg_I_mul_ofReal_ne_zero hq a
  have hd_lin1 : HasDerivAt (fun z : ℂ ↦ I * ((u : ℂ) * z)) (I * (u : ℂ)) (z₀ : ℂ) := by
    simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (u : ℂ)).const_mul I
  have hd_lin2 : HasDerivAt (fun z : ℂ ↦ -(I * ((u : ℂ) * z))) (-(I * (u : ℂ))) (z₀ : ℂ) :=
    hd_lin1.neg
  have hpt1 : I * ((u : ℂ) * (z₀ : ℂ)) = -I * (a : ℂ) := by
    dsimp only [a]; push_cast; ring
  have hpt2 : -(I * ((u : ℂ) * (z₀ : ℂ))) = I * (a : ℂ) := by
    dsimp only [a]; push_cast; ring
  have had2_at : HasDerivAt (qExp (-θ)) (deriv (qExp (-θ)) (-I * (a : ℂ)))
      (I * ((u : ℂ) * (z₀ : ℂ))) := by
    rw [hpt1]; exact had2.differentiableAt.hasDerivAt
  have had1_at : HasDerivAt (qExp (-θ)) (deriv (qExp (-θ)) (I * (a : ℂ)))
      (-(I * ((u : ℂ) * (z₀ : ℂ)))) := by
    rw [hpt2]; exact had1.differentiableAt.hasDerivAt
  have hd_e1 : HasDerivAt (fun z : ℂ ↦ qExp (-θ) (I * ((u : ℂ) * z)))
      (deriv (qExp (-θ)) (-I * (a : ℂ)) * (I * (u : ℂ))) (z₀ : ℂ) :=
    had2_at.comp (z₀ : ℂ) hd_lin1
  have hd_e2 : HasDerivAt (fun z : ℂ ↦ qExp (-θ) (-(I * ((u : ℂ) * z))))
      (deriv (qExp (-θ)) (I * (a : ℂ)) * (-(I * (u : ℂ)))) (z₀ : ℂ) :=
    had1_at.comp (z₀ : ℂ) hd_lin2
  have hd_two_g : HasDerivAt (fun z : ℂ ↦ 2 * negG θ ξ z)
      ((1 - I * (s : ℂ)) * (deriv (qExp (-θ)) (-I * (a : ℂ)) * (I * (u : ℂ))) +
        (1 + I * (s : ℂ)) * (deriv (qExp (-θ)) (I * (a : ℂ)) * (-(I * (u : ℂ))))) (z₀ : ℂ) := by
    have hfun : (fun z : ℂ ↦ 2 * negG θ ξ z) = fun z : ℂ ↦
        (1 - I * (s : ℂ)) * qExp (-θ) (I * ((u : ℂ) * z)) +
          (1 + I * (s : ℂ)) * qExp (-θ) (-(I * ((u : ℂ) * z))) :=
      funext (negG_eq_comb_qExp θ ξ)
    rw [hfun]
    exact (hd_e1.const_mul _).add (hd_e2.const_mul _)
  have hd_g : HasDerivAt (negG θ ξ)
      (2⁻¹ * ((1 - I * (s : ℂ)) * (deriv (qExp (-θ)) (-I * (a : ℂ)) * (I * (u : ℂ))) +
        (1 + I * (s : ℂ)) * (deriv (qExp (-θ)) (I * (a : ℂ)) * (-(I * (u : ℂ))))))
      (z₀ : ℂ) :=
    (hd_two_g.const_mul (2⁻¹ : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ring)
  have hlog_eq := logDeriv_qExp_I_add_neg_I_all hq a
  let L : ℂ := logDeriv (qExp (-θ)) (I * (a : ℂ)) + logDeriv (qExp (-θ)) (-I * (a : ℂ))
  have hL_real : L = ((L.re : ℝ) : ℂ) := Complex.ext rfl hlog_eq.1
  have hB1 : (1 + I * (s : ℂ)) * qExp (-θ) (I * (a : ℂ)) =
      I * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ) := by
    rw [qExp_I_mul, hcos_eq]
    linear_combination ((s : ℂ) * qSin (-θ) (a : ℂ)) * Complex.I_sq
  have hB2 : (1 - I * (s : ℂ)) * qExp (-θ) (-I * (a : ℂ)) =
      -I * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ) := by
    rw [qExp_neg_I_mul, hcos_eq]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hder1 : deriv (qExp (-θ)) (-I * (a : ℂ)) =
      logDeriv (qExp (-θ)) (-I * (a : ℂ)) * qExp (-θ) (-I * (a : ℂ)) := by
    rw [logDeriv_apply, div_mul_cancel₀ _ hne2]
  have hder2 : deriv (qExp (-θ)) (I * (a : ℂ)) =
      logDeriv (qExp (-θ)) (I * (a : ℂ)) * qExp (-θ) (I * (a : ℂ)) := by
    rw [logDeriv_apply, div_mul_cancel₀ _ hne1]
  refine ⟨L.re, hlog_eq.2, ?_, hsin_pos⟩
  rw [hd_g.deriv, hder1, hder2]
  calc (2⁻¹ : ℂ) *
        ((1 - I * (s : ℂ)) * (logDeriv (qExp (-θ)) (-I * (a : ℂ)) * qExp (-θ) (-I * (a : ℂ)) *
            (I * (u : ℂ))) +
          (1 + I * (s : ℂ)) * (logDeriv (qExp (-θ)) (I * (a : ℂ)) * qExp (-θ) (I * (a : ℂ)) *
            (-(I * (u : ℂ)))))
      = (2⁻¹ : ℂ) * (I * (u : ℂ)) * logDeriv (qExp (-θ)) (-I * (a : ℂ)) *
            ((1 - I * (s : ℂ)) * qExp (-θ) (-I * (a : ℂ))) +
          (2⁻¹ : ℂ) * (-(I * (u : ℂ))) * logDeriv (qExp (-θ)) (I * (a : ℂ)) *
            ((1 + I * (s : ℂ)) * qExp (-θ) (I * (a : ℂ))) := by ring
    _ = (2⁻¹ : ℂ) * (I * (u : ℂ)) * logDeriv (qExp (-θ)) (-I * (a : ℂ)) *
            (-I * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ)) +
          (2⁻¹ : ℂ) * (-(I * (u : ℂ))) * logDeriv (qExp (-θ)) (I * (a : ℂ)) *
            (I * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ)) := by rw [hB1, hB2]
    _ = ((u : ℂ) / 2 * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ) * L) * (-(I : ℂ) ^ 2) := by
          dsimp only [L]; ring
    _ = ((u : ℂ) / 2 * (1 + (s : ℂ) ^ 2) * qSin (-θ) (a : ℂ) * L) := by
          rw [Complex.I_sq]; ring
    _ = _ := by
          rw [hL_real, hsin_real, ← Complex.ofReal_pow s 2, hs_sq]
          push_cast; rfl

lemma deriv_negG_negZ0_im_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (deriv (negG θ ξ) (negZ0 θ ξ : ℂ)).im = 0 := by
  obtain ⟨r, _, hr, _⟩ := deriv_negG_negZ0_formula hθ hξ0 hξ1
  rw [hr, Complex.ofReal_im]

lemma deriv_negG_negZ0_re_neg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (deriv (negG θ ξ) (negZ0 θ ξ : ℂ)).re < 0 := by
  obtain ⟨r, hr_pos, hr, hsin_pos⟩ := deriv_negG_negZ0_formula hθ hξ0 hξ1
  rw [hr, Complex.ofReal_re]
  have hu : negU ξ < 0 := negU_neg hξ0 hξ1
  have h1γ : 0 < 1 + negGamma ξ := by linarith [negGamma_pos hξ0 hξ1]
  nlinarith [mul_pos (mul_pos h1γ hsin_pos) hr_pos]

lemma deriv_negG_negZ0_ne_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    deriv (negG θ ξ) (negZ0 θ ξ : ℂ) ≠ 0 := fun h0 ↦
  (deriv_negG_negZ0_re_neg hθ hξ0 hξ1).ne (by rw [h0, Complex.zero_re])

/-- Analytic order of $g$ at $z_0$ is $1$ ($z_0$ is a simple zero of $g$). -/
theorem analyticOrderAt_negG_negZ0 {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    analyticOrderAt (negG θ ξ) (negZ0 θ ξ : ℂ) = 1 := by
  let z₀ : ℂ := (negZ0 θ ξ : ℂ)
  have han : AnalyticAt ℂ (negG θ ξ) z₀ := analyticAt_negG_negZ0 hθ ξ
  let ψ : ℂ → ℂ := dslope (negG θ ξ) z₀
  have hψ_an : AnalyticAt ℂ ψ z₀ := han.dslope z₀
  have hψ_ne : ψ z₀ ≠ 0 := by
    dsimp only [ψ]
    rw [dslope_same]
    exact deriv_negG_negZ0_ne_zero hθ hξ0 hξ1
  have hfac : ∀ z : ℂ, negG θ ξ z = (z - z₀) ^ 1 • ψ z := fun z ↦ by
    dsimp only [ψ]
    rw [pow_one, sub_smul_dslope, negG_negZ0 hθ hξ0 hξ1, sub_zero]
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, han.analyticOrderAt_eq_natCast]
  exact ⟨ψ, hψ_an, hψ_ne, Eventually.of_forall hfac⟩

private lemma negR1Quot_num_negZ0_eq {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ num : ℝ, 0 < num ∧
      qCos (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) -
          ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
            qSin (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) =
        (num : ℂ) := by
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hs_pos : 0 < Real.sqrt (negGamma ξ) := Real.sqrt_pos.mpr (negGamma_pos hξ0 hξ1)
  let a : ℝ := -negU ξ * negZ0 θ ξ
  have ha_pos : 0 < a := mul_pos (neg_pos.mpr (negU_neg hξ0 hξ1)) (negZ0_pos θ hξ0 hξ1)
  have ha_lt : a < qCosFirstZero (-θ) := neg_negU_mul_negZ0_lt_qCosFirstZero θ hξ0 hξ1
  have hcos_pos : 0 < (qCos (-θ) (a : ℂ)).re :=
    qCos_ofReal_re_pos_of_mem_Ico hq ⟨ha_pos.le, ha_lt⟩
  have hsin_pos : 0 < (qSin (-θ) (a : ℂ)).re :=
    qSin_ofReal_re_pos_of_mem_Ioo hq ⟨ha_pos, ha_lt⟩
  let num : ℂ :=
    qCos (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) -
      ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ * negZ0 θ ξ : ℝ) : ℂ)
  have him : num.im = 0 := by
    dsimp only [num]
    rw [Complex.ofReal_mul]
    exact negR1Quot_num_real_im_zero hθ ξ (negZ0 θ ξ)
  have hneg : ((negU ξ * negZ0 θ ξ : ℝ) : ℂ) = -(a : ℂ) := by
    dsimp only [a]; push_cast; ring
  have hre :
      num.re = (qCos (-θ) (a : ℂ)).re + (Real.sqrt (negGamma ξ))⁻¹ * (qSin (-θ) (a : ℂ)).re :=
    by
    dsimp only [num]
    rw [hneg, qCos_neg, qSin_neg, ← Complex.ofReal_inv]
    simp only [mul_neg, sub_neg_eq_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨num.re, ?_, Complex.ext rfl him⟩
  rw [hre]
  exact add_pos hcos_pos (mul_pos (inv_pos.mpr hs_pos) hsin_pos)

/-- Positivity of $c = \mathrm{negC}_{\theta, \xi} > 0$ for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem negC_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    0 < negC θ ξ := by
  obtain ⟨num, hnum_pos, hnum_eq⟩ := negR1Quot_num_negZ0_eq hθ hξ0 hξ1
  have hder_im := deriv_negG_negZ0_im_zero hθ hξ0 hξ1
  have hder_neg := deriv_negG_negZ0_re_neg hθ hξ0 hξ1
  have hder_real : deriv (negG θ ξ) (negZ0 θ ξ : ℂ) =
      ((deriv (negG θ ξ) (negZ0 θ ξ : ℂ)).re : ℂ) :=
    Complex.ext rfl hder_im
  rw [negC_def, hnum_eq, hder_real, ← Complex.ofReal_div, Complex.ofReal_re, neg_pos]
  exact div_neg_of_pos_of_neg hnum_pos hder_neg

/-- Lemma 4.8 (`c_non_zero_negtheta`): $c \ne 0$ for $\theta < 0$ and $\xi \in (0, 1)$. -/
theorem negC_ne_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    negC θ ξ ≠ 0 :=
  (negC_pos hθ hξ0 hξ1).ne'

lemma ofReal_negC_eq {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (negC θ ξ : ℂ) =
      -((qCos (-θ) ((negU ξ : ℂ) * (negZ0 θ ξ : ℂ)) -
          ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) *
            qSin (-θ) ((negU ξ : ℂ) * (negZ0 θ ξ : ℂ))) /
        deriv (negG θ ξ) (negZ0 θ ξ : ℂ)) := by
  obtain ⟨num, _, hnum_eq⟩ := negR1Quot_num_negZ0_eq hθ hξ0 hξ1
  have hder_real : deriv (negG θ ξ) (negZ0 θ ξ : ℂ) =
      ((deriv (negG θ ξ) (negZ0 θ ξ : ℂ)).re : ℂ) :=
    Complex.ext rfl (deriv_negG_negZ0_im_zero hθ hξ0 hξ1)
  rw [← Complex.ofReal_mul, negC_def, hnum_eq, hder_real, ← Complex.ofReal_div,
    Complex.ofReal_re, ← Complex.ofReal_neg]

/-- Lemma 4.8 (`z_0_simple`): for $\theta < 0$ and $\xi \in (0, 1)$,
1. $z_0$ is a simple zero of $g$ (`analyticOrderAt (negG θ ξ) z₀ = 1` and
   `deriv (negG θ ξ) z₀ ≠ 0`);
2. $(z_0 - z) \mathrm{negR1Quot}_{\theta, \xi}(z)$ extends analytically across $z_0$ with value
   `negC θ ξ > 0`;
3. `negR1Quot θ ξ` has a simple pole at $z_0$ with residue `-(negC θ ξ)`. -/
theorem z_0_simple {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    analyticOrderAt (negG θ ξ) (negZ0 θ ξ : ℂ) = 1 ∧
      deriv (negG θ ξ) (negZ0 θ ξ : ℂ) ≠ 0 ∧
      0 < negC θ ξ ∧
      negC θ ξ ≠ 0 ∧
      AnalyticAt ℂ
        (fun z : ℂ ↦
          if z = (negZ0 θ ξ : ℂ) then (negC θ ξ : ℂ)
          else ((negZ0 θ ξ : ℂ) - z) * negR1Quot θ ξ z)
        (negZ0 θ ξ : ℂ) ∧
      Tendsto (fun z : ℂ ↦ ((negZ0 θ ξ : ℂ) - z) * negR1Quot θ ξ z)
        (𝓝[≠] (negZ0 θ ξ : ℂ)) (𝓝 (negC θ ξ : ℂ)) ∧
      meromorphicOrderAt (negR1Quot θ ξ) (negZ0 θ ξ : ℂ) = -1 ∧
      TauCeti.Contour.residue (negR1Quot θ ξ) (negZ0 θ ξ : ℂ) = -(negC θ ξ : ℂ) := by
  let z₀ : ℂ := (negZ0 θ ξ : ℂ)
  have hq : 0 < -θ := neg_pos.mpr hθ
  have hord_g := analyticOrderAt_negG_negZ0 hθ hξ0 hξ1
  have hder_ne := deriv_negG_negZ0_ne_zero hθ hξ0 hξ1
  have hc_pos := negC_pos hθ hξ0 hξ1
  have hc_ne := hc_pos.ne'
  have hc_eq := ofReal_negC_eq hθ hξ0 hξ1
  let num : ℂ → ℂ := fun z ↦
    qCos (-θ) ((negU ξ : ℂ) * z) -
      ((Real.sqrt (negGamma ξ) : ℝ)⁻¹ : ℂ) * qSin (-θ) ((negU ξ : ℂ) * z)
  have hnum_an : AnalyticAt ℂ num z₀ := by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ (negU ξ : ℂ) * z) z₀ :=
      analyticAt_const.mul analyticAt_id
    have hnot : -θ < 1 → (negU ξ : ℂ) * z₀ ∉ qPoleSet (-θ) := fun hlt ↦ by
      dsimp only [z₀]; rw [← Complex.ofReal_mul]
      exact ofReal_notMem_qPoleSet hq hlt _
    exact ((analyticAt_qCos_of_pos hq hnot).comp hlin).sub
      (analyticAt_const.mul ((analyticAt_qSin_of_pos hq hnot).comp hlin))
  let ψ : ℂ → ℂ := dslope (negG θ ξ) z₀
  have hψ_an : AnalyticAt ℂ ψ z₀ := (analyticAt_negG_negZ0 hθ ξ).dslope z₀
  have hψ_z₀ : ψ z₀ = deriv (negG θ ξ) z₀ := dslope_same (negG θ ξ) z₀
  have hψ_ne : ψ z₀ ≠ 0 := by rw [hψ_z₀]; exact hder_ne
  let φ : ℂ → ℂ := fun z ↦ -(num z / ψ z)
  have hφ_an : AnalyticAt ℂ φ z₀ := (hnum_an.div hψ_an hψ_ne).neg
  have hφ_z₀ : φ z₀ = (negC θ ξ : ℂ) := by
    dsimp only [φ, num]; rw [hψ_z₀, hc_eq]
  have hφ_ne : φ z₀ ≠ 0 := by
    rw [hφ_z₀]; exact Complex.ofReal_ne_zero.mpr hc_ne
  have hψ_ev : ∀ᶠ z in 𝓝 z₀, ψ z ≠ 0 := hψ_an.continuousAt.eventually_ne hψ_ne
  have hev_ext :
      (fun z : ℂ ↦
          if z = z₀ then (negC θ ξ : ℂ) else (z₀ - z) * negR1Quot θ ξ z) =ᶠ[𝓝 z₀] φ := by
    filter_upwards [hψ_ev] with z hz_ne
    by_cases hz0 : z = z₀
    · subst hz0; simp [hφ_z₀]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
      have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0
      have hg_fac : negG θ ξ z = (z - z₀) * ψ z := by
        have hd := sub_smul_dslope (negG θ ξ) z₀ z
        rw [show negG θ ξ z₀ = 0 from negG_negZ0 hθ hξ0 hξ1, sub_zero, smul_eq_mul] at hd
        exact hd.symm
      rw [negR1Quot_def]
      change (z₀ - z) * (num z / negG θ ξ z) = -(num z / ψ z)
      rw [hg_fac]
      field_simp [hsub_ne, hz_ne]
      ring
  have hext_an : AnalyticAt ℂ
      (fun z : ℂ ↦ if z = z₀ then (negC θ ξ : ℂ) else (z₀ - z) * negR1Quot θ ξ z) z₀ :=
    hφ_an.congr hev_ext.symm
  have hev_punct : (fun z : ℂ ↦ (z₀ - z) * negR1Quot θ ξ z) =ᶠ[𝓝[≠] z₀] φ := by
    filter_upwards [nhdsWithin_le_nhds hψ_ev, self_mem_nhdsWithin] with z hz_ne hz0
    have hz0' : z ≠ z₀ := hz0
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz0'
    have hg_fac : negG θ ξ z = (z - z₀) * ψ z := by
      have hd := sub_smul_dslope (negG θ ξ) z₀ z
      rw [show negG θ ξ z₀ = 0 from negG_negZ0 hθ hξ0 hξ1, sub_zero, smul_eq_mul] at hd
      exact hd.symm
    rw [negR1Quot_def]
    change (z₀ - z) * (num z / negG θ ξ z) = -(num z / ψ z)
    rw [hg_fac]
    field_simp [hsub_ne, hz_ne]
    ring
  have htend : Tendsto (fun z : ℂ ↦ (z₀ - z) * negR1Quot θ ξ z) (𝓝[≠] z₀)
      (𝓝 (negC θ ξ : ℂ)) :=
    (hφ_z₀ ▸ hφ_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_punct.symm
  have hsmul_eq : negR1Quot θ ξ =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-1 : ℤ) • (-φ z) := by
    filter_upwards [hev_punct, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ z₀ := hz0
    have hsub_ne : z₀ - z ≠ 0 := sub_ne_zero.mpr hz0'.symm
    rw [smul_eq_mul, zpow_neg_one, ← hz]
    field_simp [hsub_ne]
    ring
  have hm_quot : MeromorphicAt (negR1Quot θ ξ) z₀ := by
    have h1 : MeromorphicAt (fun z : ℂ ↦ (z - z₀) ^ (-1 : ℤ) • (-φ z)) z₀ := by
      have hid : MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
        (analyticAt_id.sub analyticAt_const).meromorphicAt
      exact (hid.zpow (-1)).smul hφ_an.neg.meromorphicAt
    exact h1.congr hsmul_eq.symm
  have hord_quot : meromorphicOrderAt (negR1Quot θ ξ) z₀ = -1 :=
    (meromorphicOrderAt_eq_int_iff hm_quot).mpr
      ⟨fun z ↦ -φ z, hφ_an.neg, neg_ne_zero.mpr hφ_ne, hsmul_eq⟩
  have hres_quot : TauCeti.Contour.residue (negR1Quot θ ξ) z₀ = -(negC θ ξ : ℂ) := by
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hφ_an.neg hsmul_eq]
    simp [hφ_z₀]
  exact ⟨hord_g, hder_ne, hc_pos, hc_ne, hext_an, htend, hord_quot, hres_quot⟩

end Papers.arxiv_2609_08794

