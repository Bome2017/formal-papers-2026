module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07292.Operators

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Homogeneous Missingness Least Concave Majorant and Three-Regime Envelope

Analytical theory of the homogeneous-missingness variance envelope (`arXiv:2610.07292v1`,
Section 2.2 and Appendices A.3–A.4):

- Auxiliary transcendental function $h(x) = \frac{2x}{1 + x} - \log(1 + x)$ (`lcmAuxFunc`), unique
  positive root $x_\star > 1$ (`xStar`, ), critical observation probability
  $q_\star = (1 + x_\star)^{-1}$ (`qStar`), slope constant $\kappa_\star = q_\star \sqrt{x_\star}$
  (`kappaStar`), and tangency threshold $\tau_q = \sqrt{x_\star q / (1 - q)}$ (`tauThreshold`).
- Closed-form envelope $\overline{\phi}_q$ (`phiBar`, ) and
  **Claim 3**: majorization $\phi_q \le \overline{\phi}_q$ on $[0, 1]$,
  concavity and monotonicity of $\overline{\phi}_q$ on $[0, 1]$ and $[0, \infty)$, and minimality
  among all concave majorants of $\phi_q$ on $[0, 1]$.
- Homogeneous coordinate variance bound via Jensen's inequality,
  monotonicity of $\xi_q(D) = D\,\overline{\phi}_q(R / (2D))$ (**Claim 4**,
  ), and the three-regime upper bound on
  $\frac{1}{\mu}\overline{\phi}_q(\frac{R\mu}{2})$ used in Corollary 3.

## Main declarations

- `Papers.arxiv_2610_07292.lcmAuxFunc`, `Papers.arxiv_2610_07292.xStar`,
  `Papers.arxiv_2610_07292.qStar`, `Papers.arxiv_2610_07292.kappaStar`,
  `Papers.arxiv_2610_07292.tauThreshold`, `Papers.arxiv_2610_07292.phiBar`
- `Papers.arxiv_2610_07292.phiProfile_le_phiBar`,
  `Papers.arxiv_2610_07292.concaveOn_Icc_phiBar`,
  `Papers.arxiv_2610_07292.concaveOn_Ici_phiBar`,
  `Papers.arxiv_2610_07292.monotoneOn_Ici_phiBar`,
  `Papers.arxiv_2610_07292.phiBar_le_of_concaveOn_majorant`
- `Papers.arxiv_2610_07292.coordVarFactor_const_le`,
  `Papers.arxiv_2610_07292.xiEnvelope`,
  `Papers.arxiv_2610_07292.monotoneOn_Ioi_xiEnvelope`,
  `Papers.arxiv_2610_07292.simplifiedRegimeExponent`,
  `Papers.arxiv_2610_07292.div_mu_mul_phiBar_le_simplified`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Section 2.2 & App. A.3–A.4:
  - , , :
    `lcmAuxFunc`, `existsUnique_pos_lcmAuxFunc_eq_zero`, `xStar`, `qStar`, `kappaStar`,
    `tauThreshold`, `phiBar`, `phiProfile_le_phiBar`, `concaveOn_Icc_phiBar`,
    `phiBar_le_of_concaveOn_majorant`.
  - : `coordVarFactor_const_le`.
  - , : `xiEnvelope`, `monotoneOn_Ioi_xiEnvelope`.
  - , ,
    , ,
    , :
    `simplifiedRegimeExponent`, `div_mu_mul_phiBar_le_simplified`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open Set Filter
open scoped BigOperators Topology

/-! ### Critical root $x_\star$ and thresholds $q_\star, \kappa_\star, \tau_q$ -/

/-- Auxiliary function $h(x) := \frac{2x}{1 + x} - \log(1 + x)$. -/
noncomputable def lcmAuxFunc (x : ℝ) : ℝ :=
  2 * x / (1 + x) - Real.log (1 + x)

lemma lcmAuxFunc_def (x : ℝ) : lcmAuxFunc x = 2 * x / (1 + x) - Real.log (1 + x) := rfl

@[simp] lemma lcmAuxFunc_zero : lcmAuxFunc 0 = 0 := by simp [lcmAuxFunc]

private lemma hasDerivAt_lcmAuxFunc {x : ℝ} (hx : -1 < x) :
    HasDerivAt lcmAuxFunc ((1 - x) / (1 + x) ^ 2) x := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hdiv := h1.div h2 hpos.ne'
  have hlog := h2.log hpos.ne'
  refine (hdiv.sub hlog).congr_deriv ?_
  field_simp [hpos.ne']
  ring

private lemma strictMonoOn_Icc_lcmAuxFunc : StrictMonoOn lcmAuxFunc (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun x hx ↦ ?_
  · intro y hy
    exact (hasDerivAt_lcmAuxFunc (by linarith [hy.1])).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    rw [(hasDerivAt_lcmAuxFunc (by linarith [hx.1])).deriv]
    exact div_pos (by linarith [hx.2]) (sq_pos_of_pos (by linarith [hx.1]))

private lemma strictAntiOn_Ici_lcmAuxFunc : StrictAntiOn lcmAuxFunc (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ fun x hx ↦ ?_
  · intro y hy
    have hy' : 1 ≤ y := hy
    exact (hasDerivAt_lcmAuxFunc (by linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    have hx' : 1 < x := hx
    rw [(hasDerivAt_lcmAuxFunc (by linarith)).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))

/-- Unique existence of the positive root $x_\star > 0$ of $h(x) = \frac{2x}{1 + x} - \log(1 + x)
= 0$. -/
theorem existsUnique_pos_lcmAuxFunc_eq_zero : ∃! x : ℝ, 0 < x ∧ lcmAuxFunc x = 0 := by
  have h1_pos : 0 < lcmAuxFunc 1 := by
    have hlt := strictMonoOn_Icc_lcmAuxFunc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    rwa [lcmAuxFunc_zero] at hlt
  let b : ℝ := Real.exp 2 - 1
  have hb_gt : 1 < b := by
    have he := Real.add_one_le_exp 2
    dsimp only [b]; linarith
  have hb_neg : lcmAuxFunc b < 0 := by
    have h1b : 1 + b = Real.exp 2 := by dsimp only [b]; ring
    rw [lcmAuxFunc_def, h1b, Real.log_exp]
    have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    have hsimp : 2 * b / Real.exp 2 - 2 = -2 / Real.exp 2 := by
      dsimp only [b]; field_simp [hexp_ne]; ring
    rw [hsimp]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.exp_pos 2)
  have hcont : ContinuousOn (fun x ↦ -lcmAuxFunc x) (Set.Icc 1 b) := fun x hx ↦
    ((hasDerivAt_lcmAuxFunc (by linarith [hx.1])).continuousAt.continuousWithinAt).neg
  have hivt : (0 : ℝ) ∈ (fun x ↦ -lcmAuxFunc x) '' Set.Icc 1 b :=
    intermediate_value_Icc hb_gt.le hcont ⟨by linarith, by linarith⟩
  rcases hivt with ⟨x₀, hx₀_mem, hx₀_eq⟩
  have hx₀_zero : lcmAuxFunc x₀ = 0 := by linarith
  have hx₀_gt1 : 1 < x₀ := lt_of_le_of_ne hx₀_mem.1 fun h ↦ by
    subst h; linarith
  refine ⟨x₀, ⟨by linarith, hx₀_zero⟩, ?_⟩
  rintro y ⟨hy_pos, hy_zero⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · exfalso
    have hpos := strictMonoOn_Icc_lcmAuxFunc ⟨le_rfl, zero_le_one⟩ ⟨hy_pos.le, hy1⟩ hy_pos
    linarith [lcmAuxFunc_zero]
  · exact strictAntiOn_Ici_lcmAuxFunc.injOn hy1.le hx₀_gt1.le (hy_zero.trans hx₀_zero.symm)

/-- Unique positive root $x_\star > 1$ of $\frac{2x}{1 + x} - \log(1 + x) = 0$. -/
noncomputable def xStar : ℝ := existsUnique_pos_lcmAuxFunc_eq_zero.choose

lemma xStar_pos : 0 < xStar := existsUnique_pos_lcmAuxFunc_eq_zero.choose_spec.1.1

lemma lcmAuxFunc_xStar : lcmAuxFunc xStar = 0 :=
  existsUnique_pos_lcmAuxFunc_eq_zero.choose_spec.1.2

lemma one_lt_xStar : 1 < xStar := by
  by_contra hle
  push Not at hle
  have hpos := strictMonoOn_Icc_lcmAuxFunc ⟨le_rfl, zero_le_one⟩ ⟨xStar_pos.le, hle⟩ xStar_pos
  linarith [lcmAuxFunc_zero, lcmAuxFunc_xStar]

lemma log_one_add_xStar : Real.log (1 + xStar) = 2 * xStar / (1 + xStar) := by
  have h := lcmAuxFunc_xStar
  rw [lcmAuxFunc_def] at h
  linarith

private lemma lcmAuxFunc_nonneg_of_le_xStar {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ xStar) :
    0 ≤ lcmAuxFunc x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · exact (lcmAuxFunc_zero ▸ strictMonoOn_Icc_lcmAuxFunc
        ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hpos).le
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [lcmAuxFunc_xStar]
    · exact (lcmAuxFunc_xStar ▸ strictAntiOn_Ici_lcmAuxFunc hx1.le one_lt_xStar.le hlt).le

/-- Critical missingness threshold $q_\star := (1 + x_\star)^{-1} \in (0, \frac{1}{2})$. -/
noncomputable def qStar : ℝ := 1 / (1 + xStar)

lemma qStar_def : qStar = 1 / (1 + xStar) := rfl

lemma qStar_pos : 0 < qStar := div_pos zero_lt_one (by linarith [one_lt_xStar])

lemma qStar_lt_half : qStar < 1 / 2 := by
  rw [qStar_def]
  exact one_div_lt_one_div_of_lt zero_lt_two (by linarith [one_lt_xStar])

lemma qStar_lt_one : qStar < 1 := qStar_lt_half.trans (by norm_num)

/-- Critical slope constant $\kappa_\star := \frac{\sqrt{x_\star}}{1 + x_\star} = q_\star
\sqrt{x_\star}$. -/
noncomputable def kappaStar : ℝ := Real.sqrt xStar / (1 + xStar)

lemma kappaStar_def : kappaStar = Real.sqrt xStar / (1 + xStar) := rfl

lemma kappaStar_pos : 0 < kappaStar :=
  div_pos (Real.sqrt_pos.mpr xStar_pos) (by linarith [one_lt_xStar])

/-- Tangency threshold $\tau_q := \sqrt{x_\star q / (1 - q)}$. -/
noncomputable def tauThreshold (q : ℝ) : ℝ :=
  Real.sqrt (xStar * q / (1 - q))

lemma tauThreshold_def (q : ℝ) : tauThreshold q = Real.sqrt (xStar * q / (1 - q)) := rfl

lemma tauThreshold_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < tauThreshold q := by
  rw [tauThreshold_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos xStar_pos hq0) (sub_pos.mpr hq1))

lemma tauThreshold_lt_one {q : ℝ} (hq0 : 0 < q) (hq : q < qStar) : tauThreshold q < 1 := by
  have hq1 : q < 1 := hq.trans qStar_lt_one
  have h1x : 0 < 1 + xStar := by linarith [one_lt_xStar]
  have hmul : q * (1 + xStar) < 1 := by
    rw [qStar_def] at hq
    exact (lt_div_iff₀ h1x).mp hq
  have hdiv : xStar * q / (1 - q) < 1 := by
    rw [div_lt_one (sub_pos.mpr hq1)]
    linarith
  rw [tauThreshold_def]
  calc Real.sqrt (xStar * q / (1 - q))
      < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg xStar_pos.le hq0.le) (sub_nonneg.mpr hq1.le))
          hdiv
    _ = 1 := Real.sqrt_one

private lemma gamma_mul_tauThreshold_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) / q * tauThreshold q ^ 2 = xStar := by
  have hnn : 0 ≤ xStar * q / (1 - q) :=
    div_nonneg (mul_nonneg xStar_pos.le hq0.le) (sub_nonneg.mpr hq1.le)
  rw [tauThreshold_def, Real.sq_sqrt hnn]
  have hq_ne : q ≠ 0 := hq0.ne'
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [hq_ne, h1q_ne]

/-! ### Closed-form least concave majorant $\overline{\phi}_q$ and Claim 3 -/

/-- Closed-form least concave majorant $\overline{\phi}_q$ of $\phi_q$ extended by $\log(1 / q)$
for $s > 1$. -/
noncomputable def phiBar (q s : ℝ) : ℝ :=
  if 1 < s then Real.log (1 / q)
  else if qStar ≤ q then s * Real.log (1 / q)
  else if s ≤ tauThreshold q then 2 * kappaStar * Real.sqrt ((1 - q) / q) * s
  else phiProfile q s

lemma phiBar_def (q s : ℝ) :
    phiBar q s =
      if 1 < s then Real.log (1 / q)
      else if qStar ≤ q then s * Real.log (1 / q)
      else if s ≤ tauThreshold q then 2 * kappaStar * Real.sqrt ((1 - q) / q) * s
      else phiProfile q s := rfl

@[simp] lemma phiBar_zero_right (q : ℝ) : phiBar q 0 = 0 := by
  rw [phiBar_def]
  have h1 : ¬ (1 : ℝ) < 0 := by norm_num
  have htau : (0 : ℝ) ≤ tauThreshold q := Real.sqrt_nonneg _
  simp [h1, htau]

lemma phiBar_of_one_le {q s : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hs : 1 ≤ s) :
    phiBar q s = Real.log (1 / q) := by
  rw [phiBar_def]
  rcases lt_or_eq_of_le hs with hlt | rfl
  · simp [hlt]
  · simp only [lt_irrefl, ↓reduceIte]
    split_ifs with hq_ge htau
    · ring
    · exfalso
      exact not_le.mpr (tauThreshold_lt_one hq.1 (not_le.mp hq_ge)) htau
    · exact phiProfile_one_right hq.1

lemma phiBar_eq_phiBar_min_one {q s : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    phiBar q s = phiBar q (min s 1) := by
  rcases le_or_gt s 1 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs.le, phiBar_of_one_le hq hs.le, phiBar_of_one_le hq le_rfl]

private lemma linear_tau_eq_phiProfile_tau {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    2 * kappaStar * Real.sqrt ((1 - q) / q) * tauThreshold q =
      phiProfile q (tauThreshold q) := by
  rw [phiProfile_def, gamma_mul_tauThreshold_sq hq0 hq1, log_one_add_xStar, kappaStar_def,
    tauThreshold_def]
  have h1 : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq1.le) hq0.le
  rw [mul_assoc (2 * (Real.sqrt xStar / (1 + xStar))), ← Real.sqrt_mul h1]
  have hmul : (1 - q) / q * (xStar * q / (1 - q)) = xStar := by
    have hq_ne : q ≠ 0 := hq0.ne'
    have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp [hq_ne, h1q_ne]
  rw [hmul]
  have hsq : Real.sqrt xStar * Real.sqrt xStar = xStar := Real.mul_self_sqrt xStar_pos.le
  calc 2 * (Real.sqrt xStar / (1 + xStar)) * Real.sqrt xStar
      = 2 * (Real.sqrt xStar * Real.sqrt xStar) / (1 + xStar) := by ring
    _ = 2 * xStar / (1 + xStar) := by rw [hsq]

private lemma hasDerivAt_phiProfile_div {q s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ phiProfile q u / u)
      (lcmAuxFunc ((1 - q) / q * s ^ 2) / s ^ 2) s := by
  let γ : ℝ := (1 - q) / q
  have hγ : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hq1) hq0.le
  have hden_pos : 0 < 1 + γ * s ^ 2 := by nlinarith [sq_nonneg s]
  have hquad : HasDerivAt (fun u : ℝ ↦ 1 + γ * u ^ 2) (2 * γ * s) s := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hsq.const_mul γ).const_add (1 : ℝ)
  have hphi : HasDerivAt (phiProfile q) (2 * γ * s / (1 + γ * s ^ 2)) s := by
    rw [show phiProfile q = fun u ↦ Real.log (1 + γ * u ^ 2) from funext (phiProfile_def q)]
    exact (hquad.log hden_pos.ne').congr_deriv (by ring)
  refine (hphi.div (hasDerivAt_id s) hs.ne').congr_deriv ?_
  rw [lcmAuxFunc_def, phiProfile_def]
  dsimp only [γ, id_eq]
  have hs_ne : s ≠ 0 := hs.ne'
  have hd_ne : 1 + (1 - q) / q * s ^ 2 ≠ 0 := hden_pos.ne'
  field_simp [hs_ne, hd_ne]

private lemma monotoneOn_phiProfile_div {q b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb_gamma : (1 - q) / q * b ^ 2 ≤ xStar) :
    phiProfile q a / a ≤ phiProfile q b / b := by
  have hmono : MonotoneOn (fun u : ℝ ↦ phiProfile q u / u) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ fun u hu ↦ ?_
    · intro u hu
      exact (hasDerivAt_phiProfile_div hq0 hq1 (lt_of_lt_of_le ha hu.1)).continuousAt
        |>.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_phiProfile_div hq0 hq1 (ha.trans hu.1)).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc] at hu
      have hu_pos : 0 < u := ha.trans hu.1
      rw [(hasDerivAt_phiProfile_div hq0 hq1 hu_pos).deriv]
      have hγ : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq1) hq0.le
      have hug : (1 - q) / q * u ^ 2 ≤ xStar := by
        have hsq : u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hu_pos.le hu.2.le 2
        exact (mul_le_mul_of_nonneg_left hsq hγ).trans hb_gamma
      exact div_nonneg (lcmAuxFunc_nonneg_of_le_xStar (mul_nonneg hγ (sq_nonneg u)) hug)
        (sq_nonneg u)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Majorant property of $\overline{\phi}_q$: for all $q \in (0, 1]$ and $s \in [0, 1]$,
$\phi_q(s) \le \overline{\phi}_q(s)$. -/
theorem phiProfile_le_phiBar {q s : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phiProfile q s ≤ phiBar q s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp
  rw [phiBar_def, ite_eq_right (not_lt.mpr hs.2)]
  split_ifs with hq_ge htau
  · have hgamma_le : (1 - q) / q * 1 ^ 2 ≤ xStar := by
      rw [one_pow, mul_one, div_le_iff₀ hq.1]
      have h1x : 0 < 1 + xStar := by linarith [one_lt_xStar]
      rw [qStar_def] at hq_ge
      linarith [(div_le_iff₀ h1x).mp hq_ge]
    have hdiv := monotoneOn_phiProfile_div hq.1 hq.2 hs_pos hs.2 hgamma_le
    rw [phiProfile_one_right hq.1, div_one] at hdiv
    linarith [(div_le_iff₀ hs_pos).mp hdiv]
  · have hq1 : q < 1 := (not_le.mp hq_ge).trans qStar_lt_one
    have hgamma_tau : (1 - q) / q * tauThreshold q ^ 2 ≤ xStar :=
      (gamma_mul_tauThreshold_sq hq.1 hq1).le
    have hdiv := monotoneOn_phiProfile_div hq.1 hq.2 hs_pos htau hgamma_tau
    have htau_pos := tauThreshold_pos hq.1 hq1
    have hslope : phiProfile q (tauThreshold q) / tauThreshold q =
        2 * kappaStar * Real.sqrt ((1 - q) / q) := by
      rw [← linear_tau_eq_phiProfile_tau hq.1 hq1]
      exact mul_div_cancel_right₀ _ htau_pos.ne'
    rw [hslope] at hdiv
    exact (div_le_iff₀ hs_pos).mp hdiv
  · exact le_rfl

/-- Concavity of $\overline{\phi}_q$ on $[0, 1]$ for all $q \in (0, 1]$. -/
theorem concaveOn_Icc_phiBar {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (phiBar q) := by
  by_cases hq_ge : qStar ≤ q
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hval : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiBar q u = u * Real.log (1 / q) := fun u hu ↦ by
      rw [phiBar_def, ite_eq_right (not_lt.mpr hu.2), ite_eq_left hq_ge]
    have hcomb_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc 0 1) hx hy ha hb hab
    rw [hval x hx, hval y hy, hval _ hcomb_mem]
    simp only [smul_eq_mul]
    linarith [show (a * x + b * y) * Real.log (1 / q) =
      a * (x * Real.log (1 / q)) + b * (y * Real.log (1 / q)) by ring]
  · have hq_lt : q < qStar := not_le.mp hq_ge
    have hq1 : q < 1 := hq_lt.trans qStar_lt_one
    let τ := tauThreshold q
    let γ := (1 - q) / q
    have hτ0 : 0 < τ := tauThreshold_pos hq.1 hq1
    have hτ1 : τ < 1 := tauThreshold_lt_one hq.1 hq_lt
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hq1) hq.1
    let g : ℝ → ℝ := fun s ↦
      if s ≤ τ then 2 * kappaStar * Real.sqrt γ * s else phiProfile q s
    let g' : ℝ → ℝ := fun s ↦
      if s ≤ τ then 2 * kappaStar * Real.sqrt γ else 2 * γ * s / (1 + γ * s ^ 2)
    have hg_eq : Set.EqOn g (phiBar q) (Set.Icc 0 1) := fun s hs ↦ by
      dsimp only [g]
      rw [phiBar_def, ite_eq_right (not_lt.mpr hs.2), ite_eq_right hq_ge]
    have hjoin : 2 * kappaStar * Real.sqrt γ * τ = phiProfile q τ :=
      linear_tau_eq_phiProfile_tau hq.1 hq1
    have hjoin' : 2 * γ * τ / (1 + γ * τ ^ 2) = 2 * kappaStar * Real.sqrt γ := by
      have hgτ2 : γ * τ ^ 2 = xStar := gamma_mul_tauThreshold_sq hq.1 hq1
      have hgτ : γ * τ = Real.sqrt γ * Real.sqrt xStar := by
        dsimp only [τ]
        rw [tauThreshold_def]
        calc γ * Real.sqrt (xStar * q / (1 - q))
            = Real.sqrt (γ ^ 2) * Real.sqrt (xStar * q / (1 - q)) := by
              rw [Real.sqrt_sq hγ_pos.le]
          _ = Real.sqrt (γ ^ 2 * (xStar * q / (1 - q))) := (Real.sqrt_mul (sq_nonneg γ) _).symm
          _ = Real.sqrt (γ * xStar) := by
              congr 1
              dsimp only [γ]
              have hq_ne : q ≠ 0 := hq.1.ne'
              have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
              field_simp [hq_ne, h1q_ne]
          _ = Real.sqrt γ * Real.sqrt xStar := Real.sqrt_mul hγ_pos.le xStar
      rw [hgτ2, kappaStar_def, show 2 * γ * τ = 2 * (γ * τ) by ring, hgτ]
      ring
    have hphi_cont : Continuous (phiProfile q) := by
      rw [show phiProfile q = fun u ↦ Real.log (1 + γ * u ^ 2) from funext (phiProfile_def q)]
      exact Continuous.log (continuous_const.add (continuous_const.mul (continuous_pow 2)))
        fun u ↦ ne_of_gt (by nlinarith [sq_nonneg u])
    have hg_cont : Continuous g :=
      Continuous.if_le (continuous_const.mul continuous_id) hphi_cont
        continuous_id continuous_const (fun s hs ↦ by rw [hs]; exact hjoin)
    have hphi_deriv : ∀ u : ℝ, HasDerivAt (phiProfile q) (2 * γ * u / (1 + γ * u ^ 2)) u := by
      intro u
      have hden_pos : 0 < 1 + γ * u ^ 2 := by nlinarith [sq_nonneg u]
      have hquad : HasDerivAt (fun t : ℝ ↦ 1 + γ * t ^ 2) (2 * γ * u) u := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hsq.const_mul γ).const_add (1 : ℝ)
      rw [show phiProfile q = fun t ↦ Real.log (1 + γ * t ^ 2) from funext (phiProfile_def q)]
      exact (hquad.log hden_pos.ne').congr_deriv (by ring)
    have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := by
      intro s hs
      rcases lt_trichotomy s τ with hlt | hseq | hgt
      · have hlin : HasDerivAt (fun u : ℝ ↦ 2 * kappaStar * Real.sqrt γ * u)
            (2 * kappaStar * Real.sqrt γ) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * kappaStar * Real.sqrt γ)
        have hev : g =ᶠ[𝓝 s] fun u ↦ 2 * kappaStar * Real.sqrt γ * u := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
          exact ite_eq_left (le_of_lt hu)
        simpa only [g', ite_eq_left hlt.le] using hlin.congr_of_eventuallyEq hev
      · have hlin_w : HasDerivWithinAt g (2 * kappaStar * Real.sqrt γ) (Set.Iic s) s := by
          have hlin : HasDerivWithinAt (fun u : ℝ ↦ 2 * kappaStar * Real.sqrt γ * u)
              (2 * kappaStar * Real.sqrt γ) (Set.Iic s) s := by
            simpa using ((hasDerivAt_id s).const_mul (2 * kappaStar * Real.sqrt γ))
              |>.hasDerivWithinAt
          exact hlin.congr (fun u hu ↦ ite_eq_left (hseq ▸ hu)) (ite_eq_left hseq.le)
        have hphi_w : HasDerivWithinAt g (2 * kappaStar * Real.sqrt γ) (Set.Ici s) s := by
          have hp := (hphi_deriv s).hasDerivWithinAt (s := Set.Ici s)
          have hjs : 2 * γ * s / (1 + γ * s ^ 2) = 2 * kappaStar * Real.sqrt γ := by
            simpa only [hseq] using hjoin'
          rw [hjs] at hp
          refine hp.congr (fun u hu ↦ ?_) ?_
          · rcases eq_or_lt_of_le (hu : s ≤ u) with hsu | hgt
            · rw [← hsu, hseq]
              exact (ite_eq_left le_rfl).trans hjoin
            · exact ite_eq_right (not_le.mpr (hseq ▸ hgt))
          · rw [hseq]
            exact (ite_eq_left le_rfl).trans hjoin
        have hunion := hlin_w.union hphi_w
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        simpa only [g', ite_eq_left hseq.le] using hunion
      · have hev : g =ᶠ[𝓝 s] phiProfile q := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
          exact ite_eq_right (not_le.mpr hu)
        simpa only [g', ite_eq_right (not_le.mpr hgt)] using
          (hphi_deriv s).congr_of_eventuallyEq hev
    have hanti_tail : ∀ {u v : ℝ}, τ ≤ u → u ≤ v →
        2 * γ * v / (1 + γ * v ^ 2) ≤ 2 * γ * u / (1 + γ * u ^ 2) := by
      intro u v hu huv
      have hu_pos : 0 < u := lt_of_lt_of_le hτ0 hu
      have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have hd1 : 0 < 1 + γ * u ^ 2 := by positivity
      have hd2 : 0 < 1 + γ * v ^ 2 := by positivity
      have hguv : 1 ≤ γ * u * v := by
        have h1 : xStar ≤ γ * u * v := by
          rw [← gamma_mul_tauThreshold_sq hq.1 hq1]
          change (1 - q) / q * τ ^ 2 ≤ γ * u * v
          have hmul_uv : τ ^ 2 ≤ u * v := by nlinarith
          calc γ * τ ^ 2 ≤ γ * (u * v) := mul_le_mul_of_nonneg_left hmul_uv hγ_pos.le
            _ = γ * u * v := by ring
        linarith [one_lt_xStar]
      have hdiff : 0 ≤ 2 * γ * u / (1 + γ * u ^ 2) - 2 * γ * v / (1 + γ * v ^ 2) := by
        have hrew : 2 * γ * u / (1 + γ * u ^ 2) - 2 * γ * v / (1 + γ * v ^ 2) =
            2 * γ * (v - u) * (γ * u * v - 1) / ((1 + γ * u ^ 2) * (1 + γ * v ^ 2)) := by
          field_simp [hd1.ne', hd2.ne']
          ring
        rw [hrew]
        refine div_nonneg ?_ (mul_pos hd1 hd2).le
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr huv)) (sub_nonneg.mpr hguv)
      linarith
    have hg'_anti : AntitoneOn (deriv g) (interior (Set.Icc 0 1)) := by
      rw [interior_Icc]
      intro u hu v hv huv
      rw [(hg_deriv u hu).deriv, (hg_deriv v hv).deriv]
      dsimp only [g']
      split_ifs with hvτ huτ huτ'
      · exact le_rfl
      · exfalso; linarith
      · rw [← hjoin']
        exact hanti_tail le_rfl (le_of_lt (not_le.mp hvτ))
      · exact hanti_tail (le_of_lt (not_le.mp huτ')) huv
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
      rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
    exact (hg'_anti.concaveOn_of_deriv (convex_Icc 0 1) hg_cont.continuousOn hg_diff).congr hg_eq

private lemma monotoneOn_Icc_phiBar {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (phiBar q) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  by_cases hq_ge : qStar ≤ q
  · rw [phiBar_def, ite_eq_right (not_lt.mpr hu.2), ite_eq_left hq_ge,
      phiBar_def, ite_eq_right (not_lt.mpr hv.2), ite_eq_left hq_ge]
    have hlog : 0 ≤ Real.log (1 / q) :=
      Real.log_nonneg ((one_le_div hq.1).mpr hq.2)
    exact mul_le_mul_of_nonneg_right huv hlog
  · have hq_lt : q < qStar := not_le.mp hq_ge
    have hq1 : q < 1 := hq_lt.trans qStar_lt_one
    have hγ : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq.2) hq.1.le
    have hc : 0 ≤ 2 * kappaStar * Real.sqrt ((1 - q) / q) :=
      mul_nonneg (by linarith [kappaStar_pos]) (Real.sqrt_nonneg _)
    have hphi_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → phiProfile q a ≤ phiProfile q b := by
      intro a b ha hab
      rw [phiProfile_def, phiProfile_def]
      refine Real.log_le_log (by nlinarith [sq_nonneg a]) ?_
      have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      nlinarith
    rw [phiBar_def, ite_eq_right (not_lt.mpr hu.2), ite_eq_right hq_ge,
      phiBar_def, ite_eq_right (not_lt.mpr hv.2), ite_eq_right hq_ge]
    split_ifs with huτ hvτ hvτ'
    · exact mul_le_mul_of_nonneg_left huv hc
    · calc 2 * kappaStar * Real.sqrt ((1 - q) / q) * u
          ≤ 2 * kappaStar * Real.sqrt ((1 - q) / q) * tauThreshold q :=
            mul_le_mul_of_nonneg_left huτ hc
        _ = phiProfile q (tauThreshold q) := linear_tau_eq_phiProfile_tau hq.1 hq1
        _ ≤ phiProfile q v :=
            hphi_mono (tauThreshold_pos hq.1 hq1).le (le_of_lt (not_le.mp hvτ))
    · exfalso; linarith
    · exact hphi_mono hu.1 huv

/-- Monotonicity of $\overline{\phi}_q$ on $[0, \infty)$ for $q \in (0, 1]$. -/
theorem monotoneOn_Ici_phiBar {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (phiBar q) (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  rw [phiBar_eq_phiBar_min_one hq (s := u), phiBar_eq_phiBar_min_one hq (s := v)]
  exact monotoneOn_Icc_phiBar hq
    ⟨le_min (hu : 0 ≤ u) zero_le_one, min_le_right _ _⟩
    ⟨le_min (hv : 0 ≤ v) zero_le_one, min_le_right _ _⟩
    (min_le_min_right 1 huv)

/-- Concavity of $\overline{\phi}_q$ on $[0, \infty)$ for $q \in (0, 1]$. -/
theorem concaveOn_Ici_phiBar {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (phiBar q) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [phiBar_eq_phiBar_min_one hq (s := x), phiBar_eq_phiBar_min_one hq (s := y),
    phiBar_eq_phiBar_min_one hq (s := a • x + b • y)]
  simp only [smul_eq_mul]
  have hx_mem : min x 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hx zero_le_one, min_le_right _ _⟩
  have hy_mem : min y 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hy zero_le_one, min_le_right _ _⟩
  have hconc := (concaveOn_Icc_phiBar hq).2 hx_mem hy_mem ha hb hab
  simp only [smul_eq_mul] at hconc
  have hmin_le : a * min x 1 + b * min y 1 ≤ min (a * x + b * y) 1 := by
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc a * min x 1 + b * min y 1
          ≤ a * 1 + b * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = 1 := by linarith
  have hcomb_mem : a * min x 1 + b * min y 1 ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hx_mem hy_mem ha hb hab
  have hmin_mem : min (a * x + b * y) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) zero_le_one, min_le_right _ _⟩
  exact hconc.trans (monotoneOn_Icc_phiBar hq hcomb_mem hmin_mem hmin_le)

/-- Least concave majorant minimality of $\overline{\phi}_q$: any concave majorant $g$ of
$\phi_q$ on $[0, 1]$ satisfies $\overline{\phi}_q(s) \le g(s)$ for all $s \in [0, 1]$. -/
theorem phiBar_le_of_concaveOn_majorant {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hg_maj : ∀ s ∈ Set.Icc (0 : ℝ) 1, phiProfile q s ≤ g s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    phiBar q s ≤ g s := by
  have hg0 : 0 ≤ g 0 := by simpa using hg_maj 0 ⟨le_rfl, zero_le_one⟩
  rw [phiBar_def, ite_eq_right (not_lt.mpr hs.2)]
  split_ifs with hq_ge htau
  · have hcomb := hg_conc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcomb
    have hg1 : Real.log (1 / q) ≤ g 1 := by
      simpa [phiProfile_one_right hq.1] using hg_maj 1 ⟨zero_le_one, le_rfl⟩
    nlinarith [sub_nonneg.mpr hs.2, hs.1]
  · have hq_lt : q < qStar := not_le.mp hq_ge
    have hq1 : q < 1 := hq_lt.trans qStar_lt_one
    have hτ0 : 0 < tauThreshold q := tauThreshold_pos hq.1 hq1
    have hτ1 : tauThreshold q < 1 := tauThreshold_lt_one hq.1 hq_lt
    have hw1 : 0 ≤ s / tauThreshold q := div_nonneg hs.1 hτ0.le
    have hw0 : 0 ≤ 1 - s / tauThreshold q :=
      sub_nonneg.mpr ((div_le_one hτ0).mpr htau)
    have hcomb := hg_conc.2 ⟨le_rfl, zero_le_one⟩ ⟨hτ0.le, hτ1.le⟩ hw0 hw1 (sub_add_cancel 1 _)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ s hτ0.ne'] at hcomb
    have hgτ : phiProfile q (tauThreshold q) ≤ g (tauThreshold q) :=
      hg_maj _ ⟨hτ0.le, hτ1.le⟩
    rw [← linear_tau_eq_phiProfile_tau hq.1 hq1] at hgτ
    have hlin_le : 2 * kappaStar * Real.sqrt ((1 - q) / q) * s ≤
        s / tauThreshold q * g (tauThreshold q) := by
      calc 2 * kappaStar * Real.sqrt ((1 - q) / q) * s
          = (s / tauThreshold q) *
              (2 * kappaStar * Real.sqrt ((1 - q) / q) * tauThreshold q) := by
            field_simp [hτ0.ne']
        _ ≤ (s / tauThreshold q) * g (tauThreshold q) :=
            mul_le_mul_of_nonneg_left hgτ hw1
    nlinarith
  · exact hg_maj s hs

lemma phiBar_nonneg {q s : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hs : 0 ≤ s) :
    0 ≤ phiBar q s := by
  simpa only [phiBar_zero_right] using monotoneOn_Ici_phiBar hq le_rfl hs hs

lemma phiBar_le_log_inv {q s : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hs : 0 ≤ s) :
    phiBar q s ≤ Real.log (1 / q) := by
  rw [phiBar_eq_phiBar_min_one hq, ← phiBar_of_one_le hq le_rfl]
  exact monotoneOn_Ici_phiBar hq (le_min hs zero_le_one) zero_le_one (min_le_right s 1)

/-! ### Homogeneous coordinate variance bound and perspective monotonicity -/

/-- Homogeneous coordinate variance bound: for $d \ge 1$, $R \ge 0$, and $q \in (0, 1]$, every
coordinate variance factor under homogeneous observation probability $q$ satisfies
$$b_j((q, \ldots, q), R) \le \frac{1}{q} \exp\Bigl\{ (d - 1)\,\overline{\phi}_q\Bigl(
\frac{R}{2(d - 1)}\Bigr)\Bigr\}.$$ -/
theorem coordVarFactor_const_le {d : ℕ} (hd : 1 ≤ d) {R q : ℝ} (hR : 0 ≤ R)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (j : Fin d) :
    coordVarFactor (fun _ : Fin d ↦ q) R j ≤
      (1 / q) * Real.exp (((d : ℝ) - 1) * phiBar q (R / (2 * ((d : ℝ) - 1)))) := by
  rw [coordVarFactor_def]
  refine csSup_le ⟨_, ⟨0, zero_mem_varFeasibleSet hR, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg zero_le_one hq.1.le)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have herase : (Finset.univ.erase j : Finset (Fin 1)) = ∅ := by
      ext k; simp [Fin.eq_zero k, Fin.eq_zero j]
    rw [herase]; simp
  · have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hcard : ((Finset.univ.erase j).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hd, Nat.cast_one]
    have hmaj : ∑ k ∈ Finset.univ.erase j, phiProfile q (s k) ≤
        ∑ k ∈ Finset.univ.erase j, phiBar q (s k) :=
      Finset.sum_le_sum fun k _ ↦ phiProfile_le_phiBar hq (hs.1 k)
    let w : Fin d → ℝ := fun _ ↦ 1 / ((d : ℝ) - 1)
    have hw_nn : ∀ k ∈ Finset.univ.erase j, 0 ≤ w k :=
      fun _ _ ↦ div_nonneg zero_le_one hd_sub_pos.le
    have hw_sum : ∑ k ∈ Finset.univ.erase j, w k = 1 := by
      simp only [w, Finset.sum_const, nsmul_eq_mul, hcard]
      exact mul_one_div_cancel hd_sub_pos.ne'
    have hjensen := (concaveOn_Ici_phiBar hq).le_map_sum hw_nn hw_sum
      fun k _ ↦ (hs.1 k).1
    simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hsum_er_le : ∑ k ∈ Finset.univ.erase j, s k ≤ R / 2 := by
      have h0 : 0 ≤ s j := (hs.1 j).1
      have hall := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)
      linarith [hs.2]
    have havg_nn : 0 ≤ 1 / ((d : ℝ) - 1) * ∑ k ∈ Finset.univ.erase j, s k :=
      mul_nonneg (div_nonneg zero_le_one hd_sub_pos.le)
        (Finset.sum_nonneg fun k _ ↦ (hs.1 k).1)
    have havg_le : 1 / ((d : ℝ) - 1) * ∑ k ∈ Finset.univ.erase j, s k ≤
        R / (2 * ((d : ℝ) - 1)) := by
      calc 1 / ((d : ℝ) - 1) * ∑ k ∈ Finset.univ.erase j, s k
          ≤ 1 / ((d : ℝ) - 1) * (R / 2) :=
            mul_le_mul_of_nonneg_left hsum_er_le (div_nonneg zero_le_one hd_sub_pos.le)
        _ = R / (2 * ((d : ℝ) - 1)) := by field_simp [hd_sub_pos.ne']
    have hrhs_nn : 0 ≤ R / (2 * ((d : ℝ) - 1)) :=
      div_nonneg hR (mul_nonneg zero_le_two hd_sub_pos.le)
    have hmono := monotoneOn_Ici_phiBar hq havg_nn hrhs_nn havg_le
    have hmul_j := mul_le_mul_of_nonneg_left (hjensen.trans hmono) hd_sub_pos.le
    rw [← mul_assoc, mul_one_div_cancel hd_sub_pos.ne', one_mul] at hmul_j
    exact hmaj.trans hmul_j

/-- Perspective envelope $\xi_q(D) := D\,\overline{\phi}_q\bigl(\frac{R}{2 D}\bigr)$. -/
noncomputable def xiEnvelope (R q D : ℝ) : ℝ :=
  D * phiBar q (R / (2 * D))

lemma xiEnvelope_def (R q D : ℝ) : xiEnvelope R q D = D * phiBar q (R / (2 * D)) := rfl

/-- Perspective monotonicity: for all $R \ge 0$ and $q \in (0, 1]$, the map
$D \mapsto D\,\overline{\phi}_q\bigl(\frac{R}{2 D}\bigr)$ is non-decreasing on $(0, \infty)$. -/
theorem monotoneOn_Ioi_xiEnvelope {R q : ℝ} (hR : 0 ≤ R) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (xiEnvelope R q) (Set.Ioi (0 : ℝ)) := by
  intro D₁ hD₁ D₂ hD₂ hle
  have hD₁_pos : 0 < D₁ := hD₁
  have hD₂_pos : 0 < D₂ := hD₂
  rw [xiEnvelope_def, xiEnvelope_def]
  let v := R / (2 * D₁)
  have hv_nn : 0 ≤ v := div_nonneg hR (by positivity)
  have ha : 0 ≤ D₁ / D₂ := div_nonneg hD₁_pos.le hD₂_pos.le
  have hb : 0 ≤ 1 - D₁ / D₂ := sub_nonneg.mpr ((div_le_one hD₂_pos).mpr hle)
  have hconc := (concaveOn_Ici_phiBar hq).2 hv_nn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ha hb
    (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, phiBar_zero_right] at hconc
  have harg : D₁ / D₂ * v = R / (2 * D₂) := by
    dsimp only [v]
    field_simp [hD₁_pos.ne', hD₂_pos.ne']
  rw [harg] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hD₂_pos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hD₂_pos.ne'] at hmul

/-! ### Three-regime simplification of $\frac{1}{\mu}\overline{\phi}_q(\frac{R\mu}{2})$ -/

/-- Three-regime rate exponent. -/
noncomputable def simplifiedRegimeExponent (C R μ q : ℝ) : ℝ :=
  if R * μ ≤ Real.sqrt q then C * (R / Real.sqrt q) * Real.log (2 - q)
  else if R * μ ≤ 1 then (C / μ) * Real.log (1 + (1 - q) / q * R ^ 2 * μ ^ 2)
  else (C / μ) * Real.log (1 / q)

lemma simplifiedRegimeExponent_def (C R μ q : ℝ) :
    simplifiedRegimeExponent C R μ q =
      if R * μ ≤ Real.sqrt q then C * (R / Real.sqrt q) * Real.log (2 - q)
      else if R * μ ≤ 1 then (C / μ) * Real.log (1 + (1 - q) / q * R ^ 2 * μ ^ 2)
      else (C / μ) * Real.log (1 / q) := rfl

lemma simplifiedRegimeExponent_nonneg {C R μ q : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hμ : 0 < μ)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ simplifiedRegimeExponent C R μ q := by
  rw [simplifiedRegimeExponent_def]
  split_ifs
  · exact mul_nonneg (mul_nonneg hC (div_nonneg hR (Real.sqrt_nonneg q)))
      (Real.log_nonneg (by linarith [hq.2]))
  · have hγ : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq.2) hq.1.le
    exact mul_nonneg (div_nonneg hC hμ.le)
      (Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hγ (sq_nonneg R)) (sq_nonneg μ)]))
  · exact mul_nonneg (div_nonneg hC hμ.le) (Real.log_nonneg ((one_le_div hq.1).mpr hq.2))

private noncomputable def upperSimplConst : ℝ :=
  let cI := max (kappaStar / Real.log (2 - qStar)) (1 / qStar)
  let c' := kappaStar * (2 * Real.sqrt xStar + 1 / Real.sqrt (1 - qStar))
  let cII := max (max c' 1) (1 / qStar)
  max (max cI cII) 1

private lemma one_le_upperSimplConst : 1 ≤ upperSimplConst := le_max_right _ _

private lemma log_two_sub_ge_half_one_sub {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - q) / 2 ≤ Real.log (2 - q) := by
  have h2q_pos : 0 < 2 - q := by linarith [hq.2]
  have hinv_le := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h2q_pos)
  rw [one_div, Real.log_inv] at hinv_le
  have h1 : (1 - q) / (2 - q) ≤ Real.log (2 - q) := by
    have hrew : 1 - (2 - q)⁻¹ = (1 - q) / (2 - q) := by field_simp [h2q_pos.ne']; ring
    linarith
  have h2 : (1 - q) / 2 ≤ (1 - q) / (2 - q) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hq.2) h2q_pos (by linarith [hq.1])
  exact h2.trans h1

/-- Universal three-regime upper bound on
$\frac{1}{\mu}\overline{\phi}_q\bigl(\frac{R\mu}{2}\bigr)$. -/
theorem div_mu_mul_phiBar_le_simplified :
    ∃ C : ℝ, 0 < C ∧ ∀ {R μ q : ℝ}, 0 ≤ R → 0 < μ → q ∈ Set.Ioc (0 : ℝ) 1 →
      (1 / μ) * phiBar q (R * μ / 2) ≤ simplifiedRegimeExponent C R μ q := by
  refine ⟨upperSimplConst, lt_of_lt_of_le zero_lt_one one_le_upperSimplConst, ?_⟩
  intro R μ q hR hμ hq
  let C := upperSimplConst
  let cI := max (kappaStar / Real.log (2 - qStar)) (1 / qStar)
  let c' := kappaStar * (2 * Real.sqrt xStar + 1 / Real.sqrt (1 - qStar))
  let cII := max (max c' 1) (1 / qStar)
  have hcI_le : cI ≤ C := (le_max_left cI cII).trans (le_max_left _ 1)
  have hcII_le : cII ≤ C := (le_max_right cI cII).trans (le_max_left _ 1)
  have h1_le_C : 1 ≤ C := one_le_upperSimplConst
  have hlog2q_nn : 0 ≤ Real.log (2 - q) := Real.log_nonneg (by linarith [hq.2])
  have hlog_inv_le : Real.log (1 / q) ≤ (1 - q) / q := by
    have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hq.1)
    have hrew : 1 / q - 1 = (1 - q) / q := by field_simp [hq.1.ne']
    linarith
  unfold simplifiedRegimeExponent
  split_ifs with hreg1 hreg2
  · -- Regime I: R * μ ≤ √q
    by_cases hq_ge : qStar ≤ q
    · have hx2 : R * μ / 2 ≤ 1 := by
        have hsq : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq.2
        linarith
      rw [phiBar_def, ite_eq_right (not_lt.mpr hx2), ite_eq_left hq_ge]
      have hK_eq : (1 / μ) * (R * μ / 2 * Real.log (1 / q)) = (R / 2) * Real.log (1 / q) := by
        field_simp [hμ.ne']
      rw [hK_eq]
      have hstep1 : (R / 2) * Real.log (1 / q) ≤ (R / q) * Real.log (2 - q) := by
        calc (R / 2) * Real.log (1 / q)
            ≤ (R / 2) * ((1 - q) / q) :=
              mul_le_mul_of_nonneg_left hlog_inv_le (div_nonneg hR zero_le_two)
          _ = (R / q) * ((1 - q) / 2) := by ring
          _ ≤ (R / q) * Real.log (2 - q) :=
              mul_le_mul_of_nonneg_left (log_two_sub_ge_half_one_sub hq)
                (div_nonneg hR hq.1.le)
      have hstep2 : (R / q) * Real.log (2 - q) ≤
          (1 / qStar) * (R / Real.sqrt q) * Real.log (2 - q) := by
        have hq_inv : 1 / q ≤ 1 / qStar := one_div_le_one_div_of_le qStar_pos hq_ge
        have hsq_le : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq.2
        have hR_le : R ≤ R / Real.sqrt q :=
          le_div_self hR (Real.sqrt_pos.mpr hq.1) hsq_le
        calc (R / q) * Real.log (2 - q)
            = (1 / q) * R * Real.log (2 - q) := by ring
          _ ≤ (1 / qStar) * (R / Real.sqrt q) * Real.log (2 - q) := by
              refine mul_le_mul_of_nonneg_right ?_ hlog2q_nn
              exact mul_le_mul hq_inv hR_le hR (div_nonneg zero_le_one qStar_pos.le)
      have hcI_2 : 1 / qStar ≤ C := (le_max_right _ _).trans hcI_le
      refine (hstep1.trans hstep2).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcI_2 (div_nonneg hR (Real.sqrt_nonneg q))) hlog2q_nn
    · have hq_lt : q < qStar := not_le.mp hq_ge
      have hq1 : q < 1 := hq_lt.trans qStar_lt_one
      have hsq_le_tau : Real.sqrt q ≤ tauThreshold q := by
        rw [tauThreshold_def]
        refine Real.sqrt_le_sqrt ?_
        have h1 : 1 ≤ xStar / (1 - q) :=
          (one_le_div (sub_pos.mpr hq1)).mpr (by linarith [one_lt_xStar, hq.1])
        calc q = 1 * q := (one_mul q).symm
          _ ≤ (xStar / (1 - q)) * q := mul_le_mul_of_nonneg_right h1 hq.1.le
          _ = xStar * q / (1 - q) := by ring
      have hRμ_nn : 0 ≤ R * μ := mul_nonneg hR hμ.le
      have hx_tau : R * μ / 2 ≤ tauThreshold q := by linarith
      have hx_le1 : R * μ / 2 ≤ 1 := hx_tau.trans (tauThreshold_lt_one hq.1 hq_lt).le
      rw [phiBar_def, ite_eq_right (not_lt.mpr hx_le1), ite_eq_right hq_ge, ite_eq_left hx_tau]
      have hK_eq : (1 / μ) * (2 * kappaStar * Real.sqrt ((1 - q) / q) * (R * μ / 2)) =
          kappaStar * R * Real.sqrt ((1 - q) / q) := by
        field_simp [hμ.ne']
      rw [hK_eq]
      have hsqrt_le : Real.sqrt ((1 - q) / q) ≤ 1 / Real.sqrt q := by
        rw [Real.sqrt_div (sub_nonneg.mpr hq.2)]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr (by linarith [hq.1]))
          (Real.sqrt_nonneg q)
      have hlog_qstar_pos : 0 < Real.log (2 - qStar) :=
        Real.log_pos (by linarith [qStar_lt_one])
      have hlog_mono : Real.log (2 - qStar) ≤ Real.log (2 - q) :=
        Real.log_le_log (by linarith [qStar_lt_one]) (by linarith)
      have hcI_1 : kappaStar / Real.log (2 - qStar) ≤ C := (le_max_left _ _).trans hcI_le
      calc kappaStar * R * Real.sqrt ((1 - q) / q)
          ≤ kappaStar * R * (1 / Real.sqrt q) :=
            mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg kappaStar_pos.le hR)
        _ = (kappaStar / Real.log (2 - qStar)) * (R / Real.sqrt q) * Real.log (2 - qStar) := by
            field_simp [hlog_qstar_pos.ne']
        _ ≤ C * (R / Real.sqrt q) * Real.log (2 - q) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right hcI_1 (div_nonneg hR (Real.sqrt_nonneg q)))
              hlog_mono hlog_qstar_pos.le
              (mul_nonneg (by linarith) (div_nonneg hR (Real.sqrt_nonneg q)))
  · -- Regime II: √q < R * μ ≤ 1
    have hx_gt : Real.sqrt q < R * μ := not_le.mp hreg1
    have hq1 : q < 1 := by
      by_contra hge1
      have hqe : q = 1 := le_antisymm hq.2 (not_lt.mp hge1)
      subst hqe; simp at hx_gt; linarith
    have hx2_le1 : R * μ / 2 ≤ 1 := by linarith
    let γ := (1 - q) / q
    have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hq1) hq.1
    have harg_eq : 1 + (1 - q) / q * R ^ 2 * μ ^ 2 = 1 + γ * (R * μ) ^ 2 := by
      dsimp only [γ]; ring
    rw [harg_eq]
    have hlog_rhs_nn : 0 ≤ Real.log (1 + γ * (R * μ) ^ 2) :=
      Real.log_nonneg (by nlinarith [mul_nonneg hγ_pos.le (sq_nonneg (R * μ))])
    by_cases hq_ge : qStar ≤ q
    · rw [phiBar_def, ite_eq_right (not_lt.mpr hx2_le1), ite_eq_left hq_ge]
      have hK_eq : (1 / μ) * (R * μ / 2 * Real.log (1 / q)) =
          (R * μ / μ) * (Real.log (1 / q) / 2) := by ring
      rw [hK_eq]
      have hlog_half : Real.log (1 / q) / 2 ≤ (1 / qStar) * Real.log (2 - q) := by
        have hq_inv : 1 / q ≤ 1 / qStar := one_div_le_one_div_of_le qStar_pos hq_ge
        calc Real.log (1 / q) / 2
            ≤ ((1 - q) / q) / 2 := div_le_div_of_nonneg_right hlog_inv_le zero_le_two
          _ = (1 / q) * ((1 - q) / 2) := by ring
          _ ≤ (1 / qStar) * Real.log (2 - q) :=
              mul_le_mul hq_inv (log_two_sub_ge_half_one_sub hq)
                (div_nonneg (sub_nonneg.mpr hq.2) zero_le_two)
                (div_nonneg zero_le_one qStar_pos.le)
      have h2q_le : 2 - q ≤ 1 + γ * (R * μ) ^ 2 := by
        have hq_lt_sq : q < (R * μ) ^ 2 := by
          have hsq := pow_lt_pow_left₀ hx_gt (Real.sqrt_nonneg q) (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt hq.1.le] at hsq
        have hdiv1 : 1 < (R * μ) ^ 2 / q := (one_lt_div hq.1).mpr hq_lt_sq
        have h1q_le : 1 - q ≤ γ * (R * μ) ^ 2 := by
          calc 1 - q = (1 - q) * 1 := (mul_one _).symm
            _ ≤ (1 - q) * ((R * μ) ^ 2 / q) :=
                mul_le_mul_of_nonneg_left hdiv1.le (sub_nonneg.mpr hq.2)
            _ = γ * (R * μ) ^ 2 := by dsimp only [γ]; ring
        linarith
      have hlog_le : Real.log (2 - q) ≤ Real.log (1 + γ * (R * μ) ^ 2) :=
        Real.log_le_log (by linarith [hq.2]) h2q_le
      have hcII_3 : 1 / qStar ≤ C := (le_max_right _ _).trans hcII_le
      calc (R * μ / μ) * (Real.log (1 / q) / 2)
          ≤ (1 / μ) * ((1 / qStar) * Real.log (2 - q)) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hreg2 hμ.le) hlog_half
              (div_nonneg (Real.log_nonneg ((one_le_div hq.1).mpr hq.2)) zero_le_two)
              (div_nonneg zero_le_one hμ.le)
        _ ≤ (1 / μ) * (C * Real.log (1 + γ * (R * μ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcII_3 hlog_le hlog2q_nn (by linarith))
              (div_nonneg zero_le_one hμ.le)
        _ = (C / μ) * Real.log (1 + γ * (R * μ) ^ 2) := by ring
    · have hq_lt : q < qStar := not_le.mp hq_ge
      rw [phiBar_def, ite_eq_right (not_lt.mpr hx2_le1), ite_eq_right hq_ge]
      split_ifs with hx_tau
      · let y := R * μ * Real.sqrt γ
        have hy_pos : 0 < y :=
          mul_pos (lt_of_le_of_lt (Real.sqrt_nonneg q) hx_gt) (Real.sqrt_pos.mpr hγ_pos)
        have hy_sq : y ^ 2 = γ * (R * μ) ^ 2 := by
          dsimp only [y]; rw [mul_pow, Real.sq_sqrt hγ_pos.le]; ring
        have hy_lo : Real.sqrt (1 - qStar) < y := by
          have h1 : Real.sqrt q * Real.sqrt γ = Real.sqrt (1 - q) := by
            rw [← Real.sqrt_mul hq.1.le]
            congr 1; dsimp only [γ]; field_simp [hq.1.ne']
          have h2 : Real.sqrt (1 - qStar) < Real.sqrt (1 - q) :=
            Real.sqrt_lt_sqrt (sub_nonneg.mpr qStar_lt_one.le) (by linarith)
          calc Real.sqrt (1 - qStar) < Real.sqrt q * Real.sqrt γ := h2.trans_eq h1.symm
            _ < R * μ * Real.sqrt γ := mul_lt_mul_of_pos_right hx_gt (Real.sqrt_pos.mpr hγ_pos)
        have hy_hi : y ≤ 2 * Real.sqrt xStar := by
          have htau_gamma : tauThreshold q * Real.sqrt γ = Real.sqrt xStar := by
            rw [tauThreshold_def, ← Real.sqrt_mul (div_nonneg (mul_nonneg xStar_pos.le hq.1.le)
              (sub_nonneg.mpr hq1.le))]
            congr 1; dsimp only [γ]
            have hq_ne : q ≠ 0 := hq.1.ne'
            have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
            field_simp [hq_ne, h1q_ne]
          calc R * μ * Real.sqrt γ
              ≤ (2 * tauThreshold q) * Real.sqrt γ :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg γ)
            _ = 2 * (tauThreshold q * Real.sqrt γ) := by ring
            _ = 2 * Real.sqrt xStar := by rw [htau_gamma]
        have hlog_lb : y ^ 2 / (1 + y ^ 2) ≤ Real.log (1 + y ^ 2) := by
          have h1y : 0 < 1 + y ^ 2 := by positivity
          have hinv := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1y)
          rw [one_div, Real.log_inv] at hinv
          have hrew : 1 - (1 + y ^ 2)⁻¹ = y ^ 2 / (1 + y ^ 2) := by
            field_simp [h1y.ne']; ring
          linarith
        have hy_le_log : y ≤ (2 * Real.sqrt xStar + 1 / Real.sqrt (1 - qStar)) *
            Real.log (1 + γ * (R * μ) ^ 2) := by
          have h1 : y ≤ (y + 1 / y) * Real.log (1 + y ^ 2) := by
            have hmul := mul_le_mul_of_nonneg_left hlog_lb
              (add_nonneg hy_pos.le (div_nonneg zero_le_one hy_pos.le))
            have hid : (y + 1 / y) * (y ^ 2 / (1 + y ^ 2)) = y := by
              have h1y : 1 + y ^ 2 ≠ 0 := by positivity
              field_simp [hy_pos.ne', h1y]; ring
            rwa [hid] at hmul
          have hinv_y : 1 / y ≤ 1 / Real.sqrt (1 - qStar) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (sub_pos.mpr qStar_lt_one)) hy_lo.le
          rw [hy_sq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (add_le_add hy_hi hinv_y) hlog_rhs_nn)
        have hc'_le : c' ≤ C := ((le_max_left c' 1).trans (le_max_left _ _)).trans hcII_le
        calc (1 / μ) * (2 * kappaStar * Real.sqrt γ * (R * μ / 2))
            = (kappaStar / μ) * y := by dsimp only [y]; ring
          _ ≤ (kappaStar / μ) *
                ((2 * Real.sqrt xStar + 1 / Real.sqrt (1 - qStar)) *
                  Real.log (1 + γ * (R * μ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hy_le_log (div_nonneg kappaStar_pos.le hμ.le)
          _ = (c' / μ) * Real.log (1 + γ * (R * μ) ^ 2) := by dsimp only [c']; ring
          _ ≤ (C / μ) * Real.log (1 + γ * (R * μ) ^ 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc'_le hμ.le) hlog_rhs_nn
      · rw [phiProfile_def]
        have hle_arg : 1 + γ * (R * μ / 2) ^ 2 ≤ 1 + γ * (R * μ) ^ 2 := by
          have hquarter : (R * μ / 2) ^ 2 ≤ (R * μ) ^ 2 := by nlinarith [sq_nonneg (R * μ)]
          nlinarith
        have hlog_le : Real.log (1 + γ * (R * μ / 2) ^ 2) ≤ Real.log (1 + γ * (R * μ) ^ 2) :=
          Real.log_le_log (by positivity) hle_arg
        calc (1 / μ) * Real.log (1 + γ * (R * μ / 2) ^ 2)
            ≤ (1 / μ) * Real.log (1 + γ * (R * μ) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_one hμ.le)
          _ ≤ (C / μ) * Real.log (1 + γ * (R * μ) ^ 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1_le_C hμ.le) hlog_rhs_nn
  · -- Regime III: R * μ > 1
    have hphi_le := phiBar_le_log_inv hq (by positivity : 0 ≤ R * μ / 2)
    have hlog_nn : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq.1).mpr hq.2)
    calc (1 / μ) * phiBar q (R * μ / 2)
        ≤ (1 / μ) * Real.log (1 / q) :=
          mul_le_mul_of_nonneg_left hphi_le (div_nonneg zero_le_one hμ.le)
      _ ≤ (C / μ) * Real.log (1 / q) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1_le_C hμ.le) hlog_nn

end Papers.arxiv_2610_07292
