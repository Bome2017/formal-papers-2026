module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.TransportEstimates

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Smooth Majorant `r_η` for `[Q[W_η]]_-` on `[0, b_η]`

Extraction of uniform `Q`-estimate parameters from `TransportEstimates` and construction of the
smooth nonnegative majorant `rRaw` strictly exceeding `[Q[W_η]]_-` on `[0, b_η]` for §4 (Step 3)
of Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded mass property"*
(`arXiv:2608.21053`).

## Main declarations

- `negQZeroConst`, `negQZeroEta`, `negQExpConst`, `bStarPosEta`, `negSlopeEta`: extracted uniform
  estimate parameters from `TransportEstimates`.
- `rOneParam`, `rBump`, `rBeta1`, `rBeta3`, `rTerm0`, `rTerm1`, `rTerm2`, `rTerm3`, `rRaw`:
  components of the smooth majorant `r_η`.
- `negPart_QOp_WTransport_lt_rRaw_on_Icc`: strict majorization `[Q[W_η]]_- < r_η` on `[0, b_η]`.

## Source correspondence & errata

- Compiled source `main.tex` §4, Step 3 (`\cref{prop:transport}`).
  Errata: None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2608_21053

/-! ### 1. Extracted Uniform Estimate Parameters -/

/-- Constant `C > 0` bounding `[Q[W_η]]_- ≤ C η` on `[0, a_η⁻¹]`. -/
def negQZeroConst : ℝ :=
  Classical.choose exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a

/-- Positivity of `negQZeroConst`. -/
theorem negQZeroConst_pos : 0 < negQZeroConst :=
  (Classical.choose_spec exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a).1

/-- Threshold `η₀ ∈ (0, 1/10)` for the `O(η)` bound on `[Q[W_η]]_-` over `[0, a_η⁻¹]`. -/
def negQZeroEta : ℝ :=
  Classical.choose (Classical.choose_spec exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a).2

/-- Membership `negQZeroEta ∈ (0, 1/10)`. -/
theorem negQZeroEta_mem : negQZeroEta ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
  (Classical.choose_spec
    (Classical.choose_spec exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a).2).1

/-- Pointwise bound `[Q[W_η]]_- ≤ negQZeroConst * η` on `[0, a_η⁻¹]`. -/
theorem negQZero_bound {η x : ℝ} (hη : η ∈ Set.Ioo 0 negQZeroEta)
    (hx : x ∈ Set.Icc 0 (aParam η)⁻¹) (w : EllipticFiber) :
    max (-(QOp (WTransport η) x w)) 0 ≤ negQZeroConst * η :=
  (Classical.choose_spec
    (Classical.choose_spec exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a).2).2 η hη x hx w

/-- Constant `C > 0` in `[Q[W_η]]_- ≤ C q² t² e^{-t/4}` on `[a_η⁻¹, b_η]` for `t ≥ 1`. -/
def negQExpConst : ℝ :=
  Classical.choose exists_negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_one_le_t

/-- Positivity of `negQExpConst`. -/
theorem negQExpConst_pos : 0 < negQExpConst :=
  (Classical.choose_spec exists_negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_one_le_t).1

/-- Pointwise bound `[Q[W_η]]_- ≤ negQExpConst * q² t² e^{-t/4}` when `t ≥ 1`. -/
theorem negQExp_bound {η x : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (hx : x ∈ Set.Icc (aParam η)⁻¹ (bParam η)) (ht : 1 ≤ tTransport η x) (w : EllipticFiber) :
    max (-(QOp (WTransport η) x w)) 0 ≤
      negQExpConst * qTransport η x ^ 2 * tTransport η x ^ 2 * Real.exp (-(tTransport η x) / 4) :=
  (Classical.choose_spec
    exists_negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_one_le_t).2 η hη x hx ht w

/-- Threshold `η₀ ∈ (0, 1/10)` ensuring `Q[W_η] > 0` on `[b_η, x_η^*]`. -/
def bStarPosEta : ℝ := Classical.choose exists_QOp_WTransport_pos_on_Icc_bParam_xStar

/-- Membership `bStarPosEta ∈ (0, 1/10)`. -/
theorem bStarPosEta_mem : bStarPosEta ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
  (Classical.choose_spec exists_QOp_WTransport_pos_on_Icc_bParam_xStar).1

/-- Strict positivity `0 < Q[W_η]` on `[b_η, x_η^*]` for `η ∈ (0, bStarPosEta)`. -/
theorem QOp_WTransport_pos_on_bStar {η x : ℝ} (hη : η ∈ Set.Ioo 0 bStarPosEta)
    (hx : x ∈ Set.Icc (bParam η) (xStarParam η)) (w : EllipticFiber) :
    0 < QOp (WTransport η) x w :=
  (Classical.choose_spec exists_QOp_WTransport_pos_on_Icc_bParam_xStar).2 η hη x hx w

/-- Threshold `η₀ ∈ (0, 1/10)` ensuring `[(W_η)_x]_- ≤ 1/8` everywhere. -/
def negSlopeEta : ℝ :=
  Classical.choose (exists_negPart_deriv_WTransport_le (1 / 8) (by norm_num))

/-- Membership `negSlopeEta ∈ (0, 1/10)`. -/
theorem negSlopeEta_mem : negSlopeEta ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
  (Classical.choose_spec (exists_negPart_deriv_WTransport_le (1 / 8) (by norm_num))).1

/-- Uniform negative slope bound `[(W_η)_x]_- ≤ 1/8` for `η ∈ (0, negSlopeEta)`. -/
theorem negPart_deriv_WTransport_le_eighth {η : ℝ} (hη : η ∈ Set.Ioo 0 negSlopeEta)
    (x : ℝ) (w : EllipticFiber) : max (-(deriv (fun s ↦ WTransport η s w) x)) 0 ≤ 1 / 8 :=
  (Classical.choose_spec (exists_negPart_deriv_WTransport_le (1 / 8) (by norm_num))).2 η hη x w

/-! ### 2. Smooth Majorant `rRaw` and Support Properties -/

/-- Strict majorant coefficient `max negQZeroConst 2 + 1`. -/
def constMajCoeff : ℝ := max negQZeroConst 2 + 1

/-- Definitional inequality `negQZeroConst < constMajCoeff`. -/
theorem negQZeroConst_lt_constMajCoeff : negQZeroConst < constMajCoeff := by
  rw [constMajCoeff]; linarith [le_max_left negQZeroConst 2]

/-- Strict inequality `2 < constMajCoeff`. -/
theorem two_lt_constMajCoeff : 2 < constMajCoeff := by
  rw [constMajCoeff]; linarith [le_max_right negQZeroConst 2]

/-- Positivity of `constMajCoeff`. -/
theorem constMajCoeff_pos : 0 < constMajCoeff := by
  linarith [two_lt_constMajCoeff]

/-- Transition parameter `R_1(η) = √(log (1/η))` separating `t ≤ 1` and `t ≥ 1`. -/
def rOneParam (η : ℝ) : ℝ := Real.sqrt (Real.log (1 / η))

/-- Definitional formula for `rOneParam`. -/
theorem rOneParam_def (η : ℝ) : rOneParam η = Real.sqrt (Real.log (1 / η)) := by
  rw [rOneParam]

/-- Smooth plateau cutoff `rBump η` equal to `1` on `[0, b_η]` and `0` outside
`[-1/4, b_η + (2 a_η)⁻¹]`. -/
def rBump (η x : ℝ) : ℝ :=
  chiCutoff (4 * x + 1) * (1 - chiCutoff (2 * aParam η * (x - bParam η)))

/-- Definitional formula for `rBump`. -/
theorem rBump_def (η x : ℝ) :
    rBump η x = chiCutoff (4 * x + 1) * (1 - chiCutoff (2 * aParam η * (x - bParam η))) := by
  rw [rBump]

/-- Smooth partition function activating the `t ≤ 1` terms when `q_lin ≥ R_1(η) - 1`. -/
def rBeta1 (η x : ℝ) : ℝ := chiCutoff (qLin η x - (rOneParam η - 1))

/-- Definitional formula for `rBeta1`. -/
theorem rBeta1_def (η x : ℝ) : rBeta1 η x = chiCutoff (qLin η x - (rOneParam η - 1)) := by
  rw [rBeta1]

/-- Smooth partition function activating the `t ≥ 1` term when `q_lin ≤ R_1(η) + 1`. -/
def rBeta3 (η x : ℝ) : ℝ := 1 - chiCutoff (qLin η x - rOneParam η)

/-- Definitional formula for `rBeta3`. -/
theorem rBeta3_def (η x : ℝ) : rBeta3 η x = 1 - chiCutoff (qLin η x - rOneParam η) := by
  rw [rBeta3]

/-- Constant `O(η)` majorant term in `rRaw`. -/
def rTerm0 (η x : ℝ) : ℝ := constMajCoeff * η * rBump η x

/-- Definitional formula for `rTerm0`. -/
theorem rTerm0_def (η x : ℝ) : rTerm0 η x = constMajCoeff * η * rBump η x := by
  rw [rTerm0]

/-- Polynomial `2 κ q² t` majorant term in `rRaw` for `t ≤ 1`. -/
def rTerm1 (η x : ℝ) : ℝ :=
  rBump η x * rBeta1 η x * (2 * kappaTransport * qLin η x ^ 2 * tLin η x)

/-- Definitional formula for `rTerm1`. -/
theorem rTerm1_def (η x : ℝ) :
    rTerm1 η x = rBump η x * rBeta1 η x * (2 * kappaTransport * qLin η x ^ 2 * tLin η x) := by
  rw [rTerm1]

/-- Exponential-tail majorant term in `rRaw` for `t ≤ 1`. -/
def rTerm2 (η x : ℝ) : ℝ :=
  rBump η x * rBeta1 η x * (heatTransConstOut * kappaTransport *
    Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
      (qLin η x ^ 2 + (1 - rBeta1 η x)) * tLin η x)))

/-- Definitional formula for `rTerm2`. -/
theorem rTerm2_def (η x : ℝ) :
    rTerm2 η x = rBump η x * rBeta1 η x * (heatTransConstOut * kappaTransport *
      Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
        (qLin η x ^ 2 + (1 - rBeta1 η x)) * tLin η x))) := by
  rw [rTerm2]

/-- Exponential-decay majorant term in `rRaw` for `t ≥ 1`. -/
def rTerm3 (η x : ℝ) : ℝ :=
  rBump η x * rBeta3 η x *
    (negQExpConst * qLin η x ^ 2 * tLin η x ^ 2 * Real.exp (-(tLin η x) / 4))

/-- Definitional formula for `rTerm3`. -/
theorem rTerm3_def (η x : ℝ) :
    rTerm3 η x = rBump η x * rBeta3 η x *
      (negQExpConst * qLin η x ^ 2 * tLin η x ^ 2 * Real.exp (-(tLin η x) / 4)) := by
  rw [rTerm3]

/-- Smooth nonnegative majorant `r_η(x)` exceeding `[Q[W_η]]_-` on `[0, b_η]` and supported in
`[-1/4, b_η + (2 a_η)⁻¹] ⊆ (-1/2, b_η + 1/2)`. -/
def rRaw (η x : ℝ) : ℝ := rTerm0 η x + rTerm1 η x + rTerm2 η x + rTerm3 η x

/-- Definitional formula for `rRaw`. -/
theorem rRaw_def (η x : ℝ) :
    rRaw η x = rTerm0 η x + rTerm1 η x + rTerm2 η x + rTerm3 η x := by
  rw [rRaw]

/-- Lower bound `2 < rOneParam η` for `0 < η < 1/100`. -/
theorem two_lt_rOneParam {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 100) :
    2 < rOneParam η := by
  have h100 : (100 : ℝ) < 1 / η := (lt_div_iff₀ hη0).mpr (by linarith)
  have hexp4 : Real.exp 4 < 100 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 2]
  have hlog4 : 4 < Real.log (1 / η) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (hexp4.trans h100)
  rw [rOneParam_def, Real.lt_sqrt (by norm_num)]
  linarith

/-- Lower bound `2 < aParam η` for `0 < η < κ / 8`. -/
theorem two_lt_aParam {η : ℝ} (hη0 : 0 < η) (hη : η < kappaTransport / 8) :
    2 < aParam η := by
  rw [aParam_def, Real.lt_sqrt (by norm_num), lt_div_iff₀ (mul_pos two_pos hη0)]
  linarith

/-- Separation `3 * rOneParam η < qZeroParam η` for `0 < η < 1/100`. -/
theorem three_rOneParam_lt_qZeroParam {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 100) :
    3 * rOneParam η < qZeroParam η := by
  have hη1 : η < 1 / 10 := by linarith
  have hsq : (3 * rOneParam η) ^ 2 < qZeroParam η ^ 2 := by
    rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0, mul_pow, rOneParam_def,
      Real.sq_sqrt (by linarith [log_inv_gt_two hη0 hη1])]
    have hinv : (9 : ℝ) < 1 + (η ^ 2)⁻¹ := by
      have : (10000 : ℝ) < (η ^ 2)⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hη0)]; nlinarith
      linarith
    nlinarith [log_inv_gt_two hη0 hη1]
  have h1 : 0 ≤ 3 * rOneParam η := by
    rw [rOneParam_def]; positivity
  nlinarith [ten_lt_qZeroParam hη0 hη1]

/-- Strict positivity of the denominator appearing inside `rTerm2`. -/
theorem rBeta1_denom_pos {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 100) (x : ℝ) :
    0 < 2 * heatTransConstOut * kappaTransport * (qLin η x ^ 2 + (1 - rBeta1 η x)) *
      tLin η x := by
  have hR := two_lt_rOneParam hη0 hη
  have hq_pos : 0 < qLin η x ^ 2 + (1 - rBeta1 η x) := by
    by_cases hq : qLin η x ≤ 1
    · have h0 : qLin η x - (rOneParam η - 1) ≤ 0 := by linarith
      rw [rBeta1_def, chiCutoff_eq_zero_of_nonpos h0, sub_zero]
      positivity
    · push Not at hq
      have h1 : rBeta1 η x ≤ 1 := by rw [rBeta1_def]; exact chiCutoff_le_one _
      nlinarith
  have hC := heatTransConstOut_pos
  have hκ := kappaTransport_pos
  have ht := tLin_pos hη0 x
  positivity

/-- Smoothness of `rBump η`. -/
theorem contDiff_rBump (η : ℝ) : ContDiff ℝ ∞ (rBump η) := by
  rw [show rBump η = fun x ↦ chiCutoff (4 * x + 1) *
      (1 - chiCutoff (2 * aParam η * (x - bParam η))) from funext (rBump_def η)]
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ chiCutoff (4 * x + 1)) :=
    contDiff_chiCutoff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 - chiCutoff (2 * aParam η * (x - bParam η))) :=
    contDiff_const.sub (contDiff_chiCutoff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact h1.mul h2

/-- Smoothness of `rBeta1 η`. -/
theorem contDiff_rBeta1 (η : ℝ) : ContDiff ℝ ∞ (rBeta1 η) := by
  rw [show rBeta1 η = fun x ↦ chiCutoff (qLin η x - (rOneParam η - 1)) from
    funext (rBeta1_def η)]
  exact contDiff_chiCutoff.comp ((contDiff_qLin η).sub contDiff_const)

/-- Smoothness of `rBeta3 η`. -/
theorem contDiff_rBeta3 (η : ℝ) : ContDiff ℝ ∞ (rBeta3 η) := by
  rw [show rBeta3 η = fun x ↦ 1 - chiCutoff (qLin η x - rOneParam η) from
    funext (rBeta3_def η)]
  exact contDiff_const.sub (contDiff_chiCutoff.comp ((contDiff_qLin η).sub contDiff_const))

/-- Smoothness of `rTerm0 η`. -/
theorem contDiff_rTerm0 (η : ℝ) : ContDiff ℝ ∞ (rTerm0 η) := by
  rw [show rTerm0 η = fun x ↦ constMajCoeff * η * rBump η x from funext (rTerm0_def η)]
  exact contDiff_const.mul (contDiff_rBump η)

/-- Smoothness of `rTerm1 η`. -/
theorem contDiff_rTerm1 (η : ℝ) : ContDiff ℝ ∞ (rTerm1 η) := by
  rw [show rTerm1 η = fun x ↦ rBump η x * rBeta1 η x *
      (2 * kappaTransport * qLin η x ^ 2 * tLin η x) from funext (rTerm1_def η)]
  exact ((contDiff_rBump η).mul (contDiff_rBeta1 η)).mul
    ((contDiff_const.mul ((contDiff_qLin η).pow 2)).mul (contDiff_tLin η))

/-- Smoothness of `rTerm2 η` for `0 < η < 1/100`. -/
theorem contDiff_rTerm2 {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 100) :
    ContDiff ℝ ∞ (rTerm2 η) := by
  rw [show rTerm2 η = fun x ↦ rBump η x * rBeta1 η x * (heatTransConstOut * kappaTransport *
      Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
        (qLin η x ^ 2 + (1 - rBeta1 η x)) * tLin η x))) from funext (rTerm2_def η)]
  have hden : ContDiff ℝ ∞ (fun x ↦ 2 * heatTransConstOut * kappaTransport *
      (qLin η x ^ 2 + (1 - rBeta1 η x)) * tLin η x) :=
    (contDiff_const.mul (((contDiff_qLin η).pow 2).add
      (contDiff_const.sub (contDiff_rBeta1 η)))).mul (contDiff_tLin η)
  exact ((contDiff_rBump η).mul (contDiff_rBeta1 η)).mul
    (contDiff_const.mul ((contDiff_const.div hden (fun x ↦ (rBeta1_denom_pos hη0 hη x).ne')).exp))

/-- Smoothness of `rTerm3 η`. -/
theorem contDiff_rTerm3 (η : ℝ) : ContDiff ℝ ∞ (rTerm3 η) := by
  rw [show rTerm3 η = fun x ↦ rBump η x * rBeta3 η x *
      (negQExpConst * qLin η x ^ 2 * tLin η x ^ 2 * Real.exp (-(tLin η x) / 4)) from
    funext (rTerm3_def η)]
  exact ((contDiff_rBump η).mul (contDiff_rBeta3 η)).mul
    (((contDiff_const.mul ((contDiff_qLin η).pow 2)).mul ((contDiff_tLin η).pow 2)).mul
      (((contDiff_tLin η).neg.div_const 4).exp))

/-- Smoothness of the total majorant `rRaw η`. -/
theorem contDiff_rRaw {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 100) :
    ContDiff ℝ ∞ (rRaw η) := by
  rw [show rRaw η = fun x ↦ rTerm0 η x + rTerm1 η x + rTerm2 η x + rTerm3 η x from
    funext (rRaw_def η)]
  exact (((contDiff_rTerm0 η).add (contDiff_rTerm1 η)).add (contDiff_rTerm2 hη0 hη)).add
    (contDiff_rTerm3 η)

/-- Nonnegativity of `rBump`. -/
theorem rBump_nonneg (η x : ℝ) : 0 ≤ rBump η x := by
  rw [rBump_def]
  exact mul_nonneg (chiCutoff_nonneg _) (sub_nonneg.mpr (chiCutoff_le_one _))

/-- Upper bound `rBump η x ≤ 1`. -/
theorem rBump_le_one (η x : ℝ) : rBump η x ≤ 1 := by
  rw [rBump_def]
  nlinarith [chiCutoff_nonneg (4 * x + 1), chiCutoff_le_one (4 * x + 1),
    chiCutoff_nonneg (2 * aParam η * (x - bParam η)),
    chiCutoff_le_one (2 * aParam η * (x - bParam η))]

/-- Nonnegativity of `rBeta1`. -/
theorem rBeta1_nonneg (η x : ℝ) : 0 ≤ rBeta1 η x := by
  rw [rBeta1_def]; exact chiCutoff_nonneg _

/-- Upper bound `rBeta1 η x ≤ 1`. -/
theorem rBeta1_le_one (η x : ℝ) : rBeta1 η x ≤ 1 := by
  rw [rBeta1_def]; exact chiCutoff_le_one _

/-- Nonnegativity of `rBeta3`. -/
theorem rBeta3_nonneg (η x : ℝ) : 0 ≤ rBeta3 η x := by
  rw [rBeta3_def]; exact sub_nonneg.mpr (chiCutoff_le_one _)

/-- Upper bound `rBeta3 η x ≤ 1`. -/
theorem rBeta3_le_one (η x : ℝ) : rBeta3 η x ≤ 1 := by
  rw [rBeta3_def]; linarith [chiCutoff_nonneg (qLin η x - rOneParam η)]

/-- Nonnegativity of `rTerm0`. -/
theorem rTerm0_nonneg {η : ℝ} (hη0 : 0 < η) (x : ℝ) : 0 ≤ rTerm0 η x := by
  have hB := rBump_nonneg η x
  have hC := constMajCoeff_pos
  rw [rTerm0_def]
  positivity

/-- Nonnegativity of `rTerm1`. -/
theorem rTerm1_nonneg {η : ℝ} (hη0 : 0 < η) (x : ℝ) : 0 ≤ rTerm1 η x := by
  have hB := rBump_nonneg η x
  have hb1 := rBeta1_nonneg η x
  have hκ := kappaTransport_pos
  have ht := (tLin_pos hη0 x).le
  rw [rTerm1_def]
  positivity

/-- Nonnegativity of `rTerm2`. -/
theorem rTerm2_nonneg (η x : ℝ) : 0 ≤ rTerm2 η x := by
  have hB := rBump_nonneg η x
  have hb1 := rBeta1_nonneg η x
  have hC := heatTransConstOut_pos
  have hκ := kappaTransport_pos
  rw [rTerm2_def]
  positivity

/-- Nonnegativity of `rTerm3`. -/
theorem rTerm3_nonneg (η x : ℝ) : 0 ≤ rTerm3 η x := by
  have hB := rBump_nonneg η x
  have hb3 := rBeta3_nonneg η x
  have hN := negQExpConst_pos
  rw [rTerm3_def]
  positivity

/-- Nonnegativity of `rRaw`. -/
theorem rRaw_nonneg {η : ℝ} (hη0 : 0 < η) (x : ℝ) : 0 ≤ rRaw η x := by
  rw [rRaw_def]
  linarith [rTerm0_nonneg hη0 x, rTerm1_nonneg hη0 x, rTerm2_nonneg η x, rTerm3_nonneg η x]

/-- Vanishing of `rBump` for `x ≤ -1/4`. -/
theorem rBump_eq_zero_of_le {η x : ℝ} (hx : x ≤ -1 / 4) : rBump η x = 0 := by
  rw [rBump_def, chiCutoff_eq_zero_of_nonpos (by linarith), zero_mul]

/-- Vanishing of `rRaw` for `x ≤ -1/4`. -/
theorem rRaw_eq_zero_of_le {η x : ℝ} (hx : x ≤ -1 / 4) : rRaw η x = 0 := by
  rw [rRaw_def, rTerm0_def, rTerm1_def, rTerm2_def, rTerm3_def, rBump_eq_zero_of_le hx]
  ring

/-- Vanishing of `rBump` for `x ≥ bParam η + (2 * aParam η)⁻¹`. -/
theorem rBump_eq_zero_of_ge {η x : ℝ} (hη0 : 0 < η)
    (hx : bParam η + (2 * aParam η)⁻¹ ≤ x) : rBump η x = 0 := by
  have ha := aParam_pos hη0
  have harg : 1 ≤ 2 * aParam η * (x - bParam η) := by
    have h1 : (2 * aParam η)⁻¹ ≤ x - bParam η := by linarith
    calc (1 : ℝ) = (2 * aParam η) * (2 * aParam η)⁻¹ := by field_simp
      _ ≤ 2 * aParam η * (x - bParam η) := by gcongr
  rw [rBump_def, chiCutoff_eq_one_of_one_le harg, sub_self, mul_zero]

/-- Vanishing of `rRaw` for `x ≥ bParam η + (2 * aParam η)⁻¹`. -/
theorem rRaw_eq_zero_of_ge {η x : ℝ} (hη0 : 0 < η)
    (hx : bParam η + (2 * aParam η)⁻¹ ≤ x) : rRaw η x = 0 := by
  rw [rRaw_def, rTerm0_def, rTerm1_def, rTerm2_def, rTerm3_def, rBump_eq_zero_of_ge hη0 hx]
  ring

/-- Strict inequality `bParam η + (2 * aParam η)⁻¹ < xStarParam η`. -/
theorem bParam_add_half_inv_lt_xStarParam {η : ℝ} (hη0 : 0 < η) :
    bParam η + (2 * aParam η)⁻¹ < xStarParam η := by
  have ha := aParam_pos hη0
  rw [bParam_def, xStarParam_def, ← sub_pos]
  have heq : (qZeroParam η + 1 / 2) / aParam η -
      ((qZeroParam η - 1 / 2) / aParam η + (2 * aParam η)⁻¹) = (2 * aParam η)⁻¹ := by
    field_simp; ring
  rw [heq]
  positivity

/-- Vanishing of `rRaw` for `x ≥ xStarParam η`. -/
theorem rRaw_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hx : xStarParam η ≤ x) :
    rRaw η x = 0 :=
  rRaw_eq_zero_of_ge hη0 ((bParam_add_half_inv_lt_xStarParam hη0).le.trans hx)

/-- Plateau identity `rBump η x = 1` on `[0, bParam η]`. -/
theorem rBump_eq_one_of_mem_Icc {η x : ℝ} (hη0 : 0 < η)
    (hx : x ∈ Set.Icc 0 (bParam η)) : rBump η x = 1 := by
  have ha := aParam_pos hη0
  have h1 : 1 ≤ 4 * x + 1 := by linarith [hx.1]
  have h2 : 2 * aParam η * (x - bParam η) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2)
  rw [rBump_def, chiCutoff_eq_one_of_one_le h1, chiCutoff_eq_zero_of_nonpos h2, sub_zero, mul_one]

/-! ### 3. Strict Majorization on `[0, b_η]` -/

/-- Strict majorization `[Q[W_η](x, w)]_- < rRaw η x` for `x ∈ [0, b_η]`. -/
theorem negPart_QOp_WTransport_lt_rRaw_on_Icc {η x : ℝ}
    (hη0 : 0 < η) (hη_neg : η < negQZeroEta) (hη100 : η < 1 / 100)
    (hx : x ∈ Set.Icc 0 (bParam η)) (w : EllipticFiber) :
    max (-(QOp (WTransport η) x w)) 0 < rRaw η x := by
  have hη1 : η < 1 / 10 := by linarith
  have hB := rBump_eq_one_of_mem_Icc hη0 hx
  have h0_lt : 2 * η < rTerm0 η x := by
    rw [rTerm0_def, hB, mul_one]
    nlinarith [two_lt_constMajCoeff]
  have h0_pos : 0 < rTerm0 η x := by linarith
  have ht1_nn := rTerm1_nonneg hη0 x
  have ht2_nn := rTerm2_nonneg η x
  have ht3_nn := rTerm3_nonneg η x
  rcases le_or_gt x (aParam η)⁻¹ with hx_le | hx_gt
  · have hbd := negQZero_bound ⟨hη0, hη_neg⟩ ⟨hx.1, hx_le⟩ w
    have hlt : negQZeroConst * η < rTerm0 η x := by
      rw [rTerm0_def, hB, mul_one]
      exact mul_lt_mul_of_pos_right negQZeroConst_lt_constMajCoeff hη0
    rw [rRaw_def]
    linarith
  · have hx_inv : (aParam η)⁻¹ ≤ x := hx_gt.le
    have hq_eq : qTransport η x = qLin η x := qTransport_eq_qLin hη0 hx_inv
    have ht_eq : tTransport η x = tLin η x := tTransport_eq_tLin hη0 hx_inv
    have hq_ge1 : 1 ≤ qLin η x := by
      rw [← hq_eq]; exact qTransport_ge_one_of_le_bParam hη0 hη1 hx.2
    have hR_nn : 0 ≤ rOneParam η := by rw [rOneParam_def]; exact Real.sqrt_nonneg _
    rcases le_or_gt (tLin η x) 1 with ht_le1 | ht_gt1
    · have hsq_R : rOneParam η ^ 2 ≤ qLin η x ^ 2 := by
        rw [rOneParam_def, Real.sq_sqrt (by linarith [log_inv_gt_two hη0 hη1])]
        rw [← ht_eq] at ht_le1
        have h1 : Real.exp (qTransport η x ^ 2) ≥ 1 / η := by
          rw [tTransport_def, Real.exp_neg] at ht_le1
          have hexp_pos := Real.exp_pos (qTransport η x ^ 2)
          have h2 := mul_le_mul_of_nonneg_left ht_le1 hexp_pos.le
          rw [mul_one, mul_left_comm, mul_inv_cancel₀ hexp_pos.ne', mul_one, ← one_div] at h2
          exact h2
        rw [← hq_eq]
        exact (Real.log_le_iff_le_exp (one_div_pos.mpr hη0)).mpr h1
      have hR_le_q : rOneParam η ≤ qLin η x := by nlinarith
      have hb1 : rBeta1 η x = 1 := by
        rw [rBeta1_def]; exact chiCutoff_eq_one_of_one_le (by linarith)
      have hbd := negPart_QOp_WTransport_le_on_Icc_inv_a_bParam_of_t_le_one hη0 hη1
        ⟨hx_inv, hx.2⟩ (ht_eq ▸ ht_le1) w
      rw [hq_eq, ht_eq] at hbd
      have hr1 : rTerm1 η x = 2 * kappaTransport * qLin η x ^ 2 * tLin η x := by
        rw [rTerm1_def, hB, hb1, one_mul, one_mul]
      have hr2 : rTerm2 η x = heatTransConstOut * kappaTransport *
          Real.exp (-η / (2 * heatTransConstOut * kappaTransport *
            qLin η x ^ 2 * tLin η x)) := by
        rw [rTerm2_def, hB, hb1, one_mul, one_mul, sub_self, add_zero]
      rw [rRaw_def]
      linarith
    · have hq_sq_lt : qLin η x ^ 2 < rOneParam η ^ 2 := by
        rw [rOneParam_def, Real.sq_sqrt (by linarith [log_inv_gt_two hη0 hη1])]
        have ht_gt' : 1 < η⁻¹ * Real.exp (-(qLin η x) ^ 2) := by
          rwa [tLin_def] at ht_gt1
        have hexp_lt : Real.exp (qLin η x ^ 2) < 1 / η := by
          rw [Real.exp_neg] at ht_gt'
          have hexp_pos := Real.exp_pos (qLin η x ^ 2)
          have h2 := mul_lt_mul_of_pos_left ht_gt' hexp_pos
          rw [mul_one, mul_left_comm, mul_inv_cancel₀ hexp_pos.ne', mul_one, ← one_div] at h2
          exact h2
        exact (Real.lt_log_iff_exp_lt (one_div_pos.mpr hη0)).mpr hexp_lt
      have hq_lt_R : qLin η x < rOneParam η := by nlinarith
      have hb3 : rBeta3 η x = 1 := by
        rw [rBeta3_def, chiCutoff_eq_zero_of_nonpos (by linarith), sub_zero]
      have hbd := negQExp_bound ⟨hη0, hη1⟩ ⟨hx_inv, hx.2⟩ (ht_eq ▸ ht_gt1.le) w
      rw [hq_eq, ht_eq] at hbd
      have hr3 : rTerm3 η x = negQExpConst * qLin η x ^ 2 * tLin η x ^ 2 *
          Real.exp (-(tLin η x) / 4) := by
        rw [rTerm3_def, hB, hb3, one_mul, one_mul]
      rw [rRaw_def]
      linarith

end Papers.arxiv_2608_21053

end
