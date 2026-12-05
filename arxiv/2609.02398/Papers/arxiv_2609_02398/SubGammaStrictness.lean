module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2609_02398.Defs
public import Papers.arxiv_2609_02398.SubGammaSpread

import PaperLib.Probability.Concentration.KearnsSaul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2609_02398.FiniteWindowKearnsSaul
import Papers.arxiv_2609_02398.TwoPointEdge

/-!
# Strictness Lower Bounds, Continuity, and Endpoint Limits for the Sub-Gamma Constant

This module formalizes the strict lower bounds, continuity, and endpoint limits of the two-point
sub-gamma comparison problem (`arXiv:2609.02398v1`, Appendix B):

1. **Strictness above the variance scale (`prop:sgone`)**:
   `one_lt_subGammaOptConst_one` (`1 < subGammaOptConst 1 a` for `0 < a`), proved using the
   variance-one Bernoulli family `W_x` via a third-derivative CGF bound and the optimal Laplace
   scale `ρ(x) = √((1 + x) / (1 - x)) / (1 - log (1 - x)) > 1`.
2. **Strictness above the window scale (`prop:sga`)**:
   `eventually_hasTwoSidedSubGammaMGF_nu0` (small-`p` strict sub-gamma feasibility and `Var < 1`
   at `ν₀(p) = a * (1 + log (1 / (2 * p))) / (1 - p)`) and `lt_subGammaOptConst_one`
   (`a < subGammaOptConst 1 a` for `0 < a`) via `exists_gt_one_hasTwoSidedSubGammaMGF_mul`.
3. **Continuity and endpoint limits (`lem:sgcontinuity`, `eqn:sgRlimits`)**:
   `continuousOn_subGammaMaxSpread` (upper and lower semicontinuity on `(0, 1 / 2)`),
   `continuousOn_subGammaRatio`, `tendsto_subGammaRatio_nhdsLT_half` (`→ 1` as `p ↑ 1 / 2`), and
   `tendsto_subGammaRatio_nhdsGT_zero` (`→ a` as `p ↓ 0`).

## Main declarations

* `one_lt_subGammaOptConst_one`
* `eventually_hasTwoSidedSubGammaMGF_nu0`, `lt_subGammaOptConst_one`
* `continuousOn_subGammaMaxSpread`, `continuousOn_subGammaRatio`,
  `tendsto_subGammaRatio_nhdsLT_half`, `tendsto_subGammaRatio_nhdsGT_zero`

## Source correspondence

Read against `sections/app_sg.tex` (`arXiv:2609.02398v1`):

* `\label{prop:sgone}` (`app_sg.tex:258-305`): `one_lt_subGammaOptConst_one`.
* `\label{prop:sga}` (`app_sg.tex:307-360`): `eventually_hasTwoSidedSubGammaMGF_nu0`,
  `lt_subGammaOptConst_one`.
* `\label{lem:sgcontinuity}`, `\label{eqn:sgRlimits}` (`app_sg.tex:366-395`):
  `continuousOn_subGammaMaxSpread`, `continuousOn_subGammaRatio`,
  `tendsto_subGammaRatio_nhdsLT_half`, `tendsto_subGammaRatio_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_02398

section CgfCumulantHelpers

private noncomputable def sgTiltDen (p s : ℝ) : ℝ := 1 - p + p * Real.exp s
private noncomputable def sgTiltMass (p s : ℝ) : ℝ := p * Real.exp s / sgTiltDen p s
private noncomputable def sgCgfDeriv1 (p s : ℝ) : ℝ := sgTiltMass p s - p
private noncomputable def sgCgfDeriv2 (p s : ℝ) : ℝ := sgTiltMass p s * (1 - sgTiltMass p s)
private noncomputable def sgCgfDeriv3 (p s : ℝ) : ℝ :=
  sgTiltMass p s * (1 - sgTiltMass p s) * (1 - 2 * sgTiltMass p s)

private lemma sgTiltDen_pos {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    0 < sgTiltDen p s := by
  rw [sgTiltDen]
  rcases hp.1.eq_or_lt with rfl | hp0
  · norm_num
  · linarith [sub_nonneg.mpr hp.2, mul_pos hp0 (Real.exp_pos s)]

private lemma one_sub_sgTiltMass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    1 - sgTiltMass p s = (1 - p) / sgTiltDen p s := by
  have hden : sgTiltDen p s ≠ 0 := (sgTiltDen_pos hp s).ne'
  rw [sgTiltMass, one_sub_div hden, sgTiltDen]; ring

private lemma sgTiltMass_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    sgTiltMass p s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have hden : 0 < sgTiltDen p s := sgTiltDen_pos hpIcc s
  refine ⟨div_pos (mul_pos hp.1 (Real.exp_pos s)) hden, ?_⟩
  rw [← sub_pos, one_sub_sgTiltMass hpIcc s]
  exact div_pos (sub_pos.mpr hp.2) hden

private lemma sgTiltMass_zero (p : ℝ) : sgTiltMass p 0 = p := by
  simp [sgTiltMass, sgTiltDen]

private lemma sgCgfDeriv1_zero (p : ℝ) : sgCgfDeriv1 p 0 = 0 := by
  simp [sgCgfDeriv1, sgTiltMass_zero]

private lemma sgCgfDeriv2_zero (p : ℝ) : sgCgfDeriv2 p 0 = p * (1 - p) := by
  simp [sgCgfDeriv2, sgTiltMass_zero]

private lemma sgCgfDeriv3_zero (p : ℝ) :
    sgCgfDeriv3 p 0 = p * (1 - p) * (1 - 2 * p) := by
  simp [sgCgfDeriv3, sgTiltMass_zero]

private lemma hasDerivAt_sgTiltDen (p s : ℝ) :
    HasDerivAt (sgTiltDen p) (p * Real.exp s) s :=
  (((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_bernoulliCenteredCgf_sg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (ProbabilityTheory.bernoulliCenteredCgf p) (sgCgfDeriv1 p s) s := by
  have hlin : HasDerivAt (fun x ↦ -p * x) (-p) s := by
    simpa using (hasDerivAt_id s).const_mul (-p)
  have hlog : HasDerivAt (fun x ↦ Real.log (sgTiltDen p x)) (sgTiltMass p s) s :=
    (hasDerivAt_sgTiltDen p s).log (sgTiltDen_pos hp s).ne'
  refine ((hlin.add hlog).congr_deriv (by rw [sgCgfDeriv1]; ring)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x ↦ ProbabilityTheory.bernoulliCenteredCgf_apply p x

private lemma hasDerivAt_sgTiltMass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (sgTiltMass p) (sgCgfDeriv2 p s) s := by
  have hden : sgTiltDen p s ≠ 0 := (sgTiltDen_pos hp s).ne'
  have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul p
  refine ((hnum.div (hasDerivAt_sgTiltDen p s) hden).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  rw [sgCgfDeriv2, one_sub_sgTiltMass hp s, sgTiltMass, sgTiltDen]
  field_simp [show 1 - p + p * Real.exp s ≠ 0 by simpa [sgTiltDen] using hden]; ring

private lemma hasDerivAt_sgCgfDeriv1 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (sgCgfDeriv1 p) (sgCgfDeriv2 p s) s :=
  ((hasDerivAt_sgTiltMass hp s).sub_const p).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_sgCgfDeriv2 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (sgCgfDeriv2 p) (sgCgfDeriv3 p s) s := by
  have hq := hasDerivAt_sgTiltMass hp s
  refine ((hq.mul (hq.const_sub 1)).congr_deriv (by
    rw [sgCgfDeriv3, sgCgfDeriv2]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma sgTiltMass_ge_of_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs : 0 ≤ s) : p ≤ sgTiltMass p s := by
  have hden : 0 < sgTiltDen p s := sgTiltDen_pos hp s
  have hexp : 1 ≤ Real.exp s := Real.one_le_exp hs
  rw [sgTiltMass, le_div_iff₀ hden, sgTiltDen]
  have hdiff : p * Real.exp s - p * (1 - p + p * Real.exp s) = p * (1 - p) * (Real.exp s - 1) := by
    ring
  linarith [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hexp)]

private lemma bernoulliCenteredCgf_le_cubic_of_deriv3_le {p ν c₂ c₃ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (_hν : 0 ≤ ν)
    (hc₂ : p * (1 - p) * ν ^ 2 ≤ c₂)
    (hc₃ : ∀ l : ℝ, 0 ≤ l → ν ^ 3 * sgCgfDeriv3 p (l * ν) ≤ c₃) :
    ∀ l : ℝ, 0 ≤ l →
      ProbabilityTheory.bernoulliCenteredCgf p (l * ν) ≤ c₂ * l ^ 2 / 2 + c₃ * l ^ 3 / 6 := by
  let g₂ : ℝ → ℝ := fun l ↦ ν ^ 2 * sgCgfDeriv2 p (l * ν) - c₂ - c₃ * l
  let g₁ : ℝ → ℝ := fun l ↦ ν * sgCgfDeriv1 p (l * ν) - c₂ * l - c₃ * l ^ 2 / 2
  let g₀ : ℝ → ℝ := fun l ↦
    ProbabilityTheory.bernoulliCenteredCgf p (l * ν) - c₂ * l ^ 2 / 2 - c₃ * l ^ 3 / 6
  have hg₂_deriv : ∀ l : ℝ, HasDerivAt g₂ (ν ^ 3 * sgCgfDeriv3 p (l * ν) - c₃) l := fun l ↦ by
    have hcomp := (hasDerivAt_sgCgfDeriv2 hp (l * ν)).comp l ((hasDerivAt_id l).mul_const ν)
    have hmul := hcomp.const_mul (ν ^ 2)
    have hlin := (hasDerivAt_id l).const_mul c₃
    refine ((hmul.sub_const c₂).sub hlin).congr_deriv ?_
    ring
  have hg₂_anti : AntitoneOn g₂ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun l ↦ (hg₂_deriv l).continuousAt).continuousOn
      (fun l _ ↦ (hg₂_deriv l).hasDerivWithinAt)
      fun l hl ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hl
        exact sub_nonpos.mpr (hc₃ l hl.le)
  have hg₂_nonpos : ∀ l : ℝ, 0 ≤ l → g₂ l ≤ 0 := fun l hl ↦ by
    have h0 : g₂ 0 ≤ 0 := by dsimp [g₂]; rw [zero_mul, sgCgfDeriv2_zero]; linarith
    exact (hg₂_anti le_rfl (Set.mem_Ici.mpr hl) hl).trans h0
  have hg₁_deriv : ∀ l : ℝ, HasDerivAt g₁ (g₂ l) l := fun l ↦ by
    have hcomp := (hasDerivAt_sgCgfDeriv1 hp (l * ν)).comp l ((hasDerivAt_id l).mul_const ν)
    have hmul := hcomp.const_mul ν
    have hlin := (hasDerivAt_id l).const_mul c₂
    have hsq := ((hasDerivAt_pow 2 l).const_mul c₃).div_const 2
    refine ((hmul.sub hlin).sub hsq).congr_deriv ?_
    dsimp [g₂]; ring
  have hg₁_anti : AntitoneOn g₁ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun l ↦ (hg₁_deriv l).continuousAt).continuousOn
      (fun l _ ↦ (hg₁_deriv l).hasDerivWithinAt)
      fun l hl ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hl
        exact hg₂_nonpos l hl.le
  have hg₁_nonpos : ∀ l : ℝ, 0 ≤ l → g₁ l ≤ 0 := fun l hl ↦ by
    have h0 : g₁ 0 = 0 := by dsimp [g₁]; rw [zero_mul, sgCgfDeriv1_zero]; ring
    exact (hg₁_anti le_rfl (Set.mem_Ici.mpr hl) hl).trans_eq h0
  have hg₀_deriv : ∀ l : ℝ, HasDerivAt g₀ (g₁ l) l := fun l ↦ by
    have hcomp :=
      (hasDerivAt_bernoulliCenteredCgf_sg hp (l * ν)).comp l ((hasDerivAt_id l).mul_const ν)
    have hsq := ((hasDerivAt_pow 2 l).const_mul c₂).div_const 2
    have hcu := ((hasDerivAt_pow 3 l).const_mul c₃).div_const 6
    refine ((hcomp.sub hsq).sub hcu).congr_deriv ?_
    dsimp [g₁]; ring
  have hg₀_anti : AntitoneOn g₀ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun l ↦ (hg₀_deriv l).continuousAt).continuousOn
      (fun l _ ↦ (hg₀_deriv l).hasDerivWithinAt)
      fun l hl ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hl
        exact hg₁_nonpos l hl.le
  intro l hl
  have h0 : g₀ 0 = 0 := by dsimp [g₀]; simp
  have hle := (hg₀_anti le_rfl (Set.mem_Ici.mpr hl) hl).trans_eq h0
  dsimp [g₀] at hle
  linarith

private lemma hasTwoSidedSubGammaMGF_twoPointLaw_of_Ioo {p ν a : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) (ha : 0 < a)
    (hIoo : ∀ l ∈ Set.Ioo (0 : ℝ) a⁻¹,
      ProbabilityTheory.bernoulliCenteredCgf p (l * ν) ≤ l ^ 2 / (2 * (1 - a * l))) :
    HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, by linarith [hp.2]⟩
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun _ _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  rw [Real.coe_toNNReal a ha.le] at hl ⊢
  rw [NNReal.coe_one, one_mul]
  rcases lt_trichotomy l 0 with hl_neg | rfl | hl_pos
  · have hl_pos' : 0 < -l := neg_pos.mpr hl_neg
    have hl_mem : -l ∈ Set.Ioo 0 a⁻¹ := by
      refine ⟨hl_pos', ?_⟩
      rw [inv_eq_one_div, lt_div_iff₀' ha]
      rwa [abs_of_neg hl_neg] at hl
    have hpos_bound : mgf id (twoPointLaw p ν) (-l) ≤
        Real.exp ((-l) ^ 2 / (2 * (1 - a * (-l)))) := by
      rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (-l), Real.exp_le_exp]
      exact hIoo (-l) hl_mem
    calc mgf id (twoPointLaw p ν) l
        = mgf id (twoPointLaw p ν) (-(-l)) := by rw [neg_neg]
      _ ≤ mgf id (twoPointLaw p ν) (-l) := mgf_id_twoPointLaw_neg_le hp hν hl_pos'.le
      _ ≤ Real.exp ((-l) ^ 2 / (2 * (1 - a * (-l)))) := hpos_bound
      _ = Real.exp (l ^ 2 / (2 * (1 - a * |l|))) := by rw [neg_sq, abs_of_neg hl_neg]
  · simp [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc]
  · have hl_mem : l ∈ Set.Ioo 0 a⁻¹ := by
      refine ⟨hl_pos, ?_⟩
      rw [inv_eq_one_div, lt_div_iff₀' ha]
      rwa [abs_of_pos hl_pos] at hl
    rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, abs_of_pos hl_pos, Real.exp_le_exp]
    exact hIoo l hl_mem

private lemma cgf_id_twoPointLaw_eq' {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν l : ℝ) :
    cgf id (twoPointLaw p ν) l = ProbabilityTheory.bernoulliCenteredCgf p (l * ν) := by
  rw [cgf, mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hp ν l, Real.log_exp]

private lemma log_two_lt_one' : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp one_ne_zero]

end CgfCumulantHelpers

/-! ### 1. Strictness above the variance scale (`prop:sgone`) -/

section StrictnessAboveOne

private lemma sgCgfDeriv3_le_zero_of_x_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / Real.sqrt 3)
    {s : ℝ} (hs : 0 ≤ s) :
    sgCgfDeriv3 ((1 - x) / 2) s ≤ sgCgfDeriv3 ((1 - x) / 2) 0 := by
  set p : ℝ := (1 - x) / 2
  have hx_lt1 : x < 1 := hx1.trans_lt (by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num))
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hp_lt_half : p < 1 / 2 := by dsimp [p]; linarith
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  set r : ℝ := sgTiltMass p s
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := sgTiltMass_mem_Ioo hp s
  have hr_ge : p ≤ r := sgTiltMass_ge_of_nonneg hpIcc hs
  rw [sgCgfDeriv3_zero]
  rcases le_or_gt (1 / 2) r with hr_half | hr_half
  · have h_r_nonpos : sgCgfDeriv3 p s ≤ 0 := by
      dsimp [sgCgfDeriv3]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hr_mem.1.le (sub_pos.mpr hr_mem.2).le) (by linarith)
    have h_p_pos : 0 < p * (1 - p) * (1 - 2 * p) :=
      mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (by linarith)
    exact h_r_nonpos.trans h_p_pos.le
  · set u : ℝ := 1 - 2 * p
    set v : ℝ := 1 - 2 * r
    have hu_eq : u = x := by dsimp [u, p]; ring
    have hv_nn : 0 ≤ v := by dsimp [v]; linarith
    have hv_le_u : v ≤ u := by dsimp [u, v]; linarith
    have hu_sq : u ^ 2 ≤ 1 / 3 := by
      rw [hu_eq]
      calc x ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
        _ = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have huv_le : u ^ 2 + u * v + v ^ 2 ≤ 1 := by
      have hv_sq : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv_nn hv_le_u 2
      have huv : u * v ≤ u ^ 2 := by nlinarith
      linarith
    have hdiff : p * (1 - p) * (1 - 2 * p) - sgCgfDeriv3 p s =
        (u - v) * (1 - (u ^ 2 + u * v + v ^ 2)) / 4 := by
      dsimp [sgCgfDeriv3, r, u, v]
      ring
    have hnn : 0 ≤ p * (1 - p) * (1 - 2 * p) - sgCgfDeriv3 p s := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv_le_u) (sub_nonneg.mpr huv_le)) (by norm_num)
    linarith

private lemma twoPointLaw_wx_hasTwoSidedSubGammaMGF {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x)
    (hx_sqrt3 : x ≤ 1 / Real.sqrt 3) (hx_a : x ≤ 3 * a / Real.sqrt (4 + 9 * a ^ 2)) :
    let p := (1 - x) / 2
    let ν := (Real.sqrt (p * (1 - p)))⁻¹
    HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) := by
  intro p ν
  have hx1 : x < 1 := hx_sqrt3.trans_lt (by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num))
  have hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, by linarith [hp.2]⟩
  have hp1p : 0 < p * (1 - p) := mul_pos hp.1 (by dsimp [p]; linarith)
  have hν_pos : 0 < ν := inv_pos.mpr (Real.sqrt_pos.mpr hp1p)
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hp1p_eq : p * (1 - p) = (1 - x ^ 2) / 4 := by dsimp [p]; ring
  have hν_eq : ν = 2 / Real.sqrt (1 - x ^ 2) := by
    dsimp [ν]
    rw [hp1p_eq, Real.sqrt_div h1x2_pos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      inv_div]
  have hvar1 : p * (1 - p) * ν ^ 2 = 1 := by
    dsimp [ν]; rw [inv_pow, Real.sq_sqrt hp1p.le]; exact mul_inv_cancel₀ hp1p.ne'
  have hc₃_eq : ν ^ 3 * sgCgfDeriv3 p 0 = 2 * x / Real.sqrt (1 - x ^ 2) := by
    rw [sgCgfDeriv3_zero]
    have h12p : 1 - 2 * p = x := by dsimp [p]; ring
    rw [h12p, show ν ^ 3 * (p * (1 - p) * x) = ν * (p * (1 - p) * ν ^ 2) * x by ring,
      hvar1, mul_one, hν_eq]
    ring
  have hcubic := bernoulliCenteredCgf_le_cubic_of_deriv3_le hpIcc hν_pos.le (c₂ := 1)
    (c₃ := 2 * x / Real.sqrt (1 - x ^ 2)) (le_of_eq hvar1) fun l hl ↦ by
      rw [← hc₃_eq]
      exact mul_le_mul_of_nonneg_left
        (sgCgfDeriv3_le_zero_of_x_le hx0 hx_sqrt3 (mul_nonneg hl hν_pos.le))
        (pow_nonneg hν_pos.le 3)
  have hc₃_le : 2 * x / Real.sqrt (1 - x ^ 2) ≤ 3 * a := by
    have hsq_le : x ^ 2 ≤ (3 * a / Real.sqrt (4 + 9 * a ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hx0.le hx_a 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq_le
    have h49 : (4 + 9 * a ^ 2) * x ^ 2 ≤ (3 * a) ^ 2 := by
      have hpos : (0 : ℝ) < 4 + 9 * a ^ 2 := by positivity
      have hmul := (le_div_iff₀ hpos).mp hsq_le
      linarith
    have h2x_sq : (2 * x) ^ 2 ≤ (3 * a) ^ 2 * (1 - x ^ 2) := by linarith
    have h2x_le : 2 * x ≤ 3 * a * Real.sqrt (1 - x ^ 2) := by
      calc 2 * x = Real.sqrt ((2 * x) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((3 * a) ^ 2 * (1 - x ^ 2)) := Real.sqrt_le_sqrt h2x_sq
        _ = 3 * a * Real.sqrt (1 - x ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr h1x2_pos)).mpr h2x_le
  refine hasTwoSidedSubGammaMGF_twoPointLaw_of_Ioo hp hν_pos ha fun l hl ↦ ?_
  have hal : a * l < 1 := (lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2)
  have h1al : 0 < 1 - a * l := sub_pos.mpr hal
  have h1 : ProbabilityTheory.bernoulliCenteredCgf p (l * ν) ≤
      1 * l ^ 2 / 2 + (2 * x / Real.sqrt (1 - x ^ 2)) * l ^ 3 / 6 := hcubic l hl.1.le
  have h2 : (2 * x / Real.sqrt (1 - x ^ 2)) * l ^ 3 / 6 ≤ a * l ^ 3 / 2 := by
    have hl3 : 0 ≤ l ^ 3 := pow_nonneg hl.1.le 3
    have hmul := mul_le_mul_of_nonneg_right hc₃_le hl3
    linarith
  have h3 : 1 * l ^ 2 / 2 + a * l ^ 3 / 2 = l ^ 2 / 2 * (1 + a * l) := by ring
  have h4 : (1 + a * l) * (1 - a * l) ≤ 1 := by nlinarith [sq_nonneg (a * l)]
  have h5 : 1 + a * l ≤ 1 / (1 - a * l) := (le_div_iff₀ h1al).mpr h4
  calc ProbabilityTheory.bernoulliCenteredCgf p (l * ν)
      ≤ l ^ 2 / 2 * (1 + a * l) := by linarith
    _ ≤ l ^ 2 / 2 * (1 / (1 - a * l)) := by gcongr
    _ = l ^ 2 / (2 * (1 - a * l)) := by field_simp [h1al.ne']

private lemma one_lt_rho_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 < Real.sqrt ((1 + x) / (1 - x)) / (1 - Real.log (1 - x)) := by
  let A : ℝ → ℝ := fun t ↦ Real.sqrt ((1 + t) / (1 - t))
  let B : ℝ → ℝ := fun t ↦ 1 - Real.log (1 - t)
  have hA0 : A 0 = 1 := by simp [A]
  have hB0 : B 0 = 1 := by simp [B]
  have hAB_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s ↦ A s - B s) (1 / (A t * (1 - t) ^ 2) - 1 / (1 - t)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2, hx.2]
    have ht0 : 0 < 1 + t := by linarith [ht.1]
    have hq_pos : 0 < (1 + t) / (1 - t) := div_pos ht0 ht1
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine (hnum.div hden ht1.ne').congr_deriv ?_
      field_simp [ht1.ne']; ring
    have hA_deriv : HasDerivAt A (1 / (A t * (1 - t) ^ 2)) t := by
      have hs := hq_deriv.sqrt hq_pos.ne'
      refine hs.congr_deriv ?_
      have hA_pos : 0 < A t := Real.sqrt_pos.mpr hq_pos
      change (2 / (1 - t) ^ 2) / (2 * A t) = 1 / (A t * (1 - t) ^ 2)
      field_simp [ht1.ne', hA_pos.ne']
    have hB_deriv : HasDerivAt B (1 / (1 - t)) t := by
      have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine ((hden.log ht1.ne').const_sub 1).congr_deriv ?_
      field_simp [ht1.ne']
    exact hA_deriv.sub hB_deriv
  have hmono : StrictMonoOn (fun s ↦ A s - B s) (Set.Icc 0 x) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x)
      (fun t ht ↦ (hAB_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hAB_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    have ht1 : 0 < 1 - t := by linarith [ht.2, hx.2]
    have ht0 : 0 < 1 + t := by linarith [ht.1]
    have hq_pos : 0 < (1 + t) / (1 - t) := div_pos ht0 ht1
    have hA_pos : 0 < A t := Real.sqrt_pos.mpr hq_pos
    have hA_sq : A t ^ 2 = (1 + t) / (1 - t) := Real.sq_sqrt hq_pos.le
    have h1t2_lt : (1 + t) * (1 - t) < 1 := by nlinarith [sq_pos_of_pos ht.1]
    have hA_mul : A t * (1 - t) ^ 2 < 1 - t := by
      have h1 : (A t * (1 - t)) ^ 2 = (1 + t) * (1 - t) := by
        rw [mul_pow, hA_sq]; field_simp [ht1.ne']
      have h2 : A t * (1 - t) < 1 := by
        calc A t * (1 - t) = Real.sqrt ((A t * (1 - t)) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg hA_pos.le ht1.le)).symm
          _ = Real.sqrt ((1 + t) * (1 - t)) := by rw [h1]
          _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (mul_nonneg ht0.le ht1.le) h1t2_lt
          _ = 1 := Real.sqrt_one
      nlinarith [ht1]
    have h_inv_gt : 1 / (1 - t) < 1 / (A t * (1 - t) ^ 2) :=
      one_div_lt_one_div_of_lt (mul_pos hA_pos (sq_pos_of_pos ht1)) hA_mul
    linarith
  have hdiff_pos : 0 < A x - B x := by
    have h0 := hmono (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
    dsimp only at h0
    rw [hA0, hB0, sub_self] at h0
    exact h0
  have hBx_pos : 0 < B x := by
    have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
    dsimp [B]; linarith
  exact (one_lt_div hBx_pos).mpr (by linarith)

/-- Strictness above the variance scale (`prop:sgone`): `1 < subGammaOptConst 1 a` for `a > 0`. -/
theorem one_lt_subGammaOptConst_one {a : ℝ} (ha : 0 < a) : 1 < subGammaOptConst 1 a := by
  let x : ℝ := min (1 / Real.sqrt 3) (3 * a / Real.sqrt (4 + 9 * a ^ 2))
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hx_sqrt3 : x ≤ 1 / Real.sqrt 3 := min_le_left _ _
  have hx_a : x ≤ 3 * a / Real.sqrt (4 + 9 * a ^ 2) := min_le_right _ _
  have hx1 : x < 1 := hx_sqrt3.trans_lt (by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num))
  let p : ℝ := (1 - x) / 2
  let ν : ℝ := (Real.sqrt (p * (1 - p)))⁻¹
  have hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hp1p : 0 < p * (1 - p) := mul_pos hp.1 (by dsimp [p]; linarith)
  have hν_pos : 0 < ν := inv_pos.mpr (Real.sqrt_pos.mpr hp1p)
  have hW_sg := twoPointLaw_wx_hasTwoSidedSubGammaMGF ha hx0 hx_sqrt3 hx_a
  change HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) at hW_sg
  have hopt_pos : 0 < subGammaOptConst 1 a := by
    rw [subGammaOptConst_one_eq_sSup ha]
    exact zero_lt_one.trans_le (le_csSup (bddAbove_subGammaRatio ha)
      ⟨1 / 2, by norm_num, subGammaRatio_half ha⟩)
  have hadm := isAdmissibleSubGamma_subGammaOptConst zero_lt_one ha
  have hW_sg' : HasTwoSidedSubGammaMGF id (Real.toNNReal ((1 : ℝ) ^ 2)) (Real.toNNReal a)
      (twoPointLaw p ν) := by simpa only [one_pow, Real.toNNReal_one] using hW_sg
  have hcx := hadm.isConvexOrderLe hW_sg'
  rw [Measure.map_id] at hcx
  have hle := le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hp hν_pos hopt_pos hcx
  have hρ_eq : (1 - p) * ν / (1 + Real.log (1 / (2 * p))) =
      Real.sqrt ((1 + x) / (1 - x)) / (1 - Real.log (1 - x)) := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1px : 0 < 1 + x := by linarith
    have hnum : (1 - p) * ν = Real.sqrt ((1 + x) / (1 - x)) := by
      have h1p_nn : 0 ≤ (1 - p) * ν := mul_nonneg (by dsimp [p]; linarith) hν_pos.le
      have hsq : ((1 - p) * ν) ^ 2 = (1 + x) / (1 - x) := by
        dsimp [ν]
        rw [mul_pow, inv_pow, Real.sq_sqrt hp1p.le]
        dsimp [p]; field_simp [h1x.ne', h1px.ne']; ring
      rw [← Real.sqrt_sq h1p_nn, hsq]
    have hden : 1 + Real.log (1 / (2 * p)) = 1 - Real.log (1 - x) := by
      have h2p : 2 * p = 1 - x := by dsimp [p]; ring
      rw [h2p, one_div, Real.log_inv]; ring
    rw [hnum, hden]
  have hgt := one_lt_rho_of_Ioo ⟨hx0, hx1⟩
  linarith

end StrictnessAboveOne

/-! ### 2. Strictness above the window scale (`prop:sga`) -/

section StrictnessAboveA

private lemma exp_sub_one_sub_le_sq_mul_exp_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - 1 - u ≤ u ^ 2 * Real.exp u / 2 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp t / 2 - (Real.exp t - 1 - t)
  let f' : ℝ → ℝ := fun t ↦ (t + t ^ 2 / 2 - 1) * Real.exp t + 1
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' ((2 * t + t ^ 2 / 2) * Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 - 1) (1 + t) t := by
      have hs := ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).sub_const 1
      refine hs.congr_deriv ?_; ring
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    refine ((h1.mul h2).add_const 1).congr_deriv ?_
    ring
  have hf'_mono : MonotoneOn f' (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hf'_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hf'_deriv t).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        exact mul_nonneg (by nlinarith [ht]) (Real.exp_pos t).le
  have hf'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t := fun t ht ↦ by
    have h0 : f' 0 = 0 := by dsimp [f']; simp
    exact h0.symm.trans_le (hf'_mono le_rfl (Set.mem_Ici.mpr ht) ht)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.exp s / 2) ((t + t ^ 2 / 2) * Real.exp t) t := by
      have hp := (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_exp t)
      refine (hp.div_const 2).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1 - s) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
    refine (h1.sub h2).congr_deriv ?_
    dsimp [f']; ring
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hf_deriv t).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        exact hf'_nonneg t ht.le
  have h0 : f 0 = 0 := by dsimp [f]; simp
  have hge := h0.symm.trans_le (hf_mono le_rfl (Set.mem_Ici.mpr hu) hu)
  dsimp [f] at hge
  linarith

private lemma exp_neg_sub_one_add_le_sq_div_two {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) - 1 + v ≤ v ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have h := ((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)
      refine h.congr_deriv ?_; ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    refine (hpoly.sub hexp).congr_deriv ?_
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 = 0 := by dsimp [g]; simp
  have hge := h0.symm.trans_le (hg_mono le_rfl (Set.mem_Ici.mpr hv) hv)
  dsimp [g] at hge
  linarith

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun p : ℝ ↦ 1 / p) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp hinv

private lemma tendsto_add_sq_mul_exp_neg_div_two :
    Tendsto (fun ℓ : ℝ ↦ (ℓ + (1 - Real.log 2)) ^ 2 * Real.exp (-ℓ / 2 + (1 - Real.log 2) / 2))
      atTop (𝓝 0) := by
  set d₀ : ℝ := 1 - Real.log 2
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hhalf : Tendsto (fun ℓ : ℝ ↦ ℓ / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ht2 := h2.comp hhalf
  have ht1 := h1.comp hhalf
  have ht0 := h0.comp hhalf
  have hcomb : Tendsto (fun ℓ : ℝ ↦ Real.exp (d₀ / 2) *
      (4 * ((ℓ / 2) ^ 2 * Real.exp (-(ℓ / 2))) +
        4 * d₀ * ((ℓ / 2) ^ 1 * Real.exp (-(ℓ / 2))) +
        d₀ ^ 2 * ((ℓ / 2) ^ 0 * Real.exp (-(ℓ / 2))))) atTop (𝓝 0) := by
    have hsum := ((ht2.const_mul 4).add (ht1.const_mul (4 * d₀))).add (ht0.const_mul (d₀ ^ 2))
    simpa using (hsum.const_mul (Real.exp (d₀ / 2)))
  refine hcomb.congr fun ℓ ↦ ?_
  have hexp : Real.exp (-ℓ / 2 + d₀ / 2) = Real.exp (d₀ / 2) * Real.exp (-(ℓ / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  simp only [pow_one, pow_zero, one_mul]
  ring

private lemma tendsto_add_sq_mul_exp_neg :
    Tendsto (fun ℓ : ℝ ↦ (ℓ + (1 - Real.log 2)) ^ 2 * Real.exp (-ℓ)) atTop (𝓝 0) := by
  set d₀ : ℝ := 1 - Real.log 2
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hcomb : Tendsto (fun ℓ : ℝ ↦ ℓ ^ 2 * Real.exp (-ℓ) +
      2 * d₀ * (ℓ ^ 1 * Real.exp (-ℓ)) + d₀ ^ 2 * (ℓ ^ 0 * Real.exp (-ℓ))) atTop (𝓝 0) := by
    simpa using ((h2.add (h1.const_mul (2 * d₀))).add (h0.const_mul (d₀ ^ 2)))
  refine hcomb.congr fun ℓ ↦ ?_
  simp only [pow_one, pow_zero, one_mul]
  ring

private lemma nu0_bernoulliCenteredCgf_lt {a p l : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hl : l ∈ Set.Ioo (0 : ℝ) a⁻¹)
    (h1 : (Real.log (1 / p) + (1 - Real.log 2)) ^ 2 *
      (Real.exp (-Real.log (1 / p) / 2 + (1 - Real.log 2) / 2) + p ^ 2 / (1 - p)) < 1 / a ^ 2)
    (h2 : 8 * a ^ 2 * Real.exp (1 - Real.log 2) ≤ Real.log (1 / p)) :
    ProbabilityTheory.bernoulliCenteredCgf p
        (l * (a * (1 + Real.log (1 / (2 * p))) / (1 - p))) <
      l ^ 2 / (2 * (1 - a * l)) := by
  set d₀ : ℝ := 1 - Real.log 2
  have hd₀ : 0 < d₀ := sub_pos.mpr log_two_lt_one'
  set ℓ : ℝ := Real.log (1 / p)
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  have h1p : 0 < 1 - p := sub_pos.mpr hpIoo.2
  have hℓ_eq : 1 + Real.log (1 / (2 * p)) = ℓ + d₀ := one_add_log_one_div_two_mul_eq hp.1
  have hℓd₀_pos : 0 < ℓ + d₀ := by
    rw [← hℓ_eq]; exact one_add_log_one_div_two_mul_pos hp.1 hp.2.le
  have hℓ_pos : 0 < ℓ := Real.log_pos ((one_lt_div hp.1).mpr hpIoo.2)
  let ν₀ : ℝ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
  change ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀) < l ^ 2 / (2 * (1 - a * l))
  set θ : ℝ := a * l
  have hθ_pos : 0 < θ := mul_pos ha hl.1
  have hθ_lt1 : θ < 1 := (lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2)
  have hl_eq : l = θ / a := by dsimp [θ]; field_simp [ha.ne']
  have hl_sq_eq : l ^ 2 / (2 * (1 - a * l)) = θ ^ 2 / (2 * a ^ 2 * (1 - θ)) := by
    rw [hl_eq]; field_simp [ha.ne']
  set u : ℝ := θ * (ℓ + d₀)
  set v : ℝ := θ * p * (ℓ + d₀) / (1 - p)
  have hu_nn : 0 ≤ u := mul_nonneg hθ_pos.le hℓd₀_pos.le
  have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (mul_nonneg hθ_pos.le hp.1.le) hℓd₀_pos.le) h1p.le
  have hmgf_eq : mgf id (twoPointLaw p ν₀) l =
      p * Real.exp u + (1 - p) * Real.exp (-v) := by
    rw [mgf_id_twoPointLaw hpIcc ν₀ l]
    have harg1 : l * (1 - p) * ν₀ = u := by
      dsimp [ν₀, u]; rw [hl_eq, hℓ_eq]; field_simp [ha.ne', h1p.ne']
    have harg2 : -l * p * ν₀ = -v := by
      dsimp [ν₀, v]; rw [hl_eq, hℓ_eq]; field_simp [ha.ne', h1p.ne']
    rw [harg1, harg2]
  have hmgf_pos : 0 < mgf id (twoPointLaw p ν₀) l := mgf_pos (integrable_twoPointLaw _ _ _)
  have hcgf_le_mgf : ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀) ≤
      mgf id (twoPointLaw p ν₀) l - 1 := by
    rw [← cgf_id_twoPointLaw_eq' hpIcc ν₀ l, cgf]
    exact Real.log_le_sub_one_of_pos hmgf_pos
  have hexp_p : p = Real.exp (-ℓ) := by
    dsimp [ℓ]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hp.1]
  rcases le_or_gt θ (1 / 2) with hθ_small | hθ_large
  · have hcanc : p * u = (1 - p) * v := by
      dsimp [u, v]; field_simp [h1p.ne']
    have hmgf_sub : mgf id (twoPointLaw p ν₀) l - 1 =
        p * (Real.exp u - 1 - u) + (1 - p) * (Real.exp (-v) - 1 + v) := by
      rw [hmgf_eq]; linarith
    have hterm1 : p * (Real.exp u - 1 - u) ≤ p * (u ^ 2 * Real.exp u / 2) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_sq_mul_exp_div_two hu_nn) hp.1.le
    have hterm2 : (1 - p) * (Real.exp (-v) - 1 + v) ≤ (1 - p) * (v ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (exp_neg_sub_one_add_le_sq_div_two hv_nn) h1p.le
    have hu_le : u ≤ (ℓ + d₀) / 2 := by
      dsimp [u]; nlinarith [hℓd₀_pos]
    have hpeu : p * Real.exp u ≤ Real.exp (-ℓ / 2 + d₀ / 2) := by
      calc p * Real.exp u ≤ p * Real.exp ((ℓ + d₀) / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) hp.1.le
        _ = Real.exp (-ℓ) * Real.exp ((ℓ + d₀) / 2) := by rw [← hexp_p]
        _ = Real.exp (-ℓ / 2 + d₀ / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hquad_eq : p * (u ^ 2 * Real.exp u / 2) + (1 - p) * (v ^ 2 / 2) =
        θ ^ 2 / 2 * ((ℓ + d₀) ^ 2 * (p * Real.exp u + p ^ 2 / (1 - p))) := by
      dsimp [u, v]; field_simp [h1p.ne']
    have hbound : ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀) ≤
        θ ^ 2 / 2 * ((ℓ + d₀) ^ 2 * (Real.exp (-ℓ / 2 + d₀ / 2) + p ^ 2 / (1 - p))) := by
      calc ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀)
          ≤ mgf id (twoPointLaw p ν₀) l - 1 := hcgf_le_mgf
        _ = p * (Real.exp u - 1 - u) + (1 - p) * (Real.exp (-v) - 1 + v) := hmgf_sub
        _ ≤ p * (u ^ 2 * Real.exp u / 2) + (1 - p) * (v ^ 2 / 2) := add_le_add hterm1 hterm2
        _ = θ ^ 2 / 2 * ((ℓ + d₀) ^ 2 * (p * Real.exp u + p ^ 2 / (1 - p))) := hquad_eq
        _ ≤ θ ^ 2 / 2 * ((ℓ + d₀) ^ 2 * (Real.exp (-ℓ / 2 + d₀ / 2) + p ^ 2 / (1 - p))) := by
            gcongr
    have hlt_env : θ ^ 2 / 2 *
        ((ℓ + d₀) ^ 2 * (Real.exp (-ℓ / 2 + d₀ / 2) + p ^ 2 / (1 - p))) <
        θ ^ 2 / (2 * a ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < θ ^ 2 / 2)
      refine hmul.trans_eq ?_; ring
    have hdiv_le : θ ^ 2 / (2 * a ^ 2) ≤ θ ^ 2 / (2 * a ^ 2 * (1 - θ)) := by
      refine div_le_div_of_nonneg_left (sq_nonneg θ) (by positivity) ?_
      nlinarith only [sq_pos_of_pos ha, hθ_pos, hθ_lt1]
    exact ((hbound.trans_lt hlt_env).trans_le hdiv_le).trans_eq hl_sq_eq.symm
  · set δ : ℝ := 1 - θ
    have hδ_pos : 0 < δ := sub_pos.mpr hθ_lt1
    have hexp_neg_le : (1 - p) * Real.exp (-v) ≤ 1 - p :=
      mul_le_of_le_one_right h1p.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv_nn))
    have hpeu_le : ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀) ≤ p * Real.exp u := by
      have h1' : mgf id (twoPointLaw p ν₀) l - 1 ≤ p * Real.exp u - p := by
        rw [hmgf_eq]; linarith only [hexp_neg_le]
      linarith only [hp.1, hcgf_le_mgf, h1']
    have hpeu_eq : p * Real.exp u = Real.exp (θ * d₀ - δ * ℓ) := by
      rw [hexp_p, ← Real.exp_add]
      congr 1; dsimp [u, δ]; ring
    have hpeu_bound : p * Real.exp u ≤ Real.exp d₀ * Real.exp (-δ * ℓ) := by
      rw [hpeu_eq, show θ * d₀ - δ * ℓ = θ * d₀ + (-δ * ℓ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [hd₀, hθ_lt1])) (Real.exp_pos _).le
    have hδℓ_lt : δ * ℓ * Real.exp (-δ * ℓ) < 1 := by
      have hlt1 : δ * ℓ < Real.exp (δ * ℓ) :=
        lt_of_lt_of_le (lt_add_one (δ * ℓ)) (Real.add_one_le_exp (δ * ℓ))
      have hmul := mul_lt_mul_of_pos_right hlt1 (Real.exp_pos (-δ * ℓ))
      rwa [← Real.exp_add, show δ * ℓ + -δ * ℓ = 0 by ring, Real.exp_zero] at hmul
    have hexp_δℓ : Real.exp (-δ * ℓ) < 1 / (δ * ℓ) := by
      rw [lt_div_iff₀ (mul_pos hδ_pos hℓ_pos)]
      simpa [mul_comm, mul_assoc] using hδℓ_lt
    have hlarge_lt : Real.exp d₀ * Real.exp (-δ * ℓ) < 1 / (8 * a ^ 2 * δ) := by
      have h2' : 8 * a ^ 2 * Real.exp d₀ ≤ ℓ := h2
      calc Real.exp d₀ * Real.exp (-δ * ℓ)
          < Real.exp d₀ * (1 / (δ * ℓ)) :=
            mul_lt_mul_of_pos_left hexp_δℓ (Real.exp_pos d₀)
        _ = (Real.exp d₀ / ℓ) / δ := by rw [mul_one_div, mul_comm δ ℓ, ← div_div]
        _ ≤ (1 / (8 * a ^ 2)) / δ := by
            refine div_le_div_of_nonneg_right ?_ hδ_pos.le
            rw [div_le_div_iff₀ hℓ_pos (by positivity)]
            linarith only [h2']
        _ = 1 / (8 * a ^ 2 * δ) := by rw [div_div]
    have henv_ge : 1 / (8 * a ^ 2 * δ) ≤ θ ^ 2 / (2 * a ^ 2 * (1 - θ)) := by
      change 1 / (8 * a ^ 2 * δ) ≤ θ ^ 2 / (2 * a ^ 2 * δ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hθ_sq : (1 / 4 : ℝ) ≤ θ ^ 2 := by nlinarith only [hθ_large]
      have ha2δ : 0 < a ^ 2 * δ := mul_pos (sq_pos_of_pos ha) hδ_pos
      nlinarith only [ha2δ, hθ_sq]
    exact (((hpeu_le.trans hpeu_bound).trans_lt hlarge_lt).trans_le henv_ge).trans_eq hl_sq_eq.symm

/-- Small-`p` strict sub-gamma feasibility and variance `< 1` for `ν₀(p)` (`prop:sga`). -/
theorem eventually_hasTwoSidedSubGammaMGF_nu0 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let ν₀ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
      HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν₀) ∧
        (∫ x : ℝ, x ^ 2 ∂twoPointLaw p ν₀ < 1) ∧
        (∀ l : ℝ, 0 < |l| → |l| < a⁻¹ →
          cgf id (twoPointLaw p ν₀) l < l ^ 2 / (2 * (1 - a * |l|))) := by
  let d₀ : ℝ := 1 - Real.log 2
  have hℓ := tendsto_log_one_div_nhdsGT_zero
  have hC1_1 : Tendsto (fun p : ℝ ↦
      (Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p) / 2 + d₀ / 2))
      (𝓝[>] 0) (𝓝 0) := tendsto_add_sq_mul_exp_neg_div_two.comp hℓ
  have hC1_2 : Tendsto (fun p : ℝ ↦ (Real.log (1 / p) + d₀) ^ 2 * (p ^ 2 / (1 - p)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun p : ℝ ↦ (Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p)))
        (𝓝[>] 0) (𝓝 0) := tendsto_add_sq_mul_exp_neg.comp hℓ
    have hpdiv : Tendsto (fun p : ℝ ↦ p / (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ ↦ p / (1 - p)) 0 :=
        ContinuousAt.div continuousAt_id (by fun_prop) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hsq.mul hpdiv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    have hexp_p : Real.exp (-Real.log (1 / p)) = p := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hp]
    change (Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p)) * (p / (1 - p)) =
      (Real.log (1 / p) + d₀) ^ 2 * (p ^ 2 / (1 - p))
    rw [hexp_p]
    ring
  have hC1 : ∀ᶠ p : ℝ in 𝓝[>] 0,
      (Real.log (1 / p) + d₀) ^ 2 *
        (Real.exp (-Real.log (1 / p) / 2 + d₀ / 2) + p ^ 2 / (1 - p)) < 1 / a ^ 2 := by
    have hsum := hC1_1.add hC1_2
    rw [add_zero] at hsum
    have hev := (hsum.eventually (gt_mem_nhds (by positivity : 0 < 1 / a ^ 2)))
    refine hev.mono fun p hp ↦ ?_
    simpa only [mul_add] using hp
  have hC2 : ∀ᶠ p : ℝ in 𝓝[>] 0, 8 * a ^ 2 * Real.exp d₀ ≤ Real.log (1 / p) :=
    (tendsto_atTop.mp hℓ) (8 * a ^ 2 * Real.exp d₀)
  have hC3 : ∀ᶠ p : ℝ in 𝓝[>] 0, p * a ^ 2 * (Real.log (1 / p) + d₀) ^ 2 / (1 - p) < 1 := by
    have hlim : Tendsto (fun p : ℝ ↦
        ((Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p))) * (a ^ 2 / (1 - p)))
        (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun p : ℝ ↦ (Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p)))
          (𝓝[>] 0) (𝓝 0) := tendsto_add_sq_mul_exp_neg.comp hℓ
      have hc : ContinuousAt (fun p : ℝ ↦ a ^ 2 / (1 - p)) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have hmul := hsq.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using hmul
    have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hev, self_mem_nhdsWithin] with p hp_lt (hp_pos : 0 < p)
    have hexp_p : Real.exp (-Real.log (1 / p)) = p := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hp_pos]
    change (Real.log (1 / p) + d₀) ^ 2 * Real.exp (-Real.log (1 / p)) * (a ^ 2 / (1 - p)) < 1
      at hp_lt
    rw [hexp_p] at hp_lt
    linarith [show p * a ^ 2 * (Real.log (1 / p) + d₀) ^ 2 / (1 - p) =
      ((Real.log (1 / p) + d₀) ^ 2 * p) * (a ^ 2 / (1 - p)) by ring]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hC1, hC2, hC3]
    with p hp h1 h2 h3
  set ℓ : ℝ := Real.log (1 / p)
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  have hpIoc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.le⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hpIoo.2
  have hℓ_eq : 1 + Real.log (1 / (2 * p)) = ℓ + d₀ := one_add_log_one_div_two_mul_eq hp.1
  have hℓd₀_pos : 0 < ℓ + d₀ := by
    rw [← hℓ_eq]; exact one_add_log_one_div_two_mul_pos hp.1 hp.2.le
  let ν₀ : ℝ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
  have hν₀_pos : 0 < ν₀ := div_pos (mul_pos ha (hℓ_eq ▸ hℓd₀_pos)) h1p
  have hslack_pos : ∀ l ∈ Set.Ioo (0 : ℝ) a⁻¹,
      ProbabilityTheory.bernoulliCenteredCgf p (l * ν₀) < l ^ 2 / (2 * (1 - a * l)) :=
    fun l hl ↦ nu0_bernoulliCenteredCgf_lt ha hp hl h1 h2
  have hsg : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν₀) :=
    hasTwoSidedSubGammaMGF_twoPointLaw_of_Ioo hpIoc hν₀_pos ha fun l hl ↦ (hslack_pos l hl).le
  have hvar : ∫ x : ℝ, x ^ 2 ∂twoPointLaw p ν₀ < 1 := by
    rw [integral_sq_twoPointLaw hpIcc ν₀]
    have hvar_eq : p * (1 - p) * ν₀ ^ 2 = p * a ^ 2 * (ℓ + d₀) ^ 2 / (1 - p) := by
      dsimp [ν₀]; rw [hℓ_eq]; field_simp [h1p.ne']
    rwa [hvar_eq]
  refine ⟨hsg, hvar, fun l hl0 hl_lt ↦ ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hl0) with hl_neg | hl_pos
  · have hl_mem : -l ∈ Set.Ioo (0 : ℝ) a⁻¹ := by
      refine ⟨neg_pos.mpr hl_neg, ?_⟩
      rwa [← abs_of_neg hl_neg]
    have hlt_mgf := mgf_id_twoPointLaw_neg_lt hp hν₀_pos (neg_pos.mpr hl_neg)
    rw [neg_neg] at hlt_mgf
    have hlt_cgf : cgf id (twoPointLaw p ν₀) l < cgf id (twoPointLaw p ν₀) (-l) := by
      rw [cgf, cgf]
      exact Real.log_lt_log (mgf_pos (integrable_twoPointLaw _ _ _)) hlt_mgf
    have hpos_lt := hslack_pos (-l) hl_mem
    rw [← cgf_id_twoPointLaw_eq' hpIcc ν₀ (-l)] at hpos_lt
    have hrhs_eq : (-l) ^ 2 / (2 * (1 - a * (-l))) = l ^ 2 / (2 * (1 - a * |l|)) := by
      rw [neg_sq, abs_of_neg hl_neg]
    exact hlt_cgf.trans (hpos_lt.trans_eq hrhs_eq)
  · have hl_mem : l ∈ Set.Ioo (0 : ℝ) a⁻¹ := ⟨hl_pos, by rwa [← abs_of_pos hl_pos]⟩
    rw [cgf_id_twoPointLaw_eq' hpIcc ν₀ l, abs_of_pos hl_pos]
    exact hslack_pos l hl_mem

/-- Strictness above the window scale (`prop:sga`): `a < subGammaOptConst 1 a` for `a > 0`. -/
theorem lt_subGammaOptConst_one {a : ℝ} (ha : 0 < a) : a < subGammaOptConst 1 a := by
  have hev : ∀ᶠ p : ℝ in 𝓝[>] 0, p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (let ν₀ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
       HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν₀) ∧
         (∫ x : ℝ, x ^ 2 ∂twoPointLaw p ν₀ < 1) ∧
         (∀ l : ℝ, 0 < |l| → |l| < a⁻¹ →
           cgf id (twoPointLaw p ν₀) l < l ^ 2 / (2 * (1 - a * |l|)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_hasTwoSidedSubGammaMGF_nu0 ha] with p hp hnu
    exact ⟨hp, hnu⟩
  obtain ⟨p, hp, _hsg, hvar, hslack⟩ := hev.exists
  set ν₀ : ℝ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  have hpIoc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp.1, hp.2.le⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hpIoo.2
  have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
  have hν₀_pos : 0 < ν₀ := div_pos (mul_pos ha hden_pos) h1p
  have hbdd : ∃ M : ℝ, ∀ᵐ x ∂twoPointLaw p ν₀, |x| ≤ M :=
    ⟨ν₀, (twoPointLaw_ae_mem_Icc hpIcc hν₀_pos.le).mono fun x hx ↦
      abs_le.mpr ⟨by nlinarith [hp.1, hpIoo.2, hν₀_pos, hx.1],
        by nlinarith [hp.1, hpIoo.2, hν₀_pos, hx.2]⟩⟩
  obtain ⟨r, hr_gt1, hr_sg⟩ := exists_gt_one_hasTwoSidedSubGammaMGF_mul ha aemeasurable_id
    hbdd (integral_id_twoPointLaw hpIcc ν₀) hvar hslack
  have hm_meas : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
  have hmap_eq : (twoPointLaw p ν₀).map (fun x ↦ r * x) = twoPointLaw p (r * ν₀) := by
    have hm1 : Measurable (fun x : ℝ ↦ ν₀ * (x - p)) :=
      measurable_const.mul (measurable_id.sub measurable_const)
    rw [twoPointLaw_eq_map_bernoulliMeasure hpIcc ν₀,
      twoPointLaw_eq_map_bernoulliMeasure hpIcc (r * ν₀), Measure.map_map hm_meas hm1]
    congr 1; funext x; simp only [Function.comp_apply]; ring
  have hr_sg_two : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p (r * ν₀)) := by
    rw [← hmap_eq, HasTwoSidedSubGammaMGF.id_map_iff hm_meas.aemeasurable]; exact hr_sg
  have hrν₀_pos : 0 < r * ν₀ := mul_pos (zero_lt_one.trans hr_gt1) hν₀_pos
  have hadm := isAdmissibleSubGamma_subGammaOptConst zero_lt_one ha
  have hr_sg' : HasTwoSidedSubGammaMGF id (Real.toNNReal ((1 : ℝ) ^ 2)) (Real.toNNReal a)
      (twoPointLaw p (r * ν₀)) := by simpa only [one_pow, Real.toNNReal_one] using hr_sg_two
  have hcx := hadm.isConvexOrderLe hr_sg'
  rw [Measure.map_id] at hcx
  have hopt_pos : 0 < subGammaOptConst 1 a := zero_lt_one.trans (one_lt_subGammaOptConst_one ha)
  have hle := le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hpIoc hrν₀_pos hopt_pos hcx
  have hval : (1 - p) * (r * ν₀) / (1 + Real.log (1 / (2 * p))) = r * a := by
    have hnu0 : (1 - p) * ν₀ / (1 + Real.log (1 / (2 * p))) = a := by
      dsimp [ν₀]; rw [mul_div_cancel₀ _ h1p.ne', mul_div_cancel_right₀ _ hden_pos.ne']
    calc (1 - p) * (r * ν₀) / (1 + Real.log (1 / (2 * p)))
        = r * ((1 - p) * ν₀ / (1 + Real.log (1 / (2 * p)))) := by ring
      _ = r * a := by rw [hnu0]
  rw [hval] at hle
  exact (lt_mul_of_one_lt_left ha hr_gt1).trans_le hle

end StrictnessAboveA

/-! ### 3. Continuity and endpoint limits (`lem:sgcontinuity`, `eqn:sgRlimits`) -/

section ContinuityAndLimits

private lemma continuousAt_subGammaMaxSpread_upper {a p d : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hd : subGammaMaxSpread p a < d) :
    ∀ᶠ q : ℝ in 𝓝 p, subGammaMaxSpread q a < d := by
  by_contra hnot
  set r : ℝ := min p (1 / 2 - p) / 2
  have hr_pos : 0 < r := lt_min hp.1 (sub_pos.mpr hp.2) |> fun h ↦ by positivity
  have hr_left : 0 < p - r := by
    have := min_le_left p (1 / 2 - p); dsimp [r]; linarith [hp.1]
  have hr_right : p + r < 1 / 2 := by
    have := min_le_right p (1 / 2 - p); dsimp [r]; linarith [hp.2]
  have hq_exists : ∀ n : ℕ, ∃ q ∈ Metric.ball p (min r (1 / (n + 1 : ℝ))),
      d ≤ subGammaMaxSpread q a := fun n ↦ by
    have hmem : Metric.ball p (min r (1 / (n + 1 : ℝ))) ∈ 𝓝 p :=
      Metric.ball_mem_nhds p (lt_min hr_pos (by positivity))
    by_contra! hall
    exact hnot (Filter.eventually_of_mem hmem fun q hq ↦ hall q hq)
  choose q hq_ball hq_ge using hq_exists
  have hq_Ioo : ∀ n : ℕ, q n ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun n ↦ by
    have hdist : |q n - p| < r := by
      simpa [Real.dist_eq] using (hq_ball n).trans_le (min_le_left _ _)
    have h1 := (abs_lt.mp hdist).1
    have h2 := (abs_lt.mp hdist).2
    exact ⟨by linarith, by linarith⟩
  have hq_tendsto : Tendsto q atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact (hq_ball n).trans_le ((min_le_right _ _).trans (hn_le.trans_lt hN).le)
  set c₀ : ℝ := (p - r) * (1 - (p + r))
  have hc₀_pos : 0 < c₀ := mul_pos hr_left (by linarith)
  set M : ℝ := (Real.sqrt c₀)⁻¹
  have hν_mem : ∀ n : ℕ, subGammaMaxSpread (q n) a ∈ Set.Icc (2 : ℝ) M := fun n ↦ by
    have hq_Ioo1 : q n ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hq_Ioo n).1, by linarith [(hq_Ioo n).2]⟩
    refine ⟨two_le_subGammaMaxSpread hq_Ioo1 ha, ?_⟩
    have hdist : |q n - p| < r := by
      simpa [Real.dist_eq] using (hq_ball n).trans_le (min_le_left _ _)
    have hlo : p - r ≤ q n := by linarith [(abs_lt.mp hdist).1]
    have hhi : 1 - (p + r) ≤ 1 - q n := by linarith [(abs_lt.mp hdist).2]
    have hc₀_le : c₀ ≤ q n * (1 - q n) :=
      mul_le_mul hlo hhi (by linarith) (hq_Ioo n).1.le
    exact (subGammaMaxSpread_le_variance hq_Ioo1 ha).trans
      (inv_anti₀ (Real.sqrt_pos.mpr hc₀_pos) (Real.sqrt_le_sqrt hc₀_le))
  obtain ⟨ν, hν_mem_Icc, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq hν_mem
  have hd_le_ν : d ≤ ν := ge_of_tendsto hφ_tendsto (Eventually.of_forall fun k ↦ hq_ge (φ k))
  have hν_pos : 0 < ν := lt_of_lt_of_le (by norm_num) hν_mem_Icc.1
  have hp_Ioo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp_Ioo1
  have hν_sg : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) := by
    rw [hasTwoSidedSubGammaMGF_iff_abs]
    refine ⟨fun _ _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
    have hlim : Tendsto
        (fun k : ℕ ↦ mgf id (twoPointLaw (q (φ k)) (subGammaMaxSpread (q (φ k)) a)) l)
        atTop (𝓝 (mgf id (twoPointLaw p ν) l)) := by
      have hqφ : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 p) :=
        hq_tendsto.comp hφ_mono.tendsto_atTop
      have hcont : Tendsto (fun k : ℕ ↦
          q (φ k) * Real.exp (l * (1 - q (φ k)) * subGammaMaxSpread (q (φ k)) a) +
            (1 - q (φ k)) * Real.exp (-l * q (φ k) * subGammaMaxSpread (q (φ k)) a))
          atTop (𝓝 (p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν))) := by
        refine (hqφ.mul (Real.continuous_exp.continuousAt.tendsto.comp
          (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hqφ)).mul hφ_tendsto)))).add
          (((tendsto_const_nhds.sub hqφ).mul (Real.continuous_exp.continuousAt.tendsto.comp
            (((tendsto_const_nhds.mul hqφ).mul hφ_tendsto)))))
      rw [mgf_id_twoPointLaw hp_Icc ν l]
      refine hcont.congr fun k ↦ ?_
      have hqk_Icc : q (φ k) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hq_Ioo (φ k)).1.le, by linarith [(hq_Ioo (φ k)).2]⟩
      exact (mgf_id_twoPointLaw hqk_Icc (subGammaMaxSpread (q (φ k)) a) l).symm
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hqk_Ioo1 : q (φ k) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(hq_Ioo (φ k)).1, by linarith [(hq_Ioo (φ k)).2]⟩
    exact (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hqk_Ioo1 ha).mgf_le hl
  have hν_le : ν ≤ subGammaMaxSpread p a :=
    (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hp_Ioo1 ha hν_pos).mp hν_sg
  linarith

private lemma continuousAt_subGammaMaxSpread_lower {a p c : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hc : c < subGammaMaxSpread p a) :
    ∀ᶠ q : ℝ in 𝓝 p, c < subGammaMaxSpread q a := by
  by_cases hc2 : c < 2
  · filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact hc2.trans_le (two_le_subGammaMaxSpread ⟨hq.1, by linarith [hq.2]⟩ ha)
  · have hc_ge2 : 2 ≤ c := not_lt.mp hc2
    set ν : ℝ := (c + subGammaMaxSpread p a) / 2
    set ν' : ℝ := (ν + subGammaMaxSpread p a) / 2
    have hν_gt_c : c < ν := by dsimp [ν]; linarith
    have hν_pos : 0 < ν := by linarith
    have hν_lt_ν' : ν < ν' := by dsimp [ν, ν']; linarith
    have hν'_lt : ν' < subGammaMaxSpread p a := by dsimp [ν, ν']; linarith
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo1
    have hν'_sg : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν') :=
      (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hpIoo1 ha
        (hν_pos.trans hν_lt_ν')).mpr hν'_lt.le
    have hvar_ν' : p * (1 - p) * ν' ^ 2 ≤ 1 :=
      subGamma_mul_one_sub_mul_spread_sq_le_one hpIoo1 (hν_pos.trans hν_lt_ν') ha hν'_sg
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hpIoo1.2)
    have hvar_ν_lt : p * (1 - p) * ν ^ 2 < 1 := by
      have hsq : ν ^ 2 < ν' ^ 2 := pow_lt_pow_left₀ hν_lt_ν' hν_pos.le two_ne_zero
      nlinarith
    set δ : ℝ := (1 - p * (1 - p) * ν ^ 2) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set l₀ : ℝ := min (3 * δ / ν ^ 3) (1 / (2 * a))
    have hl₀_pos : 0 < l₀ := lt_min (by positivity) (by positivity)
    have hl₀_lt_inv : l₀ < a⁻¹ :=
      (min_le_right _ _).trans_lt (by rw [one_div, inv_lt_inv₀ (by positivity) ha]; linarith)
    set ε : ℝ := min (1 / 2) (a * l₀ ^ 2 / (4 * ν))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set l₁ : ℝ := max l₀ ((1 - ε) / a)
    have hl₀_le_l₁ : l₀ ≤ l₁ := le_max_left _ _
    have hl₁_lt_inv : l₁ < a⁻¹ :=
      max_lt hl₀_lt_inv (by rw [div_lt_iff₀ ha, inv_mul_cancel₀ ha.ne']; linarith)
    let gap : ℝ → ℝ := fun l ↦
      l ^ 2 / (2 * (1 - a * l)) - ProbabilityTheory.bernoulliCenteredCgf p (l * ν)
    have hgap_cont : ContinuousOn gap (Set.Icc l₀ l₁) := by
      refine ContinuousOn.sub (ContinuousOn.div (continuous_pow 2).continuousOn
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_const.mul continuousOn_id))) fun l hl ↦ ?_)
        ((ProbabilityTheory.continuous_bernoulliCenteredCgf hpIcc).comp
          (continuous_id.mul continuous_const)).continuousOn
      have hal : a * l < 1 := by
        calc a * l ≤ a * l₁ := mul_le_mul_of_nonneg_left hl.2 ha.le
          _ < a * a⁻¹ := mul_lt_mul_of_pos_left hl₁_lt_inv ha
          _ = 1 := mul_inv_cancel₀ ha.ne'
      linarith
    obtain ⟨l_min, hl_min_mem, hl_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨l₀, le_rfl, hl₀_le_l₁⟩ hgap_cont
    have hm_pos : 0 < gap l_min := by
      have hl_pos : 0 < l_min := hl₀_pos.trans_le hl_min_mem.1
      have hl_lt : l_min < a⁻¹ := hl_min_mem.2.trans_lt hl₁_lt_inv
      have hlt_mgf := (strictMonoOn_mgf_id_twoPointLaw_spread hpIoo1 hl_pos.ne')
        (Set.mem_Ioi.mpr hν_pos) (Set.mem_Ioi.mpr (hν_pos.trans hν_lt_ν')) hν_lt_ν'
      have hca : (Real.toNNReal a : ℝ) * |l_min| < 1 := by
        rw [Real.coe_toNNReal a ha.le, abs_of_pos hl_pos]
        exact (lt_div_iff₀' ha).mp (by simpa [one_div] using hl_lt)
      have hle_mgf := hν'_sg.mgf_le hca
      rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul, abs_of_pos hl_pos] at hle_mgf
      have hlt_exp : Real.exp (ProbabilityTheory.bernoulliCenteredCgf p (l_min * ν)) <
          Real.exp (l_min ^ 2 / (2 * (1 - a * l_min))) := by
        rw [← mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l_min]
        exact hlt_mgf.trans_le hle_mgf
      dsimp [gap]
      linarith [Real.exp_lt_exp.mp hlt_exp]
    set r : ℝ := min p (1 / 2 - p) / 2
    have hr_pos : 0 < r := lt_min hp.1 (sub_pos.mpr hp.2) |> fun h ↦ by positivity
    have hr_left : 0 < p - r := by
      have := min_le_left p (1 / 2 - p); dsimp [r]; linarith [hp.1]
    have hr_right : p + r < 1 / 2 := by
      have := min_le_right p (1 / 2 - p); dsimp [r]; linarith [hp.2]
    let K : Set (ℝ × ℝ) := Set.Icc (p - r) (p + r) ×ˢ Set.Icc l₀ l₁
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    let F : ℝ × ℝ → ℝ := fun ql ↦ ProbabilityTheory.bernoulliCenteredCgf ql.1 (ql.2 * ν)
    have hF_cont : ContinuousOn F K := by
      have hlin : ContinuousOn (fun ql : ℝ × ℝ ↦ -ql.1 * (ql.2 * ν)) K :=
        (continuous_fst.neg.mul (continuous_snd.mul continuous_const)).continuousOn
      have hden_cont : ContinuousOn (fun ql : ℝ × ℝ ↦
          1 - ql.1 + ql.1 * Real.exp (ql.2 * ν)) K := by fun_prop
      have hlog : ContinuousOn (fun ql : ℝ × ℝ ↦
          Real.log (1 - ql.1 + ql.1 * Real.exp (ql.2 * ν))) K :=
        ContinuousOn.log hden_cont fun ql hql ↦ by
          have hqIcc : ql.1 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hql.1.1], by linarith [hql.1.2]⟩
          exact (sgTiltDen_pos hqIcc (ql.2 * ν)).ne'
      exact (hlin.add hlog).congr fun ql _ ↦ by
        simp [F, ProbabilityTheory.bernoulliCenteredCgf_apply]
    obtain ⟨δ_mid, hδ_mid_pos, hδ_mid⟩ :=
      Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hF_cont)
        (gap l_min) hm_pos
    have hev_var : ∀ᶠ q : ℝ in 𝓝 p, q * (1 - q) * ν ^ 2 ≤ 1 - 2 * δ := by
      have hc : ContinuousAt (fun q : ℝ ↦ q * (1 - q) * ν ^ 2) p := by fun_prop
      have hval : p * (1 - p) * ν ^ 2 < 1 - 2 * δ := by dsimp [δ]; linarith
      exact hc.eventually (gt_mem_nhds hval) |>.mono fun _ h ↦ h.le
    filter_upwards [Metric.ball_mem_nhds p (lt_min hr_pos hδ_mid_pos), hev_var]
      with q hq_ball hq_var
    have hq_dist_r : |q - p| < r := by
      simpa [Real.dist_eq] using hq_ball.trans_le (min_le_left _ _)
    have hq_Icc_r : q ∈ Set.Icc (p - r) (p + r) :=
      ⟨by linarith [(abs_lt.mp hq_dist_r).1], by linarith [(abs_lt.mp hq_dist_r).2]⟩
    have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hq_Icc_r.1], by linarith [hq_Icc_r.2]⟩
    have hq_Ioo1 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_Ioo.1, by linarith [hq_Ioo.2]⟩
    have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hq_Ioo1
    have hq_Ioc : q ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hq_Ioo.1, hq_Ioo.2.le⟩
    have hq_sg : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw q ν) := by
      refine hasTwoSidedSubGammaMGF_twoPointLaw_of_Ioo hq_Ioc hν_pos ha fun l hl ↦ ?_
      rcases le_or_gt l l₀ with h1 | h1
      · have hderiv3 : ∀ t : ℝ, 0 ≤ t → ν ^ 3 * sgCgfDeriv3 q (t * ν) ≤ ν ^ 3 := fun t _ ↦ by
          have hr_mem := sgTiltMass_mem_Ioo hq_Ioo1 (t * ν)
          have hprod : 0 ≤ sgTiltMass q (t * ν) * (1 - sgTiltMass q (t * ν)) :=
            mul_nonneg hr_mem.1.le (sub_pos.mpr hr_mem.2).le
          have hprod_le : sgTiltMass q (t * ν) * (1 - sgTiltMass q (t * ν)) ≤ 1 := by
            nlinarith [hr_mem.1, hr_mem.2]
          have hphi_le : sgCgfDeriv3 q (t * ν) ≤ 1 := by
            calc sgCgfDeriv3 q (t * ν)
                ≤ sgTiltMass q (t * ν) * (1 - sgTiltMass q (t * ν)) * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith [hr_mem.1]) hprod
              _ ≤ 1 := by linarith
          exact mul_le_of_le_one_right (pow_nonneg hν_pos.le 3) hphi_le
        have hcubic := bernoulliCenteredCgf_le_cubic_of_deriv3_le hq_Icc hν_pos.le
          (c₂ := 1 - 2 * δ) (c₃ := ν ^ 3) hq_var hderiv3 l hl.1.le
        have hc3_le : ν ^ 3 * l ^ 3 / 6 ≤ δ * l ^ 2 / 2 := by
          have hle_l0 : l ≤ 3 * δ / ν ^ 3 := h1.trans (min_le_left _ _)
          have hmul : ν ^ 3 * l ≤ 3 * δ := by
            linarith [(le_div_iff₀ (pow_pos hν_pos 3)).mp hle_l0]
          have hsq : 0 ≤ l ^ 2 := sq_nonneg l
          nlinarith
        have hal : a * l < 1 := (lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2)
        have h1al_pos : 0 < 1 - a * l := sub_pos.mpr hal
        have h1al_le1 : 1 - a * l ≤ 1 := by linarith [mul_nonneg ha.le hl.1.le]
        have hhalf : (1 - δ) * l ^ 2 / 2 ≤ l ^ 2 / 2 := by nlinarith [sq_nonneg l]
        have hden : l ^ 2 / 2 ≤ l ^ 2 / (2 * (1 - a * l)) :=
          div_le_div_of_nonneg_left (sq_nonneg l) (by positivity) (by linarith)
        linarith
      · rcases le_or_gt l l₁ with h2 | h2
        · have hl_mem : l ∈ Set.Icc l₀ l₁ := ⟨h1.le, h2⟩
          have hdist : dist (q, l) (p, l) < δ_mid := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hq_ball.trans_le (min_le_right _ _)
          have huc := hδ_mid (q, l) ⟨hq_Icc_r, hl_mem⟩ (p, l)
            ⟨⟨by linarith, by linarith⟩, hl_mem⟩ hdist
          have hgap_ge : gap l_min ≤ gap l := hl_min hl_mem
          dsimp [F, gap] at huc hgap_ge
          linarith [(abs_lt.mp huc).2]
        · have hmgf_le : mgf id (twoPointLaw q ν) l ≤ Real.exp (ν / a) := by
            rw [mgf_id_twoPointLaw hq_Icc ν l]
            have hlt_inv : l < a⁻¹ := hl.2
            have ha1 : l * (1 - q) * ν ≤ ν / a := by
              have h1 : l * (1 - q) ≤ a⁻¹ * 1 :=
                mul_le_mul hlt_inv.le (by linarith [hq_Ioo.1]) (by linarith [hq_Ioo.2])
                  (inv_pos.mpr ha).le
              calc l * (1 - q) * ν ≤ (a⁻¹ * 1) * ν := mul_le_mul_of_nonneg_right h1 hν_pos.le
                _ = ν / a := by rw [mul_one, inv_mul_eq_div]
            have ha2 : -l * q * ν ≤ ν / a := by
              have hnp : -l * q * ν ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.1.le) hq_Ioo.1.le) hν_pos.le
              exact hnp.trans (div_pos hν_pos ha).le
            calc q * Real.exp (l * (1 - q) * ν) + (1 - q) * Real.exp (-l * q * ν)
                ≤ q * Real.exp (ν / a) + (1 - q) * Real.exp (ν / a) :=
                  add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha1) hq_Ioo.1.le)
                    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha2)
                      (sub_pos.mpr hq_Ioo1.2).le)
              _ = Real.exp (ν / a) := by ring
          have hcgf_le : ProbabilityTheory.bernoulliCenteredCgf q (l * ν) ≤ ν / a := by
            rw [← cgf_id_twoPointLaw_eq' hq_Icc ν l, cgf]
            exact (Real.log_le_log (mgf_pos (integrable_twoPointLaw _ _ _)) hmgf_le).trans_eq
              (Real.log_exp _)
          have hl₀_le_l : l₀ ≤ l := hl₀_le_l₁.trans h2.le
          have h1al_le : 1 - a * l ≤ a * l₀ ^ 2 / (4 * ν) := by
            have hge : (1 - ε) / a ≤ l := (le_max_right _ _).trans h2.le
            have hmul := (div_le_iff₀' ha).mp hge
            linarith [min_le_right (1 / 2) (a * l₀ ^ 2 / (4 * ν))]
          have hal : a * l < 1 := (lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2)
          have h1al_pos : 0 < 1 - a * l := sub_pos.mpr hal
          have hl2 : l₀ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hl₀_pos.le hl₀_le_l 2
          have h_env_gt : ν / a ≤ l ^ 2 / (2 * (1 - a * l)) := by
            calc ν / a ≤ 2 * ν / a := by
                  rw [mul_div_assoc]; linarith [div_pos hν_pos ha]
              _ = l₀ ^ 2 / (2 * (a * l₀ ^ 2 / (4 * ν))) := by
                  field_simp [ha.ne', hl₀_pos.ne', hν_pos.ne']; ring
              _ ≤ l ^ 2 / (2 * (1 - a * l)) :=
                  div_le_div₀ (sq_nonneg l) hl2 (by positivity) (by linarith)
          exact hcgf_le.trans h_env_gt
    have hν_le := (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hq_Ioo1 ha hν_pos).mp
      hq_sg
    exact hν_gt_c.trans_le hν_le

/-- Continuity of `p ↦ subGammaMaxSpread p a` on `(0, 1 / 2)` (`lem:sgcontinuity`). -/
theorem continuousOn_subGammaMaxSpread {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p ↦ subGammaMaxSpread p a) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro p hp
  rw [ContinuousAt, tendsto_order]
  exact ⟨fun c hc ↦ continuousAt_subGammaMaxSpread_lower ha hp hc,
    fun d hd ↦ continuousAt_subGammaMaxSpread_upper ha hp hd⟩

/-- Continuity of `p ↦ subGammaRatio p a` on `(0, 1 / 2)` (`lem:sgcontinuity`). -/
theorem continuousOn_subGammaRatio {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p ↦ subGammaRatio p a) (Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hden : ContinuousOn (fun p : ℝ ↦ 1 + Real.log (1 / (2 * p))) (Set.Ioo 0 (1 / 2)) := by
    refine ContinuousOn.add continuousOn_const (Real.continuousOn_log.comp
      (ContinuousOn.div continuousOn_const (continuousOn_const.mul continuousOn_id)
        fun p hp ↦ (mul_pos two_pos hp.1).ne') fun p hp ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (div_pos one_pos (mul_pos two_pos hp.1)).ne'
  have heq : (fun p : ℝ ↦ subGammaRatio p a) =
      fun p : ℝ ↦ (1 - p) * subGammaMaxSpread p a / (1 + Real.log (1 / (2 * p))) :=
    funext fun p ↦ subGammaRatio_apply p a
  rw [heq]
  refine ContinuousOn.div ((continuousOn_const.sub continuousOn_id).mul
    (continuousOn_subGammaMaxSpread ha)) hden fun p hp ↦ ?_
  exact (one_add_log_one_div_two_mul_pos hp.1 hp.2.le).ne'

/-- Right-endpoint limit `subGammaRatio p a → 1` as `p → (1 / 2)⁻` (`eqn:sgRlimits`). -/
theorem tendsto_subGammaRatio_nhdsLT_half {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p ↦ subGammaRatio p a) (𝓝[<] (1 / 2)) (𝓝 1) := by
  have hden : Tendsto (fun p : ℝ ↦ 1 + Real.log (1 / (2 * p))) (𝓝[<] (1 / 2)) (𝓝 1) := by
    have hc : ContinuousAt (fun p : ℝ ↦ 1 + Real.log (1 / (2 * p))) (1 / 2) := by
      refine ContinuousAt.add continuousAt_const (Real.continuousAt_log (by norm_num) |>.comp ?_)
      exact ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
        (by norm_num)
    have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
    simpa using h0
  have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ 1 - p) (1 / 2) := by fun_prop
    have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h0
    exact h0
  have hlo_lim : Tendsto (fun p : ℝ ↦ (1 - p) * 2 / (1 + Real.log (1 / (2 * p))))
      (𝓝[<] (1 / 2)) (𝓝 1) := by
    have h := (h1p.mul (tendsto_const_nhds (x := (2 : ℝ)))).div hden one_ne_zero
    rw [show (1 / 2 : ℝ) * 2 / 1 = 1 by norm_num] at h
    exact h.congr fun _ ↦ rfl
  have hvar_lim : Tendsto (fun p : ℝ ↦ (Real.sqrt (p * (1 - p)))⁻¹) (𝓝[<] (1 / 2)) (𝓝 2) := by
    have hc : ContinuousAt (fun p : ℝ ↦ (Real.sqrt (p * (1 - p)))⁻¹) (1 / 2) := by
      refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) ?_
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
    have hval : (Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)))⁻¹ = 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rwa [hval] at h0
  have hhi_lim : Tendsto
      (fun p : ℝ ↦ (1 - p) * (Real.sqrt (p * (1 - p)))⁻¹ / (1 + Real.log (1 / (2 * p))))
      (𝓝[<] (1 / 2)) (𝓝 1) := by
    have h := (h1p.mul hvar_lim).div hden one_ne_zero
    rw [show (1 / 2 : ℝ) * 2 / 1 = 1 by norm_num] at h
    exact h.congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
    rw [subGammaRatio_apply]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (two_le_subGammaMaxSpread hpIoo1 ha) (sub_pos.mpr hpIoo1.2).le)
      hden_pos.le
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
    rw [subGammaRatio_apply]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (subGammaMaxSpread_le_variance hpIoo1 ha)
        (sub_pos.mpr hpIoo1.2).le)
      hden_pos.le

/-- Left-endpoint limit `subGammaRatio p a → a` as `p → 0⁺` (`eqn:sgRlimits`). -/
theorem tendsto_subGammaRatio_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p ↦ subGammaRatio p a) (𝓝[>] 0) (𝓝 a) := by
  set d₀ : ℝ := 1 - Real.log 2
  have hd₀ : 0 < d₀ := sub_pos.mpr log_two_lt_one'
  have hℓ : Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (𝓝[>] 0) atTop :=
    tendsto_log_one_div_nhdsGT_zero
  have hden : Tendsto (fun p : ℝ ↦ Real.log (1 / p) + d₀) (𝓝[>] 0) atTop :=
    hℓ.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun p : ℝ ↦ a * Real.log (1 / p) / (Real.log (1 / p) + d₀))
      (𝓝[>] 0) (𝓝 a) := by
    have hdiv : Tendsto (fun p : ℝ ↦ a * d₀ / (Real.log (1 / p) + d₀)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hlim : Tendsto (fun p : ℝ ↦ a - a * d₀ / (Real.log (1 / p) + d₀)) (𝓝[>] 0) (𝓝 a) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hden_pos : 0 < Real.log (1 / p) + d₀ := by
      rw [← one_add_log_one_div_two_mul_eq hp.1]
      exact one_add_log_one_div_two_mul_pos hp.1 hp.2.le
    field_simp [hden_pos.ne']; ring
  have h2 : Tendsto (fun p : ℝ ↦ Real.sqrt (2 * Real.log (1 / p)) / (Real.log (1 / p) + d₀))
      (𝓝[>] 0) (𝓝 0) := by
    have hsq_lim : Tendsto (fun p : ℝ ↦ Real.sqrt (2 / Real.log (1 / p))) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun p : ℝ ↦ 2 / Real.log (1 / p)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hℓ
      have h := (Real.continuous_sqrt.tendsto 0).comp hdiv
      rw [Real.sqrt_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      have hden_pos : 0 < Real.log (1 / p) + d₀ := by
        rw [← one_add_log_one_div_two_mul_eq hp.1]
        exact one_add_log_one_div_two_mul_pos hp.1 hp.2.le
      exact div_nonneg (Real.sqrt_nonneg _) hden_pos.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      have hℓ_pos : 0 < Real.log (1 / p) :=
        Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
      have hsq_eq : Real.sqrt (2 * Real.log (1 / p)) / Real.log (1 / p) =
          Real.sqrt (2 / Real.log (1 / p)) := by
        rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hℓ_pos.le), div_pow,
          Real.sq_sqrt (by positivity),
          show 2 * Real.log (1 / p) / Real.log (1 / p) ^ 2 = 2 / Real.log (1 / p) by
            field_simp [hℓ_pos.ne']]
      rw [← hsq_eq]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hℓ_pos (by linarith)
  have hhi_lim : Tendsto (fun p : ℝ ↦
      (a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p))) /
        (1 + Real.log (1 / (2 * p)))) (𝓝[>] 0) (𝓝 a) := by
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    rw [one_add_log_one_div_two_mul_eq hp.1]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_hasTwoSidedSubGammaMGF_nu0 ha] with p hp hnu0
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hpIoo1.2
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
    set ν₀ : ℝ := a * (1 + Real.log (1 / (2 * p))) / (1 - p)
    have hν₀_pos : 0 < ν₀ := div_pos (mul_pos ha hden_pos) h1p
    have hν₀_le : ν₀ ≤ subGammaMaxSpread p a :=
      (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hpIoo1 ha hν₀_pos).mp hnu0.1
    rw [subGammaRatio_apply]
    have ha_eq : a = (1 - p) * ν₀ / (1 + Real.log (1 / (2 * p))) := by
      dsimp [ν₀]
      rw [mul_div_cancel₀ _ h1p.ne', mul_div_cancel_right₀ _ hden_pos.ne']
    conv_lhs => rw [ha_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hν₀_le h1p.le) hden_pos.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hpIoo1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hden_pos : 0 < 1 + Real.log (1 / (2 * p)) := one_add_log_one_div_two_mul_pos hp.1 hp.2.le
    have hint := subGamma_spread_le_interior hpIoo1 ha
      (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo1 ha)
    rw [subGammaRatio_apply]
    exact div_le_div_of_nonneg_right hint hden_pos.le

end ContinuityAndLimits

end Papers.arxiv_2609_02398
