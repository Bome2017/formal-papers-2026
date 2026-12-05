module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.InfiniteLadder
public import Papers.arxiv_2610_00902.StockLLN

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Feynman–Kac Characterization of the Infinite Poisson Ladder (`arXiv:2610.00902`)

Formalization of the survival payoff functional stability and backward Kolmogorov / Feynman–Kac
characterization of `infLadderX` underlying Proposition 9.8 (`prop:conv`, `§9.4`, Appendix B.2) of
`huggingface-mfg-v4.tex` under standard Lean axioms:

* **Survival payoff functional (`fluidAttackerValue`)**: uniform bound `fluidAttackerValue_abs_le`,
  explicit `L¹`-Lipschitz stability `fluidAttackerValue_sub_abs_le`, and the semigroup cocycle
  identity `fluidAttackerValue_cocycle`.
* **Feynman–Kac / backward Kolmogorov characterization**: jump-count path `countIoc`, random
  fix-rate path `ladderFixRatePath`, expected value `feynmanKacValue`, joint measurability via
  dyadic right-step approximation, Lipschitz continuity and backward ODE derivation via independent
  increments of the canonical Poisson random measure, and uniqueness identification
  `infLadderX_eq_feynmanKac`.

## Main declarations

* `Papers.arxiv_2610_00902.fluidAttackerValue_abs_le`,
  `Papers.arxiv_2610_00902.fluidAttackerValue_sub_abs_le`,
  `Papers.arxiv_2610_00902.fluidAttackerValue_cocycle`.
* `Papers.arxiv_2610_00902.countIoc`, `Papers.arxiv_2610_00902.ladderFixRatePath`,
  `Papers.arxiv_2610_00902.feynmanKacValue`,
  `Papers.arxiv_2610_00902.infLadderX_eq_feynmanKac`.

## Source correspondence

`huggingface-mfg-v4.tex` (`arXiv:2610.00902`):
*  (`§9.4`, Appendix B.2): survival payoff functional stability and
  Feynman–Kac identification `infLadderX_eq_feynmanKac`.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal intervalIntegral Topology

/-! ### 1. Survival Payoff Functional (`fluidAttackerValue`) Properties -/

section SurvivalFunctional

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    show Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) by rw [← Real.exp_add]; congr 1; ring]
  nlinarith [Real.add_one_le_exp (-(y - x)), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx),
    Real.exp_le_one_iff.mpr (show -(y - x) ≤ 0 by linarith), Real.exp_pos (-x)]

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma one_sub_exp_neg_sub_mul_le {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) - x * Real.exp (-x) ≤ x ^ 2 / 2 := by
  let g (u : ℝ) := u ^ 2 / 2 - (1 - Real.exp (-u) - u * Real.exp (-u))
  have hgd : ∀ u : ℝ, HasDerivAt g (u * (1 - Real.exp (-u))) u := fun u ↦ by
    have hde : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id' u).neg.exp
    refine (((by simpa using (hasDerivAt_pow 2 u).div_const 2 :
      HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) u u).sub ((hde.const_sub 1).sub
        (by simpa using (hasDerivAt_id' u).fun_mul hde)))).congr_deriv ?_; ring
  have h0 : g 0 ≤ g x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hgd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hgd u).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
      rw [(hgd u).deriv]; have hu0 : 0 ≤ u := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
      exact mul_nonneg hu0 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))))
    le_rfl hx hx
  simp only [g, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, zero_mul, sub_self] at h0
  linarith

private lemma abs_src_le {r_v Att_v M_v π a ε h ψMax Amax Mmax : ℝ} (ha : 0 ≤ a)
    (hr0 : 0 ≤ r_v) (hr : r_v ≤ ψMax) (hA0 : 0 ≤ Att_v) (hA : Att_v ≤ Amax) (hM : |M_v| ≤ Mmax) :
    |(r_v + a * Att_v) * h + ε * a * (π * h * M_v)| ≤
      (ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (add_nonneg hr0 (mul_nonneg ha hA0))]
    exact mul_le_mul_of_nonneg_right
      (add_le_add hr (mul_le_mul_of_nonneg_left hA ha)) (abs_nonneg h)
  · rw [show ε * a * (π * h * M_v) = (ε * a * (π * h)) * M_v by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)

private lemma integral_le_const_mul_sub {f : ℝ → ℝ} {t r C : ℝ} (htr : t ≤ r)
    (hf : IntervalIntegrable f volume t r) (hC : ∀ u ∈ Icc t r, f u ≤ C) :
    ∫ u in t..r, f u ≤ C * (r - t) := by
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on htr hf intervalIntegrable_const hC

private lemma fluidLambda_nonneg {r : ℝ → ℝ} {η t s : ℝ} (hts : t ≤ s) (hη : 0 ≤ η)
    (hr : ∀ u ∈ Icc t s, 0 ≤ r u) : 0 ≤ fluidLambda r η t s := by
  rw [fluidLambda_apply]
  exact intervalIntegral.integral_nonneg hts fun u hu ↦ add_nonneg (hr u hu) hη

private lemma exp_neg_hazard_le_one {Att r : ℝ → ℝ} {η a t s : ℝ} (hts : t ≤ s)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hAtt : ∀ u ∈ Icc t s, 0 ≤ Att u) (hr : ∀ u ∈ Icc t s, 0 ≤ r u) :
    Real.exp (-(fluidLambda r η t s + phiInterval Att a t s)) ≤ 1 :=
  Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| add_nonneg (fluidLambda_nonneg hts hη hr)
    (phiInterval_nonneg ha (fun u hu ↦ hAtt u (uIcc_of_le hts ▸ hu)) hts)

private lemma exists_nonneg_abs_bound {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C ≥ 0, ∀ u ∈ Icc a b, |f u| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right M 0, fun u hu ↦
    (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left M 0)⟩

private lemma phiInterval_le_mul_sub {Att : ℝ → ℝ} {a Amax t r : ℝ} (ha : 0 ≤ a) (htr : t ≤ r)
    (hAtt : ContinuousOn Att (Icc t r)) (hAtt_le : ∀ u ∈ Icc t r, Att u ≤ Amax) :
    phiInterval Att a t r ≤ a * Amax * (r - t) := by
  rw [phiInterval_apply]
  exact integral_le_const_mul_sub htr ((hAtt.intervalIntegrable_of_Icc htr).const_mul a)
    fun u hu ↦ mul_le_mul_of_nonneg_left (hAtt_le u hu) ha

private lemma abs_integral_exp_src_le {Att M r : ℝ → ℝ} {π η a ε h ψMax Amax Mmax t b : ℝ}
    (htb : t ≤ b) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ s ∈ Icc t b, 0 ≤ Att s) (hAtt_le : ∀ s ∈ Icc t b, Att s ≤ Amax)
    (hM_bd : ∀ s ∈ Icc t b, |M s| ≤ Mmax)
    (hr_nn : ∀ s ∈ Icc t b, 0 ≤ r s) (hr_le : ∀ s ∈ Icc t b, r s ≤ ψMax) :
    |∫ s in t..b, Real.exp (-(fluidLambda r η t s + phiInterval Att a t s)) *
        ((r s + a * Att s) * h + ε * a * socialValue π h M s)| ≤
      ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (b - t) := by
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := b)
    (C := (ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax)
    (f := fun s ↦ Real.exp (-(fluidLambda r η t s + phiInterval Att a t s)) *
      ((r s + a * Att s) * h + ε * a * socialValue π h M s)) fun s hs ↦ by
      have hs' : s ∈ Icc t b := Ioc_subset_Icc_self (Set.uIoc_of_le htb ▸ hs)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_right (exp_neg_hazard_le_one hs'.1 hη ha
        (fun u hu ↦ hAtt_nn u ⟨hu.1, hu.2.trans hs'.2⟩)
        (fun u hu ↦ hr_nn u ⟨hu.1, hu.2.trans hs'.2⟩)) (abs_nonneg _)).trans ?_
      rw [one_mul, socialValue_apply]
      exact abs_src_le ha (hr_nn s hs') (hr_le s hs') (hAtt_nn s hs') (hAtt_le s hs') (hM_bd s hs')
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htb)] at hbd

private lemma fluidAttacker_integrand_integrable {Att M r : ℝ → ℝ} {π η a ε h t τ : ℝ}
    (hAtt : IntervalIntegrable Att volume t τ)
    (hM : IntervalIntegrable M volume t τ) (hr : IntervalIntegrable r volume t τ) :
    IntervalIntegrable
      (fun s ↦ Real.exp (-(fluidLambda r η t s + phiInterval Att a t s)) *
        ((r s + a * Att s) * h + ε * a * socialValue π h M s)) volume t τ := by
  have hL : ContinuousOn (fun s ↦ fluidLambda r η t s) (uIcc t τ) := by
    simpa [fluidLambda_def] using
      intervalIntegral.continuousOn_primitive_interval' (hr.add intervalIntegrable_const)
        left_mem_uIcc
  have hP : ContinuousOn (fun s ↦ phiInterval Att a t s) (uIcc t τ) := by
    simpa [phiInterval_def] using
      intervalIntegral.continuousOn_primitive_interval' (hAtt.const_mul a) left_mem_uIcc
  have hrhs : IntervalIntegrable
      (fun s ↦ (r s + a * Att s) * h + ε * a * socialValue π h M s) volume t τ :=
    ((hr.add (hAtt.const_mul a)).mul_const h).add
      (by simpa [socialValue_apply, mul_assoc] using hM.const_mul (ε * a * (π * h)))
  exact hrhs.continuousOn_mul (Real.continuous_exp.comp_continuousOn (hL.add hP).neg)

/-- Uniform bound on the survival payoff functional `fluidAttackerValue` over bounded nonnegative
fix-rate paths on `[t, τ]`. -/
theorem fluidAttackerValue_abs_le {Att M r : ℝ → ℝ} {π η a ε h ψMax Amax Mmax t τ : ℝ}
    (htτ : t ≤ τ) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ s ∈ Icc t τ, 0 ≤ Att s) (hAtt_le : ∀ s ∈ Icc t τ, Att s ≤ Amax)
    (hM_bd : ∀ s ∈ Icc t τ, |M s| ≤ Mmax)
    (hr_nn : ∀ s ∈ Icc t τ, 0 ≤ r s) (hr_le : ∀ s ∈ Icc t τ, r s ≤ ψMax) :
    |fluidAttackerValue Att M r π η a ε h t τ| ≤
      |(1 - π) * h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t) := by
  rw [fluidAttackerValue_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (abs_integral_exp_src_le htτ hη ha hAtt_nn hAtt_le hM_bd hr_nn hr_le))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (exp_neg_hazard_le_one htτ hη ha hAtt_nn hr_nn)
    (abs_nonneg _)).trans_eq (mul_one _)

/-- Explicit `L¹`-Lipschitz stability of `fluidAttackerValue` with respect to the fix-rate path. -/
theorem fluidAttackerValue_sub_abs_le {Att M r₁ r₂ : ℝ → ℝ} {π η a ε h ψMax Amax Mmax t τ : ℝ}
    (htτ : t ≤ τ) (hAtt : ContinuousOn Att (Icc t τ)) (hM : ContinuousOn M (Icc t τ))
    (hr₁_int : IntervalIntegrable r₁ volume t τ) (hr₂_int : IntervalIntegrable r₂ volume t τ)
    (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ s ∈ Icc t τ, 0 ≤ Att s) (hAtt_le : ∀ s ∈ Icc t τ, Att s ≤ Amax)
    (hM_bd : ∀ s ∈ Icc t τ, |M s| ≤ Mmax)
    (hr₁_nn : ∀ s ∈ Icc t τ, 0 ≤ r₁ s) (hr₁_le : ∀ s ∈ Icc t τ, r₁ s ≤ ψMax)
    (hr₂_nn : ∀ s ∈ Icc t τ, 0 ≤ r₂ s) :
    |fluidAttackerValue Att M r₁ π η a ε h t τ - fluidAttackerValue Att M r₂ π η a ε h t τ| ≤
      (|(1 - π) * h| + |h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * (τ - t)) *
        ∫ s in t..τ, |r₁ s - r₂ s| := by
  let E₁ s := Real.exp (-(fluidLambda r₁ η t s + phiInterval Att a t s))
  let E₂ s := Real.exp (-(fluidLambda r₂ η t s + phiInterval Att a t s))
  let g₁ s := (r₁ s + a * Att s) * h + ε * a * socialValue π h M s
  let g₂ s := (r₂ s + a * Att s) * h + ε * a * socialValue π h M s
  let Cg := (ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax
  let D := ∫ s in t..τ, |r₁ s - r₂ s|
  have hAtt_int := hAtt.intervalIntegrable_of_Icc (μ := volume) htτ
  have hM_int := hM.intervalIntegrable_of_Icc (μ := volume) htτ
  have hdiff_int : IntervalIntegrable (fun s ↦ |r₁ s - r₂ s|) volume t τ :=
    (hr₁_int.sub hr₂_int).abs
  have hE_diff : ∀ s ∈ Icc t τ, |E₁ s - E₂ s| ≤ D := fun s hs ↦ by
    have hP := phiInterval_nonneg ha (fun u hu ↦ hAtt_nn u
      ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩) hs.1
    have hsub : (fluidLambda r₁ η t s + phiInterval Att a t s) -
        (fluidLambda r₂ η t s + phiInterval Att a t s) = ∫ u in t..s, (r₁ u - r₂ u) := by
      have hsubI : uIcc t s ⊆ uIcc t τ := uIcc_of_le htτ ▸ uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs
      rw [add_sub_add_right_eq_sub, fluidLambda_apply, fluidLambda_apply,
        ← intervalIntegral.integral_sub ((hr₁_int.add intervalIntegrable_const).mono_set hsubI)
          ((hr₂_int.add intervalIntegrable_const).mono_set hsubI)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    refine (abs_exp_neg_sub_exp_neg_le
      (add_nonneg (fluidLambda_nonneg hs.1 hη fun u hu ↦ hr₁_nn u ⟨hu.1, hu.2.trans hs.2⟩) hP)
      (add_nonneg (fluidLambda_nonneg hs.1 hη fun u hu ↦ hr₂_nn u ⟨hu.1, hu.2.trans hs.2⟩)
        hP)).trans ?_
    rw [hsub]
    have hnorm : |∫ u in t..s, (r₁ u - r₂ u)| ≤ ∫ u in t..s, |r₁ u - r₂ u| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun u ↦ r₁ u - r₂ u) (μ := volume) hs.1
    refine hnorm.trans ?_
    have hsplit : (∫ u in t..s, |r₁ u - r₂ u|) + ∫ u in s..τ, |r₁ u - r₂ u| = D :=
      intervalIntegral.integral_add_adjacent_intervals
        (hdiff_int.mono_set (uIcc_of_le htτ ▸ uIcc_subset_Icc (left_mem_Icc.mpr htτ) hs))
        (hdiff_int.mono_set (uIcc_of_le htτ ▸ uIcc_subset_Icc hs (right_mem_Icc.mpr htτ)))
    rw [← hsplit]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ abs_nonneg _)
  have hint1 := fluidAttacker_integrand_integrable (π := π) (η := η) (a := a) (ε := ε) (h := h)
    hAtt_int hM_int hr₁_int
  have hint2 := fluidAttacker_integrand_integrable (π := π) (η := η) (a := a) (ε := ε) (h := h)
    hAtt_int hM_int hr₂_int
  have hterm : |(1 - π) * h * E₁ τ - (1 - π) * h * E₂ τ| ≤ |(1 - π) * h| * D := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hE_diff τ (right_mem_Icc.mpr htτ)) (abs_nonneg _)
  have hint_sub : |(∫ s in t..τ, E₁ s * g₁ s) - ∫ s in t..τ, E₂ s * g₂ s| ≤
      (Cg * (τ - t) + |h|) * D := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hnorm : |∫ s in t..τ, (E₁ s * g₁ s - E₂ s * g₂ s)| ≤
        ∫ s in t..τ, |E₁ s * g₁ s - E₂ s * g₂ s| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ E₁ s * g₁ s - E₂ s * g₂ s) (μ := volume) htτ
    refine (hnorm.trans (intervalIntegral.integral_mono_on htτ (hint1.sub hint2).abs
      ((intervalIntegrable_const (c := D * Cg)).add (hdiff_int.const_mul |h|))
      fun s hs ↦ ?_)).trans_eq ?_
    · rw [show E₁ s * g₁ s - E₂ s * g₂ s =
        (E₁ s - E₂ s) * g₁ s + E₂ s * ((r₁ s - r₂ s) * h) by simp only [g₁, g₂]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have hg₁ : |g₁ s| ≤ Cg := by
          simpa only [g₁, socialValue_apply] using
            abs_src_le ha (hr₁_nn s hs) (hr₁_le s hs) (hAtt_nn s hs) (hAtt_le s hs) (hM_bd s hs)
        exact mul_le_mul (hE_diff s hs) hg₁
          (abs_nonneg _) (intervalIntegral.integral_nonneg htτ fun _ _ ↦ abs_nonneg _)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
        exact (mul_le_mul_of_nonneg_right (exp_neg_hazard_le_one hs.1 hη ha
          (fun u hu ↦ hAtt_nn u ⟨hu.1, hu.2.trans hs.2⟩)
          (fun u hu ↦ hr₂_nn u ⟨hu.1, hu.2.trans hs.2⟩)) (by positivity)).trans_eq (by ring)
    · rw [intervalIntegral.integral_add (intervalIntegrable_const (c := D * Cg))
        (hdiff_int.const_mul |h|),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      dsimp only [D]; ring
  rw [show fluidAttackerValue Att M r₁ π η a ε h t τ - fluidAttackerValue Att M r₂ π η a ε h t τ =
      ((1 - π) * h * E₁ τ - (1 - π) * h * E₂ τ) +
        ((∫ s in t..τ, E₁ s * g₁ s) - ∫ s in t..τ, E₂ s * g₂ s) by
      simp only [fluidAttackerValue_apply, E₁, E₂, g₁, g₂]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Semigroup cocycle identity for `fluidAttackerValue` across an intermediate time `r ∈ [t, τ]`. -/
theorem fluidAttackerValue_cocycle {Att M ρ : ℝ → ℝ} {π η a ε h t r τ : ℝ}
    (htr : t ≤ r) (hrτ : r ≤ τ)
    (hAtt : IntervalIntegrable Att volume t τ) (hM : IntervalIntegrable M volume t τ)
    (hρ : IntervalIntegrable ρ volume t τ) :
    fluidAttackerValue Att M ρ π η a ε h t τ =
      Real.exp (-(fluidLambda ρ η t r + phiInterval Att a t r)) *
          fluidAttackerValue Att M ρ π η a ε h r τ +
        ∫ s in t..r,
          Real.exp (-(fluidLambda ρ η t s + phiInterval Att a t s)) *
            ((ρ s + a * Att s) * h + ε * a * socialValue π h M s) := by
  have htτ : t ≤ τ := htr.trans hrτ
  have hsub_tr : uIcc t r ⊆ uIcc t τ :=
    uIcc_of_le htτ ▸ uIcc_subset_Icc (left_mem_Icc.mpr htτ) ⟨htr, hrτ⟩
  have hsub_rτ : uIcc r τ ⊆ uIcc t τ :=
    uIcc_of_le htτ ▸ uIcc_subset_Icc ⟨htr, hrτ⟩ (right_mem_Icc.mpr htτ)
  have hint := fluidAttacker_integrand_integrable (π := π) (η := η) (a := a) (ε := ε) (h := h)
    hAtt hM hρ
  have hL_int : IntervalIntegrable (fun u ↦ ρ u + η) volume t τ := hρ.add intervalIntegrable_const
  have hexp_split : ∀ s ∈ Icc r τ,
      Real.exp (-(fluidLambda ρ η t s + phiInterval Att a t s)) =
        Real.exp (-(fluidLambda ρ η t r + phiInterval Att a t r)) *
          Real.exp (-(fluidLambda ρ η r s + phiInterval Att a r s)) := fun s hs ↦ by
    have hsub_rs : uIcc r s ⊆ uIcc t τ :=
      uIcc_of_le htτ ▸ uIcc_subset_Icc ⟨htr, hrτ⟩ ⟨htr.trans hs.1, hs.2⟩
    have hL_add : fluidLambda ρ η t r + fluidLambda ρ η r s = fluidLambda ρ η t s := by
      simp only [fluidLambda_apply]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hL_int.mono_set hsub_tr) (hL_int.mono_set hsub_rs)
    rw [← Real.exp_add, ← hL_add, ← phiInterval_add Att a (hAtt.mono_set hsub_tr)
      (hAtt.mono_set hsub_rs)]; congr 1; ring
  have hrτ_eq :
      (∫ s in r..τ, Real.exp (-(fluidLambda ρ η t s + phiInterval Att a t s)) *
          ((ρ s + a * Att s) * h + ε * a * socialValue π h M s)) =
        Real.exp (-(fluidLambda ρ η t r + phiInterval Att a t r)) *
          ∫ s in r..τ, Real.exp (-(fluidLambda ρ η r s + phiInterval Att a r s)) *
            ((ρ s + a * Att s) * h + ε * a * socialValue π h M s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hexp_split s (uIcc_of_le hrτ ▸ hs)]; ring
  rw [fluidAttackerValue_apply, fluidAttackerValue_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub_tr)
      (hint.mono_set hsub_rτ), hrτ_eq, hexp_split τ (right_mem_Icc.mpr hrτ)]
  ring

end SurvivalFunctional

/-! ### 2. Feynman–Kac / Backward Kolmogorov Characterization of `infLadderX` -/

section FeynmanKac

/-- Count of Poisson arrivals in `(t, min s τ]`, totalized to `0` on the null event
`ω (Ioc t τ) = ∞`. -/
noncomputable def countIoc (t τ s : ℝ) (ω : Measure ℝ) : ℕ :=
  if ω (Set.Ioc t τ) < ∞ then ⌊(ω (Set.Ioc t (min s τ))).toNNReal⌋₊ else 0

/-- Unfolding identity for `countIoc`. -/
theorem countIoc_def (t τ : ℝ) :
    countIoc t τ = fun s ω ↦
      if ω (Set.Ioc t τ) < ∞ then ⌊(ω (Set.Ioc t (min s τ))).toNNReal⌋₊ else 0 := by rfl

/-- Pointwise unfolding lemma for `countIoc`. -/
theorem countIoc_apply (t τ s : ℝ) (ω : Measure ℝ) :
    countIoc t τ s ω =
      if ω (Set.Ioc t τ) < ∞ then ⌊(ω (Set.Ioc t (min s τ))).toNNReal⌋₊ else 0 := by rfl

@[simp, grind =] theorem countIoc_self (t τ : ℝ) (ω : Measure ℝ) :
    countIoc t τ t ω = 0 := by
  rw [countIoc_apply]; simp

/-- Random fix-rate path `s ↦ ψ (n + countIoc t τ s ω)` driven by a point-process realization
`ω`. -/
noncomputable def ladderFixRatePath (ψ : ℕ → ℝ) (n : ℕ) (t τ : ℝ) (ω : Measure ℝ) (s : ℝ) : ℝ :=
  ψ (n + countIoc t τ s ω)

/-- Unfolding identity for `ladderFixRatePath`. -/
theorem ladderFixRatePath_def (ψ : ℕ → ℝ) (n : ℕ) (t τ : ℝ) :
    ladderFixRatePath ψ n t τ = fun ω s ↦ ψ (n + countIoc t τ s ω) := by rfl

/-- Pointwise unfolding lemma for `ladderFixRatePath`. -/
theorem ladderFixRatePath_apply (ψ : ℕ → ℝ) (n : ℕ) (t τ : ℝ) (ω : Measure ℝ) (s : ℝ) :
    ladderFixRatePath ψ n t τ ω s = ψ (n + countIoc t τ s ω) := by rfl

/-- Feynman–Kac expected payoff `E[F(ψ(n + N(t, ·)); t, τ)]` under the canonical inhomogeneous
Poisson random measure law with intensity `c * ladderSearchingMass Att M θ` on `(0, T]`. -/
noncomputable def feynmanKacValue (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (π η a ε h c θ : ℝ) (T : ℝ≥0)
    (n : ℕ) (t τ : ℝ) : ℝ :=
  ∫ ω, fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h t τ
    ∂(inhomIntensityMeasure (fun u ↦ c * ladderSearchingMass Att M θ u) T).poissonLaw

/-- Unfolding identity for `feynmanKacValue`. -/
theorem feynmanKacValue_def (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (π η a ε h c θ : ℝ) (T : ℝ≥0) :
    feynmanKacValue Att M ψ π η a ε h c θ T = fun n t τ ↦
      ∫ ω, fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h t τ
        ∂(inhomIntensityMeasure (fun u ↦ c * ladderSearchingMass Att M θ u) T).poissonLaw := by rfl

/-- Pointwise unfolding lemma for `feynmanKacValue`. -/
theorem feynmanKacValue_apply (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (π η a ε h c θ : ℝ) (T : ℝ≥0)
    (n : ℕ) (t τ : ℝ) :
    feynmanKacValue Att M ψ π η a ε h c θ T n t τ =
      ∫ ω, fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h t τ
        ∂(inhomIntensityMeasure (fun u ↦ c * ladderSearchingMass Att M θ u) T).poissonLaw := by rfl

@[simp, grind =] theorem feynmanKacValue_self (Att M : ℝ → ℝ) (ψ : ℕ → ℝ)
    (π η a ε h c θ : ℝ) (T : ℝ≥0) (n : ℕ) (τ : ℝ) :
    feynmanKacValue Att M ψ π η a ε h c θ T n τ τ = (1 - π) * h := by
  rw [feynmanKacValue_apply]
  simp only [fluidAttackerValue_self, integral_const, probReal_univ, one_smul]

private lemma measurable_countIoc_fixed_s (t τ s : ℝ) :
    Measurable (fun ω : Measure ℝ ↦ countIoc t τ s ω) := by
  classical
  rw [show (fun ω : Measure ℝ ↦ countIoc t τ s ω) =
      fun ω ↦ if ω (Set.Ioc t τ) < ∞ then ⌊(ω (Set.Ioc t (min s τ))).toNNReal⌋₊ else 0 from
    funext fun ω ↦ countIoc_apply t τ s ω]
  exact ((Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (Measure.measurable_coe measurableSet_Ioc)).ite
    (measurableSet_lt (Measure.measurable_coe measurableSet_Ioc) measurable_const) measurable_const

private lemma measurable_of_int_indexed {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (F : ℤ → α → β) (hF : ∀ m, Measurable (F m)) :
    Measurable (fun p : ℤ × α ↦ F p.1 p.2) := fun U hU ↦ by
  rw [show (fun p : ℤ × α ↦ F p.1 p.2) ⁻¹' U = ⋃ m : ℤ, ({m} : Set ℤ) ×ˢ (F m ⁻¹' U) by
    ext ⟨m, a⟩; simp]
  exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hF m hU)

/-- Joint measurability of `(ω, s) ↦ ladderFixRatePath ψ n t τ ω s` via dyadic right-step
approximation. -/
theorem measurable_ladderFixRatePath (ψ : ℕ → ℝ) (n : ℕ) (t τ : ℝ) :
    Measurable (fun p : Measure ℝ × ℝ ↦ ladderFixRatePath ψ n t τ p.1 p.2) := by
  let q : ℕ → ℝ → ℝ := fun k s ↦ (((⌊(2 : ℝ) ^ k * s⌋ : ℤ) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k
  have hmeas_approx : ∀ k, Measurable (fun p : Measure ℝ × ℝ ↦
      ladderFixRatePath ψ n t τ p.1 (q k p.2)) := fun k ↦
    (measurable_of_int_indexed
      (fun (m : ℤ) ω ↦ ladderFixRatePath ψ n t τ ω (((m + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k))
      fun _ ↦ Measurable.of_discrete.comp (measurable_const.add
        (measurable_countIoc_fixed_s t τ _))).comp
      ((Int.measurable_floor.comp (measurable_const.mul measurable_snd)).prodMk measurable_fst)
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  by_cases hfin : ω (Set.Ioc t τ) < ∞
  · let A : ℕ → Set ℝ := fun k ↦ Set.Ioc t (min (s + (1 / 2 : ℝ) ^ k) τ)
    have hA_anti : Antitone A := fun j k hjk ↦ Set.Ioc_subset_Ioc_right <|
      min_le_min_right τ <| add_le_add_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) s
    have hA_inter : ⋂ k, A k = Set.Ioc t (min s τ) := by
      ext x; simp only [Set.mem_iInter, A, Set.mem_Ioc, le_min_iff]
      refine ⟨fun hx ↦ ⟨(hx 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_, (hx 0).2.2⟩,
        fun hx k ↦ ⟨hx.1, by linarith [hx.2.1, show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity],
          hx.2.2⟩⟩
      obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).eventually (gt_mem_nhds hε)).exists
      linarith [(hx k).2.1]
    have hlim : Tendsto (fun k ↦ ω (A k)) atTop (𝓝 (ω (Set.Ioc t (min s τ)))) := by
      rw [← hA_inter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hA_anti
        ⟨0, ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hfin).ne⟩
    have hlt_s : ω (Set.Ioc t (min s τ)) < ∞ :=
      (measure_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hfin
    let m : ℕ := ⌊(ω (Set.Ioc t (min s τ))).toNNReal⌋₊
    have hm_lt : ω (Set.Ioc t (min s τ)) < ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hlt_s.ne]
      exact_mod_cast Nat.lt_floor_add_one (ω (Set.Ioc t (min s τ))).toNNReal
    filter_upwards [hlim.eventually (Iio_mem_nhds hm_lt)] with k hk
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hs_le : s ≤ q k s := by
      dsimp only [q]; rw [le_div_iff₀ h2pos, mul_comm]; push_cast; exact (Int.lt_floor_add_one _).le
    have hq_le : q k s ≤ s + (1 / 2 : ℝ) ^ k := by
      dsimp only [q]; push_cast
      rw [one_div, inv_pow, div_le_iff₀ h2pos, add_mul, inv_mul_cancel₀ h2pos.ne']
      linarith [Int.floor_le ((2 : ℝ) ^ k * s)]
    have hlt_q : ω (Set.Ioc t (min (q k s) τ)) < ((m + 1 : ℕ) : ℝ≥0∞) :=
      (measure_mono (Set.Ioc_subset_Ioc_right (min_le_min_right τ hq_le))).trans_lt hk
    have hfin_q : ω (Set.Ioc t (min (q k s) τ)) ≠ ∞ :=
      (hlt_q.trans (ENNReal.natCast_lt_top (m + 1))).ne
    have hnn_hi : (ω (Set.Ioc t (min (q k s) τ))).toNNReal < (m + 1 : ℕ) := by
      have : ((ω (Set.Ioc t (min (q k s) τ))).toNNReal : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞) := by
        rwa [ENNReal.coe_toNNReal hfin_q]
      exact_mod_cast this
    have hfl_eq : ⌊(ω (Set.Ioc t (min (q k s) τ))).toNNReal⌋₊ = m :=
      le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero m)).mpr hnn_hi))
        (Nat.floor_mono (ENNReal.toNNReal_mono hfin_q
          (measure_mono (Set.Ioc_subset_Ioc_right (min_le_min_right τ hs_le)))))
    simp only [ladderFixRatePath_apply, countIoc_apply, hfin, ↓reduceIte, hfl_eq, m]
  · filter_upwards with k; simp only [ladderFixRatePath_apply, countIoc_apply, hfin, ↓reduceIte]

/-- Interval integrability of the bounded random fix-rate path `ladderFixRatePath`. -/
theorem intervalIntegrable_ladderFixRatePath {ψ : ℕ → ℝ} {ψMax : ℝ}
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (n : ℕ) {t τ a b : ℝ} (ω : Measure ℝ) :
    IntervalIntegrable (ladderFixRatePath ψ n t τ ω) volume a b := by
  have hm : Measurable (ladderFixRatePath ψ n t τ ω) :=
    (measurable_ladderFixRatePath ψ n t τ).comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_⟩ <;> exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable ψMax
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, ladderFixRatePath_apply, abs_of_nonneg (hψ_nn _)]; exact hψ_le _)

/-- Measurability of the `Ioc t τ`-indicator of a function continuous on `[t, τ]`. -/
theorem measurable_indicator_Ioc_of_continuousOn {f : ℝ → ℝ} {t τ : ℝ}
    (hf : ContinuousOn f (Icc t τ)) : Measurable ((Set.Ioc t τ).indicator f) := by
  classical
  have hIcc : Measurable ((Set.Icc t τ).indicator f) := fun U hU ↦ by
    have h1 := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hU)
    have h2 : MeasurableSet (if (0 : ℝ) ∈ U then (Set.Icc t τ)ᶜ else ∅) := by
      split_ifs <;> [exact measurableSet_Icc.compl; exact MeasurableSet.empty]
    convert h1.union h2 using 1
    ext x; by_cases hx : x ∈ Set.Icc t τ
    · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_image,
        Set.domRestrict]
      refine ⟨fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩, ?_⟩
      rintro (⟨⟨_, _⟩, h, rfl⟩ | h)
      · exact h
      · split_ifs at h <;> [exact absurd hx h; exact h.elim]
    · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_image,
        Set.domRestrict]
      refine ⟨fun h ↦ Or.inr (by simp [h, hx]), ?_⟩
      rintro (⟨⟨_, hy⟩, _, rfl⟩ | h)
      · exact absurd hy hx
      · split_ifs at h with h0 <;> [exact h0; exact h.elim]
  have heq : (Set.Ioc t τ).indicator f = (Set.Ioc t τ).indicator ((Set.Icc t τ).indicator f) := by
    rw [Set.indicator_indicator, Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self]
  rw [heq]; exact hIcc.indicator measurableSet_Ioc

/-- Measurability of the Feynman–Kac survival payoff functional in the Poisson configuration `ω`. -/
theorem measurable_fluidAttackerValue_ladderFixRatePath {Att M : ℝ → ℝ} {ψ : ℕ → ℝ}
    {π η a ε h t τ : ℝ} (htτ : t ≤ τ) (hAtt : ContinuousOn Att (Icc t τ))
    (hM : ContinuousOn M (Icc t τ)) (n : ℕ) :
    Measurable (fun ω : Measure ℝ ↦
      fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h t τ) := by
  classical
  have hpath := measurable_ladderFixRatePath ψ n t τ
  let gL : (Measure ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ if t < p.2 ∧ p.2 ≤ p.1.2 then ladderFixRatePath ψ n t τ p.1.1 p.2 + η else 0
  have hgL_meas : Measurable gL :=
    ((hpath.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
      measurable_const).ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))) measurable_const
  let L : Measure ℝ × ℝ → ℝ := fun p ↦ ∫ u, gL (p, u)
  have hL_meas : Measurable L := hgL_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hL_eq : ∀ ω s, t ≤ s → L (ω, s) = fluidLambda (ladderFixRatePath ψ n t τ ω) η t s := by
    intro ω s hts; dsimp only [L]
    rw [fluidLambda_apply, intervalIntegral.integral_of_le hts,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext u; by_cases hu : u ∈ Set.Ioc t s
    · simp only [Set.indicator_of_mem hu, gL, hu.1, hu.2, and_self, ↓reduceIte]
    · simp only [Set.indicator_of_notMem hu, gL, show ¬ (t < u ∧ u ≤ s) from hu, ↓reduceIte]
  have hphi_m : Measurable ((Set.Ioc t τ).indicator (fun s ↦ phiInterval Att a t s)) :=
    measurable_indicator_Ioc_of_continuousOn <| by
      simpa [phiInterval_def, uIcc_of_le htτ] using
        intervalIntegral.continuousOn_primitive_interval'
          ((hAtt.intervalIntegrable_of_Icc htτ).const_mul a) left_mem_uIcc
  let H : Measure ℝ × ℝ → ℝ := fun p ↦
    if p.2 ∈ Set.Ioc t τ then
      Real.exp (-(L p + (Set.Ioc t τ).indicator (fun s ↦ phiInterval Att a t s) p.2)) *
        ((ladderFixRatePath ψ n t τ p.1 p.2 + a * (Set.Ioc t τ).indicator Att p.2) * h +
          ε * a * (π * h * (Set.Ioc t τ).indicator M p.2))
    else 0
  have hH_meas : Measurable H :=
    ((Real.measurable_exp.comp (hL_meas.add (hphi_m.comp measurable_snd)).neg).mul
      (((hpath.add (measurable_const.mul ((measurable_indicator_Ioc_of_continuousOn hAtt).comp
        measurable_snd))).mul measurable_const).add (measurable_const.mul (measurable_const.mul
        ((measurable_indicator_Ioc_of_continuousOn hM).comp measurable_snd))))).ite
      (measurableSet_Ioc.preimage measurable_snd) measurable_const
  have hcomb : Measurable (fun ω : Measure ℝ ↦
      (1 - π) * h * Real.exp (-(L (ω, τ) + phiInterval Att a t τ)) + ∫ s, H (ω, s)) :=
    (measurable_const.mul (Real.measurable_exp.comp
      ((hL_meas.comp (measurable_id.prodMk measurable_const)).add measurable_const).neg)).add
      hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  convert hcomb using 1; ext ω
  rw [fluidAttackerValue_apply, hL_eq ω τ htτ]; congr 1
  rw [intervalIntegral.integral_of_le htτ, ← integral_indicator measurableSet_Ioc]
  congr 1; ext s; by_cases hs : s ∈ Set.Ioc t τ
  · simp only [H, hs, ↓reduceIte, Set.indicator_of_mem hs, socialValue_apply, hL_eq ω s hs.1.le]
  · simp only [Set.indicator_of_notMem hs, H, hs, ↓reduceIte]

private lemma inhomIntensityMeasure_Ioc_of_le {lam : ℝ → ℝ} {T : ℝ≥0} {s t : ℝ}
    (hlam : IntervalIntegrable lam volume s t) (hlam_nn : ∀ u ∈ Set.Ioc s t, 0 ≤ lam u)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ (T : ℝ)) :
    (inhomIntensityMeasure lam T) (Set.Ioc s t) = ENNReal.ofReal (∫ u in s..t, lam u) := by
  rw [inhomIntensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hs0 htT),
    intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hlam)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hlam_nn))]

private lemma countIoc_restrict_self (r τ s : ℝ) (ω : Measure ℝ) :
    countIoc r τ s (ω.restrict (Set.Ioc r τ)) = countIoc r τ s ω := by
  simp only [countIoc_apply, Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (min_le_right s τ))]

private lemma feynmanKacValue_abs_le {Att M : ℝ → ℝ} {ψ : ℕ → ℝ}
    {π η a ε h c θ ψMax Amax Mmax τ : ℝ} {T : ℝ≥0} (hτ0 : 0 ≤ τ)
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u) (hAtt_le : ∀ u ∈ Icc 0 τ, Att u ≤ Amax)
    (hM_bd : ∀ u ∈ Icc 0 τ, |M u| ≤ Mmax) (m : ℕ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    |feynmanKacValue Att M ψ π η a ε h c θ T m s τ| ≤
      |(1 - π) * h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * τ := by
  rw [feynmanKacValue_apply]
  have : 0 ≤ ψMax := (hψ_nn 0).trans (hψ_le 0)
  have : 0 ≤ Amax := (hAtt_nn 0 (left_mem_Icc.mpr hτ0)).trans (hAtt_le 0 (left_mem_Icc.mpr hτ0))
  have : 0 ≤ Mmax := (abs_nonneg (M 0)).trans (hM_bd 0 (left_mem_Icc.mpr hτ0))
  have hbd := norm_integral_le_of_norm_le_const
    (μ := (inhomIntensityMeasure (fun u ↦ c * ladderSearchingMass Att M θ u) T).poissonLaw)
    (f := fun ω ↦ fluidAttackerValue Att M (ladderFixRatePath ψ m s τ ω) π η a ε h s τ)
    (C := |(1 - π) * h| + ((ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax) * τ)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (fluidAttackerValue_abs_le (π := π) (ε := ε) (h := h) hs.2 hη ha
        (fun u hu ↦ hAtt_nn u ⟨hs.1.trans hu.1, hu.2⟩)
        (fun u hu ↦ hAtt_le u ⟨hs.1.trans hu.1, hu.2⟩)
        (fun u hu ↦ hM_bd u ⟨hs.1.trans hu.1, hu.2⟩) (fun _ _ ↦ hψ_nn _) (fun _ _ ↦ hψ_le _)
        (r := ladderFixRatePath ψ m s τ ω)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show τ - s ≤ τ by linarith [hs.1]) (by positivity))))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hbd

private lemma feynmanKac_step_decomp {Att M : ℝ → ℝ} {ψ : ℕ → ℝ}
    {π η a ε h c θ ψMax Amax Mmax Smax τ : ℝ} {T : ℝ≥0}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ (T : ℝ))
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u) (hAtt_le : ∀ u ∈ Icc 0 τ, Att u ≤ Amax)
    (hM_bd : ∀ u ∈ Icc 0 τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc 0 τ, ladderSearchingMass Att M θ u ≤ Smax) :
    let Csrc := (ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax
    let B := |(1 - π) * h| + Csrc * τ
    let CR := c * Smax * ((ψMax + η + a * Amax) * B + Csrc) + (c * Smax) ^ 2 / 2 * B
    ∀ (n : ℕ) {t r : ℝ}, 0 ≤ t → t ≤ r → r ≤ τ →
      let Λtr := ∫ u in t..r, c * ladderSearchingMass Att M θ u
      let En s := Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s))
      let In := ∫ s in t..r, En s * ((ψ n + a * Att s) * h + ε * a * socialValue π h M s)
      |feynmanKacValue Att M ψ π η a ε h c θ T n t τ -
        (Real.exp (-Λtr) * (En r * feynmanKacValue Att M ψ π η a ε h c θ T n r τ + In) +
          Λtr * Real.exp (-Λtr) * feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) r τ)| ≤
        CR * (r - t) ^ 2 := by
  intro Csrc B CR n t r ht0 htr hrτ Λtr En In
  have htτ : t ≤ τ := htr.trans hrτ
  let lam u := c * ladderSearchingMass Att M θ u
  let Λ := inhomIntensityMeasure lam T; let P := Λ.poissonLaw
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hlam_tτ : IntervalIntegrable lam volume t τ :=
    (continuousOn_const.mul ((continuousOn_ladderSearchingMass (θ := θ) hAtt hM).mono
      (Icc_subset_Icc_left ht0))).intervalIntegrable_of_Icc htτ
  have hlam_tr : IntervalIntegrable lam volume t r :=
    hlam_tτ.mono_set (uIcc_of_le htτ ▸ uIcc_subset_Icc (left_mem_Icc.mpr htτ) ⟨htr, hrτ⟩)
  have hΛ_tτ_lt : Λ (Set.Ioc t τ) < ∞ := by
    rw [inhomIntensityMeasure_Ioc_of_le hlam_tτ
      (fun u hu ↦ mul_nonneg hc (hS_nn u ⟨ht0.trans hu.1.le, hu.2⟩)) ht0 htτ hτT]
    exact ENNReal.ofReal_lt_top
  have hΛ_tr_eq : Λ (Set.Ioc t r) = ENNReal.ofReal Λtr := inhomIntensityMeasure_Ioc_of_le hlam_tr
    (fun u hu ↦ mul_nonneg hc (hS_nn u ⟨ht0.trans hu.1.le, hu.2.trans hrτ⟩)) ht0 htr (hrτ.trans hτT)
  have hΛ_tr_lt : Λ (Set.Ioc t r) < ∞ := hΛ_tr_eq ▸ ENNReal.ofReal_lt_top
  have hΛtr_nn : 0 ≤ Λtr := intervalIntegral.integral_nonneg htr fun u hu ↦
    mul_nonneg hc (hS_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
  have hΛtr_le : Λtr ≤ c * Smax * (r - t) := integral_le_const_mul_sub htr hlam_tr
    fun u hu ↦ mul_le_mul_of_nonneg_left (hS_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩) hc
  have hψM : 0 ≤ ψMax := (hψ_nn 0).trans (hψ_le 0)
  have hAM : 0 ≤ Amax := (hAtt_nn 0 (left_mem_Icc.mpr hτ0)).trans (hAtt_le 0 (left_mem_Icc.mpr hτ0))
  have hMM : 0 ≤ Mmax := (abs_nonneg (M 0)).trans (hM_bd 0 (left_mem_Icc.mpr hτ0))
  have hCsrc_nn : 0 ≤ Csrc := by positivity
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg hCsrc_nn hτ0)
  let F m s ω := fluidAttackerValue Att M (ladderFixRatePath ψ m s τ ω) π η a ε h s τ
  have hF_bd : ∀ m s, 0 ≤ s → s ≤ τ → ∀ ω, |F m s ω| ≤ B := fun m s hs0 hsτ ω ↦
    (fluidAttackerValue_abs_le hsτ hη ha (fun u hu ↦ hAtt_nn u ⟨hs0.trans hu.1, hu.2⟩)
      (fun u hu ↦ hAtt_le u ⟨hs0.trans hu.1, hu.2⟩) (fun u hu ↦ hM_bd u ⟨hs0.trans hu.1, hu.2⟩)
      (fun _ _ ↦ hψ_nn _) (fun _ _ ↦ hψ_le _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith : τ - s ≤ τ) hCsrc_nn))
  have hF_meas : ∀ m s, 0 ≤ s → s ≤ τ → Measurable (F m s) := fun m s hs0 hsτ ↦
    measurable_fluidAttackerValue_ladderFixRatePath hsτ (hAtt.mono (Icc_subset_Icc_left hs0))
      (hM.mono (Icc_subset_Icc_left hs0)) m
  have hF_int : ∀ m s, 0 ≤ s → s ≤ τ → Integrable (F m s) P := fun m s hs0 hsτ ↦
    Integrable.of_bound (hF_meas m s hs0 hsτ).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd m s hs0 hsτ ω)
  let Ntr (ω : Measure ℝ) : ℕ := ⌊(ω (Set.Ioc t r)).toNNReal⌋₊
  have hNtr_m : Measurable Ntr := (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (Measure.measurable_coe measurableSet_Ioc)
  let A₀ : Set (Measure ℝ) := {ω | Ntr ω = 0}
  let A₁ : Set (Measure ℝ) := {ω | Ntr ω = 1}
  let A₂ : Set (Measure ℝ) := (A₀ ∪ A₁)ᶜ
  have hA₀_m : MeasurableSet A₀ := hNtr_m (measurableSet_singleton 0)
  have hA₁_m : MeasurableSet A₁ := hNtr_m (measurableSet_singleton 1)
  have hdisj01 : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
    change Ntr ω = 0 at h0; change Ntr ω = 1 at h1; omega
  have hlaw_Ntr : HasLaw Ntr (poissonMeasure (Real.toNNReal Λtr)) P := by
    have hnn : (Λ (Set.Ioc t r)).toNNReal = Real.toNNReal Λtr := by
      ext; change (Λ (Set.Ioc t r)).toReal = (Real.toNNReal Λtr : ℝ)
      rw [hΛ_tr_eq, ENNReal.toReal_ofReal hΛtr_nn, Real.coe_toNNReal Λtr hΛtr_nn]
    simpa only [id_eq, hnn] using hPRM.hasLaw_natFloor measurableSet_Ioc hΛ_tr_lt
  have hPAk : ∀ k : ℕ, P.real {ω | Ntr ω = k} =
      (poissonMeasure (Real.toNNReal Λtr)).real {k} := fun k ↦ by
    rw [Measure.real_def, show {ω | Ntr ω = k} = Ntr ⁻¹' {k} from rfl,
      ← Measure.map_apply hNtr_m (measurableSet_singleton k), hlaw_Ntr.map_eq, ← Measure.real_def]
  have hPA₀ : P.real A₀ = Real.exp (-Λtr) := by
    rw [hPAk 0, ProbabilityTheory.poissonMeasure_real_singleton]
    simp [Real.coe_toNNReal Λtr hΛtr_nn]
  have hPA₁ : P.real A₁ = Λtr * Real.exp (-Λtr) := by
    rw [hPAk 1, ProbabilityTheory.poissonMeasure_real_singleton]
    simp [Real.coe_toNNReal Λtr hΛtr_nn, mul_comm]
  have hPA₂ : P.real A₂ = 1 - Real.exp (-Λtr) - Λtr * Real.exp (-Λtr) := by
    rw [show A₂ = (A₀ ∪ A₁)ᶜ from rfl, measureReal_compl (hA₀_m.union hA₁_m), probReal_univ,
      measureReal_union hdisj01 hA₁_m, hPA₀, hPA₁]; ring
  have hind_mul : ∀ k m : ℕ, ∫ ω in {ω | Ntr ω = k}, F m r ω ∂P =
      P.real {ω | Ntr ω = k} * feynmanKacValue Att M ψ π η a ε h c θ T m r τ := by
    intro k m; let Ak : Set (Measure ℝ) := {ω | Ntr ω = k}
    have hAk_m : MeasurableSet Ak := hNtr_m (measurableSet_singleton k)
    have hAk_ind_m : Measurable (Ak.indicator fun _ : Measure ℝ ↦ (1 : ℝ)) :=
      measurable_const.indicator hAk_m
    have hind := (hPRM.indepFun_restrict (s := Set.Ioc t r) (t := Set.Ioc r τ)
      measurableSet_Ioc measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)).comp
      hAk_ind_m (hF_meas m r (ht0.trans htr) hrτ)
    have hc1 : (Ak.indicator (fun _ : Measure ℝ ↦ (1 : ℝ))) ∘
        (fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc t r)) = Ak.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; have hmem : ω.restrict (Set.Ioc t r) ∈ Ak ↔ ω ∈ Ak := by
        change Ntr (ω.restrict (Set.Ioc t r)) = k ↔ Ntr ω = k
        dsimp only [Ntr]; rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
      by_cases h : ω ∈ Ak <;> simp [h, hmem]
    have hc2 : F m r ∘ (fun ω : Measure ℝ ↦ ω.restrict (Set.Ioc r τ)) = F m r := by
      ext ω; simp only [Function.comp_apply, F]
      congr 1; ext s; rw [ladderFixRatePath_apply, ladderFixRatePath_apply, countIoc_restrict_self]
    simp only [id_eq, hc1, hc2] at hind
    rw [← integral_indicator hAk_m, show ∫ ω, Ak.indicator (F m r) ω ∂P =
        ∫ ω, Ak.indicator (fun _ ↦ (1 : ℝ)) ω * F m r ω ∂P from
      integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ Ak <;> simp [hω]),
      hind.integral_fun_mul_eq_mul_integral hAk_ind_m.aestronglyMeasurable
        (hF_int m r (ht0.trans htr) hrτ).aestronglyMeasurable,
      integral_indicator_const _ hAk_m, smul_eq_mul, mul_one, feynmanKacValue_apply]
  have hae_good : ∀ᵐ ω ∂P, ω (Set.Ioc t τ) < ∞ ∧ (Ntr ω : ℝ≥0∞) = ω (Set.Ioc t r) := by
    filter_upwards [hPRM.ae_lt_top measurableSet_Ioc hΛ_tτ_lt,
      hPRM.ae_natCast_natFloor_eq measurableSet_Ioc hΛ_tr_lt] with ω h1 h2; exact ⟨h1, h2⟩
  have hshift_path : ∀ ω, ω (Set.Ioc t τ) < ∞ → (Ntr ω : ℝ≥0∞) = ω (Set.Ioc t r) →
      ∀ s ∈ Icc r τ, ladderFixRatePath ψ n t τ ω s = ladderFixRatePath ψ (n + Ntr ω) r τ ω s := by
    intro ω hfin hnat s hs
    have hfin_r := (measure_mono (Set.Ioc_subset_Ioc_left htr)).trans_lt hfin
    have hadd : (ω (Set.Ioc t (min s τ))).toNNReal =
        (ω (Set.Ioc r (min s τ))).toNNReal + (Ntr ω : ℝ≥0) := by
      rw [(Set.Ioc_union_Ioc_eq_Ioc htr (le_min hs.1 hrτ)).symm,
        measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        ENNReal.toNNReal_add ((measure_mono (Set.Ioc_subset_Ioc_right hrτ)).trans_lt hfin).ne
          ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_right s τ))).trans_lt hfin_r).ne,
        ← hnat, ENNReal.toNNReal_natCast, add_comm]
    simp only [ladderFixRatePath_apply, countIoc_apply, hfin, hfin_r, ↓reduceIte, hadd,
      Nat.floor_add_natCast zero_le]
    congr 1; omega
  have hF_cocycle : ∀ ω, F n t ω =
      Real.exp (-(fluidLambda (ladderFixRatePath ψ n t τ ω) η t r + phiInterval Att a t r)) *
          fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h r τ +
        ∫ s in t..r,
          Real.exp (-(fluidLambda (ladderFixRatePath ψ n t τ ω) η t s + phiInterval Att a t s)) *
            ((ladderFixRatePath ψ n t τ ω s + a * Att s) * h + ε * a * socialValue π h M s) :=
    fun ω ↦ fluidAttackerValue_cocycle htr hrτ
      ((hAtt.mono (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc htτ)
      ((hM.mono (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc htτ)
      (intervalIntegrable_ladderFixRatePath hψ_nn hψ_le n ω)
  have hval_congr_rτ : ∀ ω, ω (Set.Ioc t τ) < ∞ → (Ntr ω : ℝ≥0∞) = ω (Set.Ioc t r) →
      fluidAttackerValue Att M (ladderFixRatePath ψ n t τ ω) π η a ε h r τ =
        F (n + Ntr ω) r ω := fun ω hfin hnat ↦ by
    have hsp := hshift_path ω hfin hnat
    have hL : ∀ s ∈ Icc r τ, fluidLambda (ladderFixRatePath ψ n t τ ω) η r s =
        fluidLambda (ladderFixRatePath ψ (n + Ntr ω) r τ ω) η r s := fun s hs ↦ by
      simp only [fluidLambda_apply]
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [hsp u ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩]
    simp only [F, fluidAttackerValue_apply, hL τ (right_mem_Icc.mpr hrτ)]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hL s (uIcc_of_le hrτ ▸ hs), hsp s (uIcc_of_le hrτ ▸ hs)]
  have hIntA₀ : ∫ ω in A₀, F n t ω ∂P =
      Real.exp (-Λtr) * (En r * feynmanKacValue Att M ψ π η a ε h c θ T n r τ + In) := by
    have hae0 : ∀ᵐ ω ∂(P.restrict A₀), F n t ω = En r * F n r ω + In := by
      filter_upwards [ae_restrict_of_ae hae_good, ae_restrict_mem hA₀_m] with ω ⟨hfin, hnat⟩ hω0
      have hN0 : Ntr ω = 0 := hω0
      have hpath0 : ∀ s ∈ Icc t r, ladderFixRatePath ψ n t τ ω s = ψ n := fun s hs ↦ by
        have hz : ω (Set.Ioc t (min s τ)) = 0 := le_antisymm ((measure_mono
          (Set.Ioc_subset_Ioc_right ((min_le_left s τ).trans hs.2))).trans
          (by rw [← hnat, hN0]; simp)) bot_le
        simp [ladderFixRatePath_apply, countIoc_apply, hfin, hz]
      have hL0 : ∀ s ∈ Icc t r, fluidLambda (ladderFixRatePath ψ n t τ ω) η t s =
          (ψ n + η) * (s - t) := fun s hs ↦ by
        rw [fluidLambda_apply, intervalIntegral.integral_congr fun u hu ↦ by
          rw [hpath0 u ⟨(uIcc_of_le hs.1 ▸ hu).1, (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩],
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hF_cocycle ω, hval_congr_rτ ω hfin hnat, hN0, add_zero, hL0 r (right_mem_Icc.mpr htr)]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [hL0 s (uIcc_of_le htr ▸ hs), hpath0 s (uIcc_of_le htr ▸ hs)]
    rw [integral_congr_ae hae0,
      integral_add ((hF_int n r (ht0.trans htr) hrτ).integrableOn.const_mul (En r))
        integrableOn_const, integral_const_mul, hind_mul 0 n, integral_const,
      show (P.restrict A₀).real univ = P.real A₀ by
        rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def], smul_eq_mul]
    change En r * (P.real A₀ * feynmanKacValue Att M ψ π η a ε h c θ T n r τ) + P.real A₀ * In = _
    rw [hPA₀]; ring
  let C₁ := (ψMax + η + a * Amax) * B + Csrc
  have hIntA₁_diff : |∫ ω in A₁, F n t ω ∂P -
      Λtr * Real.exp (-Λtr) * feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) r τ| ≤
      c * Smax * C₁ * (r - t) ^ 2 := by
    rw [show Λtr * Real.exp (-Λtr) * feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) r τ =
        ∫ ω in A₁, F (n + 1) r ω ∂P by rw [hind_mul 1 (n + 1)]; exact congrArg (· * _) hPA₁.symm,
      ← integral_sub (hF_int n t ht0 htτ).integrableOn
        (hF_int (n + 1) r (ht0.trans htr) hrτ).integrableOn]
    have hae1 : ∀ᵐ ω ∂(P.restrict A₁), ‖F n t ω - F (n + 1) r ω‖ ≤ C₁ * (r - t) := by
      filter_upwards [ae_restrict_of_ae hae_good, ae_restrict_mem hA₁_m] with ω ⟨hfin, hnat⟩ hω1
      rw [Real.norm_eq_abs, hF_cocycle ω, hval_congr_rτ ω hfin hnat, show Ntr ω = 1 from hω1]
      set Eω := Real.exp
        (-(fluidLambda (ladderFixRatePath ψ n t τ ω) η t r + phiInterval Att a t r))
      set Iω := ∫ s in t..r,
        Real.exp (-(fluidLambda (ladderFixRatePath ψ n t τ ω) η t s + phiInterval Att a t s)) *
          ((ladderFixRatePath ψ n t τ ω s + a * Att s) * h + ε * a * socialValue π h M s)
      rw [show Eω * F (n + 1) r ω + Iω - F (n + 1) r ω = (Eω - 1) * F (n + 1) r ω + Iω by ring]
      have hE_le : |Eω - 1| ≤ (ψMax + η + a * Amax) * (r - t) := by
        have hE1 : Eω ≤ 1 := exp_neg_hazard_le_one htr hη ha
          (fun u hu ↦ hAtt_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩) (fun _ _ ↦ hψ_nn _)
        rw [abs_of_nonpos (sub_nonpos.mpr hE1), neg_sub]
        have hL_le := integral_le_const_mul_sub htr
          ((intervalIntegrable_ladderFixRatePath (t := t) (τ := τ) hψ_nn hψ_le n ω).add
            (intervalIntegrable_const (a := t) (b := r) (μ := volume) (c := η)))
          (fun u _ ↦ add_le_add (hψ_le (n + countIoc t τ u ω)) le_rfl)
        rw [← fluidLambda_apply] at hL_le
        linarith [one_sub_exp_neg_le (fluidLambda (ladderFixRatePath ψ n t τ ω) η t r +
          phiInterval Att a t r), phiInterval_le_mul_sub ha htr (hAtt.mono (Icc_subset_Icc ht0 hrτ))
            fun u hu ↦ hAtt_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩]
      have hterm1 : |(Eω - 1) * F (n + 1) r ω| ≤ (ψMax + η + a * Amax) * B * (r - t) := by
        rw [abs_mul]
        exact (mul_le_mul hE_le (hF_bd (n + 1) r (ht0.trans htr) hrτ ω) (abs_nonneg _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr htr))).trans_eq (by ring)
      have hterm2 : |Iω| ≤ Csrc * (r - t) := abs_integral_exp_src_le htr hη ha
        (fun u hu ↦ hAtt_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
        (fun u hu ↦ hAtt_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
        (fun u hu ↦ hM_bd u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
        (fun _ _ ↦ hψ_nn _) (fun _ _ ↦ hψ_le _)
      exact (abs_add_le _ _).trans (by dsimp only [C₁]; linarith)
    have hbound := norm_integral_le_of_norm_le_const (μ := P.restrict A₁) hae1
    rw [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ] at hbound
    change |∫ ω in A₁, (F n t ω - F (n + 1) r ω) ∂P| ≤ C₁ * (r - t) * P.real A₁ at hbound
    have hPA₁_le : P.real A₁ ≤ c * Smax * (r - t) := by
      rw [hPA₁]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛtr_nn))
        hΛtr_nn).trans ((mul_one Λtr).le.trans hΛtr_le)
    exact (hbound.trans (mul_le_mul_of_nonneg_left hPA₁_le
      (mul_nonneg (by positivity) (sub_nonneg.mpr htr)))).trans_eq (by ring)
  have hIntA₂ : |∫ ω in A₂, F n t ω ∂P| ≤ (c * Smax) ^ 2 / 2 * B * (r - t) ^ 2 := by
    have hbd := norm_integral_le_of_norm_le_const (μ := P.restrict A₂) (C := B)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd n t ht0 htτ ω)
    rw [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ] at hbd
    change |∫ ω in A₂, F n t ω ∂P| ≤ B * P.real A₂ at hbd
    have hPA₂_le : P.real A₂ ≤ (c * Smax) ^ 2 / 2 * (r - t) ^ 2 := by
      rw [hPA₂]; refine (one_sub_exp_neg_sub_mul_le hΛtr_nn).trans ?_
      have hsq : Λtr ^ 2 ≤ (c * Smax * (r - t)) ^ 2 := pow_le_pow_left₀ hΛtr_nn hΛtr_le 2
      nlinarith
    exact (hbd.trans (mul_le_mul_of_nonneg_left hPA₂_le hB_nn)).trans_eq (by ring)
  have hsplit_P : feynmanKacValue Att M ψ π η a ε h c θ T n t τ =
      (∫ ω in A₀, F n t ω ∂P) + (∫ ω in A₁, F n t ω ∂P) + ∫ ω in A₂, F n t ω ∂P := by
    rw [feynmanKacValue_apply, ← integral_add_compl (hA₀_m.union hA₁_m) (hF_int n t ht0 htτ),
      setIntegral_union hdisj01 hA₁_m (hF_int n t ht0 htτ).integrableOn
        (hF_int n t ht0 htτ).integrableOn]
  rw [hsplit_P, hIntA₀]
  rw [show (Real.exp (-Λtr) * (En r * feynmanKacValue Att M ψ π η a ε h c θ T n r τ + In) +
        (∫ ω in A₁, F n t ω ∂P) + ∫ ω in A₂, F n t ω ∂P) -
      (Real.exp (-Λtr) * (En r * feynmanKacValue Att M ψ π η a ε h c θ T n r τ + In) +
        Λtr * Real.exp (-Λtr) * feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) r τ) =
      ((∫ ω in A₁, F n t ω ∂P) -
        Λtr * Real.exp (-Λtr) * feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) r τ) +
      ∫ ω in A₂, F n t ω ∂P by ring]
  exact (abs_add_le _ _).trans (by dsimp only [CR, C₁]; linarith)

private lemma tendsto_one_sub_exp_neg_div {f g : ℝ → ℝ} {L : ℝ} {l : Filter ℝ}
    (hf : Tendsto (fun x ↦ g x * f x) l (𝓝 L)) (hf0 : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ g x * (1 - Real.exp (-f x))) l (𝓝 L) := by
  let φ u := if u = 0 then (1 : ℝ) else u⁻¹ * (1 - Real.exp (-u))
  have hφ_cont : ContinuousAt φ 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1
    rw [continuousAt_iff_punctured_nhds, show φ 0 = 1 by simp [φ]]
    have h1 : Tendsto (fun u ↦ u⁻¹ * (1 - Real.exp (-u))) (𝓝[≠] 0) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr fun u ↦ by simp [slope_def_field, div_eq_inv_mul]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); simp [φ, hu]
  have hφf : Tendsto (fun x ↦ φ (f x)) l (𝓝 1) := by
    simpa only [Function.comp_def, show φ 0 = 1 by simp [φ]] using hφ_cont.tendsto.comp hf0
  have hmul : Tendsto (fun x ↦ φ (f x) * (g x * f x)) l (𝓝 L) := by
    simpa only [one_mul] using hφf.mul hf
  refine hmul.congr fun x ↦ ?_
  by_cases hfx : f x = 0
  · simp [φ, hfx]
  · simp only [φ, hfx, ↓reduceIte]; field_simp [hfx]

private lemma feynmanKacValue_cont_and_deriv {Att M : ℝ → ℝ} {ψ : ℕ → ℝ}
    {π η a ε h c θ ψMax Amax Mmax Smax τ : ℝ} {T : ℝ≥0}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ (T : ℝ))
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u) (hAtt_le : ∀ u ∈ Icc 0 τ, Att u ≤ Amax)
    (hM_bd : ∀ u ∈ Icc 0 τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc 0 τ, ladderSearchingMass Att M θ u ≤ Smax) :
    (∀ n, ContinuousOn (fun t ↦ feynmanKacValue Att M ψ π η a ε h c θ T n t τ) (Icc 0 τ)) ∧
    (∀ n, ∀ t₀ ∈ Ioo 0 τ,
      HasDerivAt (fun t ↦ feynmanKacValue Att M ψ π η a ε h c θ T n t τ)
        ((ψ n + a * Att t₀ + η) * feynmanKacValue Att M ψ π η a ε h c θ T n t₀ τ -
          (ψ n + a * Att t₀) * h - ε * a * socialValue π h M t₀ -
          c * ladderSearchingMass Att M θ t₀ *
            (feynmanKacValue Att M ψ π η a ε h c θ T (n + 1) t₀ τ -
              feynmanKacValue Att M ψ π η a ε h c θ T n t₀ τ)) t₀) := by
  let V m t := feynmanKacValue Att M ψ π η a ε h c θ T m t τ
  let S := ladderSearchingMass Att M θ
  let Csrc := (ψMax + a * Amax) * |h| + |ε * a * (π * h)| * Mmax
  let B := |(1 - π) * h| + Csrc * τ
  let CR := c * Smax * ((ψMax + η + a * Amax) * B + Csrc) + (c * Smax) ^ 2 / 2 * B
  have hψM : 0 ≤ ψMax := (hψ_nn 0).trans (hψ_le 0)
  have hAM : 0 ≤ Amax := (hAtt_nn 0 (left_mem_Icc.mpr hτ0)).trans (hAtt_le 0 (left_mem_Icc.mpr hτ0))
  have hMM : 0 ≤ Mmax := (abs_nonneg (M 0)).trans (hM_bd 0 (left_mem_Icc.mpr hτ0))
  have hSM : 0 ≤ Smax := (hS_nn 0 (left_mem_Icc.mpr hτ0)).trans (hS_le 0 (left_mem_Icc.mpr hτ0))
  have hCsrc_nn : 0 ≤ Csrc := by positivity
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg hCsrc_nn hτ0)
  have hCR_nn : 0 ≤ CR := by positivity
  have hcS_cont : ContinuousOn (fun u ↦ c * S u) (Icc 0 τ) :=
    continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)
  have hV_bd : ∀ m, ∀ s ∈ Icc 0 τ, |V m s| ≤ B := fun m s hs ↦
    feynmanKacValue_abs_le hτ0 hψ_nn hψ_le hη ha hAtt_nn hAtt_le hM_bd m hs
  have hstep_all := feynmanKac_step_decomp (π := π) (η := η) (a := a) (ε := ε) (h := h) (c := c)
    (θ := θ) (T := T) hτ0 hτT hAtt hM hψ_nn hψ_le hη ha hc hAtt_nn hAtt_le hM_bd hS_nn hS_le
  have hcont : ∀ n, ContinuousOn (V n) (Icc 0 τ) := fun n ↦ by
    let Klip := (c * Smax + ψMax + η + a * Amax) * B + Csrc + c * Smax * B + CR * τ
    have hlip_ord : ∀ {t r : ℝ}, 0 ≤ t → t ≤ r → r ≤ τ → |V n t - V n r| ≤ Klip * (r - t) := by
      intro t r ht0 htr hrτ
      have hstep := hstep_all n ht0 htr hrτ; dsimp only at hstep
      let Λtr := ∫ u in t..r, c * S u
      let En s := Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s))
      let In := ∫ s in t..r, En s * ((ψ n + a * Att s) * h + ε * a * socialValue π h M s)
      have hΛ_nn : 0 ≤ Λtr := intervalIntegral.integral_nonneg htr fun u hu ↦
        mul_nonneg hc (hS_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
      have hΛ_le : Λtr ≤ c * Smax * (r - t) := integral_le_const_mul_sub htr
        ((hcS_cont.mono (Icc_subset_Icc ht0 hrτ)).intervalIntegrable_of_Icc htr)
        fun u hu ↦ mul_le_mul_of_nonneg_left (hS_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩) hc
      have hprod_diff : |Real.exp (-Λtr) * En r - 1| ≤
          (c * Smax + ψMax + η + a * Amax) * (r - t) := by
        have hexp_nn : 0 ≤ Λtr + (ψ n + η) * (r - t) + phiInterval Att a t r :=
          add_nonneg (add_nonneg hΛ_nn (mul_nonneg (add_nonneg (hψ_nn n) hη) (sub_nonneg.mpr htr)))
            (phiInterval_nonneg ha (fun u hu ↦ hAtt_nn u
              ⟨ht0.trans (uIcc_of_le htr ▸ hu).1, (uIcc_of_le htr ▸ hu).2.trans hrτ⟩) htr)
        rw [show Real.exp (-Λtr) * En r = Real.exp (-(Λtr + (ψ n + η) * (r - t) +
            phiInterval Att a t r)) by dsimp only [En]; rw [← Real.exp_add]; congr 1; ring,
          abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hexp_nn))),
          neg_sub]
        have hψ_mul : (ψ n + η) * (r - t) ≤ (ψMax + η) * (r - t) :=
          mul_le_mul_of_nonneg_right (add_le_add (hψ_le n) le_rfl) (sub_nonneg.mpr htr)
        linarith [one_sub_exp_neg_le (Λtr + (ψ n + η) * (r - t) + phiInterval Att a t r),
          phiInterval_le_mul_sub ha htr (hAtt.mono (Icc_subset_Icc ht0 hrτ))
            fun u hu ↦ hAtt_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩]
      have hIn_bd : |In| ≤ Csrc * (r - t) := by
        have hIn_eq : In = ∫ s in t..r, Real.exp (-(fluidLambda (fun _ ↦ ψ n) η t s +
            phiInterval Att a t s)) * ((ψ n + a * Att s) * h + ε * a * socialValue π h M s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            simp only [En, fluidLambda_apply, intervalIntegral.integral_const,
              smul_eq_mul, mul_comm]
        rw [hIn_eq]
        exact abs_integral_exp_src_le htr hη ha
          (fun u hu ↦ hAtt_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
          (fun u hu ↦ hAtt_le u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
          (fun u hu ↦ hM_bd u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
          (fun _ _ ↦ hψ_nn n) (fun _ _ ↦ hψ_le n)
      set a0 := V n t -
        (Real.exp (-Λtr) * (En r * V n r + In) + Λtr * Real.exp (-Λtr) * V (n + 1) r)
      set a1 := (Real.exp (-Λtr) * En r - 1) * V n r
      set a2 := Real.exp (-Λtr) * In; set a3 := Λtr * Real.exp (-Λtr) * V (n + 1) r
      have hT0 : |a0| ≤ CR * τ * (r - t) :=
        hstep.trans ((mul_le_mul_of_nonneg_left (by nlinarith : (r - t) ^ 2 ≤ τ * (r - t))
          hCR_nn).trans_eq (by ring))
      have hT1 : |a1| ≤ (c * Smax + ψMax + η + a * Amax) * B * (r - t) := by
        dsimp only [a1]; rw [abs_mul]
        exact (mul_le_mul hprod_diff (hV_bd n r ⟨ht0.trans htr, hrτ⟩) (abs_nonneg _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr htr))).trans_eq (by ring)
      have hT2 : |a2| ≤ Csrc * (r - t) := by
        dsimp only [a2]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ_nn))
          (abs_nonneg _)).trans (by rw [one_mul]; exact hIn_bd)
      have hT3 : |a3| ≤ c * Smax * B * (r - t) := by
        dsimp only [a3]; rw [abs_mul, abs_mul, abs_of_nonneg hΛ_nn, abs_of_pos (Real.exp_pos _)]
        have hL1 := (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ_nn))
          hΛ_nn).trans ((mul_one Λtr).le.trans hΛ_le)
        exact (mul_le_mul hL1 (hV_bd (n + 1) r ⟨ht0.trans htr, hrτ⟩) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hc hSM) (sub_nonneg.mpr htr))).trans_eq (by ring)
      rw [show V n t - V n r = a0 + (a1 + a2 + a3) by dsimp only [a0, a1, a2, a3]; ring]
      linarith [abs_add_le a0 (a1 + a2 + a3), abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Klip)
      fun x hx y hy ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal Klip (by positivity)]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hlip_ord hx.1 hxy hy.2
    · rw [abs_sub_comm x y, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, abs_sub_comm]
      exact hlip_ord hy.1 hyx hx.2
  refine ⟨hcont, ?_⟩
  intro n t₀ ht₀
  let src s := (ψ n + a * Att s) * h + ε * a * socialValue π h M s
  let rate u := (ψ n + η) + a * Att u + c * S u
  let D := (ψ n + a * Att t₀ + η) * V n t₀ - (ψ n + a * Att t₀) * h -
    ε * a * socialValue π h M t₀ - c * S t₀ * (V (n + 1) t₀ - V n t₀)
  have hsrc_cont : ContinuousOn src (Icc 0 τ) :=
    ((continuousOn_const.add (continuousOn_const.mul hAtt)).mul continuousOn_const).add
      ((continuousOn_const.mul hM).congr fun s _ ↦ by
        change ε * a * socialValue π h M s = (ε * a * (π * h)) * M s
        simp only [socialValue_apply]; ring)
  have hrate_cont : ContinuousOn rate (Icc 0 τ) :=
    (continuousOn_const.add (continuousOn_const.mul hAtt)).add hcS_cont
  have hIcc_nhds : Icc 0 τ ∈ 𝓝 t₀ := Icc_mem_nhds ht₀.1 ht₀.2
  have hderiv_prim : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 τ) →
      HasDerivAt (fun x ↦ ∫ u in t₀..x, f u) (f t₀) t₀ := fun hf ↦
    intervalIntegral.integral_hasDerivAt_right ((hf.intervalIntegrable_of_Icc hτ0).mono_set
        (uIcc_of_le hτ0 ▸ uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self ht₀)))
      ⟨Icc 0 τ, hIcc_nhds, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf.continuousAt hIcc_nhds)
  have hslope_r : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 τ) →
      Tendsto (fun x ↦ (x - t₀)⁻¹ * ∫ u in t₀..x, f u) (𝓝[>] t₀) (𝓝 (f t₀)) := fun hf ↦
    ((hasDerivAt_iff_tendsto_slope.mp (hderiv_prim hf)).mono_left (nhdsWithin_mono t₀ (s := Ioi t₀)
      fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))).congr fun _ ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hslope_l : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 τ) →
      Tendsto (fun x ↦ (t₀ - x)⁻¹ * ∫ u in x..t₀, f u) (𝓝[<] t₀) (𝓝 (f t₀)) := fun hf ↦
    ((hasDerivAt_iff_tendsto_slope.mp (hderiv_prim hf)).mono_left (nhdsWithin_mono t₀ (s := Iio t₀)
      fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_lt hx))).congr fun x ↦ by
      simp only [slope_def_field, intervalIntegral.integral_same, sub_zero, div_eq_inv_mul]
      rw [intervalIntegral.integral_symm t₀ x,
        show (t₀ - x)⁻¹ = -((x - t₀)⁻¹) by rw [← inv_neg, neg_sub]]; ring
  have hzero_r : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 τ) →
      Tendsto (fun x ↦ ∫ u in t₀..x, f u) (𝓝[>] t₀) (𝓝 0) := fun hf ↦ by
    simpa [intervalIntegral.integral_same] using
      (hderiv_prim hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero_l : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 τ) →
      Tendsto (fun x ↦ ∫ u in x..t₀, f u) (𝓝[<] t₀) (𝓝 0) := fun {f} hf ↦ by
    have h1 : Tendsto (fun x ↦ -(∫ u in t₀..x, f u)) (𝓝[<] t₀) (𝓝 0) := by
      simpa [intervalIntegral.integral_same] using
        ((hderiv_prim hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).neg
    exact h1.congr fun x ↦ (intervalIntegral.integral_symm t₀ x).symm
  let C_I := (ψMax + η + a * Amax) * Csrc
  have hmain_err : ∀ {t r : ℝ}, 0 ≤ t → t ≤ r → r ≤ τ →
      |(V n r - V n t) -
        ((1 - Real.exp (-(∫ u in t..r, rate u))) * V n r -
          Real.exp (-(∫ u in t..r, c * S u)) * (∫ s in t..r, src s) -
          (∫ u in t..r, c * S u) * Real.exp (-(∫ u in t..r, c * S u)) * V (n + 1) r)| ≤
        (CR + C_I) * (r - t) ^ 2 := by
    intro t r ht0 htr hrτ
    have hstep := hstep_all n ht0 htr hrτ; dsimp only at hstep
    let Λtr := ∫ u in t..r, c * S u
    let En s := Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s))
    let In := ∫ s in t..r, En s * src s
    have hΛ_nn : 0 ≤ Λtr := intervalIntegral.integral_nonneg htr fun u hu ↦
      mul_nonneg hc (hS_nn u ⟨ht0.trans hu.1, hu.2.trans hrτ⟩)
    have hAtt_tr : IntervalIntegrable Att volume t r :=
      (hAtt.mono (Icc_subset_Icc ht0 hrτ)).intervalIntegrable_of_Icc htr
    have hrate_eq : Λtr + ((ψ n + η) * (r - t) + phiInterval Att a t r) = ∫ u in t..r, rate u := by
      have h1 := intervalIntegral.integral_add
        (intervalIntegrable_const (a := t) (b := r) (μ := volume) (c := ψ n + η))
        (hAtt_tr.const_mul a)
      have h2 := intervalIntegral.integral_add
        ((intervalIntegrable_const (a := t) (b := r) (μ := volume) (c := ψ n + η)).add
          (hAtt_tr.const_mul a))
        ((hcS_cont.mono (Icc_subset_Icc ht0 hrτ)).intervalIntegrable_of_Icc htr)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
      dsimp only [Λtr, rate]; rw [phiInterval_apply]; linarith
    have hIn_approx : |In - ∫ s in t..r, src s| ≤ C_I * (r - t) ^ 2 := by
      have hP_cont : ContinuousOn (fun s ↦ phiInterval Att a t s) (Icc t r) := by
        simpa [phiInterval_def, uIcc_of_le htr] using
          intervalIntegral.continuousOn_primitive_interval' (hAtt_tr.const_mul a) left_mem_uIcc
      have hEn_cont : ContinuousOn En (Icc t r) := Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add hP_cont).neg)
      rw [show In - ∫ s in t..r, src s = ∫ s in t..r, (En s * src s - src s) from
        (intervalIntegral.integral_sub
          ((hEn_cont.mul (hsrc_cont.mono (Icc_subset_Icc ht0 hrτ))).intervalIntegrable_of_Icc htr)
          ((hsrc_cont.mono (Icc_subset_Icc ht0 hrτ)).intervalIntegrable_of_Icc htr)).symm]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r)
        (C := C_I * (r - t)) (f := fun s ↦ En s * src s - src s) fun s hs ↦ by
          have hs' : s ∈ Icc t r := Ioc_subset_Icc_self (Set.uIoc_of_le htr ▸ hs)
          rw [Real.norm_eq_abs, show En s * src s - src s = (En s - 1) * src s by ring, abs_mul]
          have harg_nn := add_nonneg (mul_nonneg (add_nonneg (hψ_nn n) hη) (sub_nonneg.mpr hs'.1))
            (phiInterval_nonneg ha (fun u hu ↦ hAtt_nn u ⟨ht0.trans (uIcc_of_le hs'.1 ▸ hu).1,
              (uIcc_of_le hs'.1 ▸ hu).2.trans (hs'.2.trans hrτ)⟩) hs'.1)
          have hE1 : |En s - 1| ≤ (ψMax + η + a * Amax) * (r - t) := by
            rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg_nn))),
              neg_sub]
            have hP_le := (phiInterval_le_mul_sub ha hs'.1
              (hAtt.mono (Icc_subset_Icc ht0 (hs'.2.trans hrτ)))
              fun u hu ↦ hAtt_le u ⟨ht0.trans hu.1, hu.2.trans (hs'.2.trans hrτ)⟩).trans
              (mul_le_mul_of_nonneg_left (show s - t ≤ r - t by linarith [hs'.2])
                (mul_nonneg ha hAM))
            have h1 : (ψ n + η) * (s - t) ≤ (ψMax + η) * (r - t) := by
              nlinarith [hψ_le n, hs'.1, hs'.2]
            linarith [one_sub_exp_neg_le ((ψ n + η) * (s - t) + phiInterval Att a t s)]
          have hsrc_bd : |src s| ≤ Csrc := by
            simpa only [src, socialValue_apply] using abs_src_le ha (hψ_nn n) (hψ_le n)
              (hAtt_nn s ⟨ht0.trans hs'.1, hs'.2.trans hrτ⟩)
              (hAtt_le s ⟨ht0.trans hs'.1, hs'.2.trans hrτ⟩)
              (hM_bd s ⟨ht0.trans hs'.1, hs'.2.trans hrτ⟩)
          exact (mul_le_mul hE1 hsrc_bd (abs_nonneg _)
            (mul_nonneg (by positivity) (sub_nonneg.mpr htr))).trans_eq (by dsimp only [C_I]; ring)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htr)] at hbd
      linarith [show C_I * (r - t) * (r - t) = C_I * (r - t) ^ 2 by ring]
    have hcomb : Real.exp (-Λtr) * En r = Real.exp (-(∫ u in t..r, rate u)) := by
      rw [← hrate_eq]; dsimp only [En, Λtr]; rw [← Real.exp_add]; congr 1; ring
    rw [show (V n r - V n t) - ((1 - Real.exp (-(∫ u in t..r, rate u))) * V n r -
          Real.exp (-Λtr) * (∫ s in t..r, src s) - Λtr * Real.exp (-Λtr) * V (n + 1) r) =
        -(V n t - (Real.exp (-Λtr) * (En r * V n r + In) + Λtr * Real.exp (-Λtr) * V (n + 1) r)) -
          Real.exp (-Λtr) * (In - ∫ s in t..r, src s) by rw [← hcomb]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-Λtr) * |In - ∫ s in t..r, src s| ≤ C_I * (r - t) ^ 2 :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ_nn))
        (abs_nonneg _)).trans (by rw [one_mul]; exact hIn_approx)
    have hstep' : |V n t - (Real.exp (-Λtr) * (En r * V n r + In) +
        Λtr * Real.exp (-Λtr) * V (n + 1) r)| ≤ CR * (r - t) ^ 2 := hstep
    linarith
  have hD_eq : D = rate t₀ * V n t₀ - 1 * src t₀ - (c * S t₀) * 1 * V (n + 1) t₀ := by
    dsimp only [D, rate, src]; ring
  have hRight : Tendsto (fun x ↦ (x - t₀)⁻¹ * (V n x - V n t₀)) (𝓝[>] t₀) (𝓝 D) := by
    let G x := (x - t₀)⁻¹ * (1 - Real.exp (-(∫ u in t₀..x, rate u))) * V n x -
      Real.exp (-(∫ u in t₀..x, c * S u)) * ((x - t₀)⁻¹ * ∫ s in t₀..x, src s) -
      ((x - t₀)⁻¹ * ∫ u in t₀..x, c * S u) * Real.exp (-(∫ u in t₀..x, c * S u)) * V (n + 1) x
    have h3e : Tendsto (fun x ↦ Real.exp (-(∫ u in t₀..x, c * S u))) (𝓝[>] t₀) (𝓝 1) := by
      simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hzero_r hcS_cont).neg
    have hG_lim : Tendsto G (𝓝[>] t₀) (𝓝 D) := by
      rw [hD_eq]
      exact (((tendsto_one_sub_exp_neg_div (hslope_r hrate_cont) (hzero_r hrate_cont)).mul
          (((hcont n).continuousAt hIcc_nhds).tendsto.mono_left nhdsWithin_le_nhds)).sub
        (h3e.mul (hslope_r hsrc_cont))).sub (((hslope_r hcS_cont).mul h3e).mul
          (((hcont (n + 1)).continuousAt hIcc_nhds).tendsto.mono_left nhdsWithin_le_nhds))
    have herr0 : Tendsto (fun x ↦ (x - t₀)⁻¹ * (V n x - V n t₀) - G x) (𝓝[>] t₀) (𝓝 0) := by
      have hlin : Tendsto (fun x ↦ (CR + C_I) * (x - t₀)) (𝓝[>] t₀) (𝓝 0) := by
        have hc : Continuous (fun x ↦ (CR + C_I) * (x - t₀)) := by fun_prop
        simpa using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀.2)] with x hx1 hx2
      have hpos : 0 < x - t₀ := sub_pos.mpr hx1
      rw [Real.norm_eq_abs, show (x - t₀)⁻¹ * (V n x - V n t₀) - G x = (x - t₀)⁻¹ *
        ((V n x - V n t₀) - ((1 - Real.exp (-(∫ u in t₀..x, rate u))) * V n x -
          Real.exp (-(∫ u in t₀..x, c * S u)) * (∫ s in t₀..x, src s) -
          (∫ u in t₀..x, c * S u) * Real.exp (-(∫ u in t₀..x, c * S u)) * V (n + 1) x)) by
        dsimp only [G]; ring, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      exact (mul_le_mul_of_nonneg_left (hmain_err ht₀.1.le hx1.le hx2.le)
        (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp [hpos.ne'])
    simpa using herr0.add hG_lim
  have hLeft : Tendsto (fun x ↦ (x - t₀)⁻¹ * (V n x - V n t₀)) (𝓝[<] t₀) (𝓝 D) := by
    let G x := (t₀ - x)⁻¹ * (1 - Real.exp (-(∫ u in x..t₀, rate u))) * V n t₀ -
      Real.exp (-(∫ u in x..t₀, c * S u)) * ((t₀ - x)⁻¹ * ∫ s in x..t₀, src s) -
      ((t₀ - x)⁻¹ * ∫ u in x..t₀, c * S u) * Real.exp (-(∫ u in x..t₀, c * S u)) * V (n + 1) t₀
    have h3e : Tendsto (fun x ↦ Real.exp (-(∫ u in x..t₀, c * S u))) (𝓝[<] t₀) (𝓝 1) := by
      simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hzero_l hcS_cont).neg
    have hG_lim : Tendsto G (𝓝[<] t₀) (𝓝 D) := by
      rw [hD_eq]
      exact (((tendsto_one_sub_exp_neg_div (hslope_l hrate_cont) (hzero_l hrate_cont)).mul
          tendsto_const_nhds).sub (h3e.mul (hslope_l hsrc_cont))).sub
        (((hslope_l hcS_cont).mul h3e).mul tendsto_const_nhds)
    have herr0 : Tendsto (fun x ↦ (x - t₀)⁻¹ * (V n x - V n t₀) - G x) (𝓝[<] t₀) (𝓝 0) := by
      have hlin : Tendsto (fun x ↦ (CR + C_I) * (t₀ - x)) (𝓝[<] t₀) (𝓝 0) := by
        have hc : Continuous (fun x ↦ (CR + C_I) * (t₀ - x)) := by fun_prop
        simpa using (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht₀.1)] with x hx1 hx2
      have hpos : 0 < t₀ - x := sub_pos.mpr hx1
      have hslope_eq : (x - t₀)⁻¹ * (V n x - V n t₀) = (t₀ - x)⁻¹ * (V n t₀ - V n x) := by
        rw [show x - t₀ = -(t₀ - x) by ring, inv_neg]; ring
      rw [Real.norm_eq_abs, show (x - t₀)⁻¹ * (V n x - V n t₀) - G x = (t₀ - x)⁻¹ *
        ((V n t₀ - V n x) - ((1 - Real.exp (-(∫ u in x..t₀, rate u))) * V n t₀ -
          Real.exp (-(∫ u in x..t₀, c * S u)) * (∫ s in x..t₀, src s) -
          (∫ u in x..t₀, c * S u) * Real.exp (-(∫ u in x..t₀, c * S u)) * V (n + 1) t₀)) by
        rw [hslope_eq]; dsimp only [G]; ring, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      exact (mul_le_mul_of_nonneg_left (hmain_err hx2.le hx1.le ht₀.2.le)
        (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp [hpos.ne'])
    simpa using herr0.add hG_lim
  rw [hasDerivAt_iff_tendsto_slope, show (𝓝[≠] t₀) = 𝓝[<] t₀ ⊔ 𝓝[>] t₀ by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi], tendsto_sup]
  exact ⟨hLeft.congr fun x ↦ by dsimp only [V]; simp [slope_def_field, div_eq_inv_mul],
    hRight.congr fun x ↦ by dsimp only [V]; simp [slope_def_field, div_eq_inv_mul]⟩

/-- **Feynman–Kac characterization of the infinite Poisson ladder**: for bounded nonnegative
fix rates `ψ`, continuous `Att, M` on `[0, τ]` with `τ ≤ T`, the infinite ladder value
`infLadderX` agrees identically with the Feynman–Kac expectation `feynmanKacValue`. -/
theorem infLadderX_eq_feynmanKac {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {ψMax π η a ε h c θ τ : ℝ}
    {T : ℝ≥0} (hτ0 : 0 ≤ τ) (hτT : τ ≤ (T : ℝ))
    (hAtt : ContinuousOn Att (Icc 0 τ)) (hM : ContinuousOn M (Icc 0 τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hAtt_nn : ∀ u ∈ Icc 0 τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc 0 τ, 0 ≤ ladderSearchingMass Att M θ u)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    infLadderX Att M ψ ψMax π η a ε h c θ n t τ =
      feynmanKacValue Att M ψ π η a ε h c θ T n t τ := by
  obtain ⟨Amax, _, hAmax⟩ := exists_nonneg_abs_bound hAtt
  obtain ⟨Mmax, hMmax, hM_bd⟩ := exists_nonneg_abs_bound hM
  obtain ⟨Smax, hSmax, hSmax_bd⟩ :=
    exists_nonneg_abs_bound (continuousOn_ladderSearchingMass hAtt hM)
  have hAtt_le : ∀ u ∈ Icc 0 τ, Att u ≤ Amax := fun u hu ↦ (le_abs_self _).trans (hAmax u hu)
  have hS_le : ∀ u ∈ Icc 0 τ, ladderSearchingMass Att M θ u ≤ Smax :=
    fun u hu ↦ (le_abs_self _).trans (hSmax_bd u hu)
  obtain ⟨hcont, hderiv⟩ := feynmanKacValue_cont_and_deriv hτ0 hτT hAtt hM hψ_nn hψ_le hη ha hc
    hAtt_nn hAtt_le hM_bd hS_nn hS_le
  exact (eq_infLadderX_of_ode ψMax π η a ε h c θ hτ0 hAtt hM hψ_nn ((hψ_nn 0).trans (hψ_le 0))
    hη ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le
    ⟨_, fun m _ hs ↦ feynmanKacValue_abs_le hτ0 hψ_nn hψ_le hη ha hAtt_nn hAtt_le hM_bd m hs⟩
    hcont (fun m ↦ feynmanKacValue_self Att M ψ π η a ε h c θ T m τ) hderiv n ht).symm

end FeynmanKac

end Papers.arxiv_2610_00902
