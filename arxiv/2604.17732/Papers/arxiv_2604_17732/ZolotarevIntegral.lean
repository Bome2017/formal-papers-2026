module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Papers.arxiv_2604_17732.TemperedStableLaw
public import Papers.arxiv_2604_17732.ZolotarevAngle

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Zolotarev's Integral Representation for Infinite-Variation Stable Densities

This module formalizes Nolan Theorem 3.3 / Zolotarev's integral representation for the continuous
density `leftStablePDFReal α 1` of the fully left-skewed $\alpha$-stable distribution in the
infinite-variation regime $\alpha \in [1, 2)$. The companion module
`Papers.arxiv_2604_17732.StableJointLaw` constructs the bivariate joint density
`stableJointPDFReal` and joint measure `stableJointMeasure` from this representation.

## Main declarations

- `leftStablePDFReal_one_eq_integral_zolotarev`: Zolotarev integral representation of
  `leftStablePDFReal 1 1 x` for all $x \in \mathbb{R}$.
- `leftStablePDFReal_eq_integral_zolotarev_of_pos`,
  `leftStablePDFReal_eq_integral_zolotarev_of_neg`: Zolotarev integral representations of
  `leftStablePDFReal α 1 x` for $\alpha \in (1, 2)$ and $x > 0$ or $x < 0$.

## Source correspondence

- `SimInfVar.tex`:
  - Section 2.1 (lines 116--122): `leftStablePDFReal_eq_integral_zolotarev_of_pos`,
    `leftStablePDFReal_eq_integral_zolotarev_of_neg`.
  - Section 2.2 (lines 258--261): `leftStablePDFReal_one_eq_integral_zolotarev`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate NNReal Topology Interval

/-! ### Fourier-Inversion Half-Line Reduction and Log-Polar Contour Helpers -/

section ContourInfrastructure
private def leftStableIntegrand (α x t : ℝ) : ℂ :=
  Complex.exp (-(t * x * Complex.I)) *
    Complex.exp (((leftStableS0Location α 1 * t : ℝ) : ℂ) * Complex.I +
      TauCeti.Probability.stableCharacteristicExponent α (-1) ((1 : ℝ≥0) * t))
private lemma leftStableIntegrand_neg (α x t : ℝ) :
    leftStableIntegrand α x (-t) = starRingEnd ℂ (leftStableIntegrand α x t) := by
  unfold leftStableIntegrand
  have h1 : -((-t : ℂ) * x * Complex.I) = starRingEnd ℂ (-(t * x * Complex.I)) := by
    apply Complex.ext <;> simp
  have h2 : ((leftStableS0Location α 1 * (-t) : ℝ) : ℂ) * Complex.I +
      TauCeti.Probability.stableCharacteristicExponent α (-1) ((1 : ℝ≥0) * (-t)) =
      starRingEnd ℂ (((leftStableS0Location α 1 * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent α (-1) ((1 : ℝ≥0) * t)) := by
    rw [mul_neg ((1 : ℝ≥0) : ℝ) t, TauCeti.Probability.stableCharacteristicExponent_neg]
    push_cast; rw [map_add, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]; ring
  rw [Complex.ofReal_neg, h1, h2, Complex.exp_conj, Complex.exp_conj, map_mul]
private lemma integrable_leftStableIntegrand {α : ℝ} (hα : α ∈ Ioo 0 2) (x : ℝ) :
    Integrable (leftStableIntegrand α x) := by
  have hcont : Continuous (leftStableIntegrand α x) := by
    refine (Continuous.cexp (by fun_prop)).mul ?_
    rw [show (fun t : ℝ ↦ Complex.exp (((leftStableS0Location α 1 * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent α (-1) ((1 : ℝ≥0) * t))) =
        charFun (TauCeti.Probability.stableMeasure α (-1) 1 (leftStableS0Location α 1)) by
      ext t; exact (TauCeti.Probability.charFun_stableMeasure ⟨hα.1, hα.2.le⟩ (by norm_num)
        1 (leftStableS0Location α 1) t).symm]
    exact MeasureTheory.continuous_charFun
      (μ := TauCeti.Probability.stableMeasure α (-1) 1 (leftStableS0Location α 1))
  refine (TauCeti.Probability.integrable_charFun_stableMeasure α (-1) one_pos
    (leftStableS0Location α 1)).mono hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [leftStableIntegrand, norm_mul, TauCeti.Probability.charFun_stableMeasure ⟨hα.1, hα.2.le⟩
    (by norm_num) 1 (leftStableS0Location α 1) t, Complex.norm_exp,
    show (-(t * x * Complex.I)).re = 0 by simp, Real.exp_zero, one_mul]
private lemma leftStablePDFReal_eq_one_div_pi_re_integral_exp {α : ℝ} (hα : α ∈ Ioo 0 2)
    (x : ℝ) :
    leftStablePDFReal α 1 x =
      (1 / Real.pi) * (∫ u : ℝ, (Real.exp u : ℂ) * leftStableIntegrand α x (Real.exp u)).re ∧
    Integrable (fun u : ℝ ↦ (Real.exp u : ℂ) * leftStableIntegrand α x (Real.exp u)) := by
  have hInt := integrable_leftStableIntegrand hα x
  have h_abs : ∫ t : ℝ, (leftStableIntegrand α x t).re =
      2 * ∫ t in Ioi (0 : ℝ), (leftStableIntegrand α x t).re := by
    rw [← integral_comp_abs (f := fun t : ℝ ↦ (leftStableIntegrand α x t).re)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, leftStableIntegrand_neg, Complex.conj_re])
  have hEq : leftStablePDFReal α 1 x =
      (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), leftStableIntegrand α x t).re := by
    rw [leftStablePDFReal_of_valid hα one_pos x, Real.toNNReal_one,
      TauCeti.Probability.stablePDFReal_eq ⟨hα.1, hα.2.le⟩ (by norm_num)
        1 (leftStableS0Location α 1) x]
    change (2 * Real.pi)⁻¹ * (∫ t : ℝ, leftStableIntegrand α x t).re = _
    rw [show (∫ t : ℝ, leftStableIntegrand α x t).re = ∫ t : ℝ, (leftStableIntegrand α x t).re by
          simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hInt).symm,
        show (∫ t in Ioi (0 : ℝ), leftStableIntegrand α x t).re =
          ∫ t in Ioi (0 : ℝ), (leftStableIntegrand α x t).re by
          simpa only [Complex.reCLM_apply] using
            (Complex.reCLM.integral_comp_comm hInt.integrableOn).symm, h_abs]
    field_simp [Real.pi_ne_zero]
  exact ⟨by rw [hEq, ← integral_comp_exp];
            exact congrArg (fun z : ℂ ↦ (1 / Real.pi) * z.re)
              (integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [Complex.real_smul])),
    ((integrable_comp_exp (fun t ↦ leftStableIntegrand α x t)).mpr hInt.integrableOn).congr
      (ae_of_all _ fun u ↦ by dsimp only; rw [Complex.real_smul])⟩
private lemma integral_comp_primitive {F G : ℂ → ℂ} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hF : ∀ w : ℂ, HasDerivAt F (G w) w) (hG : Continuous G)
    (hγ : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (uIcc a b)) :
    ∫ t in a..b, G (γ t) * γ' t = F (γ b) - F (γ a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) (fun t ht ↦ ?_)
    (((hG.comp_continuousOn fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt).mul
      hγ').intervalIntegrable)
  simpa only [Function.comp_apply, smul_eq_mul, mul_comm] using (hF (γ t)).scomp t (hγ t ht)
private lemma integral_curve_primitive {F G : ℂ → ℂ} {uCurve uCurve' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ w : ℂ, HasDerivAt F (G w) w) (hG : Continuous G)
    (hCurve : ∀ θ ∈ uIcc a b, HasDerivAt uCurve (uCurve' θ) θ)
    (hCurve' : ContinuousOn uCurve' (uIcc a b)) :
    ∫ θ in a..b, G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I) =
      F (uCurve b - Complex.I * b) - F (uCurve a - Complex.I * a) := by
  refine integral_comp_primitive hF hG (fun θ hθ ↦ ?_)
    ((Complex.continuous_ofReal.comp_continuousOn hCurve').sub continuousOn_const)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    convert (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I using 1
    · ext t; simp only [Complex.ofRealCLM_apply, mul_comm]
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hCurve θ hθ)).sub hd2
private lemma integral_horiz_primitive {F G : ℂ → ℂ} (hF : ∀ w : ℂ, HasDerivAt F (G w) w)
    (hG : Continuous G) (c a b : ℝ) :
    ∫ u in a..b, G (u - Complex.I * c) = F (b - Complex.I * c) - F (a - Complex.I * c) := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
    integral_comp_primitive (a := a) (b := b) hF hG (fun u _ ↦
      (Complex.ofRealCLM.hasDerivAt (x := u)).sub_const (Complex.I * (c : ℂ))) continuousOn_const
private lemma integral_vert_primitive {F G : ℂ → ℂ} (hF : ∀ w : ℂ, HasDerivAt F (G w) w)
    (hG : Continuous G) (u a b : ℝ) :
    ∫ θ in a..b, G (u - Complex.I * θ) * (-Complex.I) =
      F (u - Complex.I * b) - F (u - Complex.I * a) := by
  simpa only [Complex.ofReal_zero, zero_sub] using
    integral_curve_primitive (uCurve := fun _ ↦ u) (uCurve' := fun _ ↦ 0)
      hF hG (fun θ _ ↦ hasDerivAt_const θ u) continuousOn_const
private lemma abs_re_vertIntegral_le {G : ℂ → ℂ} {u₀ a b C : ℝ}
    (hC : ∀ θ ∈ uIoc a b, ‖G (u₀ - Complex.I * θ)‖ ≤ C) :
    |(∫ θ in a..b, G (u₀ - Complex.I * θ) * (-Complex.I)).re| ≤ C * |b - a| :=
  (Complex.abs_re_le_norm _).trans
    (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
      simpa [norm_mul, norm_neg, Complex.norm_I, mul_one] using hC θ hθ)
private lemma tendsto_vert_Bbot_zero {G : ℂ → ℂ} {uSeq θSeq : ℕ → ℝ} {Bbot : ℝ → ℝ} {a θ₀ : ℝ}
    (hu_top : Tendsto uSeq atTop atTop) (hθ_lim : Tendsto θSeq atTop (𝓝 θ₀))
    (hθ_lo : ∀ᶠ n : ℕ in atTop, a ≤ θSeq n) (hθ_le : ∀ᶠ n : ℕ in atTop, θSeq n ≤ 0)
    (hB_bot : ∀ᶠ (U : ℝ) in atTop, ∀ θ ∈ Icc a 0, ‖G (U - Complex.I * θ)‖ ≤ Bbot U)
    (hB_bot_lim : Tendsto Bbot atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ θ in (0 : ℝ)..(θSeq n), G (uSeq n - Complex.I * θ) * (-Complex.I)).re)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm'
    (((hu_top.eventually hB_bot).and (hθ_lo.and hθ_le)).mono fun n ⟨hbn, hlo, hle⟩ ↦ ?_)
    (by simpa only [zero_mul] using
      (hB_bot_lim.comp hu_top).mul ((hθ_lim.sub (tendsto_const_nhds (x := (0 : ℝ)))).abs))
  rw [Real.norm_eq_abs]; refine abs_re_vertIntegral_le fun θ hθ ↦ ?_
  rw [uIoc_of_ge hle] at hθ; exact hbn θ ⟨hlo.trans hθ.1.le, hθ.2⟩
private lemma tendsto_intervalIntegral_Ioo {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ℝ → ℝ} {a b : ℝ} {p q : ι → ℝ} (hf : IntegrableOn f (Ioo a b))
    (hord : ∀ᶠ i in l, a ≤ p i ∧ p i ≤ q i ∧ q i ≤ b)
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) :
    Tendsto (fun i ↦ ∫ θ in p i..q i, f θ) l (𝓝 (∫ θ in Ioo a b, f θ)) := by
  have hf_cc : IntegrableOn f (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hf
  rw [← integral_Icc_eq_integral_Ioo]
  refine (tendsto_integral_filter_of_dominated_convergence (fun θ ↦ ‖f θ‖)
    (.of_forall fun i ↦ hf_cc.1.indicator measurableSet_Ioc)
    (.of_forall fun i ↦ ae_of_all _ fun θ ↦ by
      by_cases hθ : θ ∈ Ioc (p i) (q i)
      · rw [indicator_of_mem hθ]
      · rw [indicator_of_notMem hθ, norm_zero]; exact norm_nonneg _)
    hf_cc.norm ?_).congr' (hord.mono fun i ⟨hpi, hpq, hqb⟩ ↦ ?_)
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hnull : volume (Icc a b \ Ioo a b) = 0 := measure_mono_null
      (fun θ ⟨h1, h2⟩ ↦ by
        simp only [mem_Ioo, not_and, not_lt] at h2
        rcases h1.1.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm h1.2 (h2 hlt)))
      (measure_union_null (measure_singleton a) (measure_singleton b))
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ hcc
    have hθ' : θ ∈ Ioo a b := by by_contra h; exact hθ ⟨hcc, h⟩
    refine tendsto_const_nhds.congr' (((hp.eventually (eventually_lt_nhds hθ'.1)).and
      (hq.eventually (eventually_gt_nhds hθ'.2))).mono fun i ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [indicator_of_mem (⟨h1, h2.le⟩ : θ ∈ Ioc (p i) (q i))]
  · dsimp only; rw [intervalIntegral.integral_of_le hpq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans (Icc_subset_Icc hpi hqb))]
private lemma tendsto_curve_integral_Ioo {G : ℂ → ℂ} {uCurve uCurve' f : ℝ → ℝ} {a b : ℝ}
    {θ₁ θ₂ : ℕ → ℝ} (hG : Differentiable ℂ G) (hint_f : IntegrableOn f (Ioo a b))
    (hCurve : ∀ θ ∈ Ioo a b, HasDerivAt uCurve (uCurve' θ) θ)
    (hCurve' : ContinuousOn uCurve' (Ioo a b))
    (hId : ∀ θ ∈ Ioo a b, (G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re = f θ)
    (hord : ∀ᶠ n : ℕ in atTop, a < θ₁ n ∧ θ₁ n ≤ θ₂ n ∧ θ₂ n < b)
    (hθ₁ : Tendsto θ₁ atTop (𝓝 a)) (hθ₂ : Tendsto θ₂ atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦
      (∫ θ in (θ₁ n)..(θ₂ n), G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re)
      atTop (𝓝 (∫ θ in Ioo a b, f θ)) := by
  refine (tendsto_intervalIntegral_Ioo hint_f
    (hord.mono fun _ ⟨h1, h12, h2⟩ ↦ ⟨h1.le, h12, h2.le⟩) hθ₁ hθ₂).congr'
    (hord.mono fun n ⟨h1n, h12n, h2n⟩ ↦ ?_)
  dsimp only
  have hsub : uIcc (θ₁ n) (θ₂ n) ⊆ Ioo a b := fun θ hθ ↦ by
    rw [uIcc_of_le h12n] at hθ; exact ⟨h1n.trans_le hθ.1, hθ.2.trans_lt h2n⟩
  have hint_i : IntervalIntegrable (fun θ : ℝ ↦
      G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)) volume (θ₁ n) (θ₂ n) :=
    ((hG.continuous.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn fun θ hθ ↦
      (hCurve θ (hsub hθ)).continuousAt.continuousWithinAt).sub
      (continuous_const.mul Complex.continuous_ofReal).continuousOn)).mul
      ((Complex.continuous_ofReal.comp_continuousOn (hCurve'.mono hsub)).sub
        continuousOn_const)).intervalIntegrable
  rw [show (∫ θ in (θ₁ n)..(θ₂ n), G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re =
        ∫ θ in (θ₁ n)..(θ₂ n), (G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re by
      simpa only [Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm hint_i).symm]
  exact intervalIntegral.integral_congr fun θ hθ ↦ (hId θ (hsub hθ)).symm
private lemma integrableOn_mul_exp_neg_mul {V : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn V (Ioo a b)) (hnn : ∀ θ ∈ Ioo a b, 0 ≤ V θ) :
    IntegrableOn (fun θ ↦ V θ * Real.exp (-c * V θ)) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  refine IntegrableOn.mono_set (Integrable.mono' (integrable_const (1 / c))
    ((hcont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hcont))).aestronglyMeasurable measurableSet_Ioo) ?_) subset_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hle : c * V θ ≤ Real.exp (c * V θ) := by linarith [Real.add_one_le_exp (c * V θ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn θ hθ) (Real.exp_pos _).le), neg_mul,
    Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]; nlinarith
private lemma exp_sub_I_mul_ofReal (u θ : ℝ) :
    Complex.exp ((u : ℂ) - Complex.I * θ) =
      (Real.exp u : ℂ) * ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) := by
  rw [show (u : ℂ) - Complex.I * θ = (u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
private lemma re_im_of_add_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a ∧ ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
private lemma exp_re_mul_saddle_dir (re im u' : ℝ) :
    (Complex.exp ((re : ℂ) + (im : ℂ) * Complex.I) * ((u' : ℂ) - Complex.I)).re =
      Real.exp re * (u' * Real.cos im + Real.sin im) := by
  rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]; ring
private lemma tendsto_Ioo_shrink {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) ∧
    Tendsto (fun n : ℕ ↦ b - 1 / ((n : ℝ) + 1)) atTop (𝓝 b) ∧
    ∀ᶠ n : ℕ in atTop, a < a + 1 / ((n : ℝ) + 1) ∧
      a + 1 / ((n : ℝ) + 1) ≤ b - 1 / ((n : ℝ) + 1) ∧ b - 1 / ((n : ℝ) + 1) < b := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨by simpa using tendsto_const_nhds.add hinv,
    by simpa using tendsto_const_nhds.sub hinv, ?_⟩
  filter_upwards [hinv.eventually (gt_mem_nhds (by linarith : 0 < (b - a) / 2))] with n hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma one_div_nat_add_one_le_pi_div_two (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ Real.pi / 2 :=
  ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
    ((le_div_iff₀ zero_lt_two).mpr (by linarith [Real.two_le_pi]))
private lemma tendsto_sin_pi_div_two_sub_div {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun θ : ℝ ↦ Real.sin (c * (Real.pi / 2 - θ)) / (c * (Real.pi / 2 - θ)))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have h0 : Tendsto (fun θ : ℝ ↦ Real.pi / 2 - θ) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Real.pi / 2)).sub (tendsto_id (α := ℝ))).mono_left
      (nhdsWithin_le_nhds (a := Real.pi / 2) (s := Iio (Real.pi / 2)))
  exact Real.tendsto_sin_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [mul_zero] using h0.const_mul c)
      (eventually_nhdsWithin_of_forall fun _ hθ ↦ mul_ne_zero hc (sub_ne_zero.mpr hθ.ne')))
private lemma curve_integral_box_re {G : ℂ → ℂ} {uCurve uCurve' : ℝ → ℝ} {a b θ₁ θ₂ : ℝ}
    (hG : Differentiable ℂ G)
    (hCurve : ∀ θ ∈ Ioo a b, HasDerivAt uCurve (uCurve' θ) θ)
    (hCurve' : ContinuousOn uCurve' (Ioo a b)) (hsub : uIcc θ₁ θ₂ ⊆ Ioo a b) :
    (∫ u in (uCurve θ₁)..(uCurve θ₂), G (u : ℂ)).re =
      (∫ θ in θ₁..θ₂, G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re -
      (∫ θ in (0 : ℝ)..θ₂, G (uCurve θ₂ - Complex.I * θ) * (-Complex.I)).re -
      (∫ θ in θ₁..0, G (uCurve θ₁ - Complex.I * θ) * (-Complex.I)).re := by
  obtain ⟨F, hF⟩ := hG.isExactOn_univ
  have hF' : ∀ w : ℂ, HasDerivAt F (G w) w := fun w ↦ hF w (mem_univ w)
  have h1 := integral_horiz_primitive hF' hG.continuous 0 (uCurve θ₁) (uCurve θ₂)
  have h2 := integral_vert_primitive hF' hG.continuous (uCurve θ₂) 0 θ₂
  have h3 := integral_curve_primitive hF' hG.continuous
    (fun θ hθ ↦ hCurve θ (hsub hθ)) (hCurve'.mono hsub)
  have h4 := integral_vert_primitive hF' hG.continuous (uCurve θ₁) θ₁ 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h1 h2 h4
  have hre := congrArg Complex.re (show (∫ u in (uCurve θ₁)..(uCurve θ₂), G (u : ℂ)) +
      (∫ θ in (0 : ℝ)..θ₂, G (uCurve θ₂ - Complex.I * θ) * (-Complex.I)) -
      (∫ θ in θ₁..θ₂, G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)) +
      (∫ θ in θ₁..0, G (uCurve θ₁ - Complex.I * θ) * (-Complex.I)) = 0 by
    rw [h1, h2, h3, h4]; ring)
  simp only [Complex.add_re, Complex.sub_re, Complex.zero_re] at hre; linarith
private lemma tendsto_shapeA_integral_re {G : ℂ → ℂ} {uCurve uCurve' f B Bbot : ℝ → ℝ}
    {a L : ℝ} (ha_lo : -Real.pi / 2 ≤ a) (ha_lt0 : a < 0) (hG : Differentiable ℂ G)
    (hRay : ∀ u : ℝ, (G ((u : ℂ) - Complex.I * (Real.pi / 2))).re = 0)
    (hint_G : Integrable (fun u : ℝ ↦ G u)) (hint_f : IntegrableOn f (Ioo a (Real.pi / 2)))
    (hCurve : ∀ θ ∈ Ioo a (Real.pi / 2), HasDerivAt uCurve (uCurve' θ) θ)
    (hCurve' : ContinuousOn uCurve' (Ioo a (Real.pi / 2)))
    (hId : ∀ θ ∈ Ioo a (Real.pi / 2),
      -(G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re = f θ)
    (hu₁ : Tendsto uCurve (𝓝[>] a) atTop) (hu₂ : Tendsto uCurve (𝓝[<] (Real.pi / 2)) (𝓝 L))
    (hB_vert : ∀ U : ℝ, ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), ‖G (U - Complex.I * θ)‖ ≤ B U)
    (hB_mono : ∀ M : ℝ, 0 ≤ M → ∀ U : ℝ, |U| ≤ M → B U ≤ B M)
    (hB_neg : Tendsto (fun R : ℝ ↦ B (-R)) atTop (𝓝 0))
    (hB_bot : ∀ᶠ (U : ℝ) in atTop, ∀ θ ∈ Icc a 0, ‖G (U - Complex.I * θ)‖ ≤ Bbot U)
    (hB_bot_lim : Tendsto Bbot atTop (𝓝 0)) :
    (∫ u : ℝ, G u).re = ∫ θ in Ioo a (Real.pi / 2), f θ := by
  obtain ⟨F, hF⟩ := hG.isExactOn_univ
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let θ₁ : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
  let θ₂ : ℕ → ℝ := fun n ↦ Real.pi / 2 - 1 / ((n : ℝ) + 1)
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨hθ₁_lim, hθ₂_lim, hord⟩ :=
    tendsto_Ioo_shrink (by linarith [Real.pi_pos] : a < Real.pi / 2)
  have hu₁_top : Tendsto (fun n : ℕ ↦ uCurve (θ₁ n)) atTop atTop :=
    hu₁.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ₁_lim
      (Eventually.of_forall fun _ ↦ lt_add_of_pos_right a (by positivity)))
  have hθ₂_lt : Tendsto θ₂ atTop (𝓝[<] (Real.pi / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ₂_lim
      (Eventually.of_forall fun _ ↦ sub_lt_self (Real.pi / 2) (by positivity))
  have hI_curve := (tendsto_curve_integral_Ioo hG hint_f.neg hCurve hCurve'
    (fun θ hθ ↦ by simp only [Pi.neg_apply]; rw [← hId θ hθ, neg_neg]) hord hθ₁_lim hθ₂_lim).neg
  simp only [Pi.neg_apply, integral_neg, neg_neg] at hI_curve
  have hI_left : Tendsto (fun n : ℕ ↦
      (∫ θ in (Real.pi / 2)..0, G (-R n - Complex.I * θ) * (-Complex.I)).re) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ ↦ B (-R n) * |0 - Real.pi / 2|) (fun n ↦ by
      rw [Real.norm_eq_abs, ← Complex.ofReal_neg]; refine abs_re_vertIntegral_le fun θ hθ ↦ ?_
      rw [uIoc_of_ge (by positivity)] at hθ
      exact hB_vert (-R n) θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
      (by simpa using (hB_neg.comp hR_top).mul_const |0 - Real.pi / 2|)
  have hI_right : Tendsto (fun n : ℕ ↦
      (∫ θ in (θ₂ n)..(Real.pi / 2), G (uCurve (θ₂ n) - Complex.I * θ) * (-Complex.I)).re)
      atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := Bornology.IsBounded.subset_closedBall
      (Metric.isBounded_range_of_tendsto (u := uCurve ∘ θ₂) (hu₂.comp hθ₂_lt)) 0
    have hM' : ∀ n : ℕ, |uCurve (θ₂ n)| ≤ M := fun n ↦ by
      simpa [Real.dist_eq] using hM (mem_range_self n)
    refine squeeze_zero_norm (a := fun n : ℕ ↦ B M * |Real.pi / 2 - θ₂ n|) (fun n ↦ ?_)
      (by simpa only [sub_self, abs_zero, mul_zero] using
        (((tendsto_const_nhds (x := Real.pi / 2)).sub hθ₂_lim).abs).const_mul (B M))
    rw [Real.norm_eq_abs]; refine abs_re_vertIntegral_le fun θ hθ ↦ ?_
    rw [uIoc_of_le (sub_le_self _ (by positivity))] at hθ
    refine (hB_vert (uCurve (θ₂ n)) θ ⟨?_, hθ.2⟩).trans
      (hB_mono M ((abs_nonneg _).trans (hM' 0)) _ (hM' n))
    have := one_div_nat_add_one_le_pi_div_two n
    have hθ1 : Real.pi / 2 - 1 / ((n : ℝ) + 1) < θ := hθ.1; linarith
  have hI_bottom := tendsto_vert_Bbot_zero hu₁_top hθ₁_lim
    (Eventually.of_forall fun _ ↦ (lt_add_of_pos_right a (by positivity)).le)
    ((hθ₁_lim.eventually (gt_mem_nhds ha_lt0)).mono fun _ h ↦ h.le) hB_bot hB_bot_lim
  have h_eq_ev : (fun n : ℕ ↦ (∫ u in (-R n)..(uCurve (θ₁ n)), G u).re) =ᶠ[atTop]
      (fun n : ℕ ↦
        -(∫ θ in (θ₁ n)..(θ₂ n), G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re -
        (∫ θ in (0 : ℝ)..(θ₁ n), G (uCurve (θ₁ n) - Complex.I * θ) * (-Complex.I)).re -
        (∫ θ in (θ₂ n)..(Real.pi / 2), G (uCurve (θ₂ n) - Complex.I * θ) * (-Complex.I)).re -
        (∫ θ in (Real.pi / 2)..0, G (-R n - Complex.I * θ) * (-Complex.I)).re) := by
    filter_upwards [hord] with n ⟨h1n, h12n, h2n⟩
    have hsub : uIcc (θ₁ n) (θ₂ n) ⊆ Ioo a (Real.pi / 2) := fun θ hθ ↦ by
      rw [uIcc_of_le h12n] at hθ; exact ⟨h1n.trans_le hθ.1, hθ.2.trans_lt h2n⟩
    have hF' : ∀ w : ℂ, HasDerivAt F (G w) w := fun w ↦ hF w (mem_univ w)
    have h1 := integral_horiz_primitive hF' hG.continuous 0 (-R n) (uCurve (θ₁ n))
    have h2 := integral_vert_primitive hF' hG.continuous (uCurve (θ₁ n)) 0 (θ₁ n)
    have h3 := integral_curve_primitive hF' hG.continuous
      (fun θ hθ ↦ hCurve θ (hsub hθ)) (hCurve'.mono hsub)
    have h4 := integral_vert_primitive hF' hG.continuous (uCurve (θ₂ n)) (θ₂ n) (Real.pi / 2)
    have h5 := integral_horiz_primitive hF' hG.continuous (Real.pi / 2) (uCurve (θ₂ n)) (-R n)
    have h6 := integral_vert_primitive hF' hG.continuous (-R n) (Real.pi / 2) 0
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat] at h1 h2 h4 h5 h6
    have h5re : (∫ u in (uCurve (θ₂ n))..(-R n), G (u - Complex.I * (Real.pi / 2))).re = 0 := by
      have hc := (Complex.reCLM.intervalIntegral_comp_comm
        ((hG.continuous.comp (Complex.continuous_ofReal.sub
          (continuous_const : Continuous fun _ : ℝ ↦ Complex.I * ((Real.pi : ℂ) / 2)))
        ).intervalIntegrable (μ := volume) (uCurve (θ₂ n)) (-R n))).symm
      dsimp only [Function.comp_apply, Pi.sub_apply, Complex.reCLM_apply] at hc
      rw [hc]; simp [hRay]
    have hre := congrArg Complex.re (show (∫ u in (-R n)..(uCurve (θ₁ n)), G (u : ℂ)) +
        (∫ θ in (0 : ℝ)..(θ₁ n), G (uCurve (θ₁ n) - Complex.I * θ) * (-Complex.I)) +
        (∫ θ in (θ₁ n)..(θ₂ n), G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)) +
        (∫ θ in (θ₂ n)..(Real.pi / 2), G (uCurve (θ₂ n) - Complex.I * θ) * (-Complex.I)) +
        (∫ u in (uCurve (θ₂ n))..(-R n), G (u - Complex.I * (Real.pi / 2))) +
        (∫ θ in (Real.pi / 2)..0, G (-R n - Complex.I * θ) * (-Complex.I)) = 0 by
      rw [h1, h2, h3, h4, h5, h6]; ring)
    simp only [Complex.add_re, Complex.zero_re, h5re, add_zero] at hre; linarith
  have hRHS := ((hI_curve.sub hI_bottom).sub hI_right).sub hI_left; rw [sub_zero, sub_zero] at hRHS
  rw [sub_zero] at hRHS
  exact tendsto_nhds_unique (((Complex.continuous_re.tendsto _).comp
    (intervalIntegral_tendsto_integral hint_G (tendsto_neg_atTop_atBot.comp hR_top)
      hu₁_top)).congr' h_eq_ev) hRHS
private lemma tendsto_shapeB_integral_re {G : ℂ → ℂ} {uCurve uCurve' f B Bbot : ℝ → ℝ}
    {b aBot : ℝ} (hb_gt : -Real.pi / 2 < b) (hb_lt0 : b < 0) (haBot_lt : aBot < b)
    (hG : Differentiable ℂ G)
    (hint_G : Integrable (fun u : ℝ ↦ G u)) (hint_f : IntegrableOn f (Ioo (-Real.pi / 2) b))
    (hCurve : ∀ θ ∈ Ioo (-Real.pi / 2) b, HasDerivAt uCurve (uCurve' θ) θ)
    (hCurve' : ContinuousOn uCurve' (Ioo (-Real.pi / 2) b))
    (hId : ∀ θ ∈ Ioo (-Real.pi / 2) b,
      (G (uCurve θ - Complex.I * θ) * (uCurve' θ - Complex.I)).re = f θ)
    (hu₁ : Tendsto uCurve (𝓝[>] (-Real.pi / 2)) atBot) (hu₂ : Tendsto uCurve (𝓝[<] b) atTop)
    (hB_vert : ∀ U : ℝ, ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), ‖G (U - Complex.I * θ)‖ ≤ B U)
    (hB_neg : Tendsto B atBot (𝓝 0))
    (hB_bot : ∀ᶠ (U : ℝ) in atTop, ∀ θ ∈ Icc aBot 0, ‖G (U - Complex.I * θ)‖ ≤ Bbot U)
    (hB_bot_lim : Tendsto Bbot atTop (𝓝 0)) :
    (∫ u : ℝ, G u).re = ∫ θ in Ioo (-Real.pi / 2) b, f θ := by
  let θ₁ : ℕ → ℝ := fun n ↦ -Real.pi / 2 + 1 / ((n : ℝ) + 1)
  let θ₂ : ℕ → ℝ := fun n ↦ b - 1 / ((n : ℝ) + 1)
  obtain ⟨hθ₁_lim, hθ₂_lim, hord⟩ := tendsto_Ioo_shrink hb_gt
  have hu₁_bot : Tendsto (fun n : ℕ ↦ uCurve (θ₁ n)) atTop atBot :=
    hu₁.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ₁_lim
      (Eventually.of_forall fun _ ↦ lt_add_of_pos_right (-Real.pi / 2) (by positivity)))
  have hu₂_top : Tendsto (fun n : ℕ ↦ uCurve (θ₂ n)) atTop atTop :=
    hu₂.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ₂_lim
      (Eventually.of_forall fun _ ↦ sub_lt_self b (by positivity)))
  have hI_right := tendsto_vert_Bbot_zero hu₂_top hθ₂_lim
    ((hθ₂_lim.eventually (lt_mem_nhds haBot_lt)).mono fun _ h ↦ h.le)
    (Eventually.of_forall fun _ ↦ (sub_lt_self b (by positivity)).le.trans hb_lt0.le)
    hB_bot hB_bot_lim
  have hI_left : Tendsto (fun n : ℕ ↦
      (∫ θ in (θ₁ n)..0, G (uCurve (θ₁ n) - Complex.I * θ) * (-Complex.I)).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ B (uCurve (θ₁ n)) * |0 - θ₁ n|) (fun n ↦ ?_)
      (by simpa only [zero_mul] using (show Tendsto (fun n : ℕ ↦
        B (uCurve (θ₁ n)) * |0 - θ₁ n|) atTop (𝓝 (0 * |0 - (-Real.pi / 2)|)) from
        (hB_neg.comp hu₁_bot).mul (((tendsto_const_nhds (x := (0 : ℝ))).sub hθ₁_lim).abs)))
    rw [Real.norm_eq_abs]; refine abs_re_vertIntegral_le fun θ hθ ↦ ?_
    have hθ₁_le : θ₁ n ≤ 0 := by
      have := one_div_nat_add_one_le_pi_div_two n; dsimp only [θ₁]; linarith
    rw [uIoc_of_le hθ₁_le] at hθ
    exact hB_vert (uCurve (θ₁ n)) θ
      ⟨(lt_add_of_pos_right (-Real.pi / 2) (by positivity)).le.trans hθ.1.le,
        hθ.2.trans Real.pi_div_two_pos.le⟩
  have hRHS := ((tendsto_curve_integral_Ioo hG hint_f hCurve hCurve' hId hord
    hθ₁_lim hθ₂_lim).sub hI_right).sub hI_left; rw [sub_zero, sub_zero] at hRHS
  refine tendsto_nhds_unique (((Complex.continuous_re.tendsto _).comp
    (intervalIntegral_tendsto_integral hint_G hu₁_bot hu₂_top)).congr'
    (hord.mono fun n ⟨h1n, h12n, h2n⟩ ↦
      curve_integral_box_re hG hCurve hCurve' fun θ hθ ↦ ?_)) hRHS
  rw [uIcc_of_le h12n] at hθ; exact ⟨h1n.trans_le hθ.1, hθ.2.trans_lt h2n⟩
private lemma tendsto_exp_add_exp_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.exp (u - c * Real.exp u)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine (Real.tendsto_exp_atTop.atTop_mul_neg (neg_lt_zero.mpr hc)
    (by simpa only [zero_sub] using h1.sub (tendsto_const_nhds (x := c)))).congr fun u ↦ ?_
  rw [show Real.exp u * (u * Real.exp (-u) - c) =
    u * (Real.exp u * Real.exp (-u)) - c * Real.exp u by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end ContourInfrastructure

/-! ### Zolotarev Integral Representation at $\alpha = 1$ -/

section ZolotarevAlphaOne
private def expArg1 (x : ℝ) (w : ℂ) : ℂ :=
  w - (x : ℂ) * Complex.I * Complex.exp w - Complex.exp w +
    ((2 / Real.pi : ℝ) : ℂ) * Complex.I * w * Complex.exp w
private def entireIntegrand1 (x : ℝ) (w : ℂ) : ℂ := Complex.exp (expArg1 x w)
private lemma entireIntegrand1_ofReal (x u : ℝ) :
    entireIntegrand1 x u = (Real.exp u : ℂ) * leftStableIntegrand 1 x (Real.exp u) := by
  rw [entireIntegrand1, expArg1, leftStableIntegrand,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one (-1) (1 : ℝ≥0)
      (leftStableS0Location 1 1) (Real.exp u),
    ← Real.toNNReal_one, stableS1Location_leftStableS0Location one_pos, Real.toNNReal_one,
    NNReal.coe_one, one_mul, abs_of_pos (Real.exp_pos u), Real.log_exp,
    show (Real.exp u : ℂ) = Complex.exp (u : ℂ) from Complex.ofReal_exp u,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring
private lemma expArg1_re_im (x u θ : ℝ) :
    (expArg1 x ((u : ℂ) - Complex.I * θ)).re =
      u + Real.exp u * ((2 / Real.pi * θ - 1) * Real.cos θ +
        (2 / Real.pi * u - x) * Real.sin θ) ∧
    (expArg1 x ((u : ℂ) - Complex.I * θ)).im =
      -θ + Real.exp u * ((2 / Real.pi * u - x) * Real.cos θ +
        (1 - (2 / Real.pi) * θ) * Real.sin θ) := by
  have heq : expArg1 x ((u : ℂ) - Complex.I * θ) =
      ((u + Real.exp u * ((2 / Real.pi * θ - 1) * Real.cos θ +
        (2 / Real.pi * u - x) * Real.sin θ) : ℝ) : ℂ) +
      ((-θ + Real.exp u * ((2 / Real.pi * u - x) * Real.cos θ +
        (1 - (2 / Real.pi) * θ) * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [expArg1, exp_sub_I_mul_ofReal]; push_cast; ring_nf
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
    rw [hI3, Complex.I_sq]; ring
  rw [heq]; exact re_im_of_add_mul_I _ _
private lemma entireIntegrand1_horiz_pi_div_two_re (x u : ℝ) :
    (entireIntegrand1 x ((u : ℂ) - Complex.I * (Real.pi / 2))).re = 0 := by
  rw [entireIntegrand1, Complex.exp_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    (expArg1_re_im x u (Real.pi / 2)).2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have him : -(Real.pi / 2) + Real.exp u * ((2 / Real.pi * u - x) * 0 +
      (1 - 2 / Real.pi * (Real.pi / 2)) * 1) = -(Real.pi / 2) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [him, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
private def saddleCurve1 (x θ : ℝ) : ℝ :=
  (Real.pi / 2) * x + (θ - Real.pi / 2) * Real.tan θ
private def saddleCurve1Deriv (θ : ℝ) : ℝ :=
  Real.tan θ + (θ - Real.pi / 2) / Real.cos θ ^ 2
private lemma hasDerivAt_saddleCurve1 (x : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (saddleCurve1 x) (saddleCurve1Deriv θ) θ := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  exact ((hasDerivAt_const θ ((Real.pi / 2) * x)).add
    (((hasDerivAt_id' θ).sub_const (Real.pi / 2)).mul (Real.hasDerivAt_tan hcos))).congr_deriv
    (by unfold saddleCurve1Deriv; ring)
private lemma continuousOn_saddleCurve1Deriv :
    ContinuousOn saddleCurve1Deriv (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  (Real.continuousOn_tan.mono fun _ (hθ : _ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne').add
    ((continuous_id.sub continuous_const).continuousOn.div
      ((Real.continuous_cos.pow 2).continuousOn) fun _ hθ ↦
        pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne')
private lemma saddleCurve1_integrand_re (x : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    -(entireIntegrand1 x (saddleCurve1 x θ - Complex.I * θ) *
      (saddleCurve1Deriv θ - Complex.I)).re =
      (Real.pi / 2) * Real.exp (Real.pi * x / 2) * zolotarevV1 θ *
        Real.exp (-Real.exp (Real.pi * x / 2) * zolotarevV1 θ) := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  have hlin : 2 / Real.pi * saddleCurve1 x θ - x = -(1 - 2 / Real.pi * θ) * Real.tan θ := by
    rw [saddleCurve1]; field_simp [Real.pi_ne_zero]; ring
  set E := Real.exp (Real.pi * x / 2) * zolotarevV1 θ
  have him : (expArg1 x (saddleCurve1 x θ - Complex.I * θ)).im = -θ := by
    rw [(expArg1_re_im x (saddleCurve1 x θ) θ).2, hlin, Real.tan_eq_sin_div_cos]
    field_simp [hcos]; ring
  have hre : (expArg1 x (saddleCurve1 x θ - Complex.I * θ)).re = saddleCurve1 x θ - E := by
    dsimp only [E]
    rw [(expArg1_re_im x (saddleCurve1 x θ) θ).1, hlin, zolotarevV1_of_ne_pi_div_two hθ.2.ne,
      saddleCurve1, Real.tan_eq_sin_div_cos,
      show Real.pi / 2 * x + (θ - Real.pi / 2) * (Real.sin θ / Real.cos θ) =
        Real.pi * x / 2 + (θ - Real.pi / 2) * (Real.sin θ / Real.cos θ) by ring, Real.exp_add,
      show (2 / Real.pi * θ - 1) * Real.cos θ +
          -(1 - 2 / Real.pi * θ) * (Real.sin θ / Real.cos θ) * Real.sin θ =
        -(1 - 2 / Real.pi * θ) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) / Real.cos θ by
          field_simp [hcos]; ring, Real.sin_sq_add_cos_sq]; ring
  rw [entireIntegrand1, show expArg1 x (saddleCurve1 x θ - Complex.I * θ) =
      ((saddleCurve1 x θ - E : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [hre, him],
    exp_re_mul_saddle_dir, Real.cos_neg, Real.sin_neg,
    show saddleCurve1 x θ - E = saddleCurve1 x θ + (-E) by ring, Real.exp_add]
  dsimp only [E]
  rw [zolotarevV1_of_ne_pi_div_two hθ.2.ne, saddleCurve1, saddleCurve1Deriv,
    Real.tan_eq_sin_div_cos,
    show Real.pi / 2 * x + (θ - Real.pi / 2) * (Real.sin θ / Real.cos θ) =
      Real.pi * x / 2 + (θ - Real.pi / 2) * (Real.sin θ / Real.cos θ) by ring, Real.exp_add]
  field_simp [Real.pi_ne_zero, hcos]; ring
private lemma tendsto_saddleCurve1_atTop_nhdsGT (x : ℝ) :
    Tendsto (saddleCurve1 x) (𝓝[>] (-Real.pi / 2)) atTop := by
  have hcos_gt : Tendsto Real.cos (𝓝[>] (-Real.pi / 2)) (𝓝[>] 0) := by
    simpa [neg_div] using Real.tendsto_cos_neg_pi_div_two
  have hsin_lt : Tendsto Real.sin (𝓝[>] (-Real.pi / 2)) (𝓝 (-1)) := by
    simpa [neg_div] using
      (Real.continuous_sin.tendsto (-Real.pi / 2)).mono_left
        (nhdsWithin_le_nhds (a := -Real.pi / 2) (s := Ioi (-Real.pi / 2)))
  have hsub_lt : Tendsto (fun θ : ℝ ↦ θ - Real.pi / 2) (𝓝[>] (-Real.pi / 2)) (𝓝 (-Real.pi)) := by
    simpa [show -Real.pi / 2 - Real.pi / 2 = -Real.pi by ring] using
      ((tendsto_id (α := ℝ)).sub_const (Real.pi / 2)).mono_left
        (nhdsWithin_le_nhds (a := -Real.pi / 2) (s := Ioi (-Real.pi / 2)))
  refine (tendsto_atTop_add_const_left (𝓝[>] (-Real.pi / 2)) ((Real.pi / 2) * x)
    ((hcos_gt.inv_tendsto_nhdsGT_zero.atTop_mul_pos Real.pi_pos
      (by simpa using hsub_lt.mul hsin_lt)).congr fun _ ↦ mul_comm _ _)).congr fun θ ↦ ?_
  rw [saddleCurve1, Real.tan_eq_sin_div_cos]; simp only [Pi.inv_apply]; ring
private lemma tendsto_saddleCurve1_nhdsLT (x : ℝ) :
    Tendsto (saddleCurve1 x) (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) * x - 1)) := by
  have h0 : Tendsto (fun θ : ℝ ↦ Real.pi / 2 - θ) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := Real.pi / 2)).sub (tendsto_id (α := ℝ))).mono_left
      (nhdsWithin_le_nhds (a := Real.pi / 2) (s := Iio (Real.pi / 2)))
  have hcos_lim : Tendsto (fun θ : ℝ ↦ Real.cos (Real.pi / 2 - θ)) (𝓝[<] (Real.pi / 2)) (𝓝 1) :=
    by simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h0
  have hsin_div : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa only [one_mul] using tendsto_sin_pi_div_two_sub_div one_ne_zero
  refine (by simpa only [sub_eq_add_neg, inv_one, mul_one] using
      ((tendsto_const_nhds (x := (Real.pi / 2) * x)).add
        (hcos_lim.neg.mul (hsin_div.inv₀ one_ne_zero))) :
    Tendsto (fun θ : ℝ ↦ (Real.pi / 2) * x +
      -Real.cos (Real.pi / 2 - θ) * (Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))⁻¹)
      (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) * x - 1))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_self Real.pi_div_two_pos)] with θ hθ
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  rw [saddleCurve1, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, inv_div]; field_simp [hcos_ne]; ring
private lemma norm_entireIntegrand1_vert_le (x U : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    ‖entireIntegrand1 x (U - Complex.I * θ)‖ ≤
      Real.exp (U + Real.exp U * (2 + 2 / Real.pi * |U| + |x|)) := by
  rw [entireIntegrand1, Complex.norm_exp, (expArg1_re_im x U θ).1]; refine Real.exp_le_exp.mpr ?_
  have hθ_abs : |θ| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have h1 : |(2 / Real.pi * θ - 1) * Real.cos θ| ≤ 2 := by
    have h2 : |2 / Real.pi * θ - 1| ≤ 2 := by
      calc |2 / Real.pi * θ - 1| ≤ 2 / Real.pi * |θ| + 1 :=
            (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (by positivity), abs_one])
        _ ≤ 2 / Real.pi * (Real.pi / 2) + 1 := by gcongr
        _ = 2 := by field_simp [Real.pi_ne_zero]; ring
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one θ, abs_nonneg (2 / Real.pi * θ - 1)]
  have h2 : |(2 / Real.pi * U - x) * Real.sin θ| ≤ 2 / Real.pi * |U| + |x| := by
    rw [abs_mul]; exact (mul_le_mul ((abs_sub _ _).trans
      (by rw [abs_mul, abs_of_pos (by positivity)])) (Real.abs_sin_le_one θ)
      (abs_nonneg _) (by positivity)).trans (by simp)
  have hbr := (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add h1 h2))
  nlinarith [Real.exp_pos U]
private lemma norm_entireIntegrand1_bottom_le (x U : ℝ) (hU : 1 ≤ 2 / Real.pi * U - x)
    {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) 0) :
    ‖entireIntegrand1 x (U - Complex.I * θ)‖ ≤ Real.exp (U - (1 / 2) * Real.exp U) := by
  rw [entireIntegrand1, Complex.norm_exp, (expArg1_re_im x U θ).1]; refine Real.exp_le_exp.mpr ?_
  have hsin_nonpos : Real.sin θ ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hθ.2)
      (by linarith [hθ.1, Real.pi_pos]); linarith [Real.sin_neg θ]
  have h2θ : 2 / Real.pi * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ.2
  have ht1 : (2 / Real.pi * θ - 1) * Real.cos θ ≤ 0 := by
    rcases hθ.1.eq_or_lt with rfl | hlo
    · simp [neg_div]
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ.2.trans_lt Real.pi_div_two_pos⟩).le
  have ht2 : (2 / Real.pi * U - x) * Real.sin θ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hsin_nonpos
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hbr : (2 / Real.pi * θ - 1) * Real.cos θ +
      (2 / Real.pi * U - x) * Real.sin θ ≤ -(1 / 2) := by
    rcases le_total (-Real.pi / 4) θ with hmid | hmid
    · have hcos4 : 1 / 2 ≤ Real.cos (-Real.pi / 4) := by
        rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]; linarith
      have hmono : Real.cos (-Real.pi / 4) ≤ Real.cos θ := by
        rw [neg_div, Real.cos_neg, ← Real.cos_neg θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hθ.2)
          (by linarith [Real.pi_pos]) (by linarith)
      nlinarith
    · have hsin4 : Real.sin (-Real.pi / 4) ≤ -(1 / 2) := by
        rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]; linarith
      have hmono : Real.sin θ ≤ Real.sin (-Real.pi / 4) := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hθ.1]) (by linarith [Real.pi_pos]) hmid; linarith
      nlinarith
  nlinarith [Real.exp_pos U]

/-- Zolotarev's integral representation of the fully left-skewed $1$-stable density
`leftStablePDFReal 1 1 x` for all $x \in \mathbb{R}$. -/
theorem leftStablePDFReal_one_eq_integral_zolotarev (x : ℝ) :
    leftStablePDFReal 1 1 x =
      (1 / 2) * Real.exp (Real.pi * x / 2) *
        ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2),
          zolotarevV1 θ * Real.exp (-Real.exp (Real.pi * x / 2) * zolotarevV1 θ) := by
  obtain ⟨hpdf, hint_exp⟩ :=
    leftStablePDFReal_eq_one_div_pi_re_integral_exp ⟨zero_lt_one, by norm_num⟩ x
  have hint_V := (integrableOn_mul_exp_neg_mul (Real.exp_pos (Real.pi * x / 2))
    (continuousOn_zolotarevV1.mono Ioo_subset_Ioc_self)
    (fun θ hθ ↦ zolotarevV1_nonneg (Ioo_subset_Icc_self hθ))).const_mul
    ((Real.pi / 2) * Real.exp (Real.pi * x / 2))
  have hB_neg : Tendsto (fun R : ℝ ↦
      Real.exp (-R + Real.exp (-R) * (2 + 2 / Real.pi * |-R| + |x|))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hRe : Tendsto (fun R : ℝ ↦ R * Real.exp (-R)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine (Filter.tendsto_atBot_add_const_right atTop 0 (tendsto_neg_atTop_atBot.atBot_add
      (by simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
        (2 + |x|)).add (hRe.const_mul (2 / Real.pi))))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; rw [abs_neg, abs_of_nonneg hR]; ring
  have h_int_eq := tendsto_shapeA_integral_re le_rfl (by linarith [Real.pi_pos])
    (by unfold entireIntegrand1 expArg1; fun_prop) (entireIntegrand1_horiz_pi_div_two_re x)
    (hint_exp.congr (ae_of_all _ fun u ↦ (entireIntegrand1_ofReal x u).symm)) hint_V
    (fun _ hθ ↦ hasDerivAt_saddleCurve1 x hθ) continuousOn_saddleCurve1Deriv
    (fun _ hθ ↦ by rw [← mul_assoc]; exact saddleCurve1_integrand_re x hθ)
    (tendsto_saddleCurve1_atTop_nhdsGT x) (tendsto_saddleCurve1_nhdsLT x)
    (fun U _ hθ ↦ norm_entireIntegrand1_vert_le x U hθ)
    (fun M _ U hU ↦ Real.exp_le_exp.mpr <| by
      have hU' : U ≤ M := (le_abs_self _).trans hU
      have hlin : 2 + 2 / Real.pi * |U| + |x| ≤ 2 + 2 / Real.pi * |M| + |x| := by
        have := hU.trans (le_abs_self M); gcongr
      exact add_le_add hU' (mul_le_mul (Real.exp_le_exp.mpr hU') hlin (by positivity)
        (Real.exp_pos M).le))
    hB_neg (((tendsto_atTop_add_const_right atTop (-x) ((tendsto_id (α := ℝ)).const_mul_atTop
      (by positivity : (0 : ℝ) < 2 / Real.pi))).eventually_ge_atTop 1).mono fun U hU _ hθ ↦
      norm_entireIntegrand1_bottom_le x U hU hθ)
    (tendsto_exp_add_exp_atTop_zero (by norm_num))
  rw [hpdf, congrArg Complex.re
    (integral_congr_ae (ae_of_all _ fun u ↦ (entireIntegrand1_ofReal x u).symm)),
    h_int_eq, integral_const_mul]; field_simp [Real.pi_ne_zero]

end ZolotarevAlphaOne

/-! ### Zolotarev Integral Representation for $\alpha \in (1, 2)$ -/

section ZolotarevAlphaGtOne
private def expArgGtOne (α x : ℝ) (w : ℂ) : ℂ :=
  w - (x : ℂ) * Complex.I * Complex.exp w -
    Complex.exp ((α : ℂ) * w) * (1 + Complex.I * Real.tan (Real.pi * α / 2))
private def entireIntegrandGtOne (α x : ℝ) (w : ℂ) : ℂ := Complex.exp (expArgGtOne α x w)
private lemma mul_zolotarevTheta0_eq' {α : ℝ} (hα : α ≠ 0) :
    α * zolotarevTheta0 α = Real.pi - Real.pi * α / 2 := by
  rw [zolotarevTheta0_def]; field_simp [hα]
private lemma cos_mul_zolotarevTheta0_pos' {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < Real.cos (α * zolotarevTheta0 α) := by
  refine Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans
    (mul_pos (zero_lt_one.trans hα.1) (zolotarevTheta0_pos hα)), ?_⟩
  rw [mul_zolotarevTheta0_eq' (zero_lt_one.trans hα.1).ne']
  have : Real.pi < Real.pi * α := lt_mul_of_one_lt_right Real.pi_pos hα.1; linarith
private lemma entireIntegrandGtOne_ofReal {α : ℝ} (hα : α ∈ Ioo 1 2) (x u : ℝ) :
    entireIntegrandGtOne α x u = (Real.exp u : ℂ) * leftStableIntegrand α x (Real.exp u) := by
  rw [entireIntegrandGtOne, expArgGtOne, leftStableIntegrand,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα.1.ne'
      (zero_lt_one.trans hα.1).ne' (-1) (1 : ℝ≥0) (leftStableS0Location α 1) (Real.exp u),
    ← Real.toNNReal_one, stableS1Location_leftStableS0Location one_pos, Real.toNNReal_one,
    NNReal.coe_one, one_mul, abs_of_pos (Real.exp_pos u), Real.sign_of_pos (Real.exp_pos u),
    ← Real.exp_mul, mul_comm u α,
    show (Real.exp u : ℂ) = Complex.exp (u : ℂ) from Complex.ofReal_exp u,
    ← Complex.exp_add, ← Complex.exp_add,
    show Complex.exp ((α : ℂ) * (u : ℂ)) = (Real.exp (α * u) : ℂ) by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp] ]
  congr 1; simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_zero, Complex.ofReal_one]; ring
private lemma expArgGtOne_re_im {α : ℝ} (hα : α ∈ Ioo 1 2) (x u θ : ℝ) :
    (expArgGtOne α x ((u : ℂ) - Complex.I * θ)).re =
      u - x * Real.exp u * Real.sin θ -
        (Real.exp (α * u) / Real.cos (α * zolotarevTheta0 α)) *
          Real.cos (α * (θ + zolotarevTheta0 α)) ∧
    (expArgGtOne α x ((u : ℂ) - Complex.I * θ)).im =
      -θ - x * Real.exp u * Real.cos θ +
        (Real.exp (α * u) / Real.cos (α * zolotarevTheta0 α)) *
          Real.sin (α * (θ + zolotarevTheta0 α)) := by
  set θ₀ := zolotarevTheta0 α
  have hcos0 : Real.cos (α * θ₀) ≠ 0 := (cos_mul_zolotarevTheta0_pos' hα).ne'
  have htan : Real.tan (Real.pi * α / 2) = -(Real.sin (α * θ₀) / Real.cos (α * θ₀)) := by
    rw [show Real.pi * α / 2 = Real.pi - α * θ₀ by
      rw [mul_zolotarevTheta0_eq' (zero_lt_one.trans hα.1).ne']; ring,
      Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  rw [show expArgGtOne α x ((u : ℂ) - Complex.I * θ) =
      ((u - x * Real.exp u * Real.sin θ -
        (Real.exp (α * u) / Real.cos (α * θ₀)) * Real.cos (α * (θ + θ₀)) : ℝ) : ℂ) +
      ((-θ - x * Real.exp u * Real.cos θ +
        (Real.exp (α * u) / Real.cos (α * θ₀)) * Real.sin (α * (θ + θ₀)) : ℝ) : ℂ) *
        Complex.I by
    rw [expArgGtOne, show (α : ℂ) * ((u : ℂ) - Complex.I * θ) =
        ((α * u : ℝ) : ℂ) - Complex.I * ((α * θ : ℝ) : ℂ) by push_cast; ring,
      exp_sub_I_mul_ofReal, exp_sub_I_mul_ofReal, htan, mul_add α θ θ₀,
      Real.cos_add, Real.sin_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm]
    apply Complex.ext <;>
      (simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, one_mul]
       field_simp [hcos0]; ring)]
  exact re_im_of_add_mul_I _ _
private lemma entireIntegrandGtOne_horiz_pi_div_two_re {α : ℝ} (hα : α ∈ Ioo 1 2) (x u : ℝ) :
    (entireIntegrandGtOne α x ((u : ℂ) - Complex.I * (Real.pi / 2))).re = 0 := by
  rw [entireIntegrandGtOne, Complex.exp_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    (expArgGtOne_re_im hα x u (Real.pi / 2)).2, Real.cos_pi_div_two,
    show α * (Real.pi / 2 + zolotarevTheta0 α) = Real.pi by
      rw [mul_add, mul_zolotarevTheta0_eq' (zero_lt_one.trans hα.1).ne']; ring, Real.sin_pi]
  simp [Real.cos_pi_div_two]
private def saddleCurveGtOne (α x θ : ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (|x| * Real.cos (α * zolotarevTheta0 α) * Real.cos θ /
    |Real.sin (α * (θ + zolotarevTheta0 α))|)
private def saddleCurveGtOneDeriv (α θ : ℝ) : ℝ :=
  -(1 / (α - 1)) * (Real.tan θ +
    α * Real.cos (α * (θ + zolotarevTheta0 α)) / Real.sin (α * (θ + zolotarevTheta0 α)))
private lemma hasDerivAt_saddleCurveGtOne {α x θ : ℝ} (hα : α ∈ Ioo 1 2) (hx : x ≠ 0)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : Real.sin (α * (θ + zolotarevTheta0 α)) ≠ 0) :
    HasDerivAt (saddleCurveGtOne α x) (saddleCurveGtOneDeriv α θ) θ := by
  set θ₀ := zolotarevTheta0 α; set K := |x| * Real.cos (α * θ₀)
  have hK : 0 < K := mul_pos (abs_pos.mpr hx) (cos_mul_zolotarevTheta0_pos' hα)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  let s : ℝ := if 0 < Real.sin (α * (θ + θ₀)) then 1 else -1
  have hs_abs : |Real.sin (α * (θ + θ₀))| = s * Real.sin (α * (θ + θ₀)) := by
    dsimp only [s]; split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hsin)]
  have hs_pos : 0 < s * Real.sin (α * (θ + θ₀)) := by rw [← hs_abs]; exact abs_pos.mpr hsin
  have hlog_d := (((Real.hasDerivAt_cos θ).const_mul K).div
    ((by simpa using ((hasDerivAt_id' θ).add_const θ₀).const_mul α :
      HasDerivAt (fun t : ℝ ↦ α * (t + θ₀)) α θ).sin.const_mul s) hs_pos.ne' |>.log
    (div_pos (mul_pos hK hcos) hs_pos).ne').const_mul (1 / (α - 1))
  have hev : (fun t : ℝ ↦ (1 / (α - 1)) * Real.log (K * Real.cos t /
      (s * Real.sin (α * (t + θ₀))))) =ᶠ[𝓝 θ] saddleCurveGtOne α x := by
    have hcont : Continuous fun t : ℝ ↦ s * Real.sin (α * (t + θ₀)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add
        continuous_const)))
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs_pos)] with t ht
    rw [mem_preimage, mem_Ioi] at ht
    have hst : |Real.sin (α * (t + θ₀))| = s * Real.sin (α * (t + θ₀)) := by
      dsimp only [s] at ht ⊢; split_ifs at ht ⊢
      · rw [one_mul] at ht ⊢; exact abs_of_pos ht
      · rw [neg_one_mul] at ht ⊢; exact abs_of_neg (neg_pos.mp ht)
    simp only [saddleCurveGtOne, θ₀, K, hst]
  refine (hlog_d.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hs0 : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have hc0 : Real.cos (α * zolotarevTheta0 α) ≠ 0 := (cos_mul_zolotarevTheta0_pos' hα).ne'
  unfold saddleCurveGtOneDeriv; simp only [Pi.div_def]; dsimp only [θ₀, K]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [(sub_pos.mpr hα.1).ne', hc0, hK.ne', hcos.ne', hs0, hsin]
  rw [sub_div, neg_div, mul_div_cancel_right₀ _ hsin]; ring
private lemma continuousOn_saddleCurveGtOneDeriv {α : ℝ} {a b : ℝ}
    (hab : Ioo a b ⊆ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin : ∀ θ ∈ Ioo a b, Real.sin (α * (θ + zolotarevTheta0 α)) ≠ 0) :
    ContinuousOn (saddleCurveGtOneDeriv α) (Ioo a b) :=
  continuousOn_const.mul ((Real.continuousOn_tan.mono fun _ hθ ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hab hθ).1], (hab hθ).2⟩).ne').add
    ((continuousOn_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const))).continuousOn).div
      (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.add continuous_const))).continuousOn hsin))
private lemma saddleCurveGtOne_integrand_re {α x θ : ℝ} (hα : α ∈ Ioo 1 2) (hx : x ≠ 0)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hsin_sgn : 0 < x * Real.sin (α * (θ + zolotarevTheta0 α))) :
    -(entireIntegrandGtOne α x (saddleCurveGtOne α x θ - Complex.I * θ) *
      (saddleCurveGtOneDeriv α θ - Complex.I)).re =
      (if 0 < x then 1 else -1) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) * zolotarevV α θ *
        Real.exp (-|x| ^ (α / (α - 1)) * zolotarevV α θ) := by
  set θ₀ := zolotarevTheta0 α; set A := (α - 1) * θ + α * θ₀
  set C := α * (θ + θ₀); set u := saddleCurveGtOne α x θ
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hcos0 : 0 < Real.cos (α * zolotarevTheta0 α) := cos_mul_zolotarevTheta0_pos' hα
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hsinC : Real.sin C ≠ 0 := fun h ↦ by simp [C, h] at hsin_sgn
  have hratio_pos : 0 < |x| * Real.cos (α * θ₀) * Real.cos θ / |Real.sin C| :=
    div_pos (mul_pos (mul_pos (abs_pos.mpr hx) hcos0) hcosθ) (abs_pos.mpr hsinC)
  have hratio_eq : |x| / |Real.sin C| = x / Real.sin C := by
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · rw [abs_of_neg hxn, abs_of_neg (by nlinarith : Real.sin C < 0), neg_div_neg_eq]
    · rw [abs_of_pos hxp, abs_of_pos (by nlinarith : 0 < Real.sin C)]
  have hexp_a1 : Real.exp ((α - 1) * u) = x * Real.cos (α * θ₀) * Real.cos θ / Real.sin C := by
    rw [show (α - 1) * u = Real.log (|x| * Real.cos (α * θ₀) * Real.cos θ / |Real.sin C|) by
          dsimp only [u, saddleCurveGtOne, θ₀, C]; field_simp [hα1.ne'],
        Real.exp_log hratio_pos, show |x| * Real.cos (α * θ₀) * Real.cos θ / |Real.sin C| =
          (|x| / |Real.sin C|) * Real.cos (α * θ₀) * Real.cos θ by ring, hratio_eq]; ring
  have hexp_au : Real.exp (α * u) = Real.exp u * Real.exp ((α - 1) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcosA : Real.cos A = Real.cos C * Real.cos θ + Real.sin C * Real.sin θ := by
    rw [show A = C - θ by dsimp [A, C]; ring, Real.cos_sub]
  have hx_pow : |x| * |x| ^ (1 / (α - 1)) = |x| ^ (α / (α - 1)) := by
    nth_rw 1 [← Real.rpow_one |x|]; rw [← Real.rpow_add (abs_pos.mpr hx)]
    congr 1; field_simp [hα1.ne']; ring
  have hV_term : x * Real.exp u * Real.cos A / Real.sin C =
      |x| ^ (α / (α - 1)) * zolotarevV α θ := by
    have hexp_u : Real.exp u = |x| ^ (1 / (α - 1)) * (Real.cos (α * θ₀)) ^ (1 / (α - 1)) *
        (Real.cos θ) ^ (1 / (α - 1)) * |Real.sin C| ^ (-1 / (α - 1)) := by
      rw [show Real.exp u = (|x| * Real.cos (α * θ₀) * Real.cos θ / |Real.sin C|) ^
            (1 / (α - 1)) by
          dsimp only [u, saddleCurveGtOne, θ₀, C]
          rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos],
        div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hcosθ.le, Real.mul_rpow (abs_nonneg _) hcos0.le,
        ← Real.rpow_neg_one, ← Real.rpow_mul (abs_nonneg _), neg_one_mul, neg_div]
    rw [zolotarevV_of_ne_pi_div_two hθ.2.ne,
      show x * Real.exp u * Real.cos A / Real.sin C = (x / Real.sin C) * Real.cos A * Real.exp u
        by ring, ← hratio_eq, div_eq_mul_inv, hexp_u,
      show |x| * |Real.sin C|⁻¹ * Real.cos A * (|x| ^ (1 / (α - 1)) * Real.cos (α * θ₀) ^
        (1 / (α - 1)) * Real.cos θ ^ (1 / (α - 1)) * |Real.sin C| ^ (-1 / (α - 1))) =
        (|x| * |x| ^ (1 / (α - 1))) * (Real.cos (α * θ₀) ^ (1 / (α - 1)) *
        Real.cos θ ^ (1 / (α - 1)) * Real.cos A *
        (|Real.sin C|⁻¹ * |Real.sin C| ^ (-1 / (α - 1)))) by ring, hx_pow,
      show |Real.sin C|⁻¹ * |Real.sin C| ^ (-1 / (α - 1)) = |Real.sin C| ^ (-α / (α - 1)) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hsinC)]
        congr 1; field_simp [hα1.ne']; ring]
  set E := |x| ^ (α / (α - 1)) * zolotarevV α θ
  have him : (expArgGtOne α x ((u : ℂ) - Complex.I * θ)).im = -θ := by
    rw [(expArgGtOne_re_im hα x u θ).2, show α * (θ + zolotarevTheta0 α) = C from rfl,
      hexp_au, hexp_a1]; field_simp [hcos0.ne', hsinC]; ring
  have hre : (expArgGtOne α x ((u : ℂ) - Complex.I * θ)).re = u - E := by
    rw [(expArgGtOne_re_im hα x u θ).1, show α * (θ + zolotarevTheta0 α) = C from rfl,
      hexp_au, hexp_a1, ← hV_term, hcosA]; dsimp only [θ₀]; field_simp [hcos0.ne', hsinC]; ring
  have hsgn_x : x * ((if 0 < x then (1 : ℝ) else -1) * |x| ^ (1 / (α - 1))) =
      |x| ^ (α / (α - 1)) := by
    split_ifs with hxp
    · rw [one_mul]; nth_rw 1 [← abs_of_pos hxp]; exact hx_pow
    · rw [show x * (-1 * |x| ^ (1 / (α - 1))) = (-x) * |x| ^ (1 / (α - 1)) by ring]
      nth_rw 1 [← abs_of_neg (lt_of_le_of_ne (not_lt.mp hxp) hx)]; exact hx_pow
  have h_deriv_term : Real.exp u * (saddleCurveGtOneDeriv α θ * Real.cos θ + -Real.sin θ) =
      -(α / (α - 1)) * (Real.exp u * Real.cos A / Real.sin C) := by
    dsimp only [saddleCurveGtOneDeriv, θ₀]
    rw [show α * (θ + zolotarevTheta0 α) = C from rfl, Real.tan_eq_sin_div_cos, hcosA]
    field_simp [hα1.ne', hcosθ.ne', hsinC]; ring
  have h_v_factor : Real.exp u * Real.cos A / Real.sin C =
      (if 0 < x then 1 else -1) * |x| ^ (1 / (α - 1)) * zolotarevV α θ :=
    mul_left_cancel₀ hx (by
      rw [show x * (Real.exp u * Real.cos A / Real.sin C) =
        x * Real.exp u * Real.cos A / Real.sin C by ring, hV_term, ← mul_assoc x, hsgn_x])
  rw [entireIntegrandGtOne, show expArgGtOne α x ((u : ℂ) - Complex.I * θ) =
      ((u - E : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [hre, him],
    exp_re_mul_saddle_dir, Real.cos_neg, Real.sin_neg, show u - E = u + (-E) by ring, Real.exp_add,
    show -(Real.exp u * Real.exp (-E) * (saddleCurveGtOneDeriv α θ * Real.cos θ + -Real.sin θ)) =
      -(Real.exp u * (saddleCurveGtOneDeriv α θ * Real.cos θ + -Real.sin θ)) * Real.exp (-E) by
      ring, h_deriv_term, h_v_factor]
  dsimp only [E]
  rw [show -(|x| ^ (α / (α - 1)) * zolotarevV α θ) = -|x| ^ (α / (α - 1)) * zolotarevV α θ by ring]
  ring
private lemma neg_mul_exp_sin_le (x U θ : ℝ) :
    -(x * Real.exp U * Real.sin θ) ≤ |x| * Real.exp U := by
  refine (neg_le_abs _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos U)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_one θ) (mul_nonneg (abs_nonneg x) (Real.exp_pos U).le)
private lemma norm_entireIntegrandGtOne_vert_le {α : ℝ} (hα : α ∈ Ioo 1 2) (x U θ : ℝ) :
    ‖entireIntegrandGtOne α x (U - Complex.I * θ)‖ ≤
      Real.exp (U + |x| * Real.exp U + Real.exp (α * U) / Real.cos (α * zolotarevTheta0 α)) := by
  rw [entireIntegrandGtOne, Complex.norm_exp, (expArgGtOne_re_im hα x U θ).1]
  refine Real.exp_le_exp.mpr ?_
  have hcos0 : 0 < Real.cos (α * zolotarevTheta0 α) := cos_mul_zolotarevTheta0_pos' hα
  have h1 := neg_mul_exp_sin_le x U θ
  have h2 : -((Real.exp (α * U) / Real.cos (α * zolotarevTheta0 α)) *
      Real.cos (α * (θ + zolotarevTheta0 α))) ≤
      Real.exp (α * U) / Real.cos (α * zolotarevTheta0 α) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hcos0.le)]
    nlinarith [Real.abs_cos_le_one (α * (θ + zolotarevTheta0 α)),
      div_nonneg (Real.exp_pos (α * U)).le hcos0.le]
  linarith
private lemma norm_entireIntegrandGtOne_bottom_le {α : ℝ} (hα : α ∈ Ioo 1 2) (x U : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (-2 * zolotarevTheta0 α) 0) :
    ‖entireIntegrandGtOne α x (U - Complex.I * θ)‖ ≤
      Real.exp (U + |x| * Real.exp U - Real.exp (α * U)) := by
  rw [entireIntegrandGtOne, Complex.norm_exp, (expArgGtOne_re_im hα x U θ).1]
  refine Real.exp_le_exp.mpr ?_; set θ₀ := zolotarevTheta0 α
  have hα0 : 0 < α := zero_lt_one.trans hα.1; have h1 := neg_mul_exp_sin_le x U θ
  have hcos_ge : Real.cos (α * θ₀) ≤ Real.cos (α * (θ + θ₀)) := by
    rw [← Real.cos_abs (α * (θ + θ₀))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by rw [mul_zolotarevTheta0_eq' hα0.ne']; nlinarith [Real.pi_pos, hα.1])
      (abs_le.mpr ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩)
  have h2 : Real.exp (α * U) ≤ (Real.exp (α * U) / Real.cos (α * θ₀)) *
      Real.cos (α * (θ + θ₀)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (cos_mul_zolotarevTheta0_pos' hα)]
    exact mul_le_mul_of_nonneg_left hcos_ge (Real.exp_pos _).le
  linarith
private lemma tendsto_exp_gtOne_bottom_zero {α : ℝ} (hα : α ∈ Ioo 1 2) (x : ℝ) :
    Tendsto (fun U : ℝ ↦ Real.exp (U + |x| * Real.exp U - Real.exp (α * U))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_; have hα0 : 0 < α := zero_lt_one.trans hα.1
  have h1 : Tendsto (fun U : ℝ ↦ U * Real.exp (-α * U)) atTop (𝓝 0) := by
    refine (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_id (α := ℝ)).const_mul_atTop hα0)).const_mul α⁻¹ :
      Tendsto (fun U : ℝ ↦ α⁻¹ * ((α * U) ^ 1 * Real.exp (-(α * U))))
        atTop (𝓝 0)).congr fun U ↦ ?_
    rw [pow_one, neg_mul]; field_simp [hα0.ne']
  have h2 : Tendsto (fun U : ℝ ↦ |x| * Real.exp ((1 - α) * U)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (sub_neg.mpr hα.1))).const_mul |x|
  refine ((Real.tendsto_exp_atTop.comp ((tendsto_id (α := ℝ)).const_mul_atTop hα0)).atTop_mul_neg
    (by norm_num : (-1 : ℝ) < 0)
    (by simpa using (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ))))).congr fun U ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [show Real.exp (α * U) * (U * Real.exp (-(α * U)) + |x| * Real.exp ((1 - α) * U) - 1) =
    U * (Real.exp (α * U) * Real.exp (-(α * U))) +
      |x| * (Real.exp (α * U) * Real.exp ((1 - α) * U)) - Real.exp (α * U) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← Real.exp_add,
    show α * U + (1 - α) * U = U by ring, mul_one]
private lemma sin_gtOne_pos_right {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)) :
    0 < Real.sin (α * (θ + zolotarevTheta0 α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 (by linarith [hθ.1])) ?_
  rw [mul_add, mul_zolotarevTheta0_eq' hα0.ne']; nlinarith [hθ.2, hα0]
private lemma sin_gtOne_neg_left {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) :
    Real.sin (α * (θ + zolotarevTheta0 α)) < 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have h1 : -Real.pi < α * (θ + zolotarevTheta0 α) :=
    (by rw [mul_add, mul_zolotarevTheta0_eq' hα0.ne']; nlinarith [Real.pi_pos, hα.2] :
      -Real.pi < α * (-Real.pi / 2 + zolotarevTheta0 α)).trans
      (mul_lt_mul_of_pos_left (by linarith [hθ.1]) hα0)
  have hp := Real.sin_pos_of_pos_of_lt_pi
    (neg_pos.mpr (mul_neg_of_pos_of_neg hα0 (by linarith [hθ.2]))) (neg_lt.mpr h1)
  rwa [Real.sin_neg, neg_pos] at hp
private lemma tendsto_saddleCurveGtOne_atTop_nhdsNE {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : x ≠ 0) :
    Tendsto (saddleCurveGtOne α x) (𝓝[≠] (-zolotarevTheta0 α)) atTop := by
  set θ₀ := zolotarevTheta0 α
  have hθ₀_Ioo : -θ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [zolotarevTheta0_lt_pi_div_two hα],
      by linarith [zolotarevTheta0_pos hα, Real.pi_div_two_pos]⟩
  have hden_lim : Tendsto (fun θ : ℝ ↦ |Real.sin (α * (θ + θ₀))|) (𝓝[≠] (-θ₀)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun θ : ℝ ↦ |Real.sin (α * (θ + θ₀))| :=
        (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))).abs
      simpa only [neg_add_cancel, mul_zero, Real.sin_zero, abs_zero] using
        (hc.tendsto (-θ₀)).mono_left (nhdsWithin_le_nhds (a := -θ₀) (s := { -θ₀ }ᶜ))
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hθ₀_Ioo), self_mem_nhdsWithin]
        with θ hθ hne
      rw [mem_Ioi, abs_pos]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (sin_gtOne_neg_left hα ⟨hθ.1, hlt⟩).ne
      · exact (sin_gtOne_pos_right hα ⟨hgt, hθ.2⟩).ne'
  exact (Real.tendsto_log_atTop.comp
    (by simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      (Filter.Tendsto.pos_mul_atTop
        (mul_pos (mul_pos (abs_pos.mpr hx) (cos_mul_zolotarevTheta0_pos' hα))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀_Ioo.1], hθ₀_Ioo.2⟩))
        (((continuous_const.mul Real.continuous_cos).tendsto (-θ₀)).mono_left
          (nhdsWithin_le_nhds (a := -θ₀) (s := { -θ₀ }ᶜ)))
        hden_lim.inv_tendsto_nhdsGT_zero))).const_mul_atTop (one_div_pos.mpr (sub_pos.mpr hα.1))
private lemma tendsto_saddleCurveGtOne_nhdsLT_pi_div_two {α x : ℝ}
    (hα : α ∈ Ioo 1 2) (hx : x ≠ 0) :
    Tendsto (saddleCurveGtOne α x) (𝓝[<] (Real.pi / 2))
      (𝓝 ((1 / (α - 1)) * Real.log (|x| * Real.cos (α * zolotarevTheta0 α) / α))) := by
  set θ₀ := zolotarevTheta0 α; have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hs1 : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa only [one_mul] using tendsto_sin_pi_div_two_sub_div one_ne_zero
  have hq_lim : Tendsto (fun θ : ℝ ↦ |x| * Real.cos (α * θ₀) * Real.cos θ /
      |Real.sin (α * (θ + θ₀))|) (𝓝[<] (Real.pi / 2)) (𝓝 (|x| * Real.cos (α * θ₀) / α)) := by
    refine (by simpa only [Pi.div_apply, div_one, mul_one] using
        ((tendsto_const_nhds (x := |x| * Real.cos (α * θ₀) / α)).mul
          (hs1.div (tendsto_sin_pi_div_two_sub_div hα0.ne') one_ne_zero)) :
      Tendsto (fun θ : ℝ ↦ (|x| * Real.cos (α * θ₀) / α) *
        ((Real.sin (Real.pi / 2 - θ) / (Real.pi / 2 - θ)) /
          (Real.sin (α * (Real.pi / 2 - θ)) / (α * (Real.pi / 2 - θ)))))
        (𝓝[<] (Real.pi / 2)) (𝓝 (|x| * Real.cos (α * θ₀) / α))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT
      (by linarith [zolotarevTheta0_pos hα, Real.pi_pos] : -θ₀ < Real.pi / 2)] with θ hθ
    rw [abs_of_pos (sin_gtOne_pos_right hα hθ),
      show Real.sin (α * (θ + θ₀)) = Real.sin (α * (Real.pi / 2 - θ)) by
        rw [show α * (θ + θ₀) = Real.pi - α * (Real.pi / 2 - θ) by
          rw [mul_add, mul_zolotarevTheta0_eq' hα0.ne']; ring, Real.sin_pi_sub],
      ← Real.sin_pi_div_two_sub θ]
    have hu_ne : Real.pi / 2 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
    set u := Real.pi / 2 - θ; rw [div_div_div_eq]; field_simp [hα0.ne', hu_ne]
  exact ((Real.continuousAt_log
    (div_pos (mul_pos (abs_pos.mpr hx) (cos_mul_zolotarevTheta0_pos' hα)) hα0).ne').tendsto.comp
    hq_lim).const_mul (1 / (α - 1))
private lemma tendsto_saddleCurveGtOne_atBot_nhdsGT_neg_pi_div_two {α x : ℝ} (hα : α ∈ Ioo 1 2)
    (hx : x ≠ 0) :
    Tendsto (saddleCurveGtOne α x) (𝓝[>] (-Real.pi / 2)) atBot := by
  set θ₀ := zolotarevTheta0 α; have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hcos0 : 0 < Real.cos (α * θ₀) := cos_mul_zolotarevTheta0_pos' hα
  have hsin_lim_pos : 0 < |Real.sin (α * (-Real.pi / 2 + θ₀))| := by
    rw [abs_pos]; intro h0
    have hp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg hα0
      (by linarith [zolotarevTheta0_lt_pi_div_two hα]))) (neg_lt.mpr
      (by rw [mul_add, mul_zolotarevTheta0_eq' hα0.ne']; nlinarith [Real.pi_pos, hα.2] :
        -Real.pi < α * (-Real.pi / 2 + θ₀)))
    rw [Real.sin_neg, h0, neg_zero] at hp; exact lt_irrefl 0 hp
  have hcos_gt : Tendsto Real.cos (𝓝[>] (-Real.pi / 2)) (𝓝[>] 0) := by
    simpa [neg_div] using Real.tendsto_cos_neg_pi_div_two
  have hden_lim : Tendsto (fun θ : ℝ ↦ |Real.sin (α * (θ + θ₀))|)
      (𝓝[>] (-Real.pi / 2)) (𝓝 |Real.sin (α * (-Real.pi / 2 + θ₀))|) :=
    ((Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.add continuous_const))).abs.tendsto
      (-Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hq_gt : Tendsto (fun θ : ℝ ↦ |x| * Real.cos (α * θ₀) * Real.cos θ /
      |Real.sin (α * (θ + θ₀))|) (𝓝[>] (-Real.pi / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Pi.div_def, mul_zero, zero_div] using
        ((tendsto_const_nhds (x := |x| * Real.cos (α * θ₀))).mul
          (hcos_gt.mono_right nhdsWithin_le_nhds)).div hden_lim hsin_lim_pos.ne') ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [zolotarevTheta0_lt_pi_div_two hα] :
      -Real.pi / 2 < -θ₀)] with θ hθ
    rw [mem_Ioi]; exact div_pos (mul_pos (mul_pos (abs_pos.mpr hx) hcos0)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1],
        by linarith [hθ.2, zolotarevTheta0_pos hα, Real.pi_pos]⟩))
      (abs_pos.mpr (sin_gtOne_neg_left hα hθ).ne)
  exact (Real.tendsto_log_nhdsGT_zero.comp hq_gt).const_mul_atBot
    (one_div_pos.mpr (sub_pos.mpr hα.1))
private lemma tendsto_gtOne_vert_atBot {α : ℝ} (hα : α ∈ Ioo 1 2) (x : ℝ) :
    Tendsto (fun U : ℝ ↦ Real.exp (U + |x| * Real.exp U +
      Real.exp (α * U) / Real.cos (α * zolotarevTheta0 α))) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((Filter.tendsto_atBot_add_const_right atBot 0
    ((tendsto_id.atBot_add (Real.tendsto_exp_atBot.const_mul |x|)).atBot_add
      ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot (zero_lt_one.trans hα.1))).div_const _))).congr
    fun _ ↦ add_zero _)
private lemma entireIntegrandGtOne_prep {α : ℝ} (hα : α ∈ Ioo 1 2) (x : ℝ) :
    leftStablePDFReal α 1 x = (1 / Real.pi) * (∫ u : ℝ, entireIntegrandGtOne α x u).re ∧
    Integrable (fun u : ℝ ↦ entireIntegrandGtOne α x u) ∧
    Differentiable ℂ (entireIntegrandGtOne α x) := by
  obtain ⟨hpdf, hint_exp⟩ :=
    leftStablePDFReal_eq_one_div_pi_re_integral_exp ⟨zero_lt_one.trans hα.1, hα.2⟩ x
  exact ⟨by rw [hpdf, congrArg Complex.re
    (integral_congr_ae (ae_of_all _ fun u ↦ (entireIntegrandGtOne_ofReal hα x u).symm))],
    hint_exp.congr (ae_of_all _ fun u ↦ (entireIntegrandGtOne_ofReal hα x u).symm),
    by unfold entireIntegrandGtOne expArgGtOne; fun_prop⟩

/-- Zolotarev's integral representation of the fully left-skewed $\alpha$-stable density
`leftStablePDFReal α 1 x` for $\alpha \in (1, 2)$ and $x > 0$. -/
theorem leftStablePDFReal_eq_integral_zolotarev_of_pos {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : 0 < x) :
    leftStablePDFReal α 1 x =
      (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) *
        ∫ θ in Ioo (-zolotarevTheta0 α) (Real.pi / 2),
          zolotarevV α θ * Real.exp (-x ^ (α / (α - 1)) * zolotarevV α θ) := by
  set θ₀ := zolotarevTheta0 α; obtain ⟨hpdf, hint_G, hG_diff⟩ := entireIntegrandGtOne_prep hα x
  have hθ₀_pos : 0 < θ₀ := zolotarevTheta0_pos hα
  have hθ₀_lt : θ₀ < Real.pi / 2 := zolotarevTheta0_lt_pi_div_two hα
  have hint_V := (integrableOn_mul_exp_neg_mul (Real.rpow_pos_of_pos hx (α / (α - 1)))
    ((continuousOn_zolotarevV_right hα).mono Ioo_subset_Ioc_self)
    (fun θ hθ ↦ zolotarevV_nonneg hα
      ⟨(by linarith : -Real.pi / 2 ≤ -θ₀).trans hθ.1.le, hθ.2.le⟩)).const_mul
    ((α / (α - 1)) * |x| ^ (1 / (α - 1)))
  have h_int_eq := tendsto_shapeA_integral_re (by linarith) (neg_lt_zero.mpr hθ₀_pos)
    hG_diff (entireIntegrandGtOne_horiz_pi_div_two_re hα x) hint_G hint_V
    (fun θ hθ ↦ hasDerivAt_saddleCurveGtOne hα hx.ne' ⟨by linarith [hθ.1], hθ.2⟩
      (sin_gtOne_pos_right hα hθ).ne')
    (continuousOn_saddleCurveGtOneDeriv (fun θ hθ ↦ ⟨by linarith [hθ.1], hθ.2⟩)
      (fun θ hθ ↦ (sin_gtOne_pos_right hα hθ).ne'))
    (fun θ hθ ↦ by
      have h := saddleCurveGtOne_integrand_re hα hx.ne' ⟨by linarith [hθ.1], hθ.2⟩
        (mul_pos hx (sin_gtOne_pos_right hα hθ))
      split_ifs at h; rw [one_mul, abs_of_pos hx] at h; rw [abs_of_pos hx, ← mul_assoc]; exact h)
    ((tendsto_saddleCurveGtOne_atTop_nhdsNE hα hx.ne').mono_left (nhdsGT_le_nhdsNE _))
    (tendsto_saddleCurveGtOne_nhdsLT_pi_div_two hα hx.ne')
    (fun U θ _ ↦ norm_entireIntegrandGtOne_vert_le hα x U θ)
    (fun M _ U hU ↦ Real.exp_le_exp.mpr <| by
      have hU' : U ≤ M := (le_abs_self _).trans hU
      have hα0 : 0 ≤ α := (zero_lt_one.trans hα.1).le
      have hcos0 : 0 ≤ Real.cos (α * θ₀) := (cos_mul_zolotarevTheta0_pos' hα).le; gcongr)
    ((tendsto_gtOne_vert_atBot hα x).comp tendsto_neg_atTop_atBot)
    (Eventually.of_forall fun (U : ℝ) _ hθ ↦ norm_entireIntegrandGtOne_bottom_le hα x U
      ⟨by linarith [hθ.1], hθ.2⟩)
    (tendsto_exp_gtOne_bottom_zero hα x)
  rw [hpdf, h_int_eq, integral_const_mul]; ring

/-- Zolotarev's integral representation of the fully left-skewed $\alpha$-stable density
`leftStablePDFReal α 1 x` for $\alpha \in (1, 2)$ and $x < 0$. -/
theorem leftStablePDFReal_eq_integral_zolotarev_of_neg {α x : ℝ} (hα : α ∈ Ioo 1 2) (hx : x < 0) :
    leftStablePDFReal α 1 x =
      (1 / Real.pi) * (α / (α - 1)) * |x| ^ (1 / (α - 1)) *
        ∫ θ in Ioo (-Real.pi / 2) (-zolotarevTheta0 α),
          zolotarevV α θ * Real.exp (-|x| ^ (α / (α - 1)) * zolotarevV α θ) := by
  set θ₀ := zolotarevTheta0 α; obtain ⟨hpdf, hint_G, hG_diff⟩ := entireIntegrandGtOne_prep hα x
  have hθ₀_pos : 0 < θ₀ := zolotarevTheta0_pos hα
  have hint_V := (integrableOn_mul_exp_neg_mul
    (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (α / (α - 1)))
    (continuousOn_zolotarevV_left hα)
    (fun θ hθ ↦ zolotarevV_nonneg hα
      ⟨hθ.1.le, hθ.2.le.trans (by linarith [hθ₀_pos, Real.pi_pos])⟩)).const_mul
    ((α / (α - 1)) * |x| ^ (1 / (α - 1)))
  have h_int_eq := tendsto_shapeB_integral_re (by linarith [zolotarevTheta0_lt_pi_div_two hα])
    (neg_lt_zero.mpr hθ₀_pos) (by linarith) hG_diff hint_G hint_V
    (fun θ hθ ↦ hasDerivAt_saddleCurveGtOne hα hx.ne
      ⟨hθ.1, by linarith [hθ.2, hθ₀_pos, Real.pi_pos]⟩ (sin_gtOne_neg_left hα hθ).ne)
    (continuousOn_saddleCurveGtOneDeriv
      (fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2, hθ₀_pos, Real.pi_pos]⟩)
      (fun θ hθ ↦ (sin_gtOne_neg_left hα hθ).ne))
    (fun θ hθ ↦ by
      have h := saddleCurveGtOne_integrand_re hα hx.ne
        ⟨hθ.1, by linarith [hθ.2, hθ₀_pos, Real.pi_pos]⟩
        (mul_pos_of_neg_of_neg hx (sin_gtOne_neg_left hα hθ))
      split_ifs at h with hxp
      · exact absurd hxp (not_lt.mpr hx.le)
      · linarith)
    (tendsto_saddleCurveGtOne_atBot_nhdsGT_neg_pi_div_two hα hx.ne)
    ((tendsto_saddleCurveGtOne_atTop_nhdsNE hα hx.ne).mono_left (nhdsLT_le_nhdsNE _))
    (fun U θ _ ↦ norm_entireIntegrandGtOne_vert_le hα x U θ) (tendsto_gtOne_vert_atBot hα x)
    (Eventually.of_forall fun (U : ℝ) _ hθ ↦ norm_entireIntegrandGtOne_bottom_le hα x U hθ)
    (tendsto_exp_gtOne_bottom_zero hα x)
  rw [hpdf, h_int_eq, integral_const_mul]; ring

end ZolotarevAlphaGtOne

end Papers.arxiv_2604_17732

end
