module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.CorrelationMap
public import Papers.arxiv_2602_05779.FiniteDimCorrection
public import Papers.arxiv_2602_05779.JacobianSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Further Sparsifying Activation Functions

This module formalizes Appendix D (*Further sparsifying activation functions*,
, `main.tex:967–1053`) of Emily Dent and Jared Tanner,
*"How Controlling the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs"*
(`arXiv:2602.05779v2`) under standard Lean axioms.

We formalize `hardShrink` (`\eqref{eq:hardshrink}`), `cHardShrink` (`\eqref{eq:hardshrink_cap}`),
and `sawtooth` (`\eqref{eq:sawtooth}`), proving their continuity, range bounds, Gaussian sparsity
probabilities, piecewise derivatives, correlation-map left derivatives at $\rho = 1$, closed-form
diagonal Jacobian moments $\mu_k$, susceptibilities $\chi_1$ and derivatives $\chi_1'$,
Edge-of-Chaos stability, finite-dimensional fourth-moment gap positivity, the sawtooth ratio bound
$\mu_2 / \mu_1^2 > 1$, and exemplar evaluations from Figure `fig:further_activations`(a)–(c).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open TauCeti.Real (erf erf_neg erf_lt_one strictMono_erf hasDerivAt_erf)
open scoped Topology NNReal

namespace Papers.arxiv_2602_05779

/-! ### Private Gaussian-integral, derivative, and piecewise-affine helpers -/

private lemma div_sqrt_q_div_sqrt_two {q : ℝ} (hq : 0 < q) (c : ℝ) :
    c / √q / √2 = c / √(2 * q) := by rw [div_div, ← Real.sqrt_mul hq.le, mul_comm q 2]
private lemma isTrainingStable_eoc_of_pos {φ : ℝ → ℝ} {qStar : ℝ} {q : ℕ → ℝ}
    (hpos : 0 < eocWeightVar φ qStar) (hconst : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable φ (eocWeightVar φ qStar) q := by
  rw [eocWeightVar_def, inv_pos] at hpos; exact isTrainingStable_eoc hpos.ne' hconst
private lemma gaussianReal_eq_zero_of_iff_le {φ : ℝ → ℝ} {c qStar : ℝ} (hq : 0 < qStar)
    (hiff : ∀ x, φ x = 0 ↔ x ≤ c) :
    (gaussianReal 0 1).real {z : ℝ | φ (√qStar * z) = 0} = cdf (gaussianReal 0 1) (c / √qStar) := by
  have hsq : 0 < √qStar := Real.sqrt_pos.mpr hq
  have hset : {z : ℝ | φ (√qStar * z) = 0} = Set.Iic (c / √qStar) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Iic, hiff]; rw [le_div_iff₀ hsq, mul_comm]
  rw [hset, ← cdf_eq_real]
private lemma integral_indicator_Ioo_gaussianPDFReal {a b : ℝ} (hab : a ≤ b) :
    (∫ z : ℝ, (Set.Ioo a b).indicator (gaussianPDFReal 0 1) z) =
      (erf (b / √2) - erf (a / √2)) / 2 := by
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral_gaussianPDFReal_zero_one]
private lemma integral_indicator_Ioi_gaussianPDFReal (b : ℝ) :
    (∫ z : ℝ, (Set.Ioi b).indicator (gaussianPDFReal 0 1) z) = (1 - erf (b / √2)) / 2 := by
  rw [integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero b,
    NNReal.coe_one, Real.sqrt_one, div_one, zero_sub,
    TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, erf_neg]; ring

private lemma hasDerivAt_erf_div_two_sqrt_two_mul {q : ℝ} (hq : 0 < q) (c : ℝ) :
    HasDerivAt (fun t ↦ erf (c / √(2 * t)) / 2)
      (-(c / √(8 * Real.pi * q ^ 3)) * Real.exp (-c ^ 2 / (2 * q))) q := by
  have h2q : 2 * q ≠ 0 := by positivity
  have hs2q : √(2 * q) ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(2 * t)) (1 / √(2 * q)) q :=
    ((Real.hasDerivAt_sqrt h2q).scomp q (by simpa using (hasDerivAt_id q).const_mul 2)).congr_deriv
      (by rw [smul_eq_mul]; field_simp [hs2q])
  have harg : HasDerivAt (fun t ↦ c / √(2 * t)) (-c / (2 * q * √(2 * q))) q :=
    ((hasDerivAt_const q c).div hsqrt hs2q).congr_deriv (by
      field_simp [hs2q]; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * q)]; ring)
  refine (((hasDerivAt_erf (c / √(2 * q))).scomp q harg).div_const 2).congr_deriv ?_
  rw [smul_eq_mul, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * q), ← neg_div,
    show 8 * Real.pi * q ^ 3 = (2 * q) ^ 2 * (Real.pi * (2 * q)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul Real.pi_pos.le]
  have hpi : √Real.pi ≠ 0 := by positivity
  field_simp [hq.ne', hpi, hs2q]

private lemma hasDerivWithinAt_corr_piecewise4 {φ : ℝ → ℝ} {a b c d1 d2 d3 d4 M σwSq σbSq qStar : ℝ}
    (hq : 0 < qStar) (hc0 : Continuous φ) (hM0 : 0 ≤ M)
    (h1 : ∀ x < a, HasDerivAt φ d1 x) (h2 : ∀ x, a < x → x < b → HasDerivAt φ d2 x)
    (h3 : ∀ x, b < x → x < c → HasDerivAt φ d3 x) (h4 : ∀ x, c < x → HasDerivAt φ d4 x)
    (hM1 : |d1| ≤ M) (hM2 : |d2| ≤ M) (hM3 : |d3| ≤ M) (hM4 : |d4| ≤ M) :
    HasDerivWithinAt (correlationMap φ σwSq σbSq qStar) (chiOne φ σwSq qStar) (Set.Iic 1) 1 := by
  have hloc : ∀ x ∉ ({a, b, c} : Finset ℝ), ∃ d, ∀ᶠ y in 𝓝 x, HasDerivAt φ d y := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hxa | hxa
    · exact ⟨d1, by filter_upwards [Iio_mem_nhds hxa] with y hy; exact h1 y hy⟩
    · rcases lt_or_gt_of_ne hx.2.1 with hxb | hxb
      · exact ⟨d2, by filter_upwards [Ioo_mem_nhds hxa hxb] with y hy; exact h2 y hy.1 hy.2⟩
      · rcases lt_or_gt_of_ne hx.2.2 with hxc | hxc
        · exact ⟨d3, by filter_upwards [Ioo_mem_nhds hxb hxc] with y hy; exact h3 y hy.1 hy.2⟩
        · exact ⟨d4, by filter_upwards [Ioi_mem_nhds hxc] with y hy; exact h4 y hy⟩
  refine hasDerivWithinAt_correlationMap_one hq {a, b, c} hc0
    (fun x hx ↦ let ⟨_, hd⟩ := hloc x hx; hd.self_of_nhds.differentiableAt)
    (fun x hx ↦ let ⟨d, hd⟩ := hloc x hx
      (continuousAt_const (y := d)).congr (hd.mono fun _ hy ↦ hy.deriv.symm))
    (M₁ := M) (fun x ↦ ?_)
  by_cases hdiff : DifferentiableAt ℝ φ x
  · have hright : ∃ r > x, ∃ d, |d| ≤ M ∧ ∀ y ∈ Set.Ioo x r, HasDerivAt φ d y := by
      by_cases hxa : x < a
      · exact ⟨a, hxa, d1, hM1, fun y hy ↦ h1 y hy.2⟩
      · by_cases hxb : x < b
        · exact ⟨b, hxb, d2, hM2, fun y hy ↦ h2 y (lt_of_le_of_lt (not_lt.mp hxa) hy.1) hy.2⟩
        · by_cases hxc : x < c
          · exact ⟨c, hxc, d3, hM3, fun y hy ↦ h3 y (lt_of_le_of_lt (not_lt.mp hxb) hy.1) hy.2⟩
          · exact ⟨x + 1, by linarith, d4, hM4,
              fun y hy ↦ h4 y (lt_of_le_of_lt (not_lt.mp hxc) hy.1)⟩
    rcases hright with ⟨r, hxr, d, hdM, hdy⟩
    have hslope : slope φ x =ᶠ[𝓝[>] x] fun _ ↦ d := by
      filter_upwards [Ioo_mem_nhdsGT hxr] with y hy
      obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ d) hy.1 hc0.continuousOn
        (fun z hz ↦ hdy z ⟨hz.1, hz.2.trans hy.2⟩)
      rw [slope_def_field, ← hξ]
    have ht1 : Tendsto (slope φ x) (𝓝[>] x) (𝓝 (deriv φ x)) := by
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp
        (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici x))
      rwa [show Set.Ici x \ {x} = Set.Ioi x by ext y; simp [lt_iff_le_and_ne]] at ht
    rw [tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hslope.symm)]; exact hdM
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]; exact hM0

private lemma diagJacobianMoment_piecewise4 {φ : ℝ → ℝ} {a b c d2 d3 d4 qStar : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hbc : b ≤ c) (hq : 0 < qStar)
    (h1 : ∀ x < a, deriv φ x = 0) (h2 : ∀ x, a < x → x < b → deriv φ x = d2)
    (h3 : ∀ x, b < x → x < c → deriv φ x = d3) (h4 : ∀ x, c < x → deriv φ x = d4) :
    diagJacobianMoment φ qStar k =
      (d2 ^ (2 * k) / 2) * (erf (b / √(2 * qStar)) - erf (a / √(2 * qStar))) +
        (d3 ^ (2 * k) / 2) * (erf (c / √(2 * qStar)) - erf (b / √(2 * qStar))) +
        (d4 ^ (2 * k) / 2) * (1 - erf (c / √(2 * qStar))) := by
  have hsq : 0 < √qStar := Real.sqrt_pos.mpr hq
  set γ := gaussianPDFReal 0 1; set a' := a / √qStar; set b' := b / √qStar; set c' := c / √qStar
  have hab' : a' ≤ b' := div_le_div_of_nonneg_right hab hsq.le
  have hbc' : b' ≤ c' := div_le_div_of_nonneg_right hbc hsq.le
  have ha' : √qStar * a' = a := mul_div_cancel₀ _ hsq.ne'
  have hb' : √qStar * b' = b := mul_div_cancel₀ _ hsq.ne'
  have hc' : √qStar * c' = c := mul_div_cancel₀ _ hsq.ne'
  have hm {u v : ℝ} (h : u < v) : √qStar * u < √qStar * v := mul_lt_mul_of_pos_left h hsq
  have hae : (fun z ↦ (deriv φ (√qStar * z)) ^ (2 * k) * γ z) =ᵐ[volume] fun z ↦
      (d2 ^ (2 * k) * (Ioo a' b').indicator γ z + d3 ^ (2 * k) * (Ioo b' c').indicator γ z) +
        d4 ^ (2 * k) * (Ioi c').indicator γ z := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({a', b', c'} : Set ℝ)ᶜ,
      mem_ae_iff.mpr (by simpa using (Set.toFinite ({a', b', c'} : Set ℝ)).measure_zero volume),
      fun z hz ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rcases lt_or_gt_of_ne hz.1 with hza | hza
    · simp only [Set.indicator_of_notMem (show z ∉ Ioo a' b' from fun h ↦ by linarith [h.1]),
        Set.indicator_of_notMem (show z ∉ Ioo b' c' from fun h ↦ by linarith [h.1]),
        Set.indicator_of_notMem (show z ∉ Ioi c' from fun h ↦ by linarith [Set.mem_Ioi.mp h]),
        mul_zero, add_zero, h1 (√qStar * z) (by linarith [hm hza]),
        zero_pow (by omega : 2 * k ≠ 0), zero_mul]
    · rcases lt_or_gt_of_ne hz.2.1 with hzb | hzb
      · simp only [Set.indicator_of_mem (show z ∈ Ioo a' b' from ⟨hza, hzb⟩),
          Set.indicator_of_notMem (show z ∉ Ioo b' c' from fun h ↦ by linarith [h.1]),
          Set.indicator_of_notMem (show z ∉ Ioi c' from fun h ↦ by linarith [Set.mem_Ioi.mp h]),
          mul_zero, add_zero, h2 (√qStar * z) (by linarith [hm hza]) (by linarith [hm hzb])]
      · rcases lt_or_gt_of_ne hz.2.2 with hzc | hzc
        · simp only [Set.indicator_of_notMem (show z ∉ Ioo a' b' from fun h ↦ by linarith [h.2]),
            Set.indicator_of_mem (show z ∈ Ioo b' c' from ⟨hzb, hzc⟩),
            Set.indicator_of_notMem (show z ∉ Ioi c' from fun h ↦ by linarith [Set.mem_Ioi.mp h]),
            mul_zero, zero_add, add_zero,
            h3 (√qStar * z) (by linarith [hm hzb]) (by linarith [hm hzc])]
        · simp only [Set.indicator_of_notMem (show z ∉ Ioo a' b' from fun h ↦ by linarith [h.2]),
            Set.indicator_of_notMem (show z ∉ Ioo b' c' from fun h ↦ by linarith [h.2]),
            Set.indicator_of_mem (show z ∈ Ioi c' from hzc), mul_zero, add_zero, zero_add,
            h4 (√qStar * z) (by linarith [hm hzc])]
  have hγ := integrable_gaussianPDFReal 0 1
  have hi1 := (hγ.indicator (s := Ioo a' b') measurableSet_Ioo).const_mul (d2 ^ (2 * k))
  have hi2 := (hγ.indicator (s := Ioo b' c') measurableSet_Ioo).const_mul (d3 ^ (2 * k))
  have hi3 := (hγ.indicator (s := Ioi c') measurableSet_Ioi).const_mul (d4 ^ (2 * k))
  have hi12 : Integrable (fun z ↦ d2 ^ (2 * k) * (Ioo a' b').indicator γ z +
      d3 ^ (2 * k) * (Ioo b' c').indicator γ z) := hi1.add hi2
  rw [diagJacobianMoment_def, integral_congr_ae hae, MeasureTheory.integral_add hi12 hi3,
    MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_indicator_Ioo_gaussianPDFReal hab', integral_indicator_Ioo_gaussianPDFReal hbc',
    integral_indicator_Ioi_gaussianPDFReal, div_sqrt_q_div_sqrt_two hq,
    div_sqrt_q_div_sqrt_two hq, div_sqrt_q_div_sqrt_two hq]; ring

/-! ### Smoothed HardShrink activation $\mathrm{HardShrink}_{\tau,\alpha,\epsilon}$ -/

/-- The smoothed HardShrink activation $\mathrm{HardShrink}_{\tau,\alpha,\epsilon}(x)$
(`\eqref{eq:hardshrink}`). -/
def hardShrink (τ α ε x : ℝ) : ℝ :=
  if x < τ - ε then 0 else if x ≤ τ + ε then α * (x - τ + ε) else x + 2 * α * ε - τ - ε

/-- Unapplied defining equation for `hardShrink`. -/
theorem hardShrink_def (τ α ε : ℝ) :
    hardShrink τ α ε = fun x ↦ if x < τ - ε then 0
      else if x ≤ τ + ε then α * (x - τ + ε) else x + 2 * α * ε - τ - ε := by rfl
/-- Pointwise piecewise formula for `hardShrink`. -/
theorem hardShrink_apply (τ α ε x : ℝ) :
    hardShrink τ α ε x = if x < τ - ε then 0
      else if x ≤ τ + ε then α * (x - τ + ε) else x + 2 * α * ε - τ - ε := by rfl
/-- Strictly below $\tau - \epsilon$, `hardShrink` vanishes. -/
@[simp] theorem hardShrink_of_lt {τ α ε x : ℝ} (h : x < τ - ε) : hardShrink τ α ε x = 0 := by
  rw [hardShrink_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
/-- On $[\tau - \epsilon, \tau + \epsilon]$, `hardShrink τ α ε x = α * (x - τ + ε)`. -/
theorem hardShrink_of_mem_Icc {τ α ε x : ℝ} (h1 : τ - ε ≤ x) (h2 : x ≤ τ + ε) :
    hardShrink τ α ε x = α * (x - τ + ε) := by
  rw [hardShrink_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h1)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
/-- Strictly above $\tau + \epsilon$ ($\epsilon \ge 0$), `hardShrink` has unit slope. -/
@[simp] theorem hardShrink_of_gt {τ α ε x : ℝ} (hε : 0 ≤ ε) (h : τ + ε < x) :
    hardShrink τ α ε x = x + 2 * α * ε - τ - ε := by
  rw [hardShrink_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by linarith)),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h))]

private lemma hardShrink_eq_decomp {τ α ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    hardShrink τ α ε x = α * min (max (x - (τ - ε)) 0) (2 * ε) + max (x - (τ + ε)) 0 := by
  rw [hardShrink_apply]; split_ifs
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- For $\epsilon \ge 0$, `hardShrink τ α ε` is continuous on $\mathbb{R}$. -/
theorem continuous_hardShrink {τ α ε : ℝ} (hε : 0 ≤ ε) : Continuous (hardShrink τ α ε) := by
  rw [show hardShrink τ α ε = fun x ↦
      α * min (max (x - (τ - ε)) 0) (2 * ε) + max (x - (τ + ε)) 0 from
    funext (hardShrink_eq_decomp hε)]; fun_prop
/-- For $\alpha \ge 0$ and $\epsilon \ge 0$, `hardShrink τ α ε x` is nonnegative. -/
theorem hardShrink_nonneg {τ α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ hardShrink τ α ε x := by
  rw [hardShrink_eq_decomp hε]
  exact add_nonneg (mul_nonneg hα (le_min (le_max_right _ _) (by linarith))) (le_max_right _ _)
/-- For $\alpha > 0$ and $\epsilon > 0$, `hardShrink τ α ε x = 0 ↔ x ≤ τ - ε`. -/
theorem hardShrink_eq_zero_iff {τ α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    hardShrink τ α ε x = 0 ↔ x ≤ τ - ε := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    rcases le_or_gt x (τ + ε) with hle | hgt
    · rw [hardShrink_of_mem_Icc hlt.le hle] at hx
      linarith [mul_pos hα (show 0 < x - τ + ε by linarith)]
    · rw [hardShrink_of_gt hε.le hgt] at hx; linarith [show (0 : ℝ) < 2 * α * ε by positivity]
  · rcases lt_or_eq_of_le hx with hlt | rfl
    · exact hardShrink_of_lt hlt
    · rw [hardShrink_of_mem_Icc le_rfl (by linarith)]; ring
/-- Gaussian sparsity probability for `hardShrink` under $z \sim \mathcal{N}(0, 1)$. -/
theorem gaussianReal_hardShrink_eq_zero {τ α ε qStar : ℝ} (hq : 0 < qStar) (hα : 0 < α)
    (hε : 0 < ε) :
    (gaussianReal 0 1).real {z : ℝ | hardShrink τ α ε (√qStar * z) = 0} =
      cdf (gaussianReal 0 1) ((τ - ε) / √qStar) :=
  gaussianReal_eq_zero_of_iff_le hq (fun _ ↦ hardShrink_eq_zero_iff hα hε)

/-- Strictly below $\tau - \epsilon$, `hardShrink τ α ε` has derivative $0$. -/
theorem hasDerivAt_hardShrink_of_lt {τ α ε x : ℝ} (h : x < τ - ε) :
    HasDerivAt (hardShrink τ α ε) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds h] with y hy; exact hardShrink_of_lt hy)
/-- Strictly below $\tau - \epsilon$, `deriv (hardShrink τ α ε) x = 0`. -/
theorem deriv_hardShrink_of_lt {τ α ε x : ℝ} (h : x < τ - ε) : deriv (hardShrink τ α ε) x = 0 :=
  (hasDerivAt_hardShrink_of_lt h).deriv
/-- On $(\tau - \epsilon, \tau + \epsilon)$, `hardShrink τ α ε` has derivative $\alpha$. -/
theorem hasDerivAt_hardShrink_of_mem_Ioo {τ α ε x : ℝ} (h1 : τ - ε < x) (h2 : x < τ + ε) :
    HasDerivAt (hardShrink τ α ε) α x :=
  (by simpa [mul_one] using (((hasDerivAt_id x).sub_const τ).add_const ε).const_mul α :
      HasDerivAt (fun y : ℝ ↦ α * (y - τ + ε)) α x).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds h1 h2] with y hy; exact hardShrink_of_mem_Icc hy.1.le hy.2.le)
/-- On $(\tau - \epsilon, \tau + \epsilon)$, `deriv (hardShrink τ α ε) x = α`. -/
theorem deriv_hardShrink_of_mem_Ioo {τ α ε x : ℝ} (h1 : τ - ε < x) (h2 : x < τ + ε) :
    deriv (hardShrink τ α ε) x = α := (hasDerivAt_hardShrink_of_mem_Ioo h1 h2).deriv
/-- Strictly above $\tau + \epsilon$ ($\epsilon \ge 0$), `hardShrink τ α ε` has derivative $1$. -/
theorem hasDerivAt_hardShrink_of_gt {τ α ε x : ℝ} (hε : 0 ≤ ε) (h : τ + ε < x) :
    HasDerivAt (hardShrink τ α ε) 1 x :=
  ((((hasDerivAt_id x).add_const (2 * α * ε)).sub_const τ).sub_const ε).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds h] with y hy; exact hardShrink_of_gt hε hy)
/-- Strictly above $\tau + \epsilon$ ($\epsilon \ge 0$), `deriv (hardShrink τ α ε) x = 1`. -/
theorem deriv_hardShrink_of_gt {τ α ε x : ℝ} (hε : 0 ≤ ε) (h : τ + ε < x) :
    deriv (hardShrink τ α ε) x = 1 := (hasDerivAt_hardShrink_of_gt hε h).deriv

/-- Left derivative $R'_{\mathrm{HardShrink}}(1^-) = \chi_{1,\mathrm{HardShrink}}(q^*)$. -/
theorem hasDerivWithinAt_correlationMap_hardShrink_one {τ α ε σwSq σbSq qStar : ℝ}
    (hε : 0 ≤ ε) (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap (hardShrink τ α ε) σwSq σbSq qStar)
      (chiOne (hardShrink τ α ε) σwSq qStar) (Set.Iic 1) 1 :=
  hasDerivWithinAt_corr_piecewise4 hq (continuous_hardShrink hε)
    (le_trans zero_le_one (le_max_right _ _)) (a := τ - ε) (b := τ + ε) (c := τ + ε)
    (fun _ h ↦ hasDerivAt_hardShrink_of_lt h)
    (fun _ h1 h2 ↦ hasDerivAt_hardShrink_of_mem_Ioo h1 h2)
    (fun _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _))
    (fun _ h ↦ hasDerivAt_hardShrink_of_gt hε h)
    (by simp [le_trans zero_le_one (le_max_right _ _)]) (le_max_left _ _)
    (by rw [abs_one]; exact le_max_right _ _) (by rw [abs_one]; exact le_max_right _ _)

/-- Closed-form diagonal Jacobian moments $\mu_k$ ($k \ge 1$) of `hardShrink`. -/
theorem diagJacobianMoment_hardShrink_eq {τ α ε qStar : ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (hq : 0 < qStar) :
    diagJacobianMoment (hardShrink τ α ε) qStar k =
      (α ^ (2 * k) / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) +
        (1 - erf ((τ + ε) / √(2 * qStar))) / 2 := by
  have h := diagJacobianMoment_piecewise4 (φ := hardShrink τ α ε) (d3 := 1) hk
    (by linarith : τ - ε ≤ τ + ε) le_rfl hq (fun _ h ↦ deriv_hardShrink_of_lt h)
    (fun _ h1 h2 ↦ deriv_hardShrink_of_mem_Ioo h1 h2)
    (fun _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _)) (fun _ h ↦ deriv_hardShrink_of_gt hε h)
  rw [h, one_pow]; ring
/-- Closed-form susceptibility $\chi_{1,\mathrm{HardShrink}_{\tau,\alpha,\epsilon}}(q^*)$. -/
theorem chiOne_hardShrink_eq {τ α ε qStar : ℝ} (hε : 0 ≤ ε) (hq : 0 < qStar) (σwSq : ℝ) :
    chiOne (hardShrink τ α ε) σwSq qStar =
      σwSq * ((α ^ 2 / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) +
        (1 - erf ((τ + ε) / √(2 * qStar))) / 2) := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, diagJacobianMoment_hardShrink_eq le_rfl hε hq, mul_one]
/-- Strict positivity of `eocWeightVar (hardShrink τ α ε) qStar` ($\epsilon \ge 0$, $q^* > 0$). -/
theorem eocWeightVar_hardShrink_pos {τ α ε qStar : ℝ} (hε : 0 ≤ ε) (hq : 0 < qStar) :
    0 < eocWeightVar (hardShrink τ α ε) qStar := by
  rw [eocWeightVar_def, inv_pos, diagJacobianMoment_hardShrink_eq le_rfl hε hq, mul_one]
  have h1 : 0 ≤ (α ^ 2 / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr
      (strictMono_erf.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))))
  linarith [half_pos (sub_pos.mpr (erf_lt_one ((τ + ε) / √(2 * qStar))))]
/-- Edge-of-Chaos training stability for `hardShrink` on constant-variance orbits. -/
theorem isTrainingStable_hardShrink_eoc {τ α ε qStar : ℝ} {q : ℕ → ℝ} (hε : 0 ≤ ε)
    (hq : 0 < qStar) (hconst : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable (hardShrink τ α ε) (eocWeightVar (hardShrink τ α ε) qStar) q :=
  isTrainingStable_eoc_of_pos (eocWeightVar_hardShrink_pos hε hq) hconst

/-- Exact susceptibility derivative $\chi'_{1,\mathrm{HardShrink}_{\tau,\alpha,\epsilon}}(q^*)$. -/
theorem deriv_chiOne_hardShrink {τ α ε qStar : ℝ} (hε : 0 ≤ ε) (hq : 0 < qStar) (σwSq : ℝ) :
    deriv (chiOne (hardShrink τ α ε) σwSq) qStar =
      (σwSq / √(8 * Real.pi * qStar ^ 3)) *
        (α ^ 2 * (τ - ε) * Real.exp (-(τ - ε) ^ 2 / (2 * qStar)) +
          (1 - α ^ 2) * (τ + ε) * Real.exp (-(τ + ε) ^ 2 / (2 * qStar))) := by
  have h1 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ + ε)
  have h2 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ - ε)
  have hcomb := (((h1.sub h2).const_mul (α ^ 2)).add (h1.const_sub (1 / 2))).const_mul σwSq
  refine ((hcomb.congr_deriv (by ring)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hq] with t ht
  simp only [Pi.add_apply, Pi.sub_apply]; rw [chiOne_hardShrink_eq hε ht σwSq]; ring

/-- Exemplar evaluations of $\mathrm{HardShrink}_{1, 10, 0.01}$
(Fig. `fig:further_activations`(a)). -/
theorem hardShrink_example_eval :
    hardShrink 1 10 (1 / 100) 0 = 0 ∧ hardShrink 1 10 (1 / 100) 1 = 1 / 10 ∧
      hardShrink 1 10 (1 / 100) 2 = 119 / 100 := by
  refine ⟨hardShrink_of_lt (by norm_num), ?_, ?_⟩
  · rw [hardShrink_of_mem_Icc (by norm_num) (by norm_num)]; norm_num
  · rw [hardShrink_of_gt (by norm_num) (by norm_num)]; norm_num

/-! ### Capped HardShrink activation $\mathrm{CHardShrink}_{\tau,\alpha,\epsilon,m}$ -/

/-- The capped HardShrink activation $\mathrm{CHardShrink}_{\tau,\alpha,\epsilon,m}(x)$
(`\eqref{eq:hardshrink_cap}`). -/
def cHardShrink (τ α ε m x : ℝ) : ℝ :=
  if x < τ - ε then 0 else if x ≤ τ + ε then α * (x - τ + ε)
  else if x ≤ m then x + 2 * α * ε - τ - ε else m + 2 * α * ε - τ - ε

/-- Unapplied defining equation for `cHardShrink`. -/
theorem cHardShrink_def (τ α ε m : ℝ) :
    cHardShrink τ α ε m = fun x ↦ if x < τ - ε then 0 else if x ≤ τ + ε then α * (x - τ + ε)
      else if x ≤ m then x + 2 * α * ε - τ - ε else m + 2 * α * ε - τ - ε := by rfl
/-- Pointwise piecewise formula for `cHardShrink`. -/
theorem cHardShrink_apply (τ α ε m x : ℝ) :
    cHardShrink τ α ε m x = if x < τ - ε then 0 else if x ≤ τ + ε then α * (x - τ + ε)
      else if x ≤ m then x + 2 * α * ε - τ - ε else m + 2 * α * ε - τ - ε := by rfl
/-- Strictly below $\tau - \epsilon$, `cHardShrink` vanishes. -/
@[simp] theorem cHardShrink_of_lt {τ α ε m x : ℝ} (h : x < τ - ε) : cHardShrink τ α ε m x = 0 := by
  rw [cHardShrink_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
/-- On $[\tau - \epsilon, \tau + \epsilon]$, `cHardShrink τ α ε m x = α * (x - τ + ε)`. -/
theorem cHardShrink_of_mem_Icc_ramp {τ α ε m x : ℝ} (h1 : τ - ε ≤ x) (h2 : x ≤ τ + ε) :
    cHardShrink τ α ε m x = α * (x - τ + ε) := by
  rw [cHardShrink_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h1)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
/-- On $(\tau + \epsilon, m]$ ($\epsilon \ge 0$), `cHardShrink` has unit slope. -/
theorem cHardShrink_of_mem_Ioc_mid {τ α ε m x : ℝ} (hε : 0 ≤ ε) (h1 : τ + ε < x) (h2 : x ≤ m) :
    cHardShrink τ α ε m x = x + 2 * α * ε - τ - ε := by
  rw [cHardShrink_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by linarith)),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
/-- Strictly above $m$ ($\epsilon \ge 0$, $\tau + \epsilon \le m$), `cHardShrink` saturates. -/
@[simp] theorem cHardShrink_of_gt {τ α ε m x : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (h : m < x) :
    cHardShrink τ α ε m x = m + 2 * α * ε - τ - ε := by
  rw [cHardShrink_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by linarith)),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by linarith)),
    ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h))]

private lemma cHardShrink_eq_decomp {τ α ε m : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (x : ℝ) :
    cHardShrink τ α ε m x =
      α * min (max (x - (τ - ε)) 0) (2 * ε) + min (max (x - (τ + ε)) 0) (m - (τ + ε)) := by
  rw [cHardShrink_apply]; split_ifs
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
      min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith)]; ring

/-- For $\epsilon \ge 0$ and $\tau + \epsilon \le m$, `cHardShrink τ α ε m` is continuous. -/
theorem continuous_cHardShrink {τ α ε m : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) :
    Continuous (cHardShrink τ α ε m) := by
  rw [show cHardShrink τ α ε m = fun x ↦
      α * min (max (x - (τ - ε)) 0) (2 * ε) + min (max (x - (τ + ε)) 0) (m - (τ + ε)) from
    funext (cHardShrink_eq_decomp hε hm)]; fun_prop
/-- For $\alpha \ge 0$, $\epsilon \ge 0$, $\tau + \epsilon \le m$, `cHardShrink` is nonneg. -/
theorem cHardShrink_nonneg {τ α ε m : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (x : ℝ) :
    0 ≤ cHardShrink τ α ε m x := by
  rw [cHardShrink_eq_decomp hε hm]
  exact add_nonneg (mul_nonneg hα (le_min (le_max_right _ _) (by linarith)))
    (le_min (le_max_right _ _) (by linarith))
/-- For $\alpha \ge 0$, $\epsilon \ge 0$, $\tau + \epsilon \le m$, `cHardShrink` is bounded. -/
theorem cHardShrink_le {τ α ε m : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (x : ℝ) :
    cHardShrink τ α ε m x ≤ m + 2 * α * ε - τ - ε := by
  rw [cHardShrink_eq_decomp hε hm]
  linarith [mul_le_mul_of_nonneg_left (min_le_right (max (x - (τ - ε)) 0) (2 * ε)) hα,
    min_le_right (max (x - (τ + ε)) 0) (m - (τ + ε))]
/-- For $\alpha > 0$, $\epsilon > 0$, $\tau + \epsilon \le m$, `cHardShrink = 0 ↔ x ≤ τ - ε`. -/
theorem cHardShrink_eq_zero_iff {τ α ε m x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hm : τ + ε ≤ m) :
    cHardShrink τ α ε m x = 0 ↔ x ≤ τ - ε := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    rcases le_or_gt x (τ + ε) with hle | hgt
    · rw [cHardShrink_of_mem_Icc_ramp hlt.le hle] at hx
      linarith [mul_pos hα (show 0 < x - τ + ε by linarith)]
    · have h2αε : 0 < 2 * α * ε := by positivity
      rcases le_or_gt x m with hxm | hxm
      · rw [cHardShrink_of_mem_Ioc_mid hε.le hgt hxm] at hx; linarith
      · rw [cHardShrink_of_gt hε.le hm hxm] at hx; linarith
  · rcases lt_or_eq_of_le hx with hlt | rfl
    · exact cHardShrink_of_lt hlt
    · rw [cHardShrink_of_mem_Icc_ramp le_rfl (by linarith)]; ring
/-- Gaussian sparsity probability for `cHardShrink` under $z \sim \mathcal{N}(0, 1)$. -/
theorem gaussianReal_cHardShrink_eq_zero {τ α ε m qStar : ℝ} (hq : 0 < qStar) (hα : 0 < α)
    (hε : 0 < ε) (hm : τ + ε ≤ m) :
    (gaussianReal 0 1).real {z : ℝ | cHardShrink τ α ε m (√qStar * z) = 0} =
      cdf (gaussianReal 0 1) ((τ - ε) / √qStar) :=
  gaussianReal_eq_zero_of_iff_le hq (fun _ ↦ cHardShrink_eq_zero_iff hα hε hm)

/-- Strictly below $\tau - \epsilon$, `cHardShrink τ α ε m` has derivative $0$. -/
theorem hasDerivAt_cHardShrink_of_lt {τ α ε m x : ℝ} (h : x < τ - ε) :
    HasDerivAt (cHardShrink τ α ε m) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds h] with y hy; exact cHardShrink_of_lt hy)
/-- Strictly below $\tau - \epsilon$, `deriv (cHardShrink τ α ε m) x = 0`. -/
theorem deriv_cHardShrink_of_lt {τ α ε m x : ℝ} (h : x < τ - ε) :
    deriv (cHardShrink τ α ε m) x = 0 := (hasDerivAt_cHardShrink_of_lt h).deriv
/-- On $(\tau - \epsilon, \tau + \epsilon)$, `cHardShrink τ α ε m` has derivative $\alpha$. -/
theorem hasDerivAt_cHardShrink_of_mem_Ioo_ramp {τ α ε m x : ℝ} (h1 : τ - ε < x) (h2 : x < τ + ε) :
    HasDerivAt (cHardShrink τ α ε m) α x :=
  (by simpa [mul_one] using (((hasDerivAt_id x).sub_const τ).add_const ε).const_mul α :
      HasDerivAt (fun y : ℝ ↦ α * (y - τ + ε)) α x).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds h1 h2] with y hy
        exact cHardShrink_of_mem_Icc_ramp hy.1.le hy.2.le)
/-- On $(\tau - \epsilon, \tau + \epsilon)$, `deriv (cHardShrink τ α ε m) x = α`. -/
theorem deriv_cHardShrink_of_mem_Ioo_ramp {τ α ε m x : ℝ} (h1 : τ - ε < x) (h2 : x < τ + ε) :
    deriv (cHardShrink τ α ε m) x = α := (hasDerivAt_cHardShrink_of_mem_Ioo_ramp h1 h2).deriv
/-- On $(\tau + \epsilon, m)$ ($\epsilon \ge 0$), `cHardShrink τ α ε m` has derivative $1$. -/
theorem hasDerivAt_cHardShrink_of_mem_Ioo_mid {τ α ε m x : ℝ} (hε : 0 ≤ ε) (h1 : τ + ε < x)
    (h2 : x < m) : HasDerivAt (cHardShrink τ α ε m) 1 x :=
  ((((hasDerivAt_id x).add_const (2 * α * ε)).sub_const τ).sub_const ε).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds h1 h2] with y hy
        exact cHardShrink_of_mem_Ioc_mid hε hy.1 hy.2.le)
/-- On $(\tau + \epsilon, m)$ ($\epsilon \ge 0$), `deriv (cHardShrink τ α ε m) x = 1`. -/
theorem deriv_cHardShrink_of_mem_Ioo_mid {τ α ε m x : ℝ} (hε : 0 ≤ ε) (h1 : τ + ε < x)
    (h2 : x < m) : deriv (cHardShrink τ α ε m) x = 1 :=
  (hasDerivAt_cHardShrink_of_mem_Ioo_mid hε h1 h2).deriv
/-- Strictly above $m$ ($\epsilon \ge 0$, $\tau + \epsilon \le m$), `cHardShrink` has deriv $0$. -/
theorem hasDerivAt_cHardShrink_of_gt {τ α ε m x : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (h : m < x) :
    HasDerivAt (cHardShrink τ α ε m) 0 x :=
  (hasDerivAt_const x (m + 2 * α * ε - τ - ε)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds h] with y hy; exact cHardShrink_of_gt hε hm hy)
/-- Strictly above $m$, `deriv (cHardShrink τ α ε m) x = 0`. -/
theorem deriv_cHardShrink_of_gt {τ α ε m x : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (h : m < x) :
    deriv (cHardShrink τ α ε m) x = 0 := (hasDerivAt_cHardShrink_of_gt hε hm h).deriv

/-- Left derivative $R'_{\mathrm{CHardShrink}}(1^-) = \chi_{1,\mathrm{CHardShrink}}(q^*)$. -/
theorem hasDerivWithinAt_correlationMap_cHardShrink_one {τ α ε m σwSq σbSq qStar : ℝ}
    (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap (cHardShrink τ α ε m) σwSq σbSq qStar)
      (chiOne (cHardShrink τ α ε m) σwSq qStar) (Set.Iic 1) 1 :=
  hasDerivWithinAt_corr_piecewise4 hq (continuous_cHardShrink hε hm)
    (le_trans zero_le_one (le_max_right _ _)) (a := τ - ε) (b := τ + ε) (c := m)
    (fun _ h ↦ hasDerivAt_cHardShrink_of_lt h)
    (fun _ h1 h2 ↦ hasDerivAt_cHardShrink_of_mem_Ioo_ramp h1 h2)
    (fun _ h1 h2 ↦ hasDerivAt_cHardShrink_of_mem_Ioo_mid hε h1 h2)
    (fun _ h ↦ hasDerivAt_cHardShrink_of_gt hε hm h)
    (by simp [le_trans zero_le_one (le_max_right _ _)]) (le_max_left _ _)
    (by rw [abs_one]; exact le_max_right _ _) (by simp [le_trans zero_le_one (le_max_right _ _)])

/-- Closed-form diagonal Jacobian moments $\mu_k$ ($k \ge 1$) of `cHardShrink`. -/
theorem diagJacobianMoment_cHardShrink_eq {τ α ε m qStar : ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : 0 ≤ ε)
    (hm : τ + ε ≤ m) (hq : 0 < qStar) :
    diagJacobianMoment (cHardShrink τ α ε m) qStar k =
      (α ^ (2 * k) / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) +
        (erf (m / √(2 * qStar)) - erf ((τ + ε) / √(2 * qStar))) / 2 := by
  have h := diagJacobianMoment_piecewise4 (φ := cHardShrink τ α ε m) hk
    (by linarith : τ - ε ≤ τ + ε) hm hq (fun _ h ↦ deriv_cHardShrink_of_lt h)
    (fun _ h1 h2 ↦ deriv_cHardShrink_of_mem_Ioo_ramp h1 h2)
    (fun _ h1 h2 ↦ deriv_cHardShrink_of_mem_Ioo_mid hε h1 h2)
    (fun _ h ↦ deriv_cHardShrink_of_gt hε hm h)
  rw [h, one_pow, zero_pow (by omega)]; ring
/-- Closed-form susceptibility $\chi_{1,\mathrm{CHardShrink}_{\tau,\alpha,\epsilon,m}}(q^*)$. -/
theorem chiOne_cHardShrink_eq {τ α ε m qStar : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m) (hq : 0 < qStar)
    (σwSq : ℝ) :
    chiOne (cHardShrink τ α ε m) σwSq qStar =
      σwSq * ((α ^ 2 / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) +
        (erf (m / √(2 * qStar)) - erf ((τ + ε) / √(2 * qStar))) / 2) := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, diagJacobianMoment_cHardShrink_eq le_rfl hε hm hq,
    mul_one]
/-- Strict positivity of `eocWeightVar (cHardShrink τ α ε m) qStar`. -/
theorem eocWeightVar_cHardShrink_pos {τ α ε m qStar : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m)
    (hact : (0 < ε ∧ α ≠ 0) ∨ τ + ε < m) (hq : 0 < qStar) :
    0 < eocWeightVar (cHardShrink τ α ε m) qStar := by
  rw [eocWeightVar_def, inv_pos, diagJacobianMoment_cHardShrink_eq le_rfl hε hm hq, mul_one]
  have h2q : 0 < √(2 * qStar) := by positivity
  have h1 : 0 ≤ (α ^ 2 / 2) * (erf ((τ + ε) / √(2 * qStar)) - erf ((τ - ε) / √(2 * qStar))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr
      (strictMono_erf.monotone (div_le_div_of_nonneg_right (by linarith) h2q.le)))
  have h2 : 0 ≤ (erf (m / √(2 * qStar)) - erf ((τ + ε) / √(2 * qStar))) / 2 :=
    div_nonneg (sub_nonneg.mpr
      (strictMono_erf.monotone (div_le_div_of_nonneg_right hm h2q.le))) zero_le_two
  rcases hact with ⟨hεpos, hαne⟩ | hmlt
  · linarith [mul_pos (half_pos (sq_pos_of_ne_zero hαne))
      (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right (by linarith : τ - ε < τ + ε) h2q)))]
  · linarith [half_pos (sub_pos.mpr (strictMono_erf (div_lt_div_of_pos_right hmlt h2q)))]
/-- Edge-of-Chaos training stability for `cHardShrink` on constant-variance orbits. -/
theorem isTrainingStable_cHardShrink_eoc {τ α ε m qStar : ℝ} {q : ℕ → ℝ} (hε : 0 ≤ ε)
    (hm : τ + ε ≤ m) (hact : (0 < ε ∧ α ≠ 0) ∨ τ + ε < m) (hq : 0 < qStar)
    (hconst : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable (cHardShrink τ α ε m) (eocWeightVar (cHardShrink τ α ε m) qStar) q :=
  isTrainingStable_eoc_of_pos (eocWeightVar_cHardShrink_pos hε hm hact hq) hconst

/-- Exact susceptibility derivative
$\chi'_{1,\mathrm{CHardShrink}_{\tau,\alpha,\epsilon,m}}(q^*)$. -/
theorem deriv_chiOne_cHardShrink {τ α ε m qStar : ℝ} (hε : 0 ≤ ε) (hm : τ + ε ≤ m)
    (hq : 0 < qStar) (σwSq : ℝ) :
    deriv (chiOne (cHardShrink τ α ε m) σwSq) qStar =
      (σwSq / √(8 * Real.pi * qStar ^ 3)) *
        (α ^ 2 * (τ - ε) * Real.exp (-(τ - ε) ^ 2 / (2 * qStar)) +
          (1 - α ^ 2) * (τ + ε) * Real.exp (-(τ + ε) ^ 2 / (2 * qStar)) -
          m * Real.exp (-m ^ 2 / (2 * qStar))) := by
  have h1 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ + ε)
  have h2 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ - ε)
  have h3 := hasDerivAt_erf_div_two_sqrt_two_mul hq m
  have hcomb := (((h1.sub h2).const_mul (α ^ 2)).add (h3.sub h1)).const_mul σwSq
  refine ((hcomb.congr_deriv (by ring)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hq] with t ht
  simp only [Pi.add_apply, Pi.sub_apply]; rw [chiOne_cHardShrink_eq hε hm ht σwSq]; ring

/-- Strict positivity of `fourthMomentGap (cHardShrink τ α ε m) qStar`. -/
theorem fourthMomentGap_cHardShrink_pos {τ α ε m qStar : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hm : τ + ε ≤ m) (hM : 0 < m + 2 * α * ε - τ - ε) (hq : 0 < qStar) :
    0 < fourthMomentGap (cHardShrink τ α ε m) qStar := by
  set M := m + 2 * α * ε - τ - ε
  refine fourthMomentGap_pos_of_two_intervals (continuous_cHardShrink hε hm)
    (fun z ↦ by rw [abs_of_nonneg (cHardShrink_nonneg hα hε hm z)]; exact cHardShrink_le hα hε hm z)
    (a := τ - ε - 2) (b := τ - ε - 1) (c := m + 1) (d := m + 2) (M₁ := 0) (M₂ := M ^ 2)
    (by linarith) (by linarith) (sq_pos_of_pos hM) ?_ ?_ hq
  · intro z hz; rw [cHardShrink_of_lt (by linarith [hz.2]), zero_pow (by norm_num)]
  · intro z hz; rw [cHardShrink_of_gt hε hm (by linarith [hz.1])]

/-- Exemplar evaluations of $\mathrm{CHardShrink}_{1, 10, 0.01, 2}$
(Fig. `fig:further_activations`(b)). -/
theorem cHardShrink_example_eval :
    cHardShrink 1 10 (1 / 100) 2 0 = 0 ∧ cHardShrink 1 10 (1 / 100) 2 1 = 1 / 10 ∧
      cHardShrink 1 10 (1 / 100) 2 (3 / 2) = 69 / 100 ∧
      cHardShrink 1 10 (1 / 100) 2 3 = 119 / 100 := by
  refine ⟨cHardShrink_of_lt (by norm_num), ?_, ?_, ?_⟩
  · rw [cHardShrink_of_mem_Icc_ramp (by norm_num) (by norm_num)]; norm_num
  · rw [cHardShrink_of_mem_Ioc_mid (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [cHardShrink_of_gt (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-! ### Sawtooth activation $\mathrm{Sawtooth}_{\tau,m}$ -/

/-- The sawtooth activation $\mathrm{Sawtooth}_{\tau,m}(x)$ (`\eqref{eq:sawtooth}`). -/
def sawtooth (τ m x : ℝ) : ℝ :=
  if |x - τ| > m then 0 else -Real.sign (x - τ) * (x - τ) + m

/-- Unapplied defining equation for `sawtooth`. -/
theorem sawtooth_def (τ m : ℝ) :
    sawtooth τ m = fun x ↦ if |x - τ| > m then 0 else -Real.sign (x - τ) * (x - τ) + m := by rfl
/-- Pointwise piecewise formula for `sawtooth`. -/
theorem sawtooth_apply (τ m x : ℝ) :
    sawtooth τ m x = if |x - τ| > m then 0 else -Real.sign (x - τ) * (x - τ) + m := by rfl
/-- Outside $[\tau - m, \tau + m]$, `sawtooth τ m x = 0`. -/
@[simp] theorem sawtooth_of_abs_gt {τ m x : ℝ} (h : m < |x - τ|) : sawtooth τ m x = 0 := by
  rw [sawtooth_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
/-- On $[\tau - m, \tau + m]$, `sawtooth τ m x = -Real.sign (x - τ) * (x - τ) + m`. -/
theorem sawtooth_of_abs_le {τ m x : ℝ} (h : |x - τ| ≤ m) :
    sawtooth τ m x = -Real.sign (x - τ) * (x - τ) + m := by
  rw [sawtooth_apply, ite_eq_right_iff.mpr (fun hgt ↦ absurd hgt (not_lt.mpr h))]

private lemma sign_mul_self_eq_abs (u : ℝ) : Real.sign u * u = |u| := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- Closed-form $\max$ representation $\mathrm{Sawtooth}_{\tau,m}(x) = \max(0, m - |x - \tau|)$. -/
theorem sawtooth_eq_max {τ m : ℝ} (_hm : 0 ≤ m) (x : ℝ) :
    sawtooth τ m x = max 0 (m - |x - τ|) := by
  rw [sawtooth_apply]; split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · push Not at h; rw [max_eq_right (by linarith), ← sign_mul_self_eq_abs (x - τ)]; ring
/-- For $m \ge 0$, `sawtooth τ m` is continuous on $\mathbb{R}$. -/
theorem continuous_sawtooth {τ m : ℝ} (hm : 0 ≤ m) : Continuous (sawtooth τ m) := by
  rw [show sawtooth τ m = fun x ↦ max 0 (m - |x - τ|) from funext (sawtooth_eq_max hm)]; fun_prop
/-- `sawtooth τ m x` is everywhere nonnegative. -/
theorem sawtooth_nonneg (τ m x : ℝ) : 0 ≤ sawtooth τ m x := by
  rw [sawtooth_apply]; split_ifs with h
  · exact le_rfl
  · push Not at h; rw [neg_mul, sign_mul_self_eq_abs]; linarith
/-- For $m \ge 0$, `sawtooth τ m x ≤ m`. -/
theorem sawtooth_le {τ m : ℝ} (hm : 0 ≤ m) (x : ℝ) : sawtooth τ m x ≤ m := by
  rw [sawtooth_eq_max hm]; exact max_le hm (by linarith [abs_nonneg (x - τ)])
/-- Reflection symmetry of `sawtooth τ m` about $x = \tau$. -/
theorem sawtooth_symm (τ m x : ℝ) : sawtooth τ m (2 * τ - x) = sawtooth τ m x := by
  have hsub : 2 * τ - x - τ = -(x - τ) := by ring
  rw [sawtooth_apply, sawtooth_apply, hsub, abs_neg, Real.sign_neg]; split_ifs <;> ring
/-- For $m > 0$, `sawtooth τ m x = 0 ↔ m ≤ |x - τ|`. -/
theorem sawtooth_eq_zero_iff {τ m x : ℝ} (hm : 0 < m) : sawtooth τ m x = 0 ↔ m ≤ |x - τ| := by
  rw [sawtooth_eq_max hm.le, max_eq_left_iff]; constructor <;> intro h <;> linarith

/-- Gaussian sparsity probability for `sawtooth` under $z \sim \mathcal{N}(0, 1)$. -/
theorem gaussianReal_sawtooth_eq_zero {τ m qStar : ℝ} (hq : 0 < qStar) (hm : 0 < m) :
    (gaussianReal 0 1).real {z : ℝ | sawtooth τ m (√qStar * z) = 0} =
      1 - (erf ((τ + m) / √(2 * qStar)) - erf ((τ - m) / √(2 * qStar))) / 2 := by
  have hsq : 0 < √qStar := Real.sqrt_pos.mpr hq
  set a := (τ - m) / √qStar; set b := (τ + m) / √qStar
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hsq.le
  have hset : {z : ℝ | sawtooth τ m (√qStar * z) = 0} = (Set.Ioo a b)ᶜ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, sawtooth_eq_zero_iff hm]
    rw [← not_lt, abs_lt, not_iff_not, lt_div_iff₀ hsq, div_lt_iff₀ hsq]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, Measure.real_def, prob_compl_eq_one_sub measurableSet_Ioo,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral_gaussianPDFReal_zero_one, div_sqrt_q_div_sqrt_two hq,
    div_sqrt_q_div_sqrt_two hq]

/-- Outside $[\tau - m, \tau + m]$, `sawtooth τ m` has derivative $0$. -/
theorem hasDerivAt_sawtooth_of_abs_gt {τ m x : ℝ} (h : m < |x - τ|) :
    HasDerivAt (sawtooth τ m) 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
    have hopen : IsOpen {y : ℝ | m < |y - τ|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    filter_upwards [hopen.mem_nhds h] with y hy; exact sawtooth_of_abs_gt hy)
/-- Outside $[\tau - m, \tau + m]$, `deriv (sawtooth τ m) x = 0`. -/
theorem deriv_sawtooth_of_abs_gt {τ m x : ℝ} (h : m < |x - τ|) : deriv (sawtooth τ m) x = 0 :=
  (hasDerivAt_sawtooth_of_abs_gt h).deriv
/-- On $(\tau - m, \tau)$, `sawtooth τ m` has derivative $1$. -/
theorem hasDerivAt_sawtooth_of_mem_Ioo_left {τ m x : ℝ} (h1 : τ - m < x) (h2 : x < τ) :
    HasDerivAt (sawtooth τ m) 1 x :=
  (((hasDerivAt_id x).sub_const τ).add_const m).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    rw [sawtooth_of_abs_le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩),
      Real.sign_of_neg (sub_neg.mpr hy.2)]; simp only [id_eq]; ring)
/-- On $(\tau - m, \tau)$, `deriv (sawtooth τ m) x = 1`. -/
theorem deriv_sawtooth_of_mem_Ioo_left {τ m x : ℝ} (h1 : τ - m < x) (h2 : x < τ) :
    deriv (sawtooth τ m) x = 1 := (hasDerivAt_sawtooth_of_mem_Ioo_left h1 h2).deriv
/-- On $(\tau, \tau + m)$, `sawtooth τ m` has derivative $-1$. -/
theorem hasDerivAt_sawtooth_of_mem_Ioo_right {τ m x : ℝ} (h1 : τ < x) (h2 : x < τ + m) :
    HasDerivAt (sawtooth τ m) (-1) x :=
  (((hasDerivAt_id x).sub_const τ).neg.add_const m).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    rw [sawtooth_of_abs_le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩),
      Real.sign_of_pos (sub_pos.mpr hy.1)]; simp only [Pi.neg_apply, id_eq]; ring)
/-- On $(\tau, \tau + m)$, `deriv (sawtooth τ m) x = -1`. -/
theorem deriv_sawtooth_of_mem_Ioo_right {τ m x : ℝ} (h1 : τ < x) (h2 : x < τ + m) :
    deriv (sawtooth τ m) x = -1 := (hasDerivAt_sawtooth_of_mem_Ioo_right h1 h2).deriv

/-- Left derivative $R'_{\mathrm{Sawtooth}}(1^-) = \chi_{1,\mathrm{Sawtooth}}(q^*)$. -/
theorem hasDerivWithinAt_correlationMap_sawtooth_one {τ m σwSq σbSq qStar : ℝ}
    (hm : 0 ≤ m) (hq : 0 < qStar) :
    HasDerivWithinAt (correlationMap (sawtooth τ m) σwSq σbSq qStar)
      (chiOne (sawtooth τ m) σwSq qStar) (Set.Iic 1) 1 :=
  hasDerivWithinAt_corr_piecewise4 hq (continuous_sawtooth hm) zero_le_one (M := 1)
    (a := τ - m) (b := τ) (c := τ + m)
    (fun _ h ↦ hasDerivAt_sawtooth_of_abs_gt (lt_abs.mpr (Or.inr (by linarith))))
    (fun _ h1 h2 ↦ hasDerivAt_sawtooth_of_mem_Ioo_left h1 h2)
    (fun _ h1 h2 ↦ hasDerivAt_sawtooth_of_mem_Ioo_right h1 h2)
    (fun _ h ↦ hasDerivAt_sawtooth_of_abs_gt (lt_abs.mpr (Or.inl (by linarith))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Closed-form diagonal Jacobian moments $\mu_k$ ($k \ge 1$) of `sawtooth`. -/
theorem diagJacobianMoment_sawtooth_eq {τ m qStar : ℝ} {k : ℕ} (hk : 1 ≤ k) (hm : 0 ≤ m)
    (hq : 0 < qStar) :
    diagJacobianMoment (sawtooth τ m) qStar k =
      (erf ((τ + m) / √(2 * qStar)) - erf ((τ - m) / √(2 * qStar))) / 2 := by
  have h := diagJacobianMoment_piecewise4 (φ := sawtooth τ m) hk (by linarith : τ - m ≤ τ)
    (by linarith : τ ≤ τ + m) hq
    (fun _ h ↦ deriv_sawtooth_of_abs_gt (lt_abs.mpr (Or.inr (by linarith))))
    (fun _ h1 h2 ↦ deriv_sawtooth_of_mem_Ioo_left h1 h2)
    (fun _ h1 h2 ↦ deriv_sawtooth_of_mem_Ioo_right h1 h2)
    (fun _ h ↦ deriv_sawtooth_of_abs_gt (lt_abs.mpr (Or.inl (by linarith))))
  rw [h, one_pow, pow_mul, neg_one_sq, one_pow, zero_pow (by omega)]; ring
/-- Closed-form susceptibility $\chi_{1,\mathrm{Sawtooth}_{\tau,m}}(q^*)$. -/
theorem chiOne_sawtooth_eq {τ m qStar : ℝ} (hm : 0 ≤ m) (hq : 0 < qStar) (σwSq : ℝ) :
    chiOne (sawtooth τ m) σwSq qStar =
      (σwSq / 2) * (erf ((τ + m) / √(2 * qStar)) - erf ((τ - m) / √(2 * qStar))) := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, diagJacobianMoment_sawtooth_eq le_rfl hm hq]; ring
/-- Strict positivity of `eocWeightVar (sawtooth τ m) qStar` ($m > 0$, $q^* > 0$). -/
theorem eocWeightVar_sawtooth_pos {τ m qStar : ℝ} (hm : 0 < m) (hq : 0 < qStar) :
    0 < eocWeightVar (sawtooth τ m) qStar := by
  rw [eocWeightVar_def, inv_pos, diagJacobianMoment_sawtooth_eq le_rfl hm.le hq]
  exact half_pos (sub_pos.mpr
    (strictMono_erf (div_lt_div_of_pos_right (by linarith) (by positivity))))
/-- Edge-of-Chaos training stability for `sawtooth` on constant-variance orbits. -/
theorem isTrainingStable_sawtooth_eoc {τ m qStar : ℝ} {q : ℕ → ℝ} (hm : 0 < m) (hq : 0 < qStar)
    (hconst : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable (sawtooth τ m) (eocWeightVar (sawtooth τ m) qStar) q :=
  isTrainingStable_eoc_of_pos (eocWeightVar_sawtooth_pos hm hq) hconst

/-- Exact susceptibility derivative $\chi'_{1,\mathrm{Sawtooth}_{\tau,m}}(q^*)$. -/
theorem deriv_chiOne_sawtooth {τ m qStar : ℝ} (hm : 0 ≤ m) (hq : 0 < qStar) (σwSq : ℝ) :
    deriv (chiOne (sawtooth τ m) σwSq) qStar =
      (σwSq / √(8 * Real.pi * qStar ^ 3)) *
        ((τ - m) * Real.exp (-(τ - m) ^ 2 / (2 * qStar)) -
          (τ + m) * Real.exp (-(τ + m) ^ 2 / (2 * qStar))) := by
  have h1 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ + m)
  have h2 := hasDerivAt_erf_div_two_sqrt_two_mul hq (τ - m)
  refine (((h1.sub h2).const_mul σwSq).congr_deriv (by ring) |>.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hq] with t ht
  simp only [Pi.sub_apply]; rw [chiOne_sawtooth_eq hm ht σwSq]; ring

/-- Strict positivity of `fourthMomentGap (sawtooth τ m) qStar` ($m > 0$, $q^* > 0$). -/
theorem fourthMomentGap_sawtooth_pos {τ m qStar : ℝ} (hm : 0 < m) (hq : 0 < qStar) :
    0 < fourthMomentGap (sawtooth τ m) qStar := by
  refine fourthMomentGap_pos_of_two_intervals (continuous_sawtooth hm.le)
    (fun z ↦ by rw [abs_of_nonneg (sawtooth_nonneg τ m z)]; exact sawtooth_le hm.le z)
    (a := τ + m + 1) (b := τ + m + 2) (c := τ - m / 2) (d := τ + m / 2)
    (M₁ := 0) (M₂ := (m / 2) ^ 2) (by linarith) (by linarith) (by positivity) ?_ ?_ hq
  · intro z hz
    rw [sawtooth_of_abs_gt (lt_abs.mpr (Or.inl (by linarith [hz.1]))), zero_pow (by norm_num)]
  · intro z hz
    have hval : m / 2 ≤ sawtooth τ m z := by
      rw [sawtooth_eq_max hm.le]
      have habs : |z - τ| ≤ m / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact le_trans (by linarith) (le_max_right _ _)
    exact pow_le_pow_left₀ (by positivity) hval 2

/-- Strict moment-ratio bound $\mu_2 / \mu_1^2 > 1$ for `sawtooth` ($m > 0$, $q^* > 0$). -/
theorem one_lt_diagJacobianMoment_ratio_sawtooth {τ m qStar : ℝ} (hm : 0 < m) (hq : 0 < qStar) :
    1 < diagJacobianMoment (sawtooth τ m) qStar 2 /
      (diagJacobianMoment (sawtooth τ m) qStar 1) ^ 2 := by
  set μ := (erf ((τ + m) / √(2 * qStar)) - erf ((τ - m) / √(2 * qStar))) / 2
  have hμ1 : diagJacobianMoment (sawtooth τ m) qStar 1 = μ :=
    diagJacobianMoment_sawtooth_eq le_rfl hm.le hq
  have hμ2 : diagJacobianMoment (sawtooth τ m) qStar 2 = μ :=
    diagJacobianMoment_sawtooth_eq (by omega) hm.le hq
  have hμ_pos : 0 < μ := half_pos (sub_pos.mpr
    (strictMono_erf (div_lt_div_of_pos_right (by linarith) (by positivity))))
  have hμ_lt_one : μ < 1 := by
    have h1 := erf_lt_one ((τ + m) / √(2 * qStar))
    have h2 := erf_lt_one (-((τ - m) / √(2 * qStar)))
    rw [erf_neg] at h2; simp only [μ]; linarith
  rw [hμ1, hμ2, sq, div_mul_eq_div_div, div_self hμ_pos.ne']
  exact (one_lt_div hμ_pos).mpr hμ_lt_one

/-- Exemplar evaluations of $\mathrm{Sawtooth}_{1, 1}$ (Fig. `fig:further_activations`(c)). -/
theorem sawtooth_example_eval :
    sawtooth 1 1 (-1) = 0 ∧ sawtooth 1 1 0 = 0 ∧ sawtooth 1 1 (1 / 2) = 1 / 2 ∧
      sawtooth 1 1 1 = 1 ∧ sawtooth 1 1 (3 / 2) = 1 / 2 ∧ sawtooth 1 1 2 = 0 := by
  refine ⟨sawtooth_of_abs_gt (by norm_num), ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sawtooth_eq_max (by norm_num)]; norm_num)

end Papers.arxiv_2602_05779

end

end
