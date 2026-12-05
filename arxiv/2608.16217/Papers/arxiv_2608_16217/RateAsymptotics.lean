module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Dell'Oro, Alberto Farina, Vittorino
   Pata, "Unified growth rates for operator semigroups under generalized Kreiss conditions",
   arXiv:2608.16217, https://arxiv.org/abs/2608.16217. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Rate Regimes and Sharpness Comparisons for Generalized Kreiss Bounds

This module formalizes under standard Lean axioms the four concrete resolvent growth families,
the large-time asymptotics and tail integrability of the associated Kreiss integral
$\int_2^t s / [g(s)]^2 \, \mathrm{d}s$, the resulting growth-rate bounds on
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s}$, and all strict asymptotic improvements over
classical literature estimates across the comparison tables of Dell'Oro, Farina, and Pata
(`arXiv:2608.16217`).

## Main declarations

* `Papers.arxiv_2608_16217.powerRate`: power super-linear profile $g(t) = t^\alpha$.
* `Papers.arxiv_2608_16217.logRate`: logarithmic profile $g(t) = t (\log(t + 1))^\beta$.
* `Papers.arxiv_2608_16217.doubleLogRate`: iterated logarithmic profile
  $g(t) = t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$.
* `Papers.arxiv_2608_16217.linearRate`: linear standard Kreiss profile $g(t) = C t$.
* `Papers.arxiv_2608_16217.integrableOn_powerRate_kreissIntegrand`,
  `Papers.arxiv_2608_16217.isLittleO_powerRate_miaBound`: tail integrability and strict
  improvement for $g(t) = t^\alpha$ ($\alpha > 1$).
* `Papers.arxiv_2608_16217.isEquivalent_integral_logRate_lt_half`,
  `Papers.arxiv_2608_16217.isEquivalent_integral_logRate_half`,
  `Papers.arxiv_2608_16217.integrableOn_logRate_kreissIntegrand`: complete trichotomy for
  $g(t) = t (\log(t + 1))^\beta$ across $\beta \in (0, 1/2)$, $\beta = 1/2$, and $\beta > 1/2$.
* `Papers.arxiv_2608_16217.isEquivalent_integral_doubleLogRate_lt_half`,
  `Papers.arxiv_2608_16217.isEquivalent_integral_doubleLogRate_half`,
  `Papers.arxiv_2608_16217.integrableOn_doubleLogRate_kreissIntegrand`: complete trichotomy for
  $g(t) = t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$ across $\gamma \in (0, 1/2)$, $1/2$,
  and $\gamma > 1/2$.
* `Papers.arxiv_2608_16217.isEquivalent_integral_linearRate`,
  `Papers.arxiv_2608_16217.isBigO_kreissRatio_linearRate`,
  `Papers.arxiv_2608_16217.isLittleO_linearRate_kreiss_id`: standard Kreiss integral asymptotic
  and $O(t / \sqrt{\log t})$ recovery for $g(t) = C t$ ($C \ge 1$).

## Source correspondence

* Notation (`f_1 = O(f_2)`, `f_1 = o(f_2)`, `f_1 \sim f_2`, lines 165–169 of `Amarena.tex`):
  modeled directly via Mathlib's `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, and
  `Asymptotics.IsEquivalent` along `Filter.atTop`.
* Section 3.1 and Table 1 (`Amarena.tex`, lines 245–263): `powerRate` declarations and Subsection
  3.1 theorems comparing $O(t^\alpha)$ against `\eqref{mia-est}`.
* Section 3.2 and Table 2 (`Amarena.tex`, lines 265–318): `logRate` declarations and Subsection
  3.2 theorems across $\beta \in (0, 1/2)$, $\beta = 1/2$, and $\beta > 1/2$ comparing against
  `\eqref{gen-kreiss-est}` and `\eqref{mia-est}`.
* Section 3.3 and Table 3 (`Amarena.tex`, lines 320–383): `doubleLogRate` declarations and
  Subsection 3.3 theorems across $\gamma \in (0, 1/2)$, $\gamma = 1/2$, and $\gamma > 1/2$
  comparing against `\eqref{gen-kreiss-est}` and `\eqref{mia-est}`.
* Section 3.4 and Table 4 (`Amarena.tex`, lines 385–410): `linearRate` declarations and Subsection
  3.4 theorems recovering `\eqref{arnold-est}` and `\eqref{mia-est}` and improving
  `\eqref{gen-kreiss-est}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Asymptotics

namespace Papers.arxiv_2608_16217

/-! ### Private Asymptotic, Calculus, and Integral Helpers -/

section PrivateHelpers

private lemma tendsto_log_log_atTop : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun t : ℝ ↦ Real.log (Real.log (Real.log t))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma eventually_log_pos : ∀ᶠ t : ℝ in atTop, 0 < Real.log t :=
  (eventually_gt_atTop 1).mono fun _ ht ↦ Real.log_pos ht

private lemma eventually_log_log_pos : ∀ᶠ t : ℝ in atTop, 0 < Real.log (Real.log t) :=
  tendsto_log_log_atTop.eventually_gt_atTop 0

private lemma eventually_log_log_log_pos :
    ∀ᶠ t : ℝ in atTop, 0 < Real.log (Real.log (Real.log t)) :=
  tendsto_log_log_log_atTop.eventually_gt_atTop 0

private lemma exp_exp_one_ge_two : (2 : ℝ) ≤ Real.exp (Real.exp 1) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ Real.exp 1 by linarith)]

private lemma log_pos_of_ge_exp_exp_one {s : ℝ} (hs : Real.exp (Real.exp 1) ≤ s) :
    0 < Real.log s := Real.log_pos (by linarith [exp_exp_one_ge_two])

private lemma log_log_pos_of_ge_exp_exp_one {s : ℝ} (hs : Real.exp (Real.exp 1) ≤ s) :
    0 < Real.log (Real.log s) := by
  have hlog : Real.exp 1 ≤ Real.log s := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hs
  exact Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma log_add_exp_gt_one {t : ℝ} (ht : 0 < t) : 1 < Real.log (t + Real.exp 1) :=
  (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) (by linarith))

private lemma isEquivalent_rpow_const {u v : ℝ → ℝ} (huv : u ~[atTop] v)
    (hv : ∀ᶠ t in atTop, 0 < v t) (p : ℝ) : (fun t ↦ (u t) ^ p) ~[atTop] (fun t ↦ (v t) ^ p) := by
  have hu : ∀ᶠ t in atTop, 0 < u t := huv.eventually_pos hv
  have h_ratio : Tendsto (u / v) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hv.mono fun _ h ↦ h.ne')).mp huv
  have h_pow : Tendsto (fun t ↦ (u t / v t) ^ p) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp h_ratio
  refine isEquivalent_of_tendsto_one (h_pow.congr' ?_)
  filter_upwards [hu, hv] with t htu htv using Real.div_rpow htu.le htv.le p

private lemma isEquivalent_sqrt {u v : ℝ → ℝ} (huv : u ~[atTop] v) (hv : ∀ᶠ t in atTop, 0 < v t) :
    (fun t ↦ Real.sqrt (u t)) ~[atTop] (fun t ↦ Real.sqrt (v t)) := by
  simp_rw [Real.sqrt_eq_rpow]; exact isEquivalent_rpow_const huv hv (1 / 2)

private lemma isEquivalent_log_of_tendsto_atTop {u v : ℝ → ℝ} (huv : u ~[atTop] v)
    (hv : Tendsto v atTop atTop) : (fun t ↦ Real.log (u t)) ~[atTop] (fun t ↦ Real.log (v t)) := by
  have hv_pos : ∀ᶠ t in atTop, 0 < v t := hv.eventually_gt_atTop 0
  have hu_pos : ∀ᶠ t in atTop, 0 < u t := huv.eventually_pos hv_pos
  have h_ratio : Tendsto (u / v) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp huv
  have h_log_ratio : Tendsto (fun t ↦ Real.log (u t / v t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h_ratio
  have h_log_v : Tendsto (fun t ↦ Real.log (v t)) atTop atTop := Real.tendsto_log_atTop.comp hv
  have h_div : Tendsto (fun t ↦ Real.log (u t / v t) / Real.log (v t) + 1) atTop (𝓝 1) := by
    simpa using (h_log_ratio.div_atTop h_log_v).add (tendsto_const_nhds (x := (1 : ℝ)))
  refine isEquivalent_of_tendsto_one (h_div.congr' ?_)
  filter_upwards [hu_pos, hv_pos, h_log_v.eventually_gt_atTop 0] with t htu htv hlv
  dsimp
  have hlog_eq : Real.log (u t) = Real.log (u t / v t) + Real.log (v t) := by
    rw [← Real.log_mul (div_pos htu htv).ne' htv.ne', div_mul_cancel₀ _ htv.ne']
  rw [hlog_eq, add_div, div_self hlv.ne']

private lemma isEquivalent_add_const_id (c : ℝ) : (fun t : ℝ ↦ t + c) ~[atTop] id :=
  IsEquivalent.add_const_of_norm_tendsto_atTop IsEquivalent.refl
    (tendsto_norm_atTop_atTop.comp tendsto_id)

private lemma isEquivalent_log_add_const (c : ℝ) :
    (fun t : ℝ ↦ Real.log (t + c)) ~[atTop] Real.log :=
  isEquivalent_log_of_tendsto_atTop (isEquivalent_add_const_id c) tendsto_id

private lemma isEquivalent_log_log_add_exp :
    (fun t : ℝ ↦ Real.log (Real.log (t + Real.exp 1))) ~[atTop]
      (fun t : ℝ ↦ Real.log (Real.log t)) :=
  isEquivalent_log_of_tendsto_atTop (isEquivalent_log_add_const (Real.exp 1)) Real.tendsto_log_atTop

/-- Divergent improper interval-integral asymptotic equivalence by compact-prefix splitting and
comparison with an antiderivative tending to `atTop`. -/
private lemma isEquivalent_intervalIntegral_of_hasDerivAt {a T₀ : ℝ} {f F F' : ℝ → ℝ}
    (haT : a ≤ T₀) (hf_cont : ContinuousOn f (Ici a)) (hF'_pos : ∀ s ∈ Ici T₀, 0 < F' s)
    (hF_deriv : ∀ s ∈ Ici T₀, HasDerivAt F (F' s) s) (hF_top : Tendsto F atTop atTop)
    (hf_equiv : f ~[atTop] F') : (fun t ↦ ∫ s in a..t, f s) ~[atTop] F := by
  have hF_cont : ContinuousOn F (Ici T₀) :=
    fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt
  have h_ratio : Tendsto (f / F') atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((eventually_ge_atTop T₀).mono fun s hs ↦ (hF'_pos s hs).ne')).mp
      hf_equiv
  have h_aux : ∀ {A t : ℝ}, T₀ ≤ A → A ≤ t →
      IntervalIntegrable f volume A t ∧ IntervalIntegrable F' volume A t ∧
        (∫ s in a..A, f s) + (∫ s in A..t, f s) = (∫ s in a..t, f s) ∧
        (∫ s in A..t, F' s) = F t - F A := by
    intro A t hT₀A htA
    have haA : a ≤ A := haT.trans hT₀A
    have hf_aA : IntervalIntegrable f volume a A :=
      (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc haA
    have hf_At : IntervalIntegrable f volume A t :=
      (hf_cont.mono fun x (hx : x ∈ Icc A t) ↦ haA.trans hx.1).intervalIntegrable_of_Icc htA
    have hF'_At : IntervalIntegrable F' volume A t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htA]
      exact intervalIntegral.integrableOn_deriv_of_nonneg
        (hF_cont.mono fun x (hx : x ∈ Icc A t) ↦ hT₀A.trans hx.1)
        (fun s hs ↦ hF_deriv s (hT₀A.trans hs.1.le))
        fun s hs ↦ (hF'_pos s (hT₀A.trans hs.1.le)).le
    refine ⟨hf_At, hF'_At, intervalIntegral.integral_add_adjacent_intervals hf_aA hf_At, ?_⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) hF'_At
    rw [uIcc_of_le htA] at hs
    exact hF_deriv s (hT₀A.trans hs.1)
  refine isEquivalent_of_tendsto_one (tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩)
  · set ε := (1 - b) / 2
    obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp ((tendsto_order.mp h_ratio).1 (1 - ε) (by grind))
    set A := max T₀ A₁
    have hT₀A : T₀ ≤ A := le_max_left _ _
    set C₀ := (∫ s in a..A, f s) - (1 - ε) * F A
    have h_lim : Tendsto (fun t ↦ C₀ / F t + (1 - ε)) atTop (𝓝 (1 - ε)) := by
      simpa using (tendsto_const_nhds.div_atTop hF_top).add tendsto_const_nhds
    filter_upwards [eventually_ge_atTop A, hF_top.eventually_gt_atTop 0,
      (tendsto_order.mp h_lim).1 b (by grind)] with t htA hFt_pos hbt
    obtain ⟨hf_At, hF'_At, h_split, h_ftc⟩ := h_aux hT₀A htA
    have h_mono : (1 - ε) * (F t - F A) ≤ ∫ s in A..t, f s := by
      rw [← h_ftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on htA (hF'_At.const_mul _) hf_At fun s hs ↦
        ((lt_div_iff₀ (hF'_pos s (hT₀A.trans hs.1))).mp (hA₁ s ((le_max_right _ _).trans hs.1))).le
    have h_num : C₀ + (1 - ε) * F t ≤ ∫ s in a..t, f s := by linarith
    exact hbt.trans_le ((by field_simp [hFt_pos.ne'] :
      C₀ / F t + (1 - ε) = (C₀ + (1 - ε) * F t) / F t).trans_le
      (div_le_div_of_nonneg_right h_num hFt_pos.le))
  · set ε := (b - 1) / 2
    obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp ((tendsto_order.mp h_ratio).2 (1 + ε) (by grind))
    set A := max T₀ A₁
    have hT₀A : T₀ ≤ A := le_max_left _ _
    set C₀ := (∫ s in a..A, f s) - (1 + ε) * F A
    have h_lim : Tendsto (fun t ↦ C₀ / F t + (1 + ε)) atTop (𝓝 (1 + ε)) := by
      simpa using (tendsto_const_nhds.div_atTop hF_top).add tendsto_const_nhds
    filter_upwards [eventually_ge_atTop A, hF_top.eventually_gt_atTop 0,
      (tendsto_order.mp h_lim).2 b (by grind)] with t htA hFt_pos hbt
    obtain ⟨hf_At, hF'_At, h_split, h_ftc⟩ := h_aux hT₀A htA
    have h_mono : ∫ s in A..t, f s ≤ (1 + ε) * (F t - F A) := by
      rw [← h_ftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on htA hf_At (hF'_At.const_mul _) fun s hs ↦
        ((div_lt_iff₀ (hF'_pos s (hT₀A.trans hs.1))).mp (hA₁ s ((le_max_right _ _).trans hs.1))).le
    have h_num : ∫ s in a..t, f s ≤ C₀ + (1 + ε) * F t := by linarith
    exact lt_of_le_of_lt ((div_le_div_of_nonneg_right h_num hFt_pos.le).trans_eq
      (by field_simp [hFt_pos.ne'])) hbt

/-- Convergent tail integrability on `(a, ∞)` from continuity on `[a, ∞)` and an asymptotic
big-O comparison against an integrable tail majorant on `(T₀, ∞)`. -/
private lemma integrableOn_Ioi_of_isBigO {a T₀ : ℝ} {f F' : ℝ → ℝ} (haT : a ≤ T₀)
    (hf_cont : ContinuousOn f (Ici a)) (h_bigO : f =O[atTop] F')
    (hF'_int : IntegrableOn F' (Ioi T₀)) :
    IntegrableOn f (Ioi a) := by
  obtain ⟨C, hC_ev⟩ := h_bigO.bound
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp hC_ev
  set A := max T₀ A₁
  have hT₀A : T₀ ≤ A := le_max_left _ _
  have haA : a ≤ A := haT.trans hT₀A
  rw [← Ioc_union_Ioi_eq_Ioi haA]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc haA).1
  · have hF'_A : IntegrableOn (fun s ↦ max C 0 * ‖F' s‖) (Ioi A) :=
      ((hF'_int.mono_set (Ioi_subset_Ioi hT₀A)).norm).const_mul (max C 0)
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi A)) :=
      (hf_cont.mono fun x (hx : x ∈ Ioi A) ↦ haA.trans hx.out.le).aestronglyMeasurable
        measurableSet_Ioi
    refine Integrable.mono' hF'_A hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsA₁ : A₁ ≤ s := (le_max_right _ _).trans hs.out.le
    exact (hA₁ s hsA₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma continuousOn_kreissIntegrand_of_pos {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 2)) (hg_pos : ∀ s ∈ Ici (2 : ℝ), 0 < g s) :
    ContinuousOn (fun s ↦ s / (g s) ^ 2) (Ici 2) :=
  continuousOn_id.div (hg_cont.pow 2) fun s hs ↦ pow_ne_zero 2 (hg_pos s hs).ne'

/-- If `f` is continuous and strictly positive on `[2, ∞)`, then `(∫ s in 2..t, f s)⁻¹ = O(1)` as
`t → ∞`, hence `g(t) / √(∫ s in 2..t, f s) = O(G(t))` whenever `g = O(G)`. -/
private lemma isBigO_div_sqrt_integral_of_pos {f g G : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 2)) (hf_pos : ∀ s ∈ Ici (2 : ℝ), 0 < f s) (hg : g =O[atTop] G) :
    (fun t ↦ g t / Real.sqrt (∫ s in (2 : ℝ)..t, f s)) =O[atTop] G := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (2 : ℝ) ≤ 3)) (hf_cont.mono Icc_subset_Ici_self)
  have hm_pos : 0 < f x₀ := hf_pos x₀ (Icc_subset_Ici_self hx₀_mem)
  have h_int_ge : ∀ t ≥ (3 : ℝ), f x₀ ≤ ∫ s in (2 : ℝ)..t, f s := fun t ht ↦ by
    have hf_23 : IntervalIntegrable f volume 2 3 :=
      (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by norm_num)
    have hf_3t : IntervalIntegrable f volume 3 t :=
      (hf_cont.mono fun x (hx : x ∈ Icc 3 t) ↦
        show (2 : ℝ) ≤ x by linarith [hx.1]).intervalIntegrable_of_Icc ht
    have h_split := intervalIntegral.integral_add_adjacent_intervals hf_23 hf_3t
    have h_low : f x₀ ≤ ∫ s in (2 : ℝ)..3, f s := by
      rw [show f x₀ = ∫ _ in (2 : ℝ)..3, f x₀ by simp; ring]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hf_23
        fun s hs ↦ hx₀_min hs
    have h_nonneg : 0 ≤ ∫ s in (3 : ℝ)..t, f s :=
      intervalIntegral.integral_nonneg ht fun s (hs : s ∈ Icc 3 t) ↦
        (hf_pos s (show (2 : ℝ) ≤ s by linarith [hs.1])).le
    linarith
  have h_inv : (fun t ↦ (Real.sqrt (∫ s in (2 : ℝ)..t, f s))⁻¹) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (Real.sqrt (f x₀))⁻¹ ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_one, mul_one]
    exact inv_anti₀ (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt (h_int_ge t ht))
  simpa [div_eq_mul_inv] using hg.mul h_inv

/-- Transfers `g =O G` and `Λ ~ L / c` (`c > 0`, `L > 0` eventually) into `g / √Λ =O G / √L`. -/
private lemma isBigO_div_sqrt_of_isEquivalent {g G Λ L : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : g =O[atTop] G) (hΛ : Λ ~[atTop] fun t ↦ L t / c)
    (hL : ∀ᶠ t in atTop, 0 < L t) :
    (fun t ↦ g t / Real.sqrt (Λ t)) =O[atTop] (fun t ↦ G t / Real.sqrt (L t)) := by
  have h_sqrt := isEquivalent_sqrt hΛ (hL.mono fun _ ht ↦ div_pos ht hc)
  have h_inv : (fun t ↦ (Real.sqrt (Λ t))⁻¹) =O[atTop] (fun t ↦ (Real.sqrt (L t))⁻¹) := by
    have h2 : (fun t ↦ (Real.sqrt (L t / c))⁻¹) =ᶠ[atTop]
        (fun t ↦ Real.sqrt c * (Real.sqrt (L t))⁻¹) := by
      filter_upwards [hL] with t ht using by rw [Real.sqrt_div ht.le, inv_div, div_eq_mul_inv]
    exact (h_sqrt.inv.trans_eventuallyEq h2).isBigO.trans ((isBigO_refl _ _).const_mul_left _)
  simpa only [div_eq_mul_inv] using hg.mul h_inv

/-- Whenever `Tendsto B atTop atTop`, dividing any profile `A` by `√(B t)` yields `o(A)`. -/
private lemma isLittleO_div_sqrt_self (A : ℝ → ℝ) {B : ℝ → ℝ} (hB : Tendsto B atTop atTop) :
    (fun t ↦ A t / Real.sqrt (B t)) =o[atTop] A := by
  have h_sqrt_top : Tendsto (fun t ↦ Real.sqrt (B t)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]; exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hB
  have h_inv_zero : (fun t ↦ (Real.sqrt (B t))⁻¹) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr h_sqrt_top.inv_tendsto_atTop
  simpa only [div_eq_mul_inv, mul_one] using (isBigO_refl A atTop).mul_isLittleO h_inv_zero

/-- Whenever `Tendsto B atTop atTop` and `p < q`, `A * B ^ p =o[atTop] A * B ^ q`. -/
private lemma isLittleO_mul_rpow_of_lt (A : ℝ → ℝ) {B : ℝ → ℝ} (hB : Tendsto B atTop atTop)
    {p q : ℝ} (hpq : p < q) : (fun t ↦ A t * (B t) ^ p) =o[atTop] (fun t ↦ A t * (B t) ^ q) := by
  have h_diff : Tendsto (fun t ↦ (B t) ^ (-(q - p))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp hB
  refine (isBigO_refl A atTop).mul_isLittleO (isLittleO_of_tendsto' ?_ (h_diff.congr' ?_))
  · filter_upwards [hB.eventually_gt_atTop 0] with _ ht hzero using
      absurd hzero (Real.rpow_pos_of_pos ht q).ne'
  · filter_upwards [hB.eventually_gt_atTop 0] with _ ht using by rw [← Real.rpow_sub ht, neg_sub]

private lemma hasDerivAt_log_rpow_div {p s : ℝ} (hp : p ≠ 0) (hs : 2 ≤ s) :
    HasDerivAt (fun x ↦ (Real.log x) ^ p / p) ((Real.log s) ^ (p - 1) / s) s := by
  have hs_pos : 0 < s := by linarith
  convert (((Real.hasDerivAt_log hs_pos.ne').rpow_const (p := p)
    (Or.inl (Real.log_pos (by linarith)).ne')).div_const p) using 1
  field_simp [hp, hs_pos.ne']

private lemma hasDerivAt_log_log_rpow_div {p s : ℝ} (hp : p ≠ 0) (hs : Real.exp (Real.exp 1) ≤ s) :
    HasDerivAt (fun x ↦ (Real.log (Real.log x)) ^ p / p)
      ((Real.log (Real.log s)) ^ (p - 1) / (s * Real.log s)) s := by
  have hs_pos : 0 < s := by linarith [exp_exp_one_ge_two]
  have hlog_pos : 0 < Real.log s := log_pos_of_ge_exp_exp_one hs
  have hd_llog : HasDerivAt (fun x ↦ Real.log (Real.log x)) ((Real.log s)⁻¹ * s⁻¹) s :=
    (Real.hasDerivAt_log hlog_pos.ne').comp s (Real.hasDerivAt_log hs_pos.ne')
  convert ((hd_llog.rpow_const (p := p)
    (Or.inl (log_log_pos_of_ge_exp_exp_one hs).ne')).div_const p) using 1
  field_simp [hp, hs_pos.ne', hlog_pos.ne']

end PrivateHelpers

/-! ### Rate Families and Monotonicity Properties -/

/-- Power super-linear Kreiss rate family $g(t) = t^\alpha$. -/
def powerRate (α t : ℝ) : ℝ := t ^ α

/-- Unfolding equation for `powerRate` as a function of time. -/
theorem powerRate_def (α : ℝ) : powerRate α = fun t ↦ t ^ α := by rfl

@[simp, grind =]
theorem powerRate_apply (α t : ℝ) : powerRate α t = t ^ α := by rfl

/-- `powerRate α` is strictly positive on `(0, ∞)`. -/
theorem powerRate_pos {α t : ℝ} (ht : 0 < t) : 0 < powerRate α t :=
  Real.rpow_pos_of_pos ht α

/-- `powerRate α` is monotone non-decreasing on `(0, ∞)` whenever `0 ≤ α`. -/
theorem powerRate_monotoneOn {α : ℝ} (hα : 0 ≤ α) : MonotoneOn (powerRate α) (Ioi 0) :=
  fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha.out.le hab hα

/-- The normalized quotient $t \mapsto t^\alpha / t$ is monotone non-decreasing on `(0, ∞)`
whenever `1 ≤ α`. -/
theorem powerRate_div_monotoneOn {α : ℝ} (hα : 1 ≤ α) :
    MonotoneOn (fun t ↦ powerRate α t / t) (Ioi 0) := by
  intro a ha b hb hab
  dsimp [powerRate]
  rw [← Real.rpow_sub_one ha.out.ne', ← Real.rpow_sub_one hb.out.ne']
  exact Real.rpow_le_rpow ha.out.le hab (sub_nonneg.mpr hα)

/-- Logarithmic fine super-linear Kreiss rate family $g(t) = t (\log(t + 1))^\beta$. -/
def logRate (β t : ℝ) : ℝ := t * (Real.log (t + 1)) ^ β

/-- Unfolding equation for `logRate` as a function of time. -/
theorem logRate_def (β : ℝ) : logRate β = fun t ↦ t * (Real.log (t + 1)) ^ β := by rfl

@[simp, grind =]
theorem logRate_apply (β t : ℝ) : logRate β t = t * (Real.log (t + 1)) ^ β := by rfl

/-- At the critical exponent $\beta = 1/2$, `logRate (1 / 2) t` coincides with
$t \sqrt{\log(t + 1)}$ (where for $t \ge 0$, $\log(t + 1) \ge 0$). -/
theorem logRate_one_half (t : ℝ) : logRate (1 / 2) t = t * Real.sqrt (Real.log (t + 1)) := by
  rw [logRate_apply, Real.sqrt_eq_rpow]

/-- Function-level identity `logRate (1 / 2) = fun t ↦ t * √(log(t + 1))`. -/
theorem logRate_one_half_eq : logRate (1 / 2) = fun t ↦ t * Real.sqrt (Real.log (t + 1)) :=
  funext logRate_one_half

/-- `logRate β` is strictly positive on `(0, ∞)`. -/
theorem logRate_pos {β t : ℝ} (ht : 0 < t) : 0 < logRate β t :=
  mul_pos ht (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) β)

/-- The normalized quotient $t \mapsto \mathrm{logRate}\,\beta\,t / t$ is monotone non-decreasing
on `(0, ∞)` whenever `0 ≤ β`. -/
theorem logRate_div_monotoneOn {β : ℝ} (hβ : 0 ≤ β) :
    MonotoneOn (fun t ↦ logRate β t / t) (Ioi 0) := by
  intro a ha b hb hab
  dsimp [logRate]
  rw [mul_div_cancel_left₀ _ ha.out.ne', mul_div_cancel_left₀ _ hb.out.ne']
  exact Real.rpow_le_rpow (Real.log_pos (by linarith [ha.out])).le
    (Real.log_le_log (by linarith [ha.out]) (by linarith)) hβ

/-- `logRate β` is monotone non-decreasing on `(0, ∞)` whenever `0 ≤ β`. -/
theorem logRate_monotoneOn {β : ℝ} (hβ : 0 ≤ β) : MonotoneOn (logRate β) (Ioi 0) := by
  intro a ha _ _ hab
  have hlog_a : 0 < Real.log (a + 1) := Real.log_pos (by linarith [ha.out])
  exact mul_le_mul hab
    (Real.rpow_le_rpow hlog_a.le (Real.log_le_log (by linarith [ha.out]) (by linarith)) hβ)
    (Real.rpow_nonneg hlog_a.le β) (ha.out.le.trans hab)

/-- Double-logarithmic finer super-linear Kreiss rate family
$g(t) = t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma$. -/
def doubleLogRate (γ t : ℝ) : ℝ :=
  t * Real.sqrt (Real.log (t + 1)) * (Real.log (Real.log (t + Real.exp 1))) ^ γ

/-- Unfolding equation for `doubleLogRate` as a function of time. -/
theorem doubleLogRate_def (γ : ℝ) :
    doubleLogRate γ =
      fun t ↦ t * Real.sqrt (Real.log (t + 1)) * (Real.log (Real.log (t + Real.exp 1))) ^ γ := by
  rfl

@[simp, grind =]
theorem doubleLogRate_apply (γ t : ℝ) :
    doubleLogRate γ t =
      t * Real.sqrt (Real.log (t + 1)) * (Real.log (Real.log (t + Real.exp 1))) ^ γ := by rfl

/-- At the critical exponent $\gamma = 1/2$, `doubleLogRate (1 / 2) t` coincides with
$t \sqrt{\log(t + 1)} \sqrt{\log \log(t + e)}$ (where for $t \ge 0$, both radicands are
nonnegative). -/
theorem doubleLogRate_one_half (t : ℝ) :
    doubleLogRate (1 / 2) t =
      t * Real.sqrt (Real.log (t + 1)) * Real.sqrt (Real.log (Real.log (t + Real.exp 1))) := by
  rw [doubleLogRate_apply, ← Real.sqrt_eq_rpow]

/-- Function-level identity
`doubleLogRate (1 / 2) = fun t ↦ t * √(log(t + 1)) * √(log(log(t + e)))`. -/
theorem doubleLogRate_one_half_eq :
    doubleLogRate (1 / 2) =
      fun t ↦ t * Real.sqrt (Real.log (t + 1)) *
        Real.sqrt (Real.log (Real.log (t + Real.exp 1))) :=
  funext doubleLogRate_one_half

/-- `doubleLogRate γ` is strictly positive on `(0, ∞)`. -/
theorem doubleLogRate_pos {γ t : ℝ} (ht : 0 < t) : 0 < doubleLogRate γ t := by
  have hlog1 : 0 < Real.log (t + 1) := Real.log_pos (by linarith)
  have hllog : 0 < Real.log (Real.log (t + Real.exp 1)) := Real.log_pos (log_add_exp_gt_one ht)
  exact mul_pos (mul_pos ht (Real.sqrt_pos.mpr hlog1)) (Real.rpow_pos_of_pos hllog γ)

/-- The normalized quotient $t \mapsto \mathrm{doubleLogRate}\,\gamma\,t / t$ is monotone
non-decreasing on `(0, ∞)` whenever `0 ≤ γ`. -/
theorem doubleLogRate_div_monotoneOn {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (fun t ↦ doubleLogRate γ t / t) (Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := ha.out
  have hb_pos : 0 < b := hb.out
  have h_eq : ∀ x : ℝ, 0 < x → doubleLogRate γ x / x =
      Real.sqrt (Real.log (x + 1)) * (Real.log (Real.log (x + Real.exp 1))) ^ γ := fun x hx ↦ by
    rw [doubleLogRate_apply, mul_assoc, mul_div_cancel_left₀ _ hx.ne']
  dsimp
  rw [h_eq a ha_pos, h_eq b hb_pos]
  have hllog_a : 0 < Real.log (Real.log (a + Real.exp 1)) :=
    Real.log_pos (log_add_exp_gt_one ha_pos)
  have hllog_le : Real.log (Real.log (a + Real.exp 1)) ≤ Real.log (Real.log (b + Real.exp 1)) :=
    Real.log_le_log (by linarith [log_add_exp_gt_one ha_pos])
      (Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith))
  exact mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith)))
    (Real.rpow_le_rpow hllog_a.le hllog_le hγ) (Real.rpow_nonneg hllog_a.le γ) (Real.sqrt_nonneg _)

/-- `doubleLogRate γ` is monotone non-decreasing on `(0, ∞)` whenever `0 ≤ γ`. -/
theorem doubleLogRate_monotoneOn {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (doubleLogRate γ) (Ioi 0) := by
  intro a ha b hb hab
  have h_div := doubleLogRate_div_monotoneOn hγ ha hb hab
  dsimp at h_div
  rw [show doubleLogRate γ a = a * (doubleLogRate γ a / a) from (mul_div_cancel₀ _ ha.out.ne').symm,
      show doubleLogRate γ b = b * (doubleLogRate γ b / b) from (mul_div_cancel₀ _ hb.out.ne').symm]
  exact mul_le_mul hab h_div (div_nonneg (doubleLogRate_pos ha.out).le ha.out.le) hb.out.le

/-- Linear standard Kreiss rate family $g(t) = C t$. -/
def linearRate (C t : ℝ) : ℝ := C * t

/-- Unfolding equation for `linearRate` as a function of time. -/
theorem linearRate_def (C : ℝ) : linearRate C = fun t ↦ C * t := by rfl

@[simp, grind =]
theorem linearRate_apply (C t : ℝ) : linearRate C t = C * t := by rfl

/-- `linearRate C` is strictly positive on `(0, ∞)` whenever `0 < C`. -/
theorem linearRate_pos {C t : ℝ} (hC : 0 < C) (ht : 0 < t) : 0 < linearRate C t := mul_pos hC ht

/-- `linearRate C` is monotone non-decreasing on `(0, ∞)` whenever `0 ≤ C`. -/
theorem linearRate_monotoneOn {C : ℝ} (hC : 0 ≤ C) : MonotoneOn (linearRate C) (Ioi 0) :=
  fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hC

/-- The normalized quotient $t \mapsto (C t) / t$ is constant (hence monotone non-decreasing) on
`(0, ∞)`. -/
theorem linearRate_div_monotoneOn (C : ℝ) :
    MonotoneOn (fun t ↦ linearRate C t / t) (Ioi 0) := fun a ha b hb _ ↦ by
  dsimp [linearRate]
  rw [mul_div_cancel_right₀ C ha.out.ne', mul_div_cancel_right₀ C hb.out.ne']

/-! ### Power Super-Linear Growth (`1 < α`) -/

private lemma continuousOn_powerRate_kreissIntegrand (α : ℝ) :
    ContinuousOn (fun s ↦ s / (powerRate α s) ^ 2) (Ici 2) :=
  continuousOn_kreissIntegrand_of_pos
    (fun s hs ↦ (Real.continuousAt_rpow_const s α
      (Or.inl (by linarith [hs.out]))).continuousWithinAt)
    fun _ hs ↦ powerRate_pos (by linarith [hs.out])

/-- For $\alpha > 1$, the Kreiss integrand $s \mapsto s / (t^\alpha)^2 = s^{1 - 2\alpha}$ is
integrable on $(2, \infty)$. -/
theorem integrableOn_powerRate_kreissIntegrand {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun s ↦ s / (powerRate α s) ^ 2) (Ioi 2) := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * α < -1) zero_lt_two).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioi
  have hs_pos : 0 < s := by linarith [hs.out]
  dsimp [powerRate]
  rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs_pos.le,
    show s / s ^ (α * (2 : ℕ)) = s ^ (1 : ℝ) / s ^ (2 * α) by simp [mul_comm],
    ← Real.rpow_sub hs_pos]

/-- For every $\alpha \in \mathbb{R}$, the Kreiss ratio for `powerRate α` satisfies
$t^\alpha / \sqrt{\int_2^t s / (s^\alpha)^2 \, \mathrm{d}s} = O(t^\alpha)$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_powerRate (α : ℝ) :
    (fun t ↦ powerRate α t / Real.sqrt (∫ s in (2 : ℝ)..t, s / (powerRate α s) ^ 2)) =O[atTop]
      powerRate α :=
  isBigO_div_sqrt_integral_of_pos (continuousOn_powerRate_kreissIntegrand α)
    (fun _ hs ↦ div_pos (by linarith [hs.out])
      (sq_pos_of_pos (powerRate_pos (by linarith [hs.out]))))
    (isBigO_refl _ _)

/-- For $t > 0$, the modified resolvent bound $g(t) (g(t) / t) / \sqrt{\log t}$ for `powerRate α` is
asymptotically equivalent (and eventually equal) to $t^{2\alpha - 1} / \sqrt{\log t}$. -/
theorem isEquivalent_miaBound_powerRate (α : ℝ) :
    (fun t ↦ powerRate α t * (powerRate α t / t) / Real.sqrt (Real.log t)) ~[atTop]
      (fun t ↦ t ^ (2 * α - 1) / Real.sqrt (Real.log t)) := by
  refine EventuallyEq.isEquivalent ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [powerRate]
  rw [← Real.rpow_sub_one ht.ne', ← Real.rpow_add ht, show α + (α - 1) = 2 * α - 1 by ring]

/-- For $\alpha > 1$, $t^\alpha = o(t^{2\alpha - 1} / \sqrt{\log t})$ as $t \to \infty$,
establishing that $O(t^\alpha)$ is strictly sharper than $O(t^{2\alpha - 1} / \sqrt{\log t})$. -/
theorem isLittleO_powerRate_miaBound {α : ℝ} (hα : 1 < α) :
    powerRate α =o[atTop] (fun t ↦ t ^ (2 * α - 1) / Real.sqrt (Real.log t)) := by
  have h_log : (fun t ↦ (Real.log t) ^ (1 / 2 : ℝ)) =o[atTop] (fun t ↦ t ^ (α - 1)) :=
    isLittleO_log_rpow_rpow_atTop (1 / 2) (sub_pos.mpr hα)
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht hzero
    exact absurd hzero (div_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.sqrt_pos.mpr (Real.log_pos ht))).ne'
  · refine h_log.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    dsimp [powerRate]
    rw [← Real.sqrt_eq_rpow, show (2 * α - 1 : ℝ) = (α - 1) + α by ring, Real.rpow_add ht_pos]
    field_simp [(Real.rpow_pos_of_pos ht_pos α).ne', (Real.rpow_pos_of_pos ht_pos (α - 1)).ne',
      (Real.sqrt_pos.mpr (Real.log_pos ht)).ne']

/-! ### Fine Super-Linear Growth (`0 < β`) -/

private lemma continuousOn_logRate_kreissIntegrand (β : ℝ) :
    ContinuousOn (fun s ↦ s / (logRate β s) ^ 2) (Ici 2) := by
  have h_log : ContinuousOn (fun s ↦ Real.log (s + 1)) (Ici 2) :=
    (continuousOn_id.add continuousOn_const).log fun s hs ↦ by dsimp; linarith [hs.out]
  exact continuousOn_kreissIntegrand_of_pos
    (continuousOn_id.mul (h_log.rpow_const fun _ hs ↦
      Or.inl (Real.log_pos (by linarith [hs.out])).ne'))
    fun _ hs ↦ logRate_pos (by linarith [hs.out])

/-- Asymptotic equivalence $t (\log(t + 1))^\beta \sim t (\log t)^\beta$ as $t \to \infty$. -/
theorem logRate_isEquivalent (β : ℝ) : logRate β ~[atTop] (fun t ↦ t * (Real.log t) ^ β) :=
  IsEquivalent.refl.mul
    (isEquivalent_rpow_const (isEquivalent_log_add_const 1) eventually_log_pos β)

private lemma isEquivalent_logRate_kreissIntegrand (β : ℝ) :
    (fun s ↦ s / (logRate β s) ^ 2) ~[atTop] (fun s ↦ (Real.log s) ^ (-2 * β) / s) := by
  refine ((IsEquivalent.refl (u := id)).div ((logRate_isEquivalent β).pow 2)).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos hs
  dsimp only [Pi.div_apply, Pi.pow_apply, id_eq]
  rw [mul_pow, ← Real.rpow_natCast ((Real.log s) ^ β) 2, ← Real.rpow_mul hlog_pos.le,
    show (-2 : ℝ) * β = -(2 * β) by ring, Real.rpow_neg hlog_pos.le,
    show β * (2 : ℕ) = 2 * β by push_cast; ring]
  field_simp [hs_pos.ne', (Real.rpow_pos_of_pos hlog_pos (2 * β)).ne']

/-- Asymptotic equivalence of the modified resolvent bound
$g(t) (g(t) / t) / \sqrt{\log t} \sim t (\log t)^{2\beta - 1/2}$ for `logRate β`. -/
theorem isEquivalent_miaBound_logRate (β : ℝ) :
    (fun t ↦ logRate β t * (logRate β t / t) / Real.sqrt (Real.log t)) ~[atTop]
      (fun t ↦ t * (Real.log t) ^ (2 * β - 1 / 2)) := by
  have h_num := (logRate_isEquivalent β).mul
    ((logRate_isEquivalent β).div (IsEquivalent.refl (u := id)))
  refine (h_num.div (IsEquivalent.refl (u := fun t ↦ Real.sqrt (Real.log t)))).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  dsimp only [Pi.div_apply, Pi.mul_apply, id_eq]
  rw [mul_div_cancel_left₀ _ ht_pos.ne', mul_assoc, ← Real.rpow_add hlog_pos,
    Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hlog_pos]
  ring_nf

/-- For $\beta < 1/2$, the Kreiss integral for `logRate β` satisfies
$\int_2^t s / [g(s)]^2 \, \mathrm{d}s \sim (\log t)^{1 - 2\beta} / (1 - 2\beta)$ as
$t \to \infty$. -/
theorem isEquivalent_integral_logRate_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    (fun t ↦ ∫ s in (2 : ℝ)..t, s / (logRate β s) ^ 2) ~[atTop]
      (fun t ↦ (Real.log t) ^ (1 - 2 * β) / (1 - 2 * β)) := by
  have hp : 0 < 1 - 2 * β := by linarith
  refine isEquivalent_intervalIntegral_of_hasDerivAt (F' := fun s ↦ (Real.log s) ^ (-2 * β) / s)
    le_rfl (continuousOn_logRate_kreissIntegrand β)
    (fun _ hs ↦ div_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith [hs.out])) _)
      (by linarith [hs.out]))
    (fun _ hs ↦ by
      simpa [show (1 - 2 * β) - 1 = -2 * β by ring] using hasDerivAt_log_rpow_div hp.ne' hs)
    (((tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop).atTop_div_const hp)
    (isEquivalent_logRate_kreissIntegrand β)

/-- For $\beta < 1/2$, the Kreiss ratio for `logRate β` satisfies
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} =
O(t (\log t)^\beta / \sqrt{(\log t)^{1 - 2\beta}})$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_logRate_lt_half {β : ℝ} (hβ : β < 1 / 2) :
    (fun t ↦ logRate β t / Real.sqrt (∫ s in (2 : ℝ)..t, s / (logRate β s) ^ 2)) =O[atTop]
      (fun t ↦ t * (Real.log t) ^ β / Real.sqrt ((Real.log t) ^ (1 - 2 * β))) :=
  isBigO_div_sqrt_of_isEquivalent (by linarith : 0 < 1 - 2 * β)
    (logRate_isEquivalent β).isBigO (isEquivalent_integral_logRate_lt_half hβ)
    (eventually_log_pos.mono fun _ ht ↦ Real.rpow_pos_of_pos ht _)

/-- For $\beta < 1/2$, $t (\log t)^\beta / \sqrt{(\log t)^{1 - 2\beta}} = o(t (\log t)^\beta)$ as
$t \to \infty$, establishing strict improvement over $O(t (\log t)^\beta)$. -/
theorem isLittleO_logRate_lt_half_genKreiss {β : ℝ} (hβ : β < 1 / 2) :
    (fun t ↦ t * (Real.log t) ^ β / Real.sqrt ((Real.log t) ^ (1 - 2 * β))) =o[atTop]
      (fun t ↦ t * (Real.log t) ^ β) :=
  isLittleO_div_sqrt_self _
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * β)).comp Real.tendsto_log_atTop)

/-- At the critical exponent $\beta = 1/2$ ($g(t) = t \sqrt{\log(t + 1)}$), the Kreiss integral
satisfies $\int_2^t s / [g(s)]^2 \, \mathrm{d}s \sim \log \log t$ as $t \to \infty$. -/
theorem isEquivalent_integral_logRate_half :
    (fun t ↦ ∫ s in (2 : ℝ)..t, s / (logRate (1 / 2) s) ^ 2) ~[atTop]
      (fun t ↦ Real.log (Real.log t)) := by
  refine isEquivalent_intervalIntegral_of_hasDerivAt (F' := fun s ↦ (s * Real.log s)⁻¹)
    le_rfl (continuousOn_logRate_kreissIntegrand (1 / 2))
    (fun _ hs ↦ inv_pos.mpr (mul_pos (by linarith [hs.out]) (Real.log_pos (by linarith [hs.out]))))
    ?_ tendsto_log_log_atTop ?_
  · intro s hs
    have hs_pos : 0 < s := by linarith [hs.out]
    have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith [hs.out])
    convert (Real.hasDerivAt_log hlog_pos.ne').comp s (Real.hasDerivAt_log hs_pos.ne') using 1
    · rfl
    · rw [mul_inv, mul_comm]
  · refine (isEquivalent_logRate_kreissIntegrand (1 / 2)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    rw [show (-2 : ℝ) * (1 / 2) = -1 by ring, Real.rpow_neg_one]
    field_simp [(by linarith : s ≠ 0), (Real.log_pos hs).ne']

/-- At $\beta = 1/2$, the Kreiss ratio satisfies
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} =
O(t \sqrt{\log t} / \sqrt{\log \log t})$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_logRate_half :
    (fun t ↦ logRate (1 / 2) t /
      Real.sqrt (∫ s in (2 : ℝ)..t, s / (logRate (1 / 2) s) ^ 2)) =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) / Real.sqrt (Real.log (Real.log t))) :=
  isBigO_div_sqrt_of_isEquivalent zero_lt_one
    (by simpa only [← Real.sqrt_eq_rpow] using (logRate_isEquivalent (1 / 2)).isBigO)
    (by simpa only [div_one] using isEquivalent_integral_logRate_half) eventually_log_log_pos

/-- At $\beta = 1/2$, $t \sqrt{\log t} / \sqrt{\log \log t} = o(t \sqrt{\log t})$ as
$t \to \infty$, strictly improving both classical bounds at the logarithmic transition. -/
theorem isLittleO_logRate_half_classical :
    (fun t ↦ t * Real.sqrt (Real.log t) / Real.sqrt (Real.log (Real.log t))) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t)) :=
  isLittleO_div_sqrt_self _ tendsto_log_log_atTop

/-- For $\beta > 1/2$, the Kreiss integrand $s \mapsto s / (\mathrm{logRate}\,\beta\,s)^2$ is
integrable on $(2, \infty)$. -/
theorem integrableOn_logRate_kreissIntegrand {β : ℝ} (hβ : 1 / 2 < β) :
    IntegrableOn (fun s ↦ s / (logRate β s) ^ 2) (Ioi 2) := by
  have hp_neg : 1 - 2 * β < 0 := by linarith
  refine integrableOn_Ioi_of_isBigO le_rfl (continuousOn_logRate_kreissIntegrand β)
    (isEquivalent_logRate_kreissIntegrand β).isBigO ?_
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun s ↦ (Real.log s) ^ (1 - 2 * β) / (1 - 2 * β)) (l := 0 / (1 - 2 * β))
    (fun _ hs ↦ by
      simpa [show (1 - 2 * β) - 1 = -2 * β by ring] using hasDerivAt_log_rpow_div hp_neg.ne hs)
    (fun _ hs ↦ div_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith [hs.out])).le _)
      (by linarith [hs.out])) ?_
  rw [show 1 - 2 * β = -(2 * β - 1) by ring]
  exact ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * β - 1)).comp
    Real.tendsto_log_atTop).div_const _

/-- For every $\beta \in \mathbb{R}$, $\mathrm{logRate}\,\beta = O(t (\log t)^\beta)$ as
$t \to \infty$. -/
theorem isBigO_logRate_self (β : ℝ) : logRate β =O[atTop] (fun t ↦ t * (Real.log t) ^ β) :=
  (logRate_isEquivalent β).isBigO

/-- For every $\beta \in \mathbb{R}$ (and in particular $\beta > 1/2$), the Kreiss ratio for
`logRate β` satisfies $g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} = O(t (\log t)^\beta)$. -/
theorem isBigO_kreissRatio_logRate_gt_half (β : ℝ) :
    (fun t ↦ logRate β t / Real.sqrt (∫ s in (2 : ℝ)..t, s / (logRate β s) ^ 2)) =O[atTop]
      (fun t ↦ t * (Real.log t) ^ β) :=
  isBigO_div_sqrt_integral_of_pos (continuousOn_logRate_kreissIntegrand β)
    (fun _ hs ↦ div_pos (by linarith [hs.out]) (sq_pos_of_pos (logRate_pos (by linarith [hs.out]))))
    (isBigO_logRate_self β)

/-- For $\beta > 1/2$, $t (\log t)^\beta = o(t (\log t)^{2\beta - 1/2})$ as $t \to \infty$,
establishing strict improvement over $O(t (\log t)^{2\beta - 1/2})$. -/
theorem isLittleO_logRate_gt_half_miaBound {β : ℝ} (hβ : 1 / 2 < β) :
    (fun t ↦ t * (Real.log t) ^ β) =o[atTop] (fun t ↦ t * (Real.log t) ^ (2 * β - 1 / 2)) :=
  isLittleO_mul_rpow_of_lt id Real.tendsto_log_atTop (by linarith)

/-! ### Finer Super-Linear Growth (`0 < γ`) -/

private lemma continuousOn_doubleLogRate_kreissIntegrand (γ : ℝ) :
    ContinuousOn (fun s ↦ s / (doubleLogRate γ s) ^ 2) (Ici 2) := by
  have hc1 : ContinuousOn (fun s ↦ Real.sqrt (Real.log (s + 1))) (Ici 2) :=
    ((continuousOn_id.add continuousOn_const).log fun s hs ↦ by dsimp; linarith [hs.out]).sqrt
  have hc_le : ContinuousOn (fun s ↦ Real.log (s + Real.exp 1)) (Ici 2) :=
    (continuousOn_id.add continuousOn_const).log fun s hs ↦ by
      dsimp; linarith [hs.out, Real.exp_pos 1]
  have hc2 : ContinuousOn (fun s ↦ Real.log (Real.log (s + Real.exp 1))) (Ici 2) :=
    hc_le.log fun s hs ↦ by linarith [log_add_exp_gt_one (by linarith [hs.out] : 0 < s)]
  exact continuousOn_kreissIntegrand_of_pos
    ((continuousOn_id.mul hc1).mul (hc2.rpow_const fun _ hs ↦
      Or.inl (Real.log_pos (log_add_exp_gt_one (by linarith [hs.out]))).ne'))
    fun _ hs ↦ doubleLogRate_pos (by linarith [hs.out])

/-- Asymptotic equivalence
$t \sqrt{\log(t + 1)} (\log \log(t + e))^\gamma \sim t \sqrt{\log t} (\log \log t)^\gamma$ as
$t \to \infty$. -/
theorem doubleLogRate_isEquivalent (γ : ℝ) :
    doubleLogRate γ ~[atTop] (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  (IsEquivalent.refl.mul (isEquivalent_sqrt (isEquivalent_log_add_const 1) eventually_log_pos)).mul
    (isEquivalent_rpow_const isEquivalent_log_log_add_exp eventually_log_log_pos γ)

private lemma isEquivalent_doubleLogRate_kreissIntegrand (γ : ℝ) :
    (fun s ↦ s / (doubleLogRate γ s) ^ 2) ~[atTop]
      (fun s ↦ (Real.log (Real.log s)) ^ (-2 * γ) / (s * Real.log s)) := by
  refine ((IsEquivalent.refl (u := id)).div
    ((doubleLogRate_isEquivalent γ).pow 2)).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with s hs
  have hs_pos : 0 < s := by linarith [exp_exp_one_ge_two]
  have hlog_pos : 0 < Real.log s := log_pos_of_ge_exp_exp_one hs
  have hllog_pos : 0 < Real.log (Real.log s) := log_log_pos_of_ge_exp_exp_one hs
  dsimp only [Pi.div_apply, Pi.pow_apply, id_eq]
  rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le,
    ← Real.rpow_natCast ((Real.log (Real.log s)) ^ γ) 2, ← Real.rpow_mul hllog_pos.le,
    show (-2 : ℝ) * γ = -(2 * γ) by ring, Real.rpow_neg hllog_pos.le,
    show γ * (2 : ℕ) = 2 * γ by push_cast; ring]
  field_simp [hs_pos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hllog_pos (2 * γ)).ne']

/-- Asymptotic equivalence of the modified resolvent bound
$g(t) (g(t) / t) / \sqrt{\log t} \sim t \sqrt{\log t} (\log \log t)^{2\gamma}$ for
`doubleLogRate γ`. -/
theorem isEquivalent_miaBound_doubleLogRate (γ : ℝ) :
    (fun t ↦ doubleLogRate γ t * (doubleLogRate γ t / t) / Real.sqrt (Real.log t)) ~[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ)) := by
  have h_num := (doubleLogRate_isEquivalent γ).mul
    ((doubleLogRate_isEquivalent γ).div (IsEquivalent.refl (u := id)))
  refine (h_num.div (IsEquivalent.refl (u := fun t ↦ Real.sqrt (Real.log t)))).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with t ht
  have ht_pos : 0 < t := by linarith [exp_exp_one_ge_two]
  have hllog_pos : 0 < Real.log (Real.log t) := log_log_pos_of_ge_exp_exp_one ht
  have hsqrt_ne : Real.sqrt (Real.log t) ≠ 0 :=
    (Real.sqrt_pos.mpr (log_pos_of_ge_exp_exp_one ht)).ne'
  dsimp only [Pi.div_apply, Pi.mul_apply, id_eq]
  rw [show (t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) / t =
      Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ by
    rw [mul_assoc, mul_div_cancel_left₀ _ ht_pos.ne'],
    show (Real.log (Real.log t)) ^ (2 * γ) =
      (Real.log (Real.log t)) ^ γ * (Real.log (Real.log t)) ^ γ by
    rw [← Real.rpow_add hllog_pos, two_mul]]
  field_simp [hsqrt_ne]

/-- For $\gamma < 1/2$, the Kreiss integral for `doubleLogRate γ` satisfies
$\int_2^t s / [g(s)]^2 \, \mathrm{d}s \sim (\log \log t)^{1 - 2\gamma} / (1 - 2\gamma)$ as
$t \to \infty$. -/
theorem isEquivalent_integral_doubleLogRate_lt_half {γ : ℝ} (hγ : γ < 1 / 2) :
    (fun t ↦ ∫ s in (2 : ℝ)..t, s / (doubleLogRate γ s) ^ 2) ~[atTop]
      (fun t ↦ (Real.log (Real.log t)) ^ (1 - 2 * γ) / (1 - 2 * γ)) := by
  have hp : 0 < 1 - 2 * γ := by linarith
  refine isEquivalent_intervalIntegral_of_hasDerivAt
    (F' := fun s ↦ (Real.log (Real.log s)) ^ (-2 * γ) / (s * Real.log s))
    exp_exp_one_ge_two (continuousOn_doubleLogRate_kreissIntegrand γ)
    (fun _ hs ↦ div_pos (Real.rpow_pos_of_pos (log_log_pos_of_ge_exp_exp_one hs) _)
      (mul_pos (by linarith [exp_exp_one_ge_two, hs.out]) (log_pos_of_ge_exp_exp_one hs)))
    (fun _ hs ↦ by simpa [show (1 - 2 * γ) - 1 = -2 * γ by ring] using
      hasDerivAt_log_log_rpow_div hp.ne' hs)
    (((tendsto_rpow_atTop hp).comp tendsto_log_log_atTop).atTop_div_const hp)
    (isEquivalent_doubleLogRate_kreissIntegrand γ)

/-- For $\gamma < 1/2$, the Kreiss ratio for `doubleLogRate γ` satisfies
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} =
O(t \sqrt{\log t} (\log \log t)^\gamma / \sqrt{(\log \log t)^{1 - 2\gamma}})$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_doubleLogRate_lt_half {γ : ℝ} (hγ : γ < 1 / 2) :
    (fun t ↦ doubleLogRate γ t /
      Real.sqrt (∫ s in (2 : ℝ)..t, s / (doubleLogRate γ s) ^ 2)) =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
        Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) :=
  isBigO_div_sqrt_of_isEquivalent (by linarith : 0 < 1 - 2 * γ)
    (doubleLogRate_isEquivalent γ).isBigO (isEquivalent_integral_doubleLogRate_lt_half hγ)
    (eventually_log_log_pos.mono fun _ ht ↦ Real.rpow_pos_of_pos ht _)

/-- For $\gamma < 1/2$,
$t \sqrt{\log t} (\log \log t)^\gamma / \sqrt{(\log \log t)^{1 - 2\gamma}} =
o(t \sqrt{\log t} (\log \log t)^\gamma)$ as $t \to \infty$. -/
theorem isLittleO_doubleLogRate_lt_half_genKreiss {γ : ℝ} (hγ : γ < 1 / 2) :
    (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
      Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  isLittleO_div_sqrt_self _
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * γ)).comp tendsto_log_log_atTop)

/-- For every $\gamma \in \mathbb{R}$,
$t \sqrt{\log t} (\log \log t)^\gamma / \sqrt{(\log \log t)^{1 - 2\gamma}} =
o(t \sqrt{\log t} (\log \log t)^{2\gamma})$ as $t \to \infty$. -/
theorem isLittleO_doubleLogRate_lt_half_miaBound (γ : ℝ) :
    (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
      Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ)) := by
  have h_eq : (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ /
      Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ))) =ᶠ[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ - 1 / 2)) := by
    filter_upwards [eventually_log_log_pos] with t ht
    have hsq : Real.sqrt ((Real.log (Real.log t)) ^ (1 - 2 * γ)) =
        (Real.log (Real.log t)) ^ ((1 - 2 * γ) * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    rw [hsq, mul_div_assoc, ← Real.rpow_sub ht]; congr 2; ring
  exact h_eq.trans_isLittleO (isLittleO_mul_rpow_of_lt
    (fun t ↦ t * Real.sqrt (Real.log t)) tendsto_log_log_atTop (by linarith))

/-- At the critical exponent $\gamma = 1/2$
($g(t) = t \sqrt{\log(t + 1)} \sqrt{\log \log(t + e)}$), the Kreiss integral satisfies
$\int_2^t s / [g(s)]^2 \, \mathrm{d}s \sim \log \log \log t$ as $t \to \infty$. -/
theorem isEquivalent_integral_doubleLogRate_half :
    (fun t ↦ ∫ s in (2 : ℝ)..t, s / (doubleLogRate (1 / 2) s) ^ 2) ~[atTop]
      (fun t ↦ Real.log (Real.log (Real.log t))) := by
  refine isEquivalent_intervalIntegral_of_hasDerivAt
    (F' := fun s ↦ (s * Real.log s * Real.log (Real.log s))⁻¹)
    exp_exp_one_ge_two (continuousOn_doubleLogRate_kreissIntegrand (1 / 2))
    (fun _ hs ↦ inv_pos.mpr (mul_pos (mul_pos (by linarith [exp_exp_one_ge_two, hs.out])
      (log_pos_of_ge_exp_exp_one hs)) (log_log_pos_of_ge_exp_exp_one hs)))
    ?_ tendsto_log_log_log_atTop ?_
  · intro s hs
    have hs_pos : 0 < s := by linarith [exp_exp_one_ge_two, hs.out]
    have hlog_pos : 0 < Real.log s := log_pos_of_ge_exp_exp_one hs
    have hllog_pos : 0 < Real.log (Real.log s) := log_log_pos_of_ge_exp_exp_one hs
    have hd1 := (Real.hasDerivAt_log hlog_pos.ne').comp s (Real.hasDerivAt_log hs_pos.ne')
    convert (Real.hasDerivAt_log hllog_pos.ne').comp s hd1 using 1
    · rfl
    · rw [mul_inv, mul_inv]; ring
  · refine (isEquivalent_doubleLogRate_kreissIntegrand (1 / 2)).trans_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with s hs
    rw [show (-2 : ℝ) * (1 / 2) = -1 by ring, Real.rpow_neg_one]
    field_simp [(by linarith [exp_exp_one_ge_two] : s ≠ 0),
      (log_pos_of_ge_exp_exp_one hs).ne', (log_log_pos_of_ge_exp_exp_one hs).ne']

/-- At $\gamma = 1/2$, the Kreiss ratio satisfies
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} =
O(t \sqrt{\log t} \sqrt{\log \log t} / \sqrt{\log \log \log t})$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_doubleLogRate_half :
    (fun t ↦ doubleLogRate (1 / 2) t /
      Real.sqrt (∫ s in (2 : ℝ)..t, s / (doubleLogRate (1 / 2) s) ^ 2)) =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
        Real.sqrt (Real.log (Real.log (Real.log t)))) := by
  have hg : doubleLogRate (1 / 2) =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t))) := by
    refine (doubleLogRate_isEquivalent (1 / 2)).isBigO.trans_eventuallyEq ?_
    filter_upwards with t using by rw [← Real.sqrt_eq_rpow]
  exact isBigO_div_sqrt_of_isEquivalent zero_lt_one hg
    (by simpa only [div_one] using isEquivalent_integral_doubleLogRate_half)
    eventually_log_log_log_pos

/-- At $\gamma = 1/2$,
$t \sqrt{\log t} \sqrt{\log \log t} / \sqrt{\log \log \log t} =
o(t \sqrt{\log t} \sqrt{\log \log t})$ as $t \to \infty$. -/
theorem isLittleO_doubleLogRate_half_genKreiss :
    (fun t ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
      Real.sqrt (Real.log (Real.log (Real.log t)))) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t))) :=
  isLittleO_div_sqrt_self _ tendsto_log_log_log_atTop

/-- At $\gamma = 1/2$,
$t \sqrt{\log t} \sqrt{\log \log t} / \sqrt{\log \log \log t} =
o(t \sqrt{\log t} \log \log t)$ as $t \to \infty$. -/
theorem isLittleO_doubleLogRate_half_miaBound :
    (fun t ↦ t * Real.sqrt (Real.log t) * Real.sqrt (Real.log (Real.log t)) /
      Real.sqrt (Real.log (Real.log (Real.log t)))) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * Real.log (Real.log t)) := by
  refine isLittleO_doubleLogRate_half_genKreiss.trans ?_
  refine (isLittleO_mul_rpow_of_lt (fun t ↦ t * Real.sqrt (Real.log t))
    tendsto_log_log_atTop (by norm_num : (1 / 2 : ℝ) < 1)).congr' ?_ ?_
  · filter_upwards with t using by congr 1; exact (Real.sqrt_eq_rpow _).symm
  · filter_upwards [eventually_log_log_pos] with _ _ using by rw [Real.rpow_one]

/-- For $\gamma > 1/2$, the Kreiss integrand
$s \mapsto s / (\mathrm{doubleLogRate}\,\gamma\,s)^2$ is integrable on $(2, \infty)$. -/
theorem integrableOn_doubleLogRate_kreissIntegrand {γ : ℝ} (hγ : 1 / 2 < γ) :
    IntegrableOn (fun s ↦ s / (doubleLogRate γ s) ^ 2) (Ioi 2) := by
  have hp_neg : 1 - 2 * γ < 0 := by linarith
  refine integrableOn_Ioi_of_isBigO exp_exp_one_ge_two
    (continuousOn_doubleLogRate_kreissIntegrand γ)
    (isEquivalent_doubleLogRate_kreissIntegrand γ).isBigO ?_
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun s ↦ (Real.log (Real.log s)) ^ (1 - 2 * γ) / (1 - 2 * γ)) (l := 0 / (1 - 2 * γ))
    (fun _ hs ↦ by simpa [show (1 - 2 * γ) - 1 = -2 * γ by ring] using
      hasDerivAt_log_log_rpow_div hp_neg.ne hs)
    (fun s hs ↦ div_nonneg (Real.rpow_nonneg (log_log_pos_of_ge_exp_exp_one hs.out.le).le _)
      (mul_pos (by linarith [exp_exp_one_ge_two, hs.out])
        (log_pos_of_ge_exp_exp_one hs.out.le)).le) ?_
  rw [show 1 - 2 * γ = -(2 * γ - 1) by ring]
  exact ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ - 1)).comp
    tendsto_log_log_atTop).div_const _

/-- For every $\gamma \in \mathbb{R}$,
$\mathrm{doubleLogRate}\,\gamma = O(t \sqrt{\log t} (\log \log t)^\gamma)$ as $t \to \infty$. -/
theorem isBigO_doubleLogRate_self (γ : ℝ) :
    doubleLogRate γ =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  (doubleLogRate_isEquivalent γ).isBigO

/-- For every $\gamma \in \mathbb{R}$ (and in particular $\gamma > 1/2$), the Kreiss ratio for
`doubleLogRate γ` satisfies
$g(t) / \sqrt{\int_2^t s / [g(s)]^2 \, \mathrm{d}s} =
O(t \sqrt{\log t} (\log \log t)^\gamma)$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_doubleLogRate_gt_half (γ : ℝ) :
    (fun t ↦ doubleLogRate γ t /
      Real.sqrt (∫ s in (2 : ℝ)..t, s / (doubleLogRate γ s) ^ 2)) =O[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) :=
  isBigO_div_sqrt_integral_of_pos (continuousOn_doubleLogRate_kreissIntegrand γ)
    (fun _ hs ↦ div_pos (by linarith [hs.out])
      (sq_pos_of_pos (doubleLogRate_pos (by linarith [hs.out]))))
    (isBigO_doubleLogRate_self γ)

/-- For $\gamma > 0$ (and in particular $\gamma > 1/2$),
$t \sqrt{\log t} (\log \log t)^\gamma = o(t \sqrt{\log t} (\log \log t)^{2\gamma})$ as
$t \to \infty$. -/
theorem isLittleO_doubleLogRate_gt_half_miaBound {γ : ℝ} (hγ : 0 < γ) :
    (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ γ) =o[atTop]
      (fun t ↦ t * Real.sqrt (Real.log t) * (Real.log (Real.log t)) ^ (2 * γ)) :=
  isLittleO_mul_rpow_of_lt (fun t ↦ t * Real.sqrt (Real.log t)) tendsto_log_log_atTop (by linarith)

/-! ### Linear Growth (`1 ≤ C`) -/

/-- For $C \in \mathbb{R}$, the modified resolvent bound $g(t) (g(t) / t) / \sqrt{\log t}$ for
`linearRate C` is asymptotically equivalent (and eventually equal) to $C^2 t / \sqrt{\log t}$. -/
theorem isEquivalent_miaBound_linearRate (C : ℝ) :
    (fun t ↦ linearRate C t * (linearRate C t / t) / Real.sqrt (Real.log t)) ~[atTop]
      (fun t ↦ C ^ 2 * t / Real.sqrt (Real.log t)) := by
  refine EventuallyEq.isEquivalent ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [linearRate]; rw [mul_div_cancel_right₀ C ht.ne']; ring

/-- For $C \ge 1$, the Kreiss integral for `linearRate C` ($g(t) = C t$) satisfies
$\int_2^t s / (C s)^2 \, \mathrm{d}s \sim (\log t) / C^2$ as $t \to \infty$. -/
theorem isEquivalent_integral_linearRate {C : ℝ} (hC : 1 ≤ C) :
    (fun t ↦ ∫ s in (2 : ℝ)..t, s / (linearRate C s) ^ 2) ~[atTop]
      (fun t ↦ Real.log t / C ^ 2) := by
  have hC_pos : 0 < C := by linarith
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
  refine isEquivalent_intervalIntegral_of_hasDerivAt (F' := fun s ↦ (s * C ^ 2)⁻¹)
    le_rfl (continuousOn_kreissIntegrand_of_pos (continuousOn_const.mul continuousOn_id)
      fun _ hs ↦ linearRate_pos hC_pos (by linarith [hs.out]))
    (fun _ hs ↦ inv_pos.mpr (mul_pos (by linarith [hs.out]) hC2_pos))
    (fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.out]
      convert (Real.hasDerivAt_log hs_pos.ne').div_const (C ^ 2) using 1
      field_simp [hs_pos.ne', hC2_pos.ne'])
    (Real.tendsto_log_atTop.atTop_div_const hC2_pos) ?_
  refine EventuallyEq.isEquivalent ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp [linearRate]; field_simp [hs.ne', hC_pos.ne']

/-- For $C \ge 1$, the Kreiss ratio for `linearRate C` satisfies
$C t / \sqrt{\int_2^t s / (C s)^2 \, \mathrm{d}s} = O(t / \sqrt{\log t})$ as $t \to \infty$. -/
theorem isBigO_kreissRatio_linearRate {C : ℝ} (hC : 1 ≤ C) :
    (fun t ↦ linearRate C t / Real.sqrt (∫ s in (2 : ℝ)..t, s / (linearRate C s) ^ 2)) =O[atTop]
      (fun t ↦ t / Real.sqrt (Real.log t)) :=
  isBigO_div_sqrt_of_isEquivalent (sq_pos_of_pos (by linarith))
    ((isBigO_refl (fun t : ℝ ↦ t) atTop).const_mul_left C) (isEquivalent_integral_linearRate hC)
    eventually_log_pos

/-- As $t \to \infty$, $t / \sqrt{\log t} = o(t)$, confirming strict asymptotic improvement of the
standard Kreiss bound over $O(t)$. -/
theorem isLittleO_linearRate_kreiss_id :
    (fun t : ℝ ↦ t / Real.sqrt (Real.log t)) =o[atTop] (fun t : ℝ ↦ t) :=
  isLittleO_div_sqrt_self _ Real.tendsto_log_atTop

end Papers.arxiv_2608_16217
