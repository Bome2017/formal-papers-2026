module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38455.TorchinskyEndpointBounds

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Positive-Slope Finite-`q` Endpoint Integral Estimates for Torchinsky's Theorem

Minkowski-integral and Stieltjes-condition `(2.4)`–`(2.5)` endpoint estimates for `I₁` and `I₂`
in the positive-slope regime (`ε > 0` for `q₀ < q₁`) in Section 4 of M. Vali Siadat &
W. Urbina-Romero, *Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`).

## Main declarations

* `Papers.arxiv_2610_38455.bound_below_integral_of_pos_slope`:
  lower-truncation endpoint integral bound `I₁` at threshold `2 · u(t)` when `ε > 0`, valid for
  all `0 < p ≤ q < ∞`.
* `Papers.arxiv_2610_38455.bound_above_integral_of_pos_slope`:
  upper-remainder endpoint integral bound `I₂` at threshold `2 · u(t)` when `ε > 0`, valid for
  all `0 < p ≤ q < ∞`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 768–823):
* Lower-truncation integral `I₁` (`OrliczSpacesVali.tex:768–803`):
  `bound_below_integral_of_pos_slope`.
* Upper-remainder integral `I₂` (`OrliczSpacesVali.tex:804–823`):
  `bound_above_integral_of_pos_slope`.

## Formalization Notes

* Lines 788–822 (`OrliczSpacesVali.tex:788-822`): Typographical slips in `(2.6)` exponents
  (`\Phi(s)^{1/s}`, `\Psi(s)^{1/q}`) and `(q_0/p_0, q_1/p_1)` vs `(p_0/q_0, p_1/q_1)` do not affect
  the formalized statements; see `TorchinskyHelpers.lean` and `README.md#formalization-notes`
  §5.4.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_38455

section EndpointIntegralBounds

private lemma deriv_nonneg_of_primitive {Ψ ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) (hψ_mono : Monotone ψ)
    (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s) {t : ℝ} (ht : 0 < t) :
    0 ≤ ψ t := by
  by_contra! hneg
  have hle : Ψ t ≤ 0 := by
    rw [hΨ_int t ht.le]
    calc ∫ s in (0 : ℝ)..t, ψ s ≤ ∫ _s in (0 : ℝ)..t, ψ t :=
          intervalIntegral.integral_mono_on ht.le hψ_mono.intervalIntegrable
            intervalIntegrable_const fun s hs ↦ hψ_mono hs.2
      _ = t * ψ t := by simp
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hneg.le
  linarith [hΨ.pos_of_ne_zero ht.ne']

/-- Lower-truncation endpoint integral bound when `ε > 0`, using integral condition `(2.5)` on
`(u⁻¹(s / 2), ∞)` at threshold `2 · u(t)`. -/
theorem bound_below_integral_of_pos_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)}
    {Φ φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hφ_mono : Monotone φ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {p p_min q M k_l ε γ K : ℝ} (hp : 0 < p) (hp_min : 0 < p_min) (hq : 0 < q) (hpq : p ≤ q)
    (hM : 0 ≤ M) (hkl : 0 ≤ k_l) (hε : 0 < ε) (hK : 0 < K)
    (hline : 1 / q = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hanti_Ψ : AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q) (Ioi 0))
    (hmono_Φ : ∀ {s : ℝ}, 0 < s → p_min * Φ s / s ≤ φ s)
    (hint_l : ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioi t, ENNReal.ofReal (Ψ s / s ^ (q + 1)) ≤ ENNReal.ofReal (k_l * (Ψ t / t ^ q)))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) (ENNReal.ofReal q) M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D)
    (hf_lp : ∀ u : ℝ, 0 < u → MemLp (signedTruncBelow u f) (ENNReal.ofReal p) μ)
    (hf_meas : AEStronglyMeasurable f μ) :
    ∃ W : ℝ → ℝ≥0∞, Measurable W ∧
      (∀ t : ℝ, 0 < t →
        ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤ W t) ∧
      ∫⁻ t in Ioi (0 : ℝ), W t ≤
        ENNReal.ofReal ((M / K) ^ q * (2 ^ q * (p / p_min) ^ (q / p) * (q * k_l))) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
            (q / p) := by
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hppos : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hr1 : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hr0 : 0 < q / p := div_pos hq hp
  have hstep1 : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
      ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
        (ENNReal.ofReal (ψ t / t ^ q) *
          (∫⁻ s in Ioi (0 : ℝ),
            {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
            (q / p)) := by
    intro t ht
    have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two (thresh_pos hΦ hΨ ε ht)
    have hw := hweak.2 (hf_mem _ hu_pos) (hf_lp _ hu_pos)
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hqtop, ENNReal.toReal_ofReal hq.le] at hw
    have hkt_pos : 0 < K * t := mul_pos hK ht
    have hpow_q : ENNReal.ofReal (K * t) ^ q *
          ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
        ENNReal.ofReal M ^ q *
          eLpNorm (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ^ q := by
      calc ENNReal.ofReal (K * t) ^ q *
            ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ}
          = (ENNReal.ofReal (K * t) *
              ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ^
                (1 / q)) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal M *
              eLpNorm (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ) ^ q :=
            ENNReal.rpow_le_rpow (hw (K * t) hkt_pos) hq.le
        _ = ENNReal.ofReal M ^ q *
              eLpNorm (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq.le
    have hmeas_lt :
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
        ENNReal.ofReal ((K * t) ^ (-q)) *
          (ENNReal.ofReal M ^ q *
            ((∫⁻ x, ‖signedTruncBelow (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) ^ (q / p))) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_q
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((K * t) ^ (-q)))
      have hcancel : ENNReal.ofReal ((K * t) ^ (-q)) * ENNReal.ofReal (K * t) ^ q = 1 := by
        rw [ENNReal.ofReal_rpow_of_nonneg hkt_pos.le hq.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hkt_pos.le (-q)),
          ← Real.rpow_add hkt_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hppos hptop, ENNReal.toReal_ofReal hp.le,
        ← ENNReal.rpow_mul (∫⁻ x, ‖signedTruncBelow (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) (1 / p) q,
        one_div_mul_eq_div] at hmul
      · exact hmul
      · exact aestronglyMeasurable_signedTruncBelow _ hf_meas
    have hlc : ∫⁻ x, ‖signedTruncBelow (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal p *
          ∫⁻ s in Ioi (0 : ℝ),
            {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s := by
      rw [lintegral_enorm_rpow_eq_layercake μ (aestronglyMeasurable_signedTruncBelow _ hf_meas) hp]
      refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_) zero_le
      by_cases hsu : s < 2 * thresh Φ Ψ ε t
      · rw [indicator_of_mem hsu]
        refine mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦ ?_) zero_le
        simp only [mem_ofPred_eq, enorm_signedTruncBelow_eq hu_pos,
          ← ofReal_norm, Real.norm_eq_abs] at hx ⊢
        split_ifs at hx with hle
        · exact hx
        · have hs_lt : s < |f x| := hsu.trans_le (le_of_not_ge hle)
          exact (ENNReal.ofReal_lt_ofReal_iff (hs.trans hs_lt)).2 hs_lt
      · rw [indicator_of_notMem hsu]
        have hempty :
            {x : α | ENNReal.ofReal s < ‖signedTruncBelow (2 * thresh Φ Ψ ε t) f x‖ₑ} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
            enorm_signedTruncBelow_eq hu_pos]
          split_ifs with hle
          · exact ENNReal.ofReal_le_ofReal (hle.trans (not_lt.1 hsu))
          · exact ENNReal.ofReal_le_ofReal (not_lt.1 hsu)
        simp [hempty]
    have hψ_nn := deriv_nonneg_of_primitive hΨ hψ_mono hΨ_int ht
    have hconst_eq : ENNReal.ofReal (ψ t) *
        (ENNReal.ofReal ((K * t) ^ (-q)) *
          (ENNReal.ofReal M ^ q * ENNReal.ofReal p ^ (q / p))) =
        ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) * ENNReal.ofReal (ψ t / t ^ q) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hM hq.le,
        ENNReal.ofReal_rpow_of_nonneg hp.le hr0.le,
        ← ENNReal.ofReal_mul (p := M ^ q) (q := p ^ (q / p)) (Real.rpow_nonneg hM q),
        ← ENNReal.ofReal_mul (p := (K * t) ^ (-q)) (Real.rpow_nonneg hkt_pos.le (-q)),
        ← ENNReal.ofReal_mul (p := ψ t) hψ_nn,
        ← ENNReal.ofReal_mul (p := (M / K) ^ q * p ^ (q / p))
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hM hK.le) q) (Real.rpow_nonneg hp.le (q / p)))]
      congr 1
      rw [Real.mul_rpow hK.le ht.le, Real.rpow_neg hK.le, Real.rpow_neg ht.le,
        Real.div_rpow hM hK.le, div_eq_mul_inv, div_eq_mul_inv]
      ring
    calc ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ}
        ≤ ENNReal.ofReal (ψ t) *
            (ENNReal.ofReal ((K * t) ^ (-q)) *
              (ENNReal.ofReal M ^ q *
                (ENNReal.ofReal p *
                  ∫⁻ s in Ioi (0 : ℝ),
                    {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
                      (fun s ↦
                        ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                  (q / p))) :=
          mul_le_mul_of_nonneg_left (hmeas_lt.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hlc hr0.le) zero_le) zero_le)) zero_le
      _ = (ENNReal.ofReal (ψ t) *
            (ENNReal.ofReal ((K * t) ^ (-q)) *
              (ENNReal.ofReal M ^ q * ENNReal.ofReal p ^ (q / p)))) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          ring
      _ = ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
            (ENNReal.ofReal (ψ t / t ^ q) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p)) := by
          rw [hconst_eq, mul_assoc]
  have hu_meas : Measurable (fun t ↦ 2 * thresh Φ Ψ ε t) := by
    refine measurable_const.mul
      (Measurable.ite (measurableSet_Ioi : MeasurableSet {t : ℝ | 0 < t}) ?_ measurable_const)
    exact hΦ.continuous_nFunctionInv.measurable.comp
      (hΨ.continuous.measurable.pow_const ε)
  have hR_meas : MeasurableSet {z : ℝ × ℝ | z.2 < 2 * thresh Φ Ψ ε z.1} :=
    measurableSet_lt measurable_snd (hu_meas.comp measurable_fst)
  have hw_meas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (ψ t / t ^ q))
      (volume.restrict (Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp
      (hψ_mono.measurable.div (measurable_id.pow_const q))).aemeasurable
  have hg_meas : AEMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ})
      (volume.restrict (Ioi 0)) := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))).mul ?_).aemeasurable
    exact Antitone.measurable fun s₁ s₂ hs ↦
      measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx
  have hmink := TauCeti.lintegral_mul_setLIntegral_rpow_le
    (R := fun t s ↦ s < 2 * thresh Φ Ψ ε t)
    (ν := volume.restrict (Ioi (0 : ℝ))) (μ := volume.restrict (Ioi (0 : ℝ)))
    hR_meas hw_meas hg_meas hr1
  have hinner : ∀ s : ℝ, 0 < s →
      (∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
        (q / p)⁻¹ ≤
      ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * (Φ s / s ^ p))) := by
    intro s hs
    have hs2 : 0 < s / 2 := half_pos hs
    have huInv_pos : 0 < threshInv Φ Ψ ε (s / 2) := threshInv_pos hΦ hΨ ε hs2
    have hset_eq : ∀ t : ℝ, 0 < t → (s < 2 * thresh Φ Ψ ε t ↔ threshInv Φ Ψ ε (s / 2) < t) := by
      intro t ht
      have hdiv : s < 2 * thresh Φ Ψ ε t ↔ s / 2 < thresh Φ Ψ ε t := by
        constructor <;> intro h <;> linarith
      rw [hdiv]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := strictMonoOn_threshInv_of_pos hΦ hΨ hε
          (mem_Ioi.2 hs2) (mem_Ioi.2 (thresh_pos hΦ hΨ ε ht)) h
        rwa [threshInv_thresh hΦ hΨ hε.ne' ht] at h1
      · by_contra hle
        push Not at hle
        have h1 := (strictMonoOn_threshInv_of_pos hΦ hΨ hε).monotoneOn
          (mem_Ioi.2 (thresh_pos hΦ hΨ ε ht)) (mem_Ioi.2 hs2) hle
        rw [threshInv_thresh hΦ hΨ hε.ne' ht] at h1
        linarith
    have htrunc : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t =
        ∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)), ENNReal.ofReal (ψ t / t ^ q) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · rw [indicator_of_mem (mem_Ioi.2 ht0)]
        by_cases hst : s < 2 * thresh Φ Ψ ε t
        · rw [indicator_of_mem hst, indicator_of_mem ((hset_eq t ht0).1 hst)]
        · rw [indicator_of_notMem hst, indicator_of_notMem (mt (hset_eq t ht0).2 hst)]
      · have hnot : t ∉ Ioi (threshInv Φ Ψ ε (s / 2)) := fun h ↦ ht0 (huInv_pos.trans h)
        simp [ht0, hnot]
    rw [htrunc]
    have hderiv_le : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (ψ t / t ^ q) ≤ ENNReal.ofReal q * ENNReal.ofReal (Ψ t / t ^ (q + 1)) := by
      intro t ht
      rw [← ENNReal.ofReal_mul hq.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := deriv_le_of_div_rpow_antitone hΨ hψ_mono hΨ_int hanti_Ψ ht
      rw [Real.rpow_add ht, Real.rpow_one]
      calc ψ t / t ^ q ≤ (q * Ψ t / t) / t ^ q :=
            div_le_div_of_nonneg_right hd (Real.rpow_nonneg ht.le q)
        _ = q * (Ψ t / (t ^ q * t)) := by ring
    have hbound_int : ∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)), ENNReal.ofReal (ψ t / t ^ q) ≤
        ENNReal.ofReal ((q * k_l) * (Φ (s / 2) / (s / 2) ^ p) ^ (q / p)) := by
      calc ∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)), ENNReal.ofReal (ψ t / t ^ q)
          ≤ ∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)),
              ENNReal.ofReal q * ENNReal.ofReal (Ψ t / t ^ (q + 1)) :=
            setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hderiv_le t (huInv_pos.trans ht)
        _ = ENNReal.ofReal q *
              ∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)), ENNReal.ofReal (Ψ t / t ^ (q + 1)) :=
            lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp
              (hΨ.continuous.measurable.div (measurable_id.pow_const (q + 1)))).aemeasurable
        _ ≤ ENNReal.ofReal q *
              ENNReal.ofReal (k_l * (Ψ (threshInv Φ Ψ ε (s / 2)) / threshInv Φ Ψ ε (s / 2) ^ q)) :=
            mul_le_mul_of_nonneg_left (hint_l _ huInv_pos) zero_le
        _ = ENNReal.ofReal ((q * k_l) * (Φ (s / 2) / (s / 2) ^ p) ^ (q / p)) := by
            rw [threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hq hline hs2,
              ← ENNReal.ofReal_mul hq.le]
            congr 1; ring
    have hΦs2_nn : 0 ≤ Φ (s / 2) / (s / 2) ^ p :=
      div_nonneg (hΦ.nonneg _) (Real.rpow_nonneg hs2.le p)
    have hΦ_mono : Φ (s / 2) / (s / 2) ^ p ≤ 2 ^ p * (Φ s / s ^ p) := by
      have hle : Φ (s / 2) ≤ Φ s :=
        hΦ.strictMonoOn_Ici.monotoneOn (mem_Ici.2 hs2.le) (mem_Ici.2 hs.le) (by linarith)
      rw [div_eq_mul_inv s 2, Real.mul_rpow hs.le (by norm_num), Real.inv_rpow zero_le_two,
        div_mul_eq_div_div, div_inv_eq_mul, ← div_eq_mul_inv s 2, mul_comm (2 ^ p)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hle (Real.rpow_nonneg hs.le p)) (Real.rpow_nonneg zero_le_two p)
    calc (∫⁻ t in Ioi (threshInv Φ Ψ ε (s / 2)), ENNReal.ofReal (ψ t / t ^ q)) ^ (q / p)⁻¹
        ≤ (ENNReal.ofReal ((q * k_l) * (Φ (s / 2) / (s / 2) ^ p) ^ (q / p))) ^ (q / p)⁻¹ :=
          ENNReal.rpow_le_rpow hbound_int (inv_nonneg.2 hr0.le)
      _ = ENNReal.ofReal ((q * k_l) ^ (p / q) * (Φ (s / 2) / (s / 2) ^ p)) := by
          rw [inv_div, ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (mul_nonneg hq.le hkl) (Real.rpow_nonneg hΦs2_nn _))
            (div_nonneg hp.le hq.le),
            Real.mul_rpow (mul_nonneg hq.le hkl) (Real.rpow_nonneg hΦs2_nn _),
            ← Real.rpow_mul hΦs2_nn, div_mul_div_cancel₀ hp.ne', div_self hq.ne', Real.rpow_one]
      _ ≤ ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * (Φ s / s ^ p))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hΦ_mono
            (Real.rpow_nonneg (mul_nonneg hq.le hkl) _))
  have houter : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
        (∫⁻ t in Ioi (0 : ℝ),
          {t : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
          (q / p)⁻¹ ≤
      ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ} := by
    rw [← lintegral_const_mul'' _ (by
      refine ((ENNReal.measurable_ofReal.comp hφ_mono.measurable).mul ?_).aemeasurable
      exact Antitone.measurable fun s₁ s₂ hs ↦
        measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hΦs_nn : 0 ≤ Φ s / s ^ p := div_nonneg (hΦ.nonneg s) (Real.rpow_nonneg hs0.le p)
    have hqk_nn : 0 ≤ (q * k_l) ^ (p / q) := Real.rpow_nonneg (mul_nonneg hq.le hkl) _
    have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
    have hp_inv : ENNReal.ofReal p_min⁻¹ * ENNReal.ofReal p_min = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hp_min.le), inv_mul_cancel₀ hp_min.ne',
        ENNReal.ofReal_one]
    calc (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
          (∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
            (q / p)⁻¹
        ≤ (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
            ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * (Φ s / s ^ p))) :=
          mul_le_mul_of_nonneg_left (hinner s hs0) zero_le
      _ = ENNReal.ofReal ((q * k_l) ^ (p / q)) * ENNReal.ofReal (2 ^ p) * 1 *
            (ENNReal.ofReal (s ^ (p - 1)) * ENNReal.ofReal (Φ s / s ^ p) *
              μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          rw [ENNReal.ofReal_mul hqk_nn, ENNReal.ofReal_mul h2p_nn]; ring
      _ = ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) *
            (ENNReal.ofReal (p_min * (s ^ (p - 1) * (Φ s / s ^ p))) *
              μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          rw [← hp_inv, ENNReal.ofReal_mul (p := (q * k_l) ^ (p / q)) hqk_nn,
            ENNReal.ofReal_mul (p := 2 ^ p) (q := p_min⁻¹) h2p_nn,
            ENNReal.ofReal_mul (p := p_min) (q := s ^ (p - 1) * (Φ s / s ^ p)) hp_min.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
          ring
      _ ≤ ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) *
            (ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal ?_) zero_le) zero_le
          have h1 : p_min * (s ^ (p - 1) * (Φ s / s ^ p)) = p_min * Φ s / s := by
            rw [Real.rpow_sub hs0, Real.rpow_one]
            field_simp [hs0.ne', (Real.rpow_pos_of_pos hs0 p).ne']
          rw [h1]
          exact hmono_Φ hs0
  have hint_meas : Measurable (fun t : ℝ ↦
      ∫⁻ s in Ioi (0 : ℝ),
        {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
          (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) := by
    have hg_m : Measurable (fun s : ℝ ↦
        ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))).mul
        (Antitone.measurable fun s₁ s₂ hs ↦
          measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx)
    have hfun : Measurable (Function.uncurry fun (t s : ℝ) ↦
        {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
          (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) :=
      (hg_m.comp measurable_snd).indicator hR_meas
    exact hfun.lintegral_prod_right
  have hmink' : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (ψ t / t ^ q) *
        (∫⁻ s in Ioi (0 : ℝ),
           {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
             (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
          (q / p) ≤
      (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
          (∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
            (q / p)⁻¹) ^
        (q / p) := by
    convert hmink using 2
    ext t
    congr 2
    rw [setLIntegral_indicator (measurableSet_lt measurable_id' measurable_const),
      Measure.restrict_restrict (measurableSet_lt measurable_id' measurable_const)]
  refine ⟨fun t ↦ ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
      (ENNReal.ofReal (ψ t / t ^ q) *
        (∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
            (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
          (q / p)),
    measurable_const.mul ((ENNReal.measurable_ofReal.comp
      (hψ_mono.measurable.div (measurable_id.pow_const q))).mul (hint_meas.pow_const _)),
    hstep1, ?_⟩
  calc ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
          (ENNReal.ofReal (ψ t / t ^ q) *
            (∫⁻ s in Ioi (0 : ℝ),
              {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
                (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
              (q / p))
      = ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (ψ t / t ^ q) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | s < 2 * thresh Φ Ψ ε t}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p) :=
        lintegral_const_mul'' _ (hw_meas.mul (hint_meas.pow_const _).aemeasurable)
    _ ≤ ENNReal.ofReal ((M / K) ^ q * p ^ (q / p)) *
          (ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
            (q / p) :=
        mul_le_mul_of_nonneg_left (hmink'.trans (ENNReal.rpow_le_rpow houter hr0.le)) zero_le
    _ = ENNReal.ofReal ((M / K) ^ q * (2 ^ q * (p / p_min) ^ (q / p) * (q * k_l))) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
            (q / p) := by
        have hqk_nn : 0 ≤ q * k_l := mul_nonneg hq.le hkl
        have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
        have hbase_nn : 0 ≤ (q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹) :=
          mul_nonneg (Real.rpow_nonneg hqk_nn _) (mul_nonneg h2p_nn (inv_nonneg.2 hp_min.le))
        have hrpow_eq : ENNReal.ofReal ((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) ^ (q / p) =
            ENNReal.ofReal (((q * k_l) ^ (p / q) * (2 ^ p * p_min⁻¹)) ^ (q / p)) :=
          ENNReal.ofReal_rpow_of_nonneg hbase_nn hr0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← mul_assoc, hrpow_eq,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_nonneg hM hK.le) q)
            (Real.rpow_nonneg hp.le (q / p)))]
        congr 2
        rw [Real.mul_rpow (Real.rpow_nonneg hqk_nn _) (mul_nonneg h2p_nn (inv_nonneg.2 hp_min.le)),
          ← Real.rpow_mul hqk_nn, div_mul_div_cancel₀ hq.ne', div_self hp.ne', Real.rpow_one,
          Real.mul_rpow h2p_nn (inv_nonneg.2 hp_min.le), ← Real.rpow_mul zero_le_two,
          mul_div_cancel₀ q hp.ne']
        simp only [div_eq_mul_inv]
        rw [Real.mul_rpow hp.le (inv_nonneg.2 hp_min.le)]
        ring

/-- Upper-remainder endpoint integral bound when `ε > 0`, using integral condition `(2.4)` on
`(0, u⁻¹(s))` and `ψ(t) ≤ q_hi · Ψ(t) / t` at threshold `2 · u(t)` for all `0 < p ≤ q < ∞`. -/
theorem bound_above_integral_of_pos_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)}
    {Φ φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hφ_mono : Monotone φ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {p q q_hi M k_m ε γ K : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hq_hi : 0 < q_hi)
    (hM : 0 ≤ M) (hkm : 0 ≤ k_m) (hε : 0 < ε) (hK : 0 < K)
    (hline : 1 / q = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hanti_Ψ_hi : AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q_hi) (Ioi 0))
    (hmono_Φ : ∀ {s : ℝ}, 0 < s → p * Φ s / s ≤ φ s)
    (hint_m : ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ s / s ^ (q + 1)) ≤ ENNReal.ofReal (k_m * (Ψ t / t ^ q)))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) (ENNReal.ofReal q) M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncAbove u f ∈ D)
    (hf_lp : ∀ u : ℝ, 0 < u → MemLp (signedTruncAbove u f) (ENNReal.ofReal p) μ)
    (hf_meas : AEStronglyMeasurable f μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
      ENNReal.ofReal ((M / K) ^ q * (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m))) *
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q / p) := by
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hppos : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hr1 : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hr0 : 0 < q / p := div_pos hq hp
  have hCp : 0 < truncAboveRpowConst p := truncAboveRpowConst_pos p
  have hpC_nn : 0 ≤ p * truncAboveRpowConst p := mul_nonneg hp.le hCp.le
  have hstep1 : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
      ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
        (ENNReal.ofReal (ψ t / t ^ q) *
          (∫⁻ s in Ioi (0 : ℝ),
            {s : ℝ | thresh Φ Ψ ε t < s}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
            (q / p)) := by
    intro t ht
    have hu0 : 0 < thresh Φ Ψ ε t := thresh_pos hΦ hΨ ε ht
    have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two hu0
    have hw := hweak.2 (hf_mem _ hu_pos) (hf_lp _ hu_pos)
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hqtop, ENNReal.toReal_ofReal hq.le] at hw
    have hkt_pos : 0 < K * t := mul_pos hK ht
    have hpow_q : ENNReal.ofReal (K * t) ^ q *
          ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
        ENNReal.ofReal M ^ q *
          eLpNorm (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ^ q := by
      calc ENNReal.ofReal (K * t) ^ q *
            ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ}
          = (ENNReal.ofReal (K * t) *
              ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} ^
                (1 / q)) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal M *
              eLpNorm (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ) ^ q :=
            ENNReal.rpow_le_rpow (hw (K * t) hkt_pos) hq.le
        _ = ENNReal.ofReal M ^ q *
              eLpNorm (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq.le
    have hmeas_lt :
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤
        ENNReal.ofReal ((K * t) ^ (-q)) *
          (ENNReal.ofReal M ^ q *
            ((∫⁻ x, ‖signedTruncAbove (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) ^ (q / p))) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_q
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((K * t) ^ (-q)))
      have hcancel : ENNReal.ofReal ((K * t) ^ (-q)) * ENNReal.ofReal (K * t) ^ q = 1 := by
        rw [ENNReal.ofReal_rpow_of_nonneg hkt_pos.le hq.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hkt_pos.le (-q)),
          ← Real.rpow_add hkt_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hppos hptop, ENNReal.toReal_ofReal hp.le,
        ← ENNReal.rpow_mul (∫⁻ x, ‖signedTruncAbove (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) (1 / p) q,
        one_div_mul_eq_div] at hmul
      · exact hmul
      · exact aestronglyMeasurable_signedTruncAbove _ hf_meas
    have hlc : ∫⁻ x, ‖signedTruncAbove (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (p * truncAboveRpowConst p) *
          ∫⁻ s in Ioi (0 : ℝ),
            {s : ℝ | thresh Φ Ψ ε t < s}.indicator
              (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s := by
      refine (lintegral_signedTruncAbove_two_mul_rpow_le_Ioi μ hp hu0 hf_meas).trans_eq ?_
      congr 1
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs0 : 0 < s
      · rw [indicator_of_mem (mem_Ioi.2 hs0)]
        by_cases hsu : thresh Φ Ψ ε t < s
        · rw [indicator_of_mem (mem_Ioi.2 hsu), indicator_of_mem hsu]
        · rw [indicator_of_notMem hsu, indicator_of_notMem hsu]
      · have hnot : s ∉ Ioi (thresh Φ Ψ ε t) := fun h ↦ hs0 (hu0.trans h)
        simp [hs0, hnot]
    have hψ_nn := deriv_nonneg_of_primitive hΨ hψ_mono hΨ_int ht
    have hconst_eq : ENNReal.ofReal (ψ t) *
        (ENNReal.ofReal ((K * t) ^ (-q)) *
          (ENNReal.ofReal M ^ q * ENNReal.ofReal (p * truncAboveRpowConst p) ^ (q / p))) =
        ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
          ENNReal.ofReal (ψ t / t ^ q) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hM hq.le,
        ENNReal.ofReal_rpow_of_nonneg hpC_nn hr0.le,
        ← ENNReal.ofReal_mul (p := M ^ q) (Real.rpow_nonneg hM q),
        ← ENNReal.ofReal_mul (p := (K * t) ^ (-q)) (Real.rpow_nonneg hkt_pos.le (-q)),
        ← ENNReal.ofReal_mul (p := ψ t) hψ_nn,
        ← ENNReal.ofReal_mul (p := (M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p))
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hM hK.le) q) (Real.rpow_nonneg hpC_nn (q / p)))]
      congr 1
      rw [Real.mul_rpow hK.le ht.le, Real.rpow_neg hK.le, Real.rpow_neg ht.le,
        Real.div_rpow hM hK.le, div_eq_mul_inv, div_eq_mul_inv]
      ring
    calc ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ}
        ≤ ENNReal.ofReal (ψ t) *
            (ENNReal.ofReal ((K * t) ^ (-q)) *
              (ENNReal.ofReal M ^ q *
                (ENNReal.ofReal (p * truncAboveRpowConst p) *
                  ∫⁻ s in Ioi (0 : ℝ),
                    {s : ℝ | thresh Φ Ψ ε t < s}.indicator
                      (fun s ↦
                        ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                  (q / p))) :=
          mul_le_mul_of_nonneg_left (hmeas_lt.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hlc hr0.le) zero_le) zero_le)) zero_le
      _ = (ENNReal.ofReal (ψ t) *
            (ENNReal.ofReal ((K * t) ^ (-q)) *
              (ENNReal.ofReal M ^ q * ENNReal.ofReal (p * truncAboveRpowConst p) ^ (q / p)))) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | thresh Φ Ψ ε t < s}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          ring
      _ = ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
            (ENNReal.ofReal (ψ t / t ^ q) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | thresh Φ Ψ ε t < s}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p)) := by
          rw [hconst_eq, mul_assoc]
  have hu_meas : Measurable (thresh Φ Ψ ε) := by
    refine Measurable.ite (measurableSet_Ioi : MeasurableSet {t : ℝ | 0 < t}) ?_ measurable_const
    exact hΦ.continuous_nFunctionInv.measurable.comp
      (hΨ.continuous.measurable.pow_const ε)
  have hR_meas : MeasurableSet {z : ℝ × ℝ | thresh Φ Ψ ε z.1 < z.2} :=
    measurableSet_lt (hu_meas.comp measurable_fst) measurable_snd
  have hw_meas : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (ψ t / t ^ q))
      (volume.restrict (Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp
      (hψ_mono.measurable.div (measurable_id.pow_const q))).aemeasurable
  have hg_meas : AEMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ})
      (volume.restrict (Ioi 0)) := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))).mul ?_).aemeasurable
    exact Antitone.measurable fun s₁ s₂ hs ↦
      measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx
  have hmink := TauCeti.lintegral_mul_setLIntegral_rpow_le
    (R := fun t s ↦ thresh Φ Ψ ε t < s)
    (ν := volume.restrict (Ioi (0 : ℝ))) (μ := volume.restrict (Ioi (0 : ℝ)))
    hR_meas hw_meas hg_meas hr1
  have hinner : ∀ s : ℝ, 0 < s →
      (∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | thresh Φ Ψ ε t < s}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
        (q / p)⁻¹ ≤
      ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * (Φ s / s ^ p)) := by
    intro s hs
    have huInv_pos : 0 < threshInv Φ Ψ ε s := threshInv_pos hΦ hΨ ε hs
    have hset_eq : ∀ t : ℝ, 0 < t → (thresh Φ Ψ ε t < s ↔ t < threshInv Φ Ψ ε s) := by
      intro t ht
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := strictMonoOn_threshInv_of_pos hΦ hΨ hε
          (mem_Ioi.2 (thresh_pos hΦ hΨ ε ht)) (mem_Ioi.2 hs) h
        rwa [threshInv_thresh hΦ hΨ hε.ne' ht] at h1
      · by_contra hle
        push Not at hle
        have h1 := (strictMonoOn_threshInv_of_pos hΦ hΨ hε).monotoneOn
          (mem_Ioi.2 hs) (mem_Ioi.2 (thresh_pos hΦ hΨ ε ht)) hle
        rw [threshInv_thresh hΦ hΨ hε.ne' ht] at h1
        linarith
    have htrunc : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | thresh Φ Ψ ε t < s}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t =
        ∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s), ENNReal.ofReal (ψ t / t ^ q) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · rw [indicator_of_mem (mem_Ioi.2 ht0)]
        by_cases hts : thresh Φ Ψ ε t < s
        · rw [indicator_of_mem hts, indicator_of_mem (mem_Ioo.2 ⟨ht0, (hset_eq t ht0).1 hts⟩)]
        · rw [indicator_of_notMem hts,
            indicator_of_notMem fun h ↦ hts ((hset_eq t ht0).2 (mem_Ioo.1 h).2)]
      · have hnot : t ∉ Ioo 0 (threshInv Φ Ψ ε s) := fun h ↦ ht0 h.1
        simp [ht0, hnot]
    rw [htrunc]
    have hderiv_le : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (ψ t / t ^ q) ≤
          ENNReal.ofReal q_hi * ENNReal.ofReal (Ψ t / t ^ (q + 1)) := by
      intro t ht
      rw [← ENNReal.ofReal_mul hq_hi.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := deriv_le_of_div_rpow_antitone hΨ hψ_mono hΨ_int hanti_Ψ_hi ht
      rw [Real.rpow_add ht, Real.rpow_one]
      calc ψ t / t ^ q ≤ (q_hi * Ψ t / t) / t ^ q :=
            div_le_div_of_nonneg_right hd (Real.rpow_nonneg ht.le q)
        _ = q_hi * (Ψ t / (t ^ q * t)) := by ring
    have hbound_int : ∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s), ENNReal.ofReal (ψ t / t ^ q) ≤
        ENNReal.ofReal ((q_hi * k_m) * (Φ s / s ^ p) ^ (q / p)) := by
      calc ∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s), ENNReal.ofReal (ψ t / t ^ q)
          ≤ ∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s),
              ENNReal.ofReal q_hi * ENNReal.ofReal (Ψ t / t ^ (q + 1)) :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hderiv_le t ht.1
        _ = ENNReal.ofReal q_hi *
              ∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s), ENNReal.ofReal (Ψ t / t ^ (q + 1)) :=
            lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp
              (hΨ.continuous.measurable.div (measurable_id.pow_const (q + 1)))).aemeasurable
        _ ≤ ENNReal.ofReal q_hi *
              ENNReal.ofReal (k_m * (Ψ (threshInv Φ Ψ ε s) / threshInv Φ Ψ ε s ^ q)) :=
            mul_le_mul_of_nonneg_left (hint_m _ huInv_pos) zero_le
        _ = ENNReal.ofReal ((q_hi * k_m) * (Φ s / s ^ p) ^ (q / p)) := by
            rw [threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hq hline hs,
              ← ENNReal.ofReal_mul hq_hi.le]
            congr 1; ring
    have hΦs_nn : 0 ≤ Φ s / s ^ p := div_nonneg (hΦ.nonneg s) (Real.rpow_nonneg hs.le p)
    calc (∫⁻ t in Ioo 0 (threshInv Φ Ψ ε s), ENNReal.ofReal (ψ t / t ^ q)) ^ (q / p)⁻¹
        ≤ (ENNReal.ofReal ((q_hi * k_m) * (Φ s / s ^ p) ^ (q / p))) ^ (q / p)⁻¹ :=
          ENNReal.rpow_le_rpow hbound_int (inv_nonneg.2 hr0.le)
      _ = ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * (Φ s / s ^ p)) := by
          rw [inv_div, ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (mul_nonneg hq_hi.le hkm) (Real.rpow_nonneg hΦs_nn _))
            (div_nonneg hp.le hq.le),
            Real.mul_rpow (mul_nonneg hq_hi.le hkm) (Real.rpow_nonneg hΦs_nn _),
            ← Real.rpow_mul hΦs_nn, div_mul_div_cancel₀ hp.ne', div_self hq.ne', Real.rpow_one]
  have houter : ∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
        (∫⁻ t in Ioi (0 : ℝ),
          {t : ℝ | thresh Φ Ψ ε t < s}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
          (q / p)⁻¹ ≤
      ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * p⁻¹) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ} := by
    rw [← lintegral_const_mul'' _ (by
      refine ((ENNReal.measurable_ofReal.comp hφ_mono.measurable).mul ?_).aemeasurable
      exact Antitone.measurable fun s₁ s₂ hs ↦
        measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hΦs_nn : 0 ≤ Φ s / s ^ p := div_nonneg (hΦ.nonneg s) (Real.rpow_nonneg hs0.le p)
    have hqk_nn : 0 ≤ (q_hi * k_m) ^ (p / q) := Real.rpow_nonneg (mul_nonneg hq_hi.le hkm) _
    have hp_inv : ENNReal.ofReal p⁻¹ * ENNReal.ofReal p = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
    calc (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
          (∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | thresh Φ Ψ ε t < s}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
            (q / p)⁻¹
        ≤ (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
            ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * (Φ s / s ^ p)) :=
          mul_le_mul_of_nonneg_left (hinner s hs0) zero_le
      _ = ENNReal.ofReal ((q_hi * k_m) ^ (p / q)) * 1 *
            (ENNReal.ofReal (s ^ (p - 1)) * ENNReal.ofReal (Φ s / s ^ p) *
              μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          rw [ENNReal.ofReal_mul hqk_nn]; ring
      _ = ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * p⁻¹) *
            (ENNReal.ofReal (p * (s ^ (p - 1) * (Φ s / s ^ p))) *
              μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          rw [← hp_inv, ENNReal.ofReal_mul (p := (q_hi * k_m) ^ (p / q)) (q := p⁻¹) hqk_nn,
            ENNReal.ofReal_mul (p := p) (q := s ^ (p - 1) * (Φ s / s ^ p)) hp.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
          ring
      _ ≤ ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * p⁻¹) *
            (ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal ?_) zero_le) zero_le
          have h1 : p * (s ^ (p - 1) * (Φ s / s ^ p)) = p * Φ s / s := by
            rw [Real.rpow_sub hs0, Real.rpow_one]
            field_simp [hs0.ne', (Real.rpow_pos_of_pos hs0 p).ne']
          rw [h1]
          exact hmono_Φ hs0
  have hint_meas : Measurable (fun t : ℝ ↦
      ∫⁻ s in Ioi (0 : ℝ),
        {s : ℝ | thresh Φ Ψ ε t < s}.indicator
          (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) := by
    have hg_m : Measurable (fun s : ℝ ↦
        ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))).mul
        (Antitone.measurable fun s₁ s₂ hs ↦
          measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs) hx)
    have hfun : Measurable (Function.uncurry fun (t s : ℝ) ↦
        {s : ℝ | thresh Φ Ψ ε t < s}.indicator
          (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) :=
      (hg_m.comp measurable_snd).indicator hR_meas
    exact hfun.lintegral_prod_right
  have hmink' : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (ψ t / t ^ q) *
        (∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | thresh Φ Ψ ε t < s}.indicator
            (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
          (q / p) ≤
      (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) *
          (∫⁻ t in Ioi (0 : ℝ),
            {t : ℝ | thresh Φ Ψ ε t < s}.indicator (fun t ↦ ENNReal.ofReal (ψ t / t ^ q)) t) ^
            (q / p)⁻¹) ^
        (q / p) := by
    convert hmink using 2
    ext t
    congr 2
    rw [setLIntegral_indicator (measurableSet_lt measurable_const measurable_id'),
      Measure.restrict_restrict (measurableSet_lt measurable_const measurable_id')]
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ}
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
            (ENNReal.ofReal (ψ t / t ^ q) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | thresh Φ Ψ ε t < s}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p)) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hstep1 t ht
    _ = ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (ψ t / t ^ q) *
              (∫⁻ s in Ioi (0 : ℝ),
                {s : ℝ | thresh Φ Ψ ε t < s}.indicator
                  (fun s ↦ ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) s) ^
                (q / p) :=
        lintegral_const_mul'' _ (hw_meas.mul (hint_meas.pow_const _).aemeasurable)
    _ ≤ ENNReal.ofReal ((M / K) ^ q * (p * truncAboveRpowConst p) ^ (q / p)) *
          (ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * p⁻¹) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
            (q / p) :=
        mul_le_mul_of_nonneg_left (hmink'.trans (ENNReal.rpow_le_rpow houter hr0.le)) zero_le
    _ = ENNReal.ofReal ((M / K) ^ q * (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m))) *
          (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
            (q / p) := by
        have hqk_nn : 0 ≤ q_hi * k_m := mul_nonneg hq_hi.le hkm
        have hbase_nn : 0 ≤ (q_hi * k_m) ^ (p / q) * p⁻¹ :=
          mul_nonneg (Real.rpow_nonneg hqk_nn _) (inv_nonneg.2 hp.le)
        have hrpow_eq : ENNReal.ofReal ((q_hi * k_m) ^ (p / q) * p⁻¹) ^ (q / p) =
            ENNReal.ofReal (((q_hi * k_m) ^ (p / q) * p⁻¹) ^ (q / p)) :=
          ENNReal.ofReal_rpow_of_nonneg hbase_nn hr0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← mul_assoc, hrpow_eq,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_nonneg hM hK.le) q)
            (Real.rpow_nonneg hpC_nn (q / p)))]
        congr 2
        rw [Real.mul_rpow hp.le hCp.le,
          Real.mul_rpow (Real.rpow_nonneg hqk_nn _) (inv_nonneg.2 hp.le),
          ← Real.rpow_mul hqk_nn, div_mul_div_cancel₀ hq.ne', div_self hp.ne', Real.rpow_one,
          div_eq_mul_inv]
        calc (M * K⁻¹) ^ q * (p ^ (q / p) * truncAboveRpowConst p ^ (q / p)) *
              (q_hi * k_m * p⁻¹ ^ (q / p))
            = (M * K⁻¹) ^ q * (p ^ (q / p) * p⁻¹ ^ (q / p)) *
                (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m)) := by ring
          _ = (M * K⁻¹) ^ q * (p * p⁻¹) ^ (q / p) *
                (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m)) := by
                rw [← Real.mul_rpow hp.le (inv_nonneg.2 hp.le)]
          _ = (M * K⁻¹) ^ q * 1 ^ (q / p) *
                (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m)) := by rw [mul_inv_cancel₀ hp.ne']
          _ = (M * K⁻¹) ^ q * (truncAboveRpowConst p ^ (q / p) * (q_hi * k_m)) := by
                rw [Real.one_rpow, mul_one]

end EndpointIntegralBounds

end Papers.arxiv_2610_38455
