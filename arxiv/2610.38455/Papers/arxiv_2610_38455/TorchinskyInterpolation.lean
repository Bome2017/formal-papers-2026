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

public import Papers.arxiv_2610_38455.TorchinskyEndpointIntegrals
public import Papers.arxiv_2610_38455.TorchinskyNegSlopeIntegrals
public import Papers.arxiv_2610_38455.YoungBanach

/-!
# Torchinsky's Orlicz–Marcinkiewicz Interpolation Theorem

Main theorem assembly for Section 4 of M. Vali Siadat & W. Urbina-Romero,
*Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`), covering all endpoint orderings
`0 < pᵢ ≤ qᵢ ≤ ∞` (`p₀ ≠ p₁`, `q₀ ≠ q₁`) and full `MemOrlicz` domain
`L^Φ(μ) ⊆ L^{p₀}(μ) + L^{p₁}(μ)`.

## Main declarations

* `Papers.arxiv_2610_38455.torchinsky_orlicz_marcinkiewicz_unit_ball`:
  modular unit-ball bound `∫ Ψ(|T f| / 2K) dν ≤ 1` when `∫ Φ(|f|) dμ ≤ 1`, covering all
  four endpoint orderings (`q₀ < q₁ < ∞`, `q₀ < q₁ = ∞` with `p₁ < ∞` or `p₁ = ∞`,
  `q₁ < q₀ < ∞`, and `q₁ < q₀ = ∞`).
* `Papers.arxiv_2610_38455.torchinsky_orlicz_marcinkiewicz`:
  Luxemburg-norm type `(Φ, Ψ)` bound `‖T f‖_Ψ ≤ 2 K ‖f‖_Φ` for every `f ∈ L^Φ(μ)` when
  `L^{p₀}(μ), L^{p₁}(μ) ⊆ D`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 728–853):
* Torchinsky's Orlicz–Marcinkiewicz theorem (`OrliczSpacesVali.tex:728–853`):
  `torchinsky_orlicz_marcinkiewicz_unit_ball`, `torchinsky_orlicz_marcinkiewicz`.

## Formalization Notes

* Proof-text and notation slips in `OrliczSpacesVali.tex:722-850` (removable `0/0` in `(2.2)` at
  `p₁ = ∞`, `\Phi` vs `\Psi`, `\Psi(s)/s^{p₁}` vs `\Phi(s)/s^{p₁}`, and `\varepsilon > 0` at line
  850) are documented in `TorchinskyHelpers.lean` and `README.md#formalization-notes` §5.4; the
  monotone/antitone ratio properties of `Φ` are derived directly from `(2.6)` via
  `torchinsky_derive_phi_monotone`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_38455

section MainTorchinskyTheorem

private lemma essSup_op_truncBelow_le_of_pos_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : (α → ℝ) → (β → ℝ)}
    {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p M ε γ K : ℝ} (hp : 0 < p) (hline : (0 : ℝ) = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hanti : AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) ∞ M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D)
    (hf_meas : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1)
    (hMK : 2 * M ≤ K) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 :=
  essSup_op_truncBelow_le_of_neg_slope hT hΦ hΨ hp hline hinv hanti hweak hf_mem hf_meas hmod
    hMK ht

private lemma essSup_op_truncAbove_le_of_neg_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : (α → ℝ) → (β → ℝ)}
    {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p M ε γ K : ℝ} (hp : 0 < p) (hline : (0 : ℝ) = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) ∞ M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncAbove u f ∈ D)
    (hf_meas : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1)
    (hMK : 2 * M ≤ K) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 :=
  essSup_op_truncAbove_le_of_pos_slope hT hΦ hΨ hp hline hinv hmono hweak hf_mem hf_meas hmod
    hMK ht

private lemma split_layercake_le_add_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure β} {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)}
    (hT : IsSublinearOn T D ν) {Φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {ε K : ℝ} (hK : 0 < K) {f : α → ℝ} (hfD : f ∈ D)
    (hf_trunc : ∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D ∧ signedTruncAbove u f ∈ D)
    {W : ℝ → ℝ≥0∞} (hW_meas : Measurable W)
    (hW_le : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) <
          ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤ W t) :
    ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν ≤
      (∫⁻ t in Ioi (0 : ℝ), W t) +
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) *
        ν {y | ENNReal.ofReal (K * t) <
          ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ}) := by
  have hψ_nn : ∀ t : ℝ, 0 < t → 0 ≤ ψ t := by
    intro t ht
    by_contra! hneg
    have hle : Ψ t ≤ 0 := by
      rw [hΨ_int t ht.le]
      calc ∫ s in (0 : ℝ)..t, ψ s ≤ ∫ _s in (0 : ℝ)..t, ψ t :=
            intervalIntegral.integral_mono_on ht.le hψ_mono.intervalIntegrable
              intervalIntegrable_const fun s hs ↦ hψ_mono hs.2
        _ = t * ψ t := by simp
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hneg.le
    linarith [hΨ.pos_of_ne_zero ht.ne']
  rw [lintegral_primitive_comp_abs_div_eq_layercake ν hψ_mono hψ_nn hΨ_int
    (hT.aestronglyMeasurable hfD) (by positivity : 0 < 2 * K),
    ← lintegral_add_left' hW_meas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two (thresh_pos hΦ hΨ ε ht0)
  have hsum : signedTruncBelow (2 * thresh Φ Ψ ε t) f +
      signedTruncAbove (2 * thresh Φ Ψ ε t) f = f :=
    signedTruncBelow_add_signedTruncAbove (2 * thresh Φ Ψ ε t) f
  have hae := hT.add_le_ae (hf_trunc _ hu_pos).1 (hf_trunc _ hu_pos).2
  rw [hsum] at hae
  have hsub : {y | ENNReal.ofReal ((2 * K) * t) < ‖T f y‖ₑ} ≤ᵐ[ν]
      {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ∪
      {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} := by
    filter_upwards [hae] with y hy hlt
    simp only [mem_ofPred_eq, mem_union, ← ofReal_norm, Real.norm_eq_abs] at hy hlt ⊢
    have hlt' : (2 * K) * t < |T f y| :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hlt
    by_contra! hboth
    have hb1 : |T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y| ≤ K * t :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hboth.1
    have hb2 : |T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y| ≤ K * t :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hboth.2
    linarith
  calc ENNReal.ofReal (ψ t) * ν {y | ENNReal.ofReal (2 * K * t) < ‖T f y‖ₑ}
      ≤ ENNReal.ofReal (ψ t) *
          (ν {y | ENNReal.ofReal (K * t) <
              ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} +
            ν {y | ENNReal.ofReal (K * t) <
              ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ}) :=
        mul_le_mul_of_nonneg_left ((measure_mono_ae hsub).trans (measure_union_le _ _)) zero_le
    _ = ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) <
            ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} +
        ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) <
            ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} :=
        mul_add _ _ _
    _ ≤ W t + ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) <
            ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} :=
        add_le_add_left (hW_le t ht0) _

private lemma modular_layercake_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hφ_mono : Monotone φ)
    (hΦ_int : ∀ s : ℝ, 0 ≤ s → Φ s = ∫ r in (0 : ℝ)..s, φ r)
    {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ} ≤ 1 := by
  have hφ_nn : ∀ s : ℝ, 0 < s → 0 ≤ φ s := by
    intro s hs
    by_contra! hneg
    have hle : Φ s ≤ 0 := by
      rw [hΦ_int s hs.le]
      calc ∫ r in (0 : ℝ)..s, φ r ≤ ∫ _r in (0 : ℝ)..s, φ s :=
            intervalIntegral.integral_mono_on hs.le hφ_mono.intervalIntegrable
              intervalIntegrable_const fun r hr ↦ hφ_mono hr.2
        _ = s * φ s := by simp
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hneg.le
    linarith [hΦ.pos_of_ne_zero hs.ne']
  have hlc :=
    lintegral_primitive_comp_abs_div_eq_layercake μ hφ_mono hφ_nn hΦ_int hf_meas zero_lt_one
  simp only [div_one, one_mul] at hlc
  exact hlc.symm.trans_le hmod

private lemma mul_rpow_le_const_of_ge {M c q K : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hq : 0 < q)
    (hK : 0 < K) (hge : M * c ^ (1 / q) ≤ K) :
    (M / K) ^ q * c ≤ 1 := by
  by_cases hM0 : M = 0
  · simp [hM0, Real.zero_rpow hq.ne']
  · have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have h1 : (M * c ^ (1 / q)) ^ q ≤ K ^ q := Real.rpow_le_rpow (by positivity) hge hq.le
    rw [Real.mul_rpow hM (Real.rpow_nonneg hc _), ← Real.rpow_mul hc,
      one_div_mul_cancel hq.ne', Real.rpow_one] at h1
    rw [Real.div_rpow hM hK.le, div_mul_eq_mul_div, div_le_one (Real.rpow_pos_of_pos hK q)]
    exact h1

private theorem torchinsky_derive_phi_monotone {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΨ : IsNFunction Ψ) {p₀ q₀ p₁ q₁ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp_lt : p₀ < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hq_ne : q₀ ≠ q₁)
    (hinv : ∀ t : ℝ, 0 < t →
      nFunctionInv Ψ t =
        nFunctionInv Φ (t ^ interpSlope (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal) *
        t ^ interpIntercept (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal)
    (hmono_Ψ_m : MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊓ q₁).toReal) (Ioi 0))
    (hanti_Ψ_l : (q₀ ⊔ q₁) < ∞ →
      AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊔ q₁).toReal) (Ioi 0)) :
    MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p₀.toReal) (Ioi 0) ∧
      (p₁ ≠ ∞ → AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p₁.toReal) (Ioi 0)) := by
  have hp₀_top : p₀ ≠ ∞ := hp_lt.ne_top
  have hp₁_pos : 0 < p₁ := hp₀.trans hp_lt
  have hp₀_r : 0 < p₀.toReal := ENNReal.toReal_pos hp₀.ne' hp₀_top
  have hq₀_pos : 0 < q₀ := hp₀.trans_le hpq₀
  have hq₁_pos : 0 < q₁ := hp₁_pos.trans_le hpq₁
  set α₀ := (1 / p₀).toReal
  set β₀ := (1 / q₀).toReal
  set α₁ := (1 / p₁).toReal
  set β₁ := (1 / q₁).toReal
  set ε := interpSlope α₀ β₀ α₁ β₁
  set γ := interpIntercept α₀ β₀ α₁ β₁
  have hα_gt : α₁ < α₀ := by
    dsimp [α₀, α₁]
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · simp [hp₀_r]
    · exact one_div_lt_one_div_of_lt hp₀_r ((ENNReal.toReal_lt_toReal hp₀_top hp₁_top).2 hp_lt)
  have hline₀ : (1 / q₀).toReal = ε / p₀.toReal + γ := by
    have h0 := interpLine_left α₀ β₀ α₁ β₁
    simpa [α₀, β₀, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h0.symm
  rcases lt_or_gt_of_ne hq_ne with hq_lt | hq_gt
  · have hq₀_top : q₀ ≠ ∞ := hq_lt.ne_top
    have hq₀_r : 0 < q₀.toReal := ENNReal.toReal_pos hq₀_pos.ne' hq₀_top
    have hβ_gt : β₁ < β₀ := by
      dsimp [β₀, β₁]
      rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
      rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
      · simp [hq₀_r]
      · exact one_div_lt_one_div_of_lt hq₀_r ((ENNReal.toReal_lt_toReal hq₀_top hq₁_top).2 hq_lt)
    have hε : 0 < ε := div_pos (sub_pos.2 hβ_gt) (sub_pos.2 hα_gt)
    rw [inf_of_le_left hq_lt.le] at hmono_Ψ_m
    rw [sup_of_le_right hq_lt.le] at hanti_Ψ_l
    refine ⟨monotoneOn_div_rpow_of_threshInv hΦ hΨ hp₀_r hq₀_pos hline₀ hinv
      (Or.inl ⟨hε, hq₀_top, hmono_Ψ_m⟩), fun hp₁_top ↦ ?_⟩
    have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_pos.ne' hp₁_top
    have hline₁ : (1 / q₁).toReal = ε / p₁.toReal + γ := by
      have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_gt.ne'
      simpa [α₁, β₁, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h1.symm
    refine antitoneOn_div_rpow_of_threshInv hΦ hΨ hp₁_r hq₁_pos hline₁ hinv (Or.inl ⟨hε, ?_⟩)
    rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
    · exact Or.inl rfl
    · exact Or.inr (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₁_top))
  · have hq₁_top : q₁ ≠ ∞ := hq_gt.ne_top
    have hq₁_r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_top
    have hβ_lt : β₀ < β₁ := by
      dsimp [β₀, β₁]
      rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
      rcases eq_or_ne q₀ ∞ with rfl | hq₀_top
      · simp [hq₁_r]
      · exact one_div_lt_one_div_of_lt hq₁_r ((ENNReal.toReal_lt_toReal hq₁_top hq₀_top).2 hq_gt)
    have hε : ε < 0 := div_neg_of_neg_of_pos (sub_neg.2 hβ_lt) (sub_pos.2 hα_gt)
    rw [inf_of_le_right hq_gt.le] at hmono_Ψ_m
    rw [sup_of_le_left hq_gt.le] at hanti_Ψ_l
    refine ⟨monotoneOn_div_rpow_of_threshInv hΦ hΨ hp₀_r hq₀_pos hline₀ hinv
      (Or.inr ⟨hε, ?_⟩), fun hp₁_top ↦ ?_⟩
    · rcases eq_or_ne q₀ ∞ with rfl | hq₀_top
      · exact Or.inl rfl
      · exact Or.inr (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₀_top))
    · have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_pos.ne' hp₁_top
      have hline₁ : (1 / q₁).toReal = ε / p₁.toReal + γ := by
        have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_gt.ne'
        simpa [α₁, β₁, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h1.symm
      exact antitoneOn_div_rpow_of_threshInv hΦ hΨ hp₁_r hq₁_pos hline₁ hinv
        (Or.inr ⟨hε, hq₁_top, hmono_Ψ_m⟩)

private theorem torchinsky_unit_ball_of_lt {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hφ_mono : Monotone φ) (hΦ_int : ∀ s : ℝ, 0 ≤ s → Φ s = ∫ r in (0 : ℝ)..s, φ r)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {p₀ q₀ p₁ q₁ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp_lt : p₀ < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hq_ne : q₀ ≠ q₁)
    {M₀ M₁ : ℝ}
    (hinv : ∀ t : ℝ, 0 < t →
      nFunctionInv Ψ t =
        nFunctionInv Φ (t ^ interpSlope (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal) *
        t ^ interpIntercept (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal)
    (hmono_Ψ_m : MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊓ q₁).toReal) (Ioi 0))
    (hint_m_ex : ∃ k_m ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊓ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_m * (Ψ t / t ^ (q₀ ⊓ q₁).toReal)))
    (hanti_Ψ_l : (q₀ ⊔ q₁) < ∞ →
      AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊔ q₁).toReal) (Ioi 0))
    (hint_l_ex : (q₀ ⊔ q₁) < ∞ → ∃ k_l ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioi t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊔ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_l * (Ψ t / t ^ (q₀ ⊔ q₁).toReal)))
    (hl_inf_ex : (q₀ ⊔ q₁) = ∞ →
      ∃ q_hi : ℝ, (q₀ ⊓ q₁).toReal < q_hi ∧ AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q_hi) (Ioi 0))
    (hweak₀ : HasWeakType T D μ ν p₀ q₀ M₀)
    (hweak₁ : HasWeakType T D μ ν p₁ q₁ M₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : α → ℝ}, f ∈ D → AEStronglyMeasurable f μ →
      (∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D ∧ signedTruncAbove u f ∈ D) →
      ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν ≤ 1 := by
  obtain ⟨hmono_Φ, hanti_Φ⟩ := torchinsky_derive_phi_monotone hΦ hΨ hp₀ hp_lt hpq₀ hpq₁ hq_ne
    hinv hmono_Ψ_m hanti_Ψ_l
  obtain ⟨k_m, hkm, hint_m⟩ := hint_m_ex
  have hp₀_top : p₀ ≠ ∞ := hp_lt.ne_top
  have hp₁_pos : 0 < p₁ := hp₀.trans hp_lt
  have hp₀_r : 0 < p₀.toReal := ENNReal.toReal_pos hp₀.ne' hp₀_top
  have hmono_Φ_deriv : ∀ {s : ℝ}, 0 < s → p₀.toReal * Φ s / s ≤ φ s :=
    fun hs ↦ le_deriv_of_div_rpow_monotone hΦ hφ_mono hΦ_int hmono_Φ hs
  set α₀ := (1 / p₀).toReal
  set β₀ := (1 / q₀).toReal
  set α₁ := (1 / p₁).toReal
  set β₁ := (1 / q₁).toReal
  set ε := interpSlope α₀ β₀ α₁ β₁
  set γ := interpIntercept α₀ β₀ α₁ β₁
  have hα_gt : α₁ < α₀ := by
    dsimp [α₀, α₁]
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · simp [hp₀_r]
    · exact one_div_lt_one_div_of_lt hp₀_r ((ENNReal.toReal_lt_toReal hp₀_top hp₁_top).2 hp_lt)
  have hα_ne : α₀ ≠ α₁ := hα_gt.ne'
  have hCp₀_nn : 0 ≤ truncAboveRpowConst p₀.toReal := (truncAboveRpowConst_pos _).le
  rcases lt_or_gt_of_ne hq_ne with hq_lt | hq_gt
  · have hq₀_top : q₀ ≠ ∞ := hq_lt.ne_top
    have hq₀_pos : 0 < q₀ := hp₀.trans_le hpq₀
    have hq₀_r : 0 < q₀.toReal := ENNReal.toReal_pos hq₀_pos.ne' hq₀_top
    have hpq₀_r : p₀.toReal ≤ q₀.toReal := ENNReal.toReal_mono hq₀_top hpq₀
    have hβ_gt : β₁ < β₀ := by
      dsimp [β₀, β₁]
      rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
      rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
      · simp [hq₀_r]
      · exact one_div_lt_one_div_of_lt hq₀_r ((ENNReal.toReal_lt_toReal hq₀_top hq₁_top).2 hq_lt)
    have hε : 0 < ε := div_pos (sub_pos.2 hβ_gt) (sub_pos.2 hα_gt)
    have hline₀ : 1 / q₀.toReal = ε / p₀.toReal + γ := by
      have h0 := interpLine_left (β₀ := β₀) (β₁ := β₁) α₀ α₁
      simpa [α₀, β₀, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h0.symm
    have hq_min : q₀ ⊓ q₁ = q₀ := inf_of_le_left hq_lt.le
    have hq_max : q₀ ⊔ q₁ = q₁ := sup_of_le_right hq_lt.le
    rw [hq_min] at hint_m hl_inf_ex
    rw [hq_max] at hanti_Ψ_l hint_l_ex hl_inf_ex
    rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
    · obtain ⟨q_hi, hq_hi_gt, hanti_Ψ_hi⟩ := hl_inf_ex rfl
      have hq_hi : 0 < q_hi := hq₀_r.trans hq_hi_gt
      set c₀ := truncAboveRpowConst p₀.toReal ^ (q₀.toReal / p₀.toReal) * (q_hi * k_m)
      refine ⟨max 1 (max (2 * M₁) (M₀ * (2 * c₀) ^ (1 / q₀.toReal))),
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {f} hfD hf_meas hf_trunc hmod ↦ ?_⟩
      set K := max 1 (max (2 * M₁) (M₀ * (2 * c₀) ^ (1 / q₀.toReal)))
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hMK₁ : 2 * M₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hMK₀ : M₀ * (2 * c₀) ^ (1 / q₀.toReal) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hI₁_zero : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (ψ t) *
            ν {y | ENNReal.ofReal (K * t) <
              ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} ≤ 0 := by
        intro t ht
        rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
        · have hγ0 : γ = 0 := by
            have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_ne
            simpa [α₁, β₁, ε, γ] using h1
          have hinv0 : ∀ s : ℝ, 0 < s →
              nFunctionInv Ψ s = nFunctionInv Φ (s ^ ε) * s ^ (0 : ℝ) := fun s hs ↦ by
            rw [hinv s hs, hγ0]
          rw [essSup_op_truncBelow_top_le hT hΦ hΨ hinv0 hweak₁
            (fun u hu ↦ (hf_trunc u hu).1) hf_meas hMK₁ ht, mul_zero]
        · have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_pos.ne' hp₁_top
          have hweak₁' : HasWeakType T D μ ν (ENNReal.ofReal p₁.toReal) ∞ M₁ := by
            rwa [ENNReal.ofReal_toReal hp₁_top]
          have hline₁ : (0 : ℝ) = ε / p₁.toReal + γ := by
            have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_ne
            simpa [α₁, β₁, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h1.symm
          rw [essSup_op_truncBelow_le_of_pos_slope hT hΦ hΨ hp₁_r hline₁ hinv
            (hanti_Φ hp₁_top) hweak₁' (fun u hu ↦ (hf_trunc u hu).1) hf_meas hmod hMK₁ ht,
            mul_zero]
      have hweak₀' :
          HasWeakType T D μ ν (ENNReal.ofReal p₀.toReal) (ENNReal.ofReal q₀.toReal) M₀ := by
        rwa [ENNReal.ofReal_toReal hp₀_top, ENNReal.ofReal_toReal hq₀_top]
      have hI₂ := bound_above_integral_of_pos_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
        hp₀_r hq₀_r hpq₀_r hq_hi hweak₀.1 hkm hε hK hline₀ hinv hanti_Ψ_hi hmono_Φ_deriv
        hint_m hweak₀' (fun u hu ↦ (hf_trunc u hu).2)
        (fun u hu ↦ by
          have := memLp_signedTruncAbove_of_monotone hΦ hp₀ hp₀_top hmono_Φ hu hf_meas hmod
          rwa [ENNReal.ofReal_toReal hp₀_top])
        hf_meas
      have hJ := modular_layercake_le_one hΦ hφ_mono hΦ_int hf_meas hmod
      have hJr : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₀.toReal / p₀.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₀_r.le hp₀_r.le)).trans_eq (ENNReal.one_rpow _)
      have hc₀ : (M₀ / K) ^ q₀.toReal * c₀ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₀.1 (by positivity) hq₀_r hK hMK₀
        linarith
      calc ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν
          ≤ (∫⁻ _t in Ioi (0 : ℝ), (0 : ℝ≥0∞)) +
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) *
                ν {y | ENNReal.ofReal (K * t) <
                  ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} :=
            split_layercake_le_add_measurable hT hΦ hΨ hψ_mono hΨ_int hK hfD hf_trunc
              measurable_const hI₁_zero
        _ ≤ ENNReal.ofReal ((M₀ / K) ^ q₀.toReal * c₀) *
              (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
                (q₀.toReal / p₀.toReal) := by simpa [c₀] using hI₂
        _ ≤ ENNReal.ofReal (1 / 2) * 1 := mul_le_mul' (ENNReal.ofReal_le_ofReal hc₀) hJr
        _ ≤ 1 := by
            rw [mul_one, ENNReal.ofReal_le_one]
            norm_num
    · obtain ⟨k_l, hkl, hint_l⟩ := hint_l_ex (lt_top_iff_ne_top.2 hq₁_top)
      have hq₁_pos : 0 < q₁ := hp₁_pos.trans_le hpq₁
      have hq₁_r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_top
      have hp₁_top : p₁ ≠ ∞ := (hpq₁.trans_lt (lt_top_iff_ne_top.2 hq₁_top)).ne
      have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_pos.ne' hp₁_top
      have hpq₁_r : p₁.toReal ≤ q₁.toReal := ENNReal.toReal_mono hq₁_top hpq₁
      have hline₁ : 1 / q₁.toReal = ε / p₁.toReal + γ := by
        have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_ne
        simpa [α₁, β₁, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h1.symm
      set c₁ := 2 ^ q₁.toReal * (p₁.toReal / p₀.toReal) ^ (q₁.toReal / p₁.toReal) *
        (q₁.toReal * k_l)
      set c₀ := truncAboveRpowConst p₀.toReal ^ (q₀.toReal / p₀.toReal) * (q₁.toReal * k_m)
      refine ⟨max 1 (max (M₁ * (2 * c₁) ^ (1 / q₁.toReal)) (M₀ * (2 * c₀) ^ (1 / q₀.toReal))),
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {f} hfD hf_meas hf_trunc hmod ↦ ?_⟩
      set K := max 1 (max (M₁ * (2 * c₁) ^ (1 / q₁.toReal)) (M₀ * (2 * c₀) ^ (1 / q₀.toReal)))
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hMK₁ : M₁ * (2 * c₁) ^ (1 / q₁.toReal) ≤ K :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hMK₀ : M₀ * (2 * c₀) ^ (1 / q₀.toReal) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hweak₁' :
          HasWeakType T D μ ν (ENNReal.ofReal p₁.toReal) (ENNReal.ofReal q₁.toReal) M₁ := by
        rwa [ENNReal.ofReal_toReal hp₁_top, ENNReal.ofReal_toReal hq₁_top]
      have hweak₀' :
          HasWeakType T D μ ν (ENNReal.ofReal p₀.toReal) (ENNReal.ofReal q₀.toReal) M₀ := by
        rwa [ENNReal.ofReal_toReal hp₀_top, ENNReal.ofReal_toReal hq₀_top]
      obtain ⟨W, hW_meas, hW_le, hI₁⟩ :=
        bound_below_integral_of_pos_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
          hp₁_r hp₀_r hq₁_r hpq₁_r hweak₁.1 hkl hε hK hline₁ hinv
          (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₁_top)) hmono_Φ_deriv hint_l hweak₁'
          (fun u hu ↦ (hf_trunc u hu).1)
          (fun u hu ↦ by
            have := memLp_signedTruncBelow_of_antitone hΦ hp₁_pos hanti_Φ hu hf_meas hmod
            rwa [ENNReal.ofReal_toReal hp₁_top])
          hf_meas
      have hI₂ := bound_above_integral_of_pos_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
        hp₀_r hq₀_r hpq₀_r hq₁_r hweak₀.1 hkm hε hK hline₀ hinv
        (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₁_top)) hmono_Φ_deriv hint_m hweak₀'
        (fun u hu ↦ (hf_trunc u hu).2)
        (fun u hu ↦ by
          have := memLp_signedTruncAbove_of_monotone hΦ hp₀ hp₀_top hmono_Φ hu hf_meas hmod
          rwa [ENNReal.ofReal_toReal hp₀_top])
        hf_meas
      have hJ := modular_layercake_le_one hΦ hφ_mono hΦ_int hf_meas hmod
      have hJr₁ : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₁.toReal / p₁.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₁_r.le hp₁_r.le)).trans_eq (ENNReal.one_rpow _)
      have hJr₀ : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₀.toReal / p₀.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₀_r.le hp₀_r.le)).trans_eq (ENNReal.one_rpow _)
      have hc₁ : (M₁ / K) ^ q₁.toReal * c₁ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₁.1 (by positivity) hq₁_r hK hMK₁
        linarith
      have hc₀ : (M₀ / K) ^ q₀.toReal * c₀ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₀.1 (by positivity) hq₀_r hK hMK₀
        linarith
      have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      calc ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν
          ≤ _ := split_layercake_le_add_measurable hT hΦ hΨ hψ_mono hΨ_int hK hfD hf_trunc
              hW_meas hW_le
        _ ≤ ENNReal.ofReal (1 / 2) * 1 + ENNReal.ofReal (1 / 2) * 1 :=
            add_le_add
              (hI₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc₁) hJr₁))
              (hI₂.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc₀) hJr₀))
        _ = 1 := by simpa using hhalf
  · have hq₁_top : q₁ ≠ ∞ := hq_gt.ne_top
    have hq₁_pos : 0 < q₁ := hp₁_pos.trans_le hpq₁
    have hq₁_r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_top
    have hp₁_top : p₁ ≠ ∞ := (hpq₁.trans_lt (lt_top_iff_ne_top.2 hq₁_top)).ne
    have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁_pos.ne' hp₁_top
    have hpq₁_r : p₁.toReal ≤ q₁.toReal := ENNReal.toReal_mono hq₁_top hpq₁
    have hβ_lt : β₀ < β₁ := by
      dsimp [β₀, β₁]
      rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
      rcases eq_or_ne q₀ ∞ with rfl | hq₀_top
      · simp [hq₁_r]
      · exact one_div_lt_one_div_of_lt hq₁_r ((ENNReal.toReal_lt_toReal hq₁_top hq₀_top).2 hq_gt)
    have hε : ε < 0 := div_neg_of_neg_of_pos (sub_neg.2 hβ_lt) (sub_pos.2 hα_gt)
    have hline₁ : 1 / q₁.toReal = ε / p₁.toReal + γ := by
      have h1 := interpLine_right (α₀ := α₀) (β₀ := β₀) (β₁ := β₁) hα_ne
      simpa [α₁, β₁, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h1.symm
    have hq_min : q₀ ⊓ q₁ = q₁ := inf_of_le_right hq_gt.le
    have hq_max : q₀ ⊔ q₁ = q₀ := sup_of_le_left hq_gt.le
    rw [hq_min] at hint_m hl_inf_ex
    rw [hq_max] at hanti_Ψ_l hint_l_ex hl_inf_ex
    rcases eq_or_ne q₀ ∞ with rfl | hq₀_top
    · obtain ⟨q_hi, hq_hi_gt, hanti_Ψ_hi⟩ := hl_inf_ex rfl
      have hq_hi : 0 < q_hi := hq₁_r.trans hq_hi_gt
      set c₁ := 2 ^ q₁.toReal * (p₁.toReal / p₀.toReal) ^ (q₁.toReal / p₁.toReal) * (q_hi * k_m)
      refine ⟨max 1 (max (2 * M₀) (M₁ * (2 * c₁) ^ (1 / q₁.toReal))),
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {f} hfD hf_meas hf_trunc hmod ↦ ?_⟩
      set K := max 1 (max (2 * M₀) (M₁ * (2 * c₁) ^ (1 / q₁.toReal)))
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hMK₀ : 2 * M₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hMK₁ : M₁ * (2 * c₁) ^ (1 / q₁.toReal) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hweak₀' : HasWeakType T D μ ν (ENNReal.ofReal p₀.toReal) ∞ M₀ := by
        rwa [ENNReal.ofReal_toReal hp₀_top]
      have hline₀ : (0 : ℝ) = ε / p₀.toReal + γ := by
        have h0 := interpLine_left α₀ β₀ α₁ β₁
        simpa [α₀, β₀, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h0.symm
      have hI₂ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ψ t) *
          ν {y | ENNReal.ofReal (K * t) <
            ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
        simp only [Pi.zero_apply]
        rw [essSup_op_truncAbove_le_of_neg_slope hT hΦ hΨ hp₀_r hline₀ hinv
          hmono_Φ hweak₀' (fun u hu ↦ (hf_trunc u hu).2) hf_meas hmod hMK₀ (mem_Ioi.1 ht),
          mul_zero]
      have hweak₁' :
          HasWeakType T D μ ν (ENNReal.ofReal p₁.toReal) (ENNReal.ofReal q₁.toReal) M₁ := by
        rwa [ENNReal.ofReal_toReal hp₁_top, ENNReal.ofReal_toReal hq₁_top]
      obtain ⟨W, hW_meas, hW_le, hI₁⟩ :=
        bound_below_integral_of_neg_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
          hp₁_r hp₀_r hq₁_r hpq₁_r hq_hi hweak₁.1 hkm hε hK hline₁ hinv hanti_Ψ_hi hmono_Φ_deriv
          hint_m hweak₁' (fun u hu ↦ (hf_trunc u hu).1)
          (fun u hu ↦ by
            have := memLp_signedTruncBelow_of_antitone hΦ hp₁_pos hanti_Φ hu hf_meas hmod
            rwa [ENNReal.ofReal_toReal hp₁_top])
          hf_meas
      have hJ := modular_layercake_le_one hΦ hφ_mono hΦ_int hf_meas hmod
      have hJr : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₁.toReal / p₁.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₁_r.le hp₁_r.le)).trans_eq (ENNReal.one_rpow _)
      have hc₁ : (M₁ / K) ^ q₁.toReal * c₁ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₁.1 (by positivity) hq₁_r hK hMK₁
        linarith
      calc ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν
          ≤ _ := split_layercake_le_add_measurable hT hΦ hΨ hψ_mono hΨ_int hK hfD hf_trunc
              hW_meas hW_le
        _ = (∫⁻ t in Ioi (0 : ℝ), W t) + 0 := by rw [hI₂]
        _ ≤ ENNReal.ofReal ((M₁ / K) ^ q₁.toReal * c₁) *
              (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
                (q₁.toReal / p₁.toReal) := by simpa [c₁] using hI₁
        _ ≤ ENNReal.ofReal (1 / 2) * 1 := mul_le_mul' (ENNReal.ofReal_le_ofReal hc₁) hJr
        _ ≤ 1 := by
            rw [mul_one, ENNReal.ofReal_le_one]
            norm_num
    · obtain ⟨k_l, hkl, hint_l⟩ := hint_l_ex (lt_top_iff_ne_top.2 hq₀_top)
      have hq₀_pos : 0 < q₀ := hp₀.trans_le hpq₀
      have hq₀_r : 0 < q₀.toReal := ENNReal.toReal_pos hq₀_pos.ne' hq₀_top
      have hpq₀_r : p₀.toReal ≤ q₀.toReal := ENNReal.toReal_mono hq₀_top hpq₀
      have hline₀ : 1 / q₀.toReal = ε / p₀.toReal + γ := by
        have h0 := interpLine_left α₀ β₀ α₁ β₁
        simpa [α₀, β₀, ε, γ, ENNReal.toReal_div, div_eq_mul_inv] using h0.symm
      set c₁ := 2 ^ q₁.toReal * (p₁.toReal / p₀.toReal) ^ (q₁.toReal / p₁.toReal) *
        (q₀.toReal * k_m)
      set c₀ := truncAboveRpowConst p₀.toReal ^ (q₀.toReal / p₀.toReal) * (q₀.toReal * k_l)
      refine ⟨max 1 (max (M₁ * (2 * c₁) ^ (1 / q₁.toReal)) (M₀ * (2 * c₀) ^ (1 / q₀.toReal))),
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {f} hfD hf_meas hf_trunc hmod ↦ ?_⟩
      set K := max 1 (max (M₁ * (2 * c₁) ^ (1 / q₁.toReal)) (M₀ * (2 * c₀) ^ (1 / q₀.toReal)))
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hMK₁ : M₁ * (2 * c₁) ^ (1 / q₁.toReal) ≤ K :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hMK₀ : M₀ * (2 * c₀) ^ (1 / q₀.toReal) ≤ K :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hweak₁' :
          HasWeakType T D μ ν (ENNReal.ofReal p₁.toReal) (ENNReal.ofReal q₁.toReal) M₁ := by
        rwa [ENNReal.ofReal_toReal hp₁_top, ENNReal.ofReal_toReal hq₁_top]
      have hweak₀' :
          HasWeakType T D μ ν (ENNReal.ofReal p₀.toReal) (ENNReal.ofReal q₀.toReal) M₀ := by
        rwa [ENNReal.ofReal_toReal hp₀_top, ENNReal.ofReal_toReal hq₀_top]
      obtain ⟨W, hW_meas, hW_le, hI₁⟩ :=
        bound_below_integral_of_neg_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
          hp₁_r hp₀_r hq₁_r hpq₁_r hq₀_r hweak₁.1 hkm hε hK hline₁ hinv
          (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₀_top)) hmono_Φ_deriv hint_m hweak₁'
          (fun u hu ↦ (hf_trunc u hu).1)
          (fun u hu ↦ by
            have := memLp_signedTruncBelow_of_antitone hΦ hp₁_pos hanti_Φ hu hf_meas hmod
            rwa [ENNReal.ofReal_toReal hp₁_top])
          hf_meas
      have hI₂ := bound_above_integral_of_neg_slope hΦ hΨ hφ_mono hψ_mono hΨ_int
        hp₀_r hq₀_r hpq₀_r hweak₀.1 hkl hε hK hline₀ hinv
        (hanti_Ψ_l (lt_top_iff_ne_top.2 hq₀_top)) hmono_Φ_deriv hint_l hweak₀'
        (fun u hu ↦ (hf_trunc u hu).2)
        (fun u hu ↦ by
          have := memLp_signedTruncAbove_of_monotone hΦ hp₀ hp₀_top hmono_Φ hu hf_meas hmod
          rwa [ENNReal.ofReal_toReal hp₀_top])
        hf_meas
      have hJ := modular_layercake_le_one hΦ hφ_mono hΦ_int hf_meas hmod
      have hJr₁ : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₁.toReal / p₁.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₁_r.le hp₁_r.le)).trans_eq (ENNReal.one_rpow _)
      have hJr₀ : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s) * μ {x | ENNReal.ofReal s < ‖f x‖ₑ}) ^
          (q₀.toReal / p₀.toReal) ≤ 1 :=
        (ENNReal.rpow_le_rpow hJ (div_nonneg hq₀_r.le hp₀_r.le)).trans_eq (ENNReal.one_rpow _)
      have hc₁ : (M₁ / K) ^ q₁.toReal * c₁ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₁.1 (by positivity) hq₁_r hK hMK₁
        linarith
      have hc₀ : (M₀ / K) ^ q₀.toReal * c₀ ≤ 1 / 2 := by
        have h1 := mul_rpow_le_const_of_ge hweak₀.1 (by positivity) hq₀_r hK hMK₀
        linarith
      have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      calc ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν
          ≤ _ := split_layercake_le_add_measurable hT hΦ hΨ hψ_mono hΨ_int hK hfD hf_trunc
              hW_meas hW_le
        _ ≤ ENNReal.ofReal (1 / 2) * 1 + ENNReal.ofReal (1 / 2) * 1 :=
            add_le_add
              (hI₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc₁) hJr₁))
              (hI₂.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc₀) hJr₀))
        _ = 1 := by simpa using hhalf

/-- **Torchinsky's Orlicz–Marcinkiewicz Interpolation Theorem (unit-ball modular form)**.

If `T` is a sublinear operator of simultaneous weak types `(p₀, q₀)` and `(p₁, q₁)` with
`0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁`, `q₀ ≠ q₁`, and N-functions `Φ(t) = ∫₀ᵗ φ(s) ds`,
`Ψ(t) = ∫₀ᵗ ψ(s) ds` satisfying the integral conditions `(2.4)`–`(2.5)` and inverse relation
`Ψ⁻¹(t) = Φ⁻¹(t^ε) t^γ` `(2.6)` along the line through `(1/pᵢ, 1/qᵢ)`, then there exists
`K > 0` such that `∫ Φ(|f|) dμ ≤ 1` implies `∫ Ψ(|T f| / (2 K)) dν ≤ 1`. -/
theorem torchinsky_orlicz_marcinkiewicz_unit_ball {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hφ_mono : Monotone φ) (hΦ_int : ∀ s : ℝ, 0 ≤ s → Φ s = ∫ r in (0 : ℝ)..s, φ r)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    {p₀ q₀ p₁ q₁ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hp_ne : p₀ ≠ p₁) (hq_ne : q₀ ≠ q₁)
    {M₀ M₁ : ℝ}
    (hinv : ∀ t : ℝ, 0 < t →
      nFunctionInv Ψ t =
        nFunctionInv Φ (t ^ interpSlope (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal) *
        t ^ interpIntercept (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal)
    (hmono_Ψ_m : MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊓ q₁).toReal) (Ioi 0))
    (hint_m_ex : ∃ k_m ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊓ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_m * (Ψ t / t ^ (q₀ ⊓ q₁).toReal)))
    (hanti_Ψ_l : (q₀ ⊔ q₁) < ∞ →
      AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊔ q₁).toReal) (Ioi 0))
    (hint_l_ex : (q₀ ⊔ q₁) < ∞ → ∃ k_l ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioi t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊔ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_l * (Ψ t / t ^ (q₀ ⊔ q₁).toReal)))
    (hl_inf_ex : (q₀ ⊔ q₁) = ∞ →
      ∃ q_hi : ℝ, (q₀ ⊓ q₁).toReal < q_hi ∧ AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q_hi) (Ioi 0))
    (hweak₀ : HasWeakType T D μ ν p₀ q₀ M₀)
    (hweak₁ : HasWeakType T D μ ν p₁ q₁ M₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : α → ℝ}, f ∈ D → AEStronglyMeasurable f μ →
      (∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D ∧ signedTruncAbove u f ∈ D) →
      ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1 →
      ∫⁻ y, ENNReal.ofReal (Ψ (|T f y| / (2 * K))) ∂ν ≤ 1 := by
  rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
  · exact torchinsky_unit_ball_of_lt hT hΦ hΨ hφ_mono hΦ_int hψ_mono hΨ_int hp₀ hp_lt hpq₀ hpq₁
      hq_ne hinv hmono_Ψ_m hint_m_ex hanti_Ψ_l hint_l_ex hl_inf_ex hweak₀ hweak₁
  · have hε_symm : interpSlope (1 / p₁).toReal (1 / q₁).toReal (1 / p₀).toReal (1 / q₀).toReal =
        interpSlope (1 / p₀).toReal (1 / q₀).toReal (1 / p₁).toReal (1 / q₁).toReal := by
      simp only [interpSlope_def]
      rw [← neg_sub (1 / q₀).toReal (1 / q₁).toReal, ← neg_sub (1 / p₀).toReal (1 / p₁).toReal,
        neg_div_neg_eq]
    have hγ_symm :
        interpIntercept (1 / p₁).toReal (1 / q₁).toReal (1 / p₀).toReal (1 / q₀).toReal =
        interpIntercept (1 / p₀).toReal (1 / q₀).toReal (1 / p₁).toReal (1 / q₁).toReal := by
      have hp₁_top : p₁ ≠ ∞ := hp_gt.ne_top
      have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁.ne' hp₁_top
      have hα_lt : (1 / p₀).toReal < (1 / p₁).toReal := by
        rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
        rcases eq_or_ne p₀ ∞ with rfl | hp₀_top
        · simp [hp₁_r]
        · exact one_div_lt_one_div_of_lt hp₁_r ((ENNReal.toReal_lt_toReal hp₁_top hp₀_top).2 hp_gt)
      have hsub : (1 / p₀).toReal - (1 / p₁).toReal ≠ 0 := sub_ne_zero.2 hα_lt.ne
      simp only [interpIntercept_def]
      field_simp
      ring
    have hinv' : ∀ t : ℝ, 0 < t →
        nFunctionInv Ψ t =
          nFunctionInv Φ (t ^ interpSlope (1 / p₁).toReal (1 / q₁).toReal
            (1 / p₀).toReal (1 / q₀).toReal) *
          t ^ interpIntercept (1 / p₁).toReal (1 / q₁).toReal
            (1 / p₀).toReal (1 / q₀).toReal := by
      intro t ht
      rw [hε_symm, hγ_symm]
      exact hinv t ht
    rw [inf_comm q₀ q₁] at hmono_Ψ_m hint_m_ex hl_inf_ex
    rw [sup_comm q₀ q₁] at hanti_Ψ_l hint_l_ex hl_inf_ex
    exact torchinsky_unit_ball_of_lt hT hΦ hΨ hφ_mono hΦ_int hψ_mono hΨ_int hp₁ hp_gt hpq₁ hpq₀
      hq_ne.symm hinv' hmono_Ψ_m hint_m_ex hanti_Ψ_l hint_l_ex hl_inf_ex hweak₁ hweak₀

/-- **Torchinsky's Orlicz–Marcinkiewicz Interpolation Theorem (Luxemburg-norm type `(Φ, Ψ)`)**.

If `T` is a sublinear operator on a domain `D` containing `L^{p₀}(μ)` and `L^{p₁}(μ)`
(`0 < pᵢ ≤ qᵢ ≤ ∞`, `p₀ ≠ p₁`, `q₀ ≠ q₁`) of simultaneous weak types `(p₀, q₀)` and `(p₁, q₁)`,
and `Φ, Ψ` are N-functions satisfying `(2.4)`–`(2.6)`, then `L^Φ(μ) ⊆ D` and there exists `K > 0`
such that `eLuxemburgNorm Ψ (T f) ν ≤ ENNReal.ofReal (2 * K) * eLuxemburgNorm Φ f μ` for every
`f ∈ L^Φ(μ)`. -/
theorem torchinsky_orlicz_marcinkiewicz {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {p₀ q₀ p₁ q₁ : ℝ≥0∞}
    (hD₀ : {g : α → ℝ | MemLp g p₀ μ} ⊆ D) (hD₁ : {g : α → ℝ | MemLp g p₁ μ} ⊆ D)
    {Φ φ Ψ ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (hφ_mono : Monotone φ) (hΦ_int : ∀ s : ℝ, 0 ≤ s → Φ s = ∫ r in (0 : ℝ)..s, φ r)
    (hψ_mono : Monotone ψ) (hΨ_int : ∀ t : ℝ, 0 ≤ t → Ψ t = ∫ s in (0 : ℝ)..t, ψ s)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hpq₀ : p₀ ≤ q₀) (hpq₁ : p₁ ≤ q₁) (hp_ne : p₀ ≠ p₁) (hq_ne : q₀ ≠ q₁)
    {M₀ M₁ : ℝ}
    (hinv : ∀ t : ℝ, 0 < t →
      nFunctionInv Ψ t =
        nFunctionInv Φ (t ^ interpSlope (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal) *
        t ^ interpIntercept (1 / p₀).toReal (1 / q₀).toReal
          (1 / p₁).toReal (1 / q₁).toReal)
    (hmono_Ψ_m : MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊓ q₁).toReal) (Ioi 0))
    (hint_m_ex : ∃ k_m ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊓ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_m * (Ψ t / t ^ (q₀ ⊓ q₁).toReal)))
    (hanti_Ψ_l : (q₀ ⊔ q₁) < ∞ →
      AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ (q₀ ⊔ q₁).toReal) (Ioi 0))
    (hint_l_ex : (q₀ ⊔ q₁) < ∞ → ∃ k_l ≥ 0, ∀ t : ℝ, 0 < t →
      ∫⁻ s in Ioi t, ENNReal.ofReal (Ψ s / s ^ ((q₀ ⊔ q₁).toReal + 1)) ≤
        ENNReal.ofReal (k_l * (Ψ t / t ^ (q₀ ⊔ q₁).toReal)))
    (hl_inf_ex : (q₀ ⊔ q₁) = ∞ →
      ∃ q_hi : ℝ, (q₀ ⊓ q₁).toReal < q_hi ∧ AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q_hi) (Ioi 0))
    (hweak₀ : HasWeakType T D μ ν p₀ q₀ M₀)
    (hweak₁ : HasWeakType T D μ ν p₁ q₁ M₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : α → ℝ}, MemOrlicz (toYoungFunction Φ) f μ →
      f ∈ D ∧ eLuxemburgNorm (toYoungFunction Ψ) (T f) ν ≤
        ENNReal.ofReal (2 * K) * eLuxemburgNorm (toYoungFunction Φ) f μ := by
  have hphi_props : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ (p₀ ⊓ p₁).toReal) (Ioi 0) ∧
      ((p₀ ⊔ p₁) ≠ ∞ → AntitoneOn (fun s : ℝ ↦ Φ s / s ^ (p₀ ⊔ p₁).toReal) (Ioi 0)) := by
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · rw [inf_of_le_left hp_lt.le, sup_of_le_right hp_lt.le]
      exact torchinsky_derive_phi_monotone hΦ hΨ hp₀ hp_lt hpq₀ hpq₁ hq_ne hinv
        hmono_Ψ_m hanti_Ψ_l
    · have hε_symm : interpSlope (1 / p₁).toReal (1 / q₁).toReal (1 / p₀).toReal (1 / q₀).toReal =
          interpSlope (1 / p₀).toReal (1 / q₀).toReal (1 / p₁).toReal (1 / q₁).toReal := by
        simp only [interpSlope_def]
        rw [← neg_sub (1 / q₀).toReal (1 / q₁).toReal, ← neg_sub (1 / p₀).toReal (1 / p₁).toReal,
          neg_div_neg_eq]
      have hγ_symm :
          interpIntercept (1 / p₁).toReal (1 / q₁).toReal (1 / p₀).toReal (1 / q₀).toReal =
          interpIntercept (1 / p₀).toReal (1 / q₀).toReal (1 / p₁).toReal (1 / q₁).toReal := by
        have hp₁_top : p₁ ≠ ∞ := hp_gt.ne_top
        have hp₁_r : 0 < p₁.toReal := ENNReal.toReal_pos hp₁.ne' hp₁_top
        have hα_lt : (1 / p₀).toReal < (1 / p₁).toReal := by
          rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one]
          rcases eq_or_ne p₀ ∞ with rfl | hp₀_top
          · simp [hp₁_r]
          · exact one_div_lt_one_div_of_lt hp₁_r
              ((ENNReal.toReal_lt_toReal hp₁_top hp₀_top).2 hp_gt)
        have hsub : (1 / p₀).toReal - (1 / p₁).toReal ≠ 0 := sub_ne_zero.2 hα_lt.ne
        simp only [interpIntercept_def]; field_simp; ring
      have hinv' : ∀ t : ℝ, 0 < t →
          nFunctionInv Ψ t =
            nFunctionInv Φ (t ^ interpSlope (1 / p₁).toReal (1 / q₁).toReal
              (1 / p₀).toReal (1 / q₀).toReal) *
            t ^ interpIntercept (1 / p₁).toReal (1 / q₁).toReal
              (1 / p₀).toReal (1 / q₀).toReal := fun t ht ↦ by
        rw [hε_symm, hγ_symm]; exact hinv t ht
      rw [inf_of_le_right hp_gt.le, sup_of_le_left hp_gt.le]
      rw [inf_comm q₀ q₁] at hmono_Ψ_m
      rw [sup_comm q₀ q₁] at hanti_Ψ_l
      exact torchinsky_derive_phi_monotone hΦ hΨ hp₁ hp_gt hpq₁ hpq₀ hq_ne.symm hinv'
        hmono_Ψ_m hanti_Ψ_l
  obtain ⟨K, hK, hball⟩ := torchinsky_orlicz_marcinkiewicz_unit_ball hT hΦ hΨ hφ_mono hΦ_int
    hψ_mono hΨ_int hp₀ hp₁ hpq₀ hpq₁ hp_ne hq_ne hinv hmono_Ψ_m hint_m_ex
    hanti_Ψ_l hint_l_ex hl_inf_ex hweak₀ hweak₁
  refine ⟨K, hK, fun {f} hf ↦ ?_⟩
  obtain ⟨f₀, f₁, hf₀, hf₁, rfl⟩ :=
    memOrlicz_decomp_memLp_add_memLp hΦ hp₀ hp₁ hp_ne hphi_props.1 hphi_props.2 hf
  have hfD : f₀ + f₁ ∈ D := hT.add_mem (hD₀ hf₀) (hD₁ hf₁)
  refine ⟨hfD, ?_⟩
  set f := f₀ + f₁
  by_cases hnorm0 : eLuxemburgNorm (toYoungFunction Φ) f μ = 0
  · have hae : f =ᵐ[μ] 0 :=
      (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction hf.aestronglyMeasurable).1 hnorm0
    have hlp₀ : MemLp f p₀ μ := (memLp_congr_ae hae).2 MemLp.zero
    have he0 : eLpNorm f p₀ μ = 0 := by rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    have hw0 := hweak₀.2 hfD hlp₀
    have hTf_ae : T f =ᵐ[ν] 0 := by
      rcases eq_or_ne q₀ ∞ with hq0_inf | hq0_fin
      · simp only [hq0_inf, ↓reduceIte, he0, mul_zero, nonpos_iff_eq_zero] at hw0
        exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hw0
      · simp only [hq0_fin, ↓reduceIte, he0, mul_zero] at hw0
        have hq0_pos : 0 < q₀.toReal := ENNReal.toReal_pos (hp₀.trans_le hpq₀).ne' hq0_fin
        have h1q0_pos : 0 < 1 / q₀.toReal := one_div_pos.2 hq0_pos
        have hmeas_zero : ∀ n : ℕ,
            ν {y | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖T f y‖ₑ} = 0 := fun n ↦ by
          have ht : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          have h1 := nonpos_iff_eq_zero.1 (hw0 _ ht)
          rcases mul_eq_zero.1 h1 with ht0 | hr0
          · exact absurd ((ENNReal.ofReal_eq_zero).1 ht0) (not_le.2 ht)
          · exact ((ENNReal.rpow_eq_zero_iff.1 hr0).resolve_right
              (fun h ↦ h.2.not_gt h1q0_pos)).1
        have hunion : {y : β | ¬T f y = (0 : β → ℝ) y} =
            ⋃ n : ℕ, {y | ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖T f y‖ₑ} := by
          ext y
          simp only [Pi.zero_apply, mem_ofPred_eq, mem_iUnion, ← ofReal_norm, Real.norm_eq_abs]
          refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ hy0 ↦ ?_⟩
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hy)
            exact ⟨n, (ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 hy)).2 hn⟩
          · rw [hy0, abs_zero, ENNReal.ofReal_zero] at hn
            exact not_lt_zero hn
        rw [Filter.EventuallyEq, ae_iff, hunion]
        exact measure_iUnion_null hmeas_zero
    rw [hnorm0, mul_zero, eLuxemburgNorm_congr_ae hTf_ae,
      eLuxemburgNorm_zero_of_map_zero (by simp [toYoungFunction_apply, hΨ.map_zero])]
  · have hnorm_top : eLuxemburgNorm (toYoungFunction Φ) f μ ≠ ∞ := hf.eLuxemburgNorm_lt_top.ne
    set c := (eLuxemburgNorm (toYoungFunction Φ) f μ).toReal
    have hc : 0 < c := ENNReal.toReal_pos hnorm0 hnorm_top
    set g : α → ℝ := fun x ↦ c⁻¹ * f x
    have hgD : g ∈ D := hT.smul_mem c⁻¹ hfD
    have hg_meas : AEStronglyMeasurable g μ := hf.aestronglyMeasurable.const_smul c⁻¹
    have hmod_g : ∫⁻ x, ENNReal.ofReal (Φ |g x|) ∂μ ≤ 1 := by
      have hdiv := lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction
        hf.aestronglyMeasurable hnorm0 hnorm_top
      refine (lintegral_congr fun x ↦ ?_).trans_le hdiv
      rw [toYoungFunction_apply]
      congr 2
      have hc_coe : ((eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal : ℝ) = c := rfl
      rw [NNReal.coe_div, coe_nnNorm, hc_coe, Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_eq_div]
    have htrunc : ∀ u : ℝ, 0 < u → signedTruncBelow u g ∈ D ∧ signedTruncAbove u g ∈ D := by
      intro u hu
      rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
      · have hm := hphi_props.1; rw [inf_of_le_left hp_lt.le] at hm
        have ha := hphi_props.2; rw [sup_of_le_right hp_lt.le] at ha
        exact ⟨hD₁ (memLp_signedTruncBelow_of_antitone hΦ hp₁ ha hu hg_meas hmod_g),
          hD₀ (memLp_signedTruncAbove_of_monotone hΦ hp₀ hp_lt.ne_top hm hu hg_meas hmod_g)⟩
      · have hm := hphi_props.1; rw [inf_of_le_right hp_gt.le] at hm
        have ha := hphi_props.2; rw [sup_of_le_left hp_gt.le] at ha
        exact ⟨hD₀ (memLp_signedTruncBelow_of_antitone hΦ hp₀ ha hu hg_meas hmod_g),
          hD₁ (memLp_signedTruncAbove_of_monotone hΦ hp₁ hp_gt.ne_top hm hu hg_meas hmod_g)⟩
    have hΨ_ball := hball hgD hg_meas htrunc hmod_g
    set r : ℝ≥0 := ⟨2 * K * c, by positivity⟩
    have hr_pos : 0 < r := NNReal.coe_pos.1 (mul_pos (by positivity) hc)
    have hmod_Tf : ∫⁻ y, toYoungFunction Ψ (‖T f y‖₊ / r) ∂ν ≤ 1 := by
      have hae := hT.smul_eq_ae c⁻¹ hfD
      refine (lintegral_congr_ae ?_).trans_le hΨ_ball
      filter_upwards [hae] with y hy
      rw [toYoungFunction_apply]
      congr 2
      have hr_coe : (r : ℝ) = 2 * K * c := rfl
      rw [NNReal.coe_div, coe_nnNorm, hr_coe, Real.norm_eq_abs]
      dsimp [g]
      rw [hy, abs_inv, abs_of_pos hc]
      field_simp [hc.ne', hK.ne']
    have hle_coe : eLuxemburgNorm (toYoungFunction Ψ) (T f) ν ≤ (r : ℝ≥0∞) :=
      (eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction (hT.aestronglyMeasurable hfD) hr_pos).2 hmod_Tf
    calc eLuxemburgNorm (toYoungFunction Ψ) (T f) ν
        ≤ (r : ℝ≥0∞) := hle_coe
      _ = ENNReal.ofReal (2 * K * c) :=
            (ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ 2 * K * c)).symm
      _ = ENNReal.ofReal (2 * K) * ENNReal.ofReal c := ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 * K) * eLuxemburgNorm (toYoungFunction Φ) f μ := by
            rw [ENNReal.ofReal_toReal hnorm_top]

end MainTorchinskyTheorem

end Papers.arxiv_2610_38455
