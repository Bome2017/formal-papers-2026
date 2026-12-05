module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orlicz Functions, Orlicz Classes, and Subcritical Parameter Selection

Formalization of Orlicz functions on `[0, ∞)`, Orlicz classes `L_ω([0, 1))`, subcritical
parameter selection below `t √(log t)`, series Orlicz-class membership via dyadic Jensen bounds,
and subcritical / critical Orlicz benchmarks for Ushangi Goginava, *"de la Vallée Poussin Means of
Walsh-Fourier Expansions"* (arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.IsOrliczFunction`,
  `Papers.arxiv_2605_05135.IsOrliczFunction.monotoneOn_div_id`,
  `Papers.arxiv_2605_05135.IsOrliczFunction.apply_le_div_mul`,
  `Papers.arxiv_2605_05135.IsOrliczFunction.isYoungFunction`,
  `Papers.arxiv_2605_05135.isNFunction_isOrliczFunction`: Orlicz functions on `[0, ∞)`,
  monotonicity of `ω(t) / t`, and bridge to `MeasureTheory.IsYoungFunction` / `IsNFunction`.
* `Papers.arxiv_2605_05135.MemOrliczClass`,
  `Papers.arxiv_2605_05135.memOrliczClass_iff_orliczModular_lt_top`,
  `Papers.arxiv_2605_05135.memOrliczClass_iff_integrableOn`,
  `Papers.arxiv_2605_05135.memOrliczClass_abs_iff`,
  `Papers.arxiv_2605_05135.MemOrliczClass.integrableOn`: Orlicz classes `L_ω([0, 1))` and
  continuous embedding `L_ω([0, 1)) ⊆ L¹([0, 1))`.
* `Papers.arxiv_2605_05135.IsOrliczFunction.exists_subcriticalOrliczParams`,
  `Papers.arxiv_2605_05135.IsOrliczFunction.memOrliczClass_tsum_of_blockBounds`: recursive
  subcritical parameter selection for `ω(t) = o(t √(log t))` and `L_ω([0, 1))` membership of
  weighted block series.
* `Papers.arxiv_2605_05135.isOrliczFunction_abs`,
  `Papers.arxiv_2605_05135.abs_isLittleO_mul_sqrt_log`,
  `Papers.arxiv_2605_05135.not_isOrliczFunction_zero`,
  `Papers.arxiv_2605_05135.subcriticalLogQuarterOrlicz`,
  `Papers.arxiv_2605_05135.isOrliczFunction_subcriticalLogQuarterOrlicz`,
  `Papers.arxiv_2605_05135.tendsto_subcriticalLogQuarterOrlicz_div_atTop`,
  `Papers.arxiv_2605_05135.subcriticalLogQuarterOrlicz_isLittleO_mul_sqrt_log`,
  `Papers.arxiv_2605_05135.criticalSqrtLogOrlicz`,
  `Papers.arxiv_2605_05135.isOrliczFunction_criticalSqrtLogOrlicz`,
  `Papers.arxiv_2605_05135.criticalSqrtLogOrlicz_bounds`,
  `Papers.arxiv_2605_05135.criticalSqrtLogOrlicz_isTheta_mul_sqrt_log`,
  `Papers.arxiv_2605_05135.not_criticalSqrtLogOrlicz_isLittleO_mul_sqrt_log`: subcritical and
  critical `L(t √(log^+ t))` Orlicz witnesses.

## Source correspondence

Corresponds to `walshVP.tex`:
* Lines 108–116, `\eqref{eq:orlicz-subcritical}`, and lines 137–145:
  `IsOrliczFunction`, `IsOrliczFunction.monotoneOn_div_id`, `IsOrliczFunction.isYoungFunction`,
  `MemOrliczClass`, `memOrliczClass_iff_orliczModular_lt_top`, `memOrliczClass_iff_integrableOn`,
  `MemOrliczClass.integrableOn`.
* `\eqref{eq:gamma-choice}` (lines 474–496) and lines 519–547:
  `IsOrliczFunction.exists_subcriticalOrliczParams`,
  `IsOrliczFunction.memOrliczClass_tsum_of_blockBounds`.
* `\label{prob:critical}` (lines 640–648):
  `subcriticalLogQuarterOrlicz`, `criticalSqrtLogOrlicz`, `criticalSqrtLogOrlicz_bounds`,
  `not_criticalSqrtLogOrlicz_isLittleO_mul_sqrt_log`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_05135

section OrliczFunctionsAndClasses

/-- A function `ω : ℝ → ℝ` is an Orlicz function on `[0, ∞)` if it is continuous and convex on
`Set.Ici 0`, satisfies `ω 0 = 0` and `0 < ω u` for all `u > 0`, and tends to `+∞` at `+∞`. -/
def IsOrliczFunction (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) ω ∧ ω 0 = 0 ∧
    (∀ u, 0 < u → 0 < ω u) ∧ Tendsto ω Filter.atTop Filter.atTop
theorem isOrliczFunction_def (ω : ℝ → ℝ) :
    IsOrliczFunction ω =
      (ContinuousOn ω (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) ω ∧ ω 0 = 0 ∧
        (∀ u, 0 < u → 0 < ω u) ∧ Tendsto ω Filter.atTop Filter.atTop) := (rfl)
@[simp, grind =] theorem isOrliczFunction_iff {ω : ℝ → ℝ} :
    IsOrliczFunction ω ↔
      ContinuousOn ω (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) ω ∧ ω 0 = 0 ∧
        (∀ u, 0 < u → 0 < ω u) ∧ Tendsto ω Filter.atTop Filter.atTop := Iff.rfl
/-- Continuity of an Orlicz function on `[0, ∞)`. -/
theorem IsOrliczFunction.continuousOn {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    ContinuousOn ω (Set.Ici 0) := hω.1
/-- Convexity of an Orlicz function on `[0, ∞)`. -/
theorem IsOrliczFunction.convexOn {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    ConvexOn ℝ (Set.Ici 0) ω := hω.2.1
/-- Every Orlicz function vanishes at `0`. -/
theorem IsOrliczFunction.map_zero {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) : ω 0 = 0 := hω.2.2.1
/-- Strict positivity of an Orlicz function on `(0, ∞)`. -/
theorem IsOrliczFunction.pos {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {u : ℝ} (hu : 0 < u) :
    0 < ω u := hω.2.2.2.1 u hu
/-- Coercivity `ω u → +∞` as `u → +∞` of an Orlicz function. -/
theorem IsOrliczFunction.tendsto_atTop {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    Tendsto ω Filter.atTop Filter.atTop := hω.2.2.2.2
/-- Nonnegativity of an Orlicz function on `[0, ∞)`. -/
theorem IsOrliczFunction.nonneg {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ω u :=
  (eq_or_lt_of_le hu).elim (fun h ↦ by simp [← h, hω.map_zero]) (fun h ↦ (hω.pos h).le)
/-- Convex star-shaped scaling `ω (θ * u) ≤ θ * ω u` for `θ ∈ [0, 1]` and `u ≥ 0`. -/
theorem IsOrliczFunction.map_mul_le {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {θ u : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : 0 ≤ u) :
    ω (θ * u) ≤ θ * ω u := by
  have hc := hω.convexOn.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hu) (sub_nonneg.2 hθ1) hθ0
    (sub_add_cancel 1 θ)
  simpa [smul_eq_mul, hω.map_zero] using hc
/-- Monotonicity of an Orlicz function on `[0, ∞)`. -/
theorem IsOrliczFunction.monotoneOn_Ici {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    MonotoneOn ω (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [le_antisymm hst hs]
  · have hscale : ω s ≤ s / t * ω t := by
      simpa [div_mul_cancel₀ s ht_pos.ne'] using
        hω.map_mul_le (div_nonneg hs ht_pos.le) ((div_le_one ht_pos).2 hst) ht
    exact hscale.trans (mul_le_of_le_one_left (hω.nonneg ht) ((div_le_one ht_pos).2 hst))
/-- For any Orlicz function `ω`, the difference quotient `t ↦ ω t / t` is nondecreasing on
`(0, ∞)`. -/
theorem IsOrliczFunction.monotoneOn_div_id {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    ω s / s ≤ ω t / t := by
  have ht : 0 < t := hs.trans_le hst
  have hscale : ω s ≤ s / t * ω t := by
    simpa [div_mul_cancel₀ s ht.ne'] using
      hω.map_mul_le (div_nonneg hs.le ht.le) ((div_le_one ht).2 hst) ht.le
  rw [div_le_iff₀ hs]
  linarith [show s / t * ω t = ω t / t * s by ring]
/-- Secant upper bound `ω u ≤ (ω B / B) * u` for `0 ≤ u ≤ B` and `0 < B`. -/
theorem IsOrliczFunction.apply_le_div_mul {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {u B : ℝ}
    (hu : 0 ≤ u) (huB : u ≤ B) (hB : 0 < B) :
    ω u ≤ ω B / B * u := by
  have hscale : ω u ≤ u / B * ω B := by
    simpa [div_mul_cancel₀ u hB.ne'] using
      hω.map_mul_le (div_nonneg hu hB.le) ((div_le_one hB).2 huB) hB.le
  linarith [show u / B * ω B = ω B / B * u by ring]
/-- Every Orlicz function `ω` induces an extended Young function
`fun t : ℝ≥0 ↦ ENNReal.ofReal (ω t)`. -/
theorem IsOrliczFunction.isYoungFunction {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    IsYoungFunction (fun t : ℝ≥0 ↦ ENNReal.ofReal (ω t)) := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ ENNReal.ofReal (ω t)) :=
    ENNReal.continuous_ofReal.comp
      (hω.continuousOn.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg)
  refine isYoungFunction_iff.2 ⟨by simp [hω.map_zero], fun a b t₁ t₂ ht ↦ ?_,
    fun x ↦ hcont.continuousWithinAt,
    ⟨⟨1, zero_lt_one, by simp⟩, ⟨1, by simp [hω.pos zero_lt_one]⟩⟩⟩
  have hc := hω.convexOn.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
    t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
  simp only [smul_eq_mul] at hc
  simp only [NNReal.coe_add, NNReal.coe_mul]
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hω.nonneg a.coe_nonneg))
      (mul_nonneg t₂.coe_nonneg (hω.nonneg b.coe_nonneg)),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])
/-- Every Krasnosel'skii–Rutickii `N`-function restricts to an Orlicz function on `[0, ∞)`. -/
theorem isNFunction_isOrliczFunction {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsOrliczFunction Φ :=
  ⟨hΦ.continuous.continuousOn, hΦ.convexOn.subset (Set.subset_univ _) (convex_Ici 0),
    hΦ.map_zero, fun _ hu ↦ hΦ.pos_of_ne_zero hu.ne', hΦ.tendsto_atTop⟩

/-- Membership of `f : ℝ → ℝ` in the Orlicz class `L_ω([0, 1))`: `f` is almost everywhere strongly
measurable on `[0, 1)` and `∫⁻ x in [0, 1), ENNReal.ofReal (ω |f x|) < ∞`. -/
def MemOrliczClass (ω : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
    ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ω |f x|) < ∞
theorem memOrliczClass_def (ω : ℝ → ℝ) (f : ℝ → ℝ) :
    MemOrliczClass ω f =
      (AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
        ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ω |f x|) < ∞) := (rfl)
@[simp, grind =] theorem memOrliczClass_iff {ω : ℝ → ℝ} {f : ℝ → ℝ} :
    MemOrliczClass ω f ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
        ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ω |f x|) < ∞ := Iff.rfl
/-- Every function in `MemOrliczClass ω` is almost everywhere strongly measurable on `[0, 1)`. -/
theorem MemOrliczClass.aestronglyMeasurable {ω : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemOrliczClass ω f) :
    AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) := hf.1
/-- Every function in `MemOrliczClass ω` has finite Orlicz `lintegral` on `[0, 1)`. -/
theorem MemOrliczClass.lintegral_lt_top {ω : ℝ → ℝ} {f : ℝ → ℝ} (hf : MemOrliczClass ω f) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ω |f x|) < ∞ := hf.2
/-- Almost-everywhere congruence invariance of `MemOrliczClass ω` on `[0, 1)`. -/
theorem MemOrliczClass.congr_ae {ω : ℝ → ℝ} {f g : ℝ → ℝ} (hf : MemOrliczClass ω f)
    (hfg : f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) :
    MemOrliczClass ω g :=
  ⟨hf.1.congr hfg, (lintegral_congr_ae (hfg.mono fun _ hx ↦ by rw [hx])).symm.trans_lt hf.2⟩
/-- Exact equivalence between `MemOrliczClass ω f` and finiteness of `MeasureTheory.orliczModular`
on `volume.restrict (Set.Ico 0 1)`. -/
theorem memOrliczClass_iff_orliczModular_lt_top {ω : ℝ → ℝ} {f : ℝ → ℝ} :
    MemOrliczClass ω f ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
        orliczModular (fun t : ℝ≥0 ↦ ENNReal.ofReal (ω t)) f
          (volume.restrict (Set.Ico (0 : ℝ) 1)) < ∞ := by
  rw [memOrliczClass_iff, orliczModular_def]
  simp only [coe_nnNorm, Real.norm_eq_abs]

private lemma continuous_comp_max_zero {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    Continuous (fun u : ℝ ↦ ω (max u 0)) :=
  hω.continuousOn.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0

/-- For an Orlicz function `ω`, `MemOrliczClass ω f` holds if and only if `f` is almost everywhere
strongly measurable on `[0, 1)` and `x ↦ ω |f x|` is Bochner integrable on `[0, 1)`. -/
theorem memOrliczClass_iff_integrableOn {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {f : ℝ → ℝ} :
    MemOrliczClass ω f ↔
      AEStronglyMeasurable f (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
        IntegrableOn (fun x ↦ ω |f x|) (Set.Ico (0 : ℝ) 1) volume := by
  rw [memOrliczClass_iff]
  refine and_congr_right fun hf_meas ↦ ?_
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ ω |f x|)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    have heq : (fun x ↦ ω |f x|) = fun x ↦ (fun u : ℝ ↦ ω (max u 0)) |f x| :=
      funext fun x ↦ by dsimp only; rw [max_eq_left (abs_nonneg (f x))]
    exact heq ▸ (continuous_comp_max_zero hω).comp_aestronglyMeasurable hf_meas.norm
  have hfin : (∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ω |f x|) < ∞) ↔
      HasFiniteIntegral (fun x ↦ ω |f x|) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [HasFiniteIntegral, lintegral_congr fun x ↦
      (Real.eNorm_eq_ofReal (hω.nonneg (abs_nonneg (f x)))).symm]
  exact hfin.trans ⟨fun h ↦ ⟨hcomp_meas, h⟩, fun h ↦ h.2⟩

/-- For `ω = abs`, the Orlicz class `MemOrliczClass abs` coincides with `L¹([0, 1))`. -/
theorem memOrliczClass_abs_iff {f : ℝ → ℝ} :
    MemOrliczClass abs f ↔ IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
  rw [memOrliczClass_iff, IntegrableOn, Integrable, HasFiniteIntegral]
  refine and_congr_right fun _ ↦ ?_
  rw [lintegral_congr fun x ↦ by rw [abs_abs, ← Real.norm_eq_abs, ofReal_norm]]

/-- Every Orlicz class `L_ω([0, 1))` associated with an Orlicz function `ω` is contained in
`L¹([0, 1))`. -/
theorem MemOrliczClass.integrableOn {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) {f : ℝ → ℝ}
    (hf : MemOrliczClass ω f) :
    IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
  obtain ⟨hf_meas, hf_int⟩ := (memOrliczClass_iff_integrableOn hω).1 hf
  have hω1 : 0 < ω 1 := hω.pos zero_lt_one
  have hs_lt : volume (Set.Ico (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hdom_int : IntegrableOn (fun x ↦ 1 + (ω 1)⁻¹ * ω |f x|) (Set.Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := hs_lt.ne)).add (hf_int.const_mul (ω 1)⁻¹)
  refine hdom_int.mono' hf_meas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases lt_or_ge |f x| 1 with hlt | hge
  · linarith [mul_nonneg (inv_nonneg.2 hω1.le) (hω.nonneg (abs_nonneg (f x)))]
  · have hsec := hω.monotoneOn_div_id zero_lt_one hge
    rw [div_one, le_div_iff₀ (zero_lt_one.trans_le hge)] at hsec
    have h := mul_le_mul_of_nonneg_left hsec (inv_nonneg.2 hω1.le)
    rw [← mul_assoc, inv_mul_cancel₀ hω1.ne', one_mul] at h
    linarith

end OrliczFunctionsAndClasses

section SubcriticalParamsAndSeries

private noncomputable def recOrliczGamma (d : ℕ → ℕ → ℝ) (chooseQ : ℕ → ℝ → ℕ) : ℕ → ℕ
  | a => chooseQ a (16 * (((a : ℝ) + 1) + ∑ k ∈ (Finset.range a).attach,
      d k.1 (recOrliczGamma d chooseQ k.1) *
        (2 : ℝ) ^ (recOrliczGamma d chooseQ k.1) *
        Real.sqrt (recOrliczGamma d chooseQ k.1 : ℝ)))
termination_by a => a
decreasing_by exact Finset.mem_range.1 k.2

/-- If `ω` is an Orlicz function satisfying the subcritical growth condition
`ω(t) = o(t √(log t))` as `t → +∞`, there exist sequences `γ : ℕ → ℕ` and `δ : ℕ → ℝ` satisfying
the decay and inductive dominance bounds needed for divergent Walsh series in `L_ω([0, 1))`. -/
theorem IsOrliczFunction.exists_subcriticalOrliczParams {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    (hω_sub : ω =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t))) :
    ∃ (γ : ℕ → ℕ) (δ : ℕ → ℝ),
      (∀ a, 1 ≤ γ a) ∧
      (∀ a, 0 < δ a) ∧
      (∀ a, δ a ≤ ((2 : ℝ) ^ (a + 1))⁻¹) ∧
      (∀ a, δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a)) ≤ ((4 : ℝ) ^ (a + 1))⁻¹) ∧
      (∀ a : ℕ, 16 * (((a : ℝ) + 1) + ∑ k ∈ Finset.range a,
          δ k * (2 : ℝ) ^ (γ k) * Real.sqrt (γ k : ℝ)) < δ a * Real.sqrt (γ a : ℝ)) := by
  let d : ℕ → ℕ → ℝ := fun a q ↦
    min ((2 : ℝ) ^ (a + 1))⁻¹ (((4 : ℝ) ^ (a + 1))⁻¹ * ((2 : ℝ) ^ (2 * q) / ω ((2 : ℝ) ^ (2 * q))))
  have hd_pos : ∀ a q, 1 ≤ q → 0 < d a q := fun a q _ ↦
    lt_min (by positivity) (mul_pos (by positivity)
      (div_pos (by positivity) (hω.pos (by positivity))))
  have hd_le2 : ∀ a q, d a q ≤ ((2 : ℝ) ^ (a + 1))⁻¹ := fun a q ↦ min_le_left _ _
  have hd_le4 : ∀ a q, 1 ≤ q →
      d a q * (ω ((2 : ℝ) ^ (2 * q)) / (2 : ℝ) ^ (2 * q)) ≤ ((4 : ℝ) ^ (a + 1))⁻¹ :=
    fun a q _ ↦ by
      have hωpos : 0 < ω ((2 : ℝ) ^ (2 * q)) := hω.pos (by positivity)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
      calc d a q * (ω ((2 : ℝ) ^ (2 * q)) / (2 : ℝ) ^ (2 * q))
          ≤ ((4 : ℝ) ^ (a + 1))⁻¹ * ((2 : ℝ) ^ (2 * q) / ω ((2 : ℝ) ^ (2 * q))) *
              (ω ((2 : ℝ) ^ (2 * q)) / (2 : ℝ) ^ (2 * q)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hωpos.le h2pos.le)
        _ = ((4 : ℝ) ^ (a + 1))⁻¹ := by field_simp [hωpos.ne', h2pos.ne']
  have hex_q : ∀ (a : ℕ) (T : ℝ), ∃ q : ℕ, 1 ≤ q ∧ T < d a q * Real.sqrt (q : ℝ) := by
    intro a T
    let M : ℝ := max T 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
    let c₀ : ℝ := Real.sqrt (2 * Real.log 2)
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.2 (mul_pos zero_lt_two (Real.log_pos one_lt_two))
    let ε : ℝ := (2 * c₀ * (4 : ℝ) ^ (a + 1) * M)⁻¹
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hω_sub.bound (by positivity : 0 < ε))
    let q₁ : ℕ := ⌈((2 : ℝ) ^ (a + 1) * (M + 1)) ^ 2⌉₊ + 1
    let q : ℕ := max q₁ ⌈max R 2⌉₊
    have hq1 : 1 ≤ q := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    have hq_sqrt_gt : M < ((2 : ℝ) ^ (a + 1))⁻¹ * Real.sqrt (q : ℝ) := by
      have hsq : ((2 : ℝ) ^ (a + 1) * (M + 1)) ^ 2 ≤ (q : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (Nat.le_succ _).trans (le_max_left q₁ ⌈max R 2⌉₊))
      have hrt : (2 : ℝ) ^ (a + 1) * (M + 1) ≤ Real.sqrt (q : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hrt (inv_nonneg.2 h2a_pos.le)
      rw [inv_mul_cancel_left₀ h2a_pos.ne'] at hmul; linarith
    have h2q_ge_R : R ≤ (2 : ℝ) ^ (2 * q) := by
      have hqR : max R 2 ≤ (q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right q₁ ⌈max R 2⌉₊)
      have hle_pow : (q : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by
        exact_mod_cast le_trans (by omega : q ≤ 2 * q) (Nat.le_of_lt Nat.lt_two_pow_self)
      exact (le_max_left R 2).trans (hqR.trans hle_pow)
    have hω_le := hR ((2 : ℝ) ^ (2 * q)) h2q_ge_R
    have hlog_eq : Real.sqrt (Real.log ((2 : ℝ) ^ (2 * q))) = c₀ * Real.sqrt (q : ℝ) := by
      rw [Real.log_pow, show ((2 * q : ℕ) : ℝ) * Real.log 2 = (2 * Real.log 2) * (q : ℝ) by
        push_cast; ring, Real.sqrt_mul (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
    have hω_pos : 0 < ω ((2 : ℝ) ^ (2 * q)) := hω.pos (by positivity)
    rw [Real.norm_of_nonneg hω_pos.le, hlog_eq,
      Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg hc₀_pos.le (Real.sqrt_nonneg _)))] at hω_le
    have h4_gt : M < (((4 : ℝ) ^ (a + 1))⁻¹ *
        ((2 : ℝ) ^ (2 * q) / ω ((2 : ℝ) ^ (2 * q)))) * Real.sqrt (q : ℝ) := by
      have hkey : 2 * M * ω ((2 : ℝ) ^ (2 * q)) ≤
          ((4 : ℝ) ^ (a + 1))⁻¹ * (2 : ℝ) ^ (2 * q) * Real.sqrt (q : ℝ) := by
        calc 2 * M * ω ((2 : ℝ) ^ (2 * q))
            ≤ 2 * M * (ε * ((2 : ℝ) ^ (2 * q) * (c₀ * Real.sqrt (q : ℝ)))) :=
              mul_le_mul_of_nonneg_left hω_le (by positivity)
          _ = ((4 : ℝ) ^ (a + 1))⁻¹ * (2 : ℝ) ^ (2 * q) * Real.sqrt (q : ℝ) := by
              dsimp [ε]; field_simp [hc₀_pos.ne', hM_pos.ne']
      have hrew : (((4 : ℝ) ^ (a + 1))⁻¹ * ((2 : ℝ) ^ (2 * q) / ω ((2 : ℝ) ^ (2 * q)))) *
          Real.sqrt (q : ℝ) =
          (((4 : ℝ) ^ (a + 1))⁻¹ * (2 : ℝ) ^ (2 * q) * Real.sqrt (q : ℝ)) /
            ω ((2 : ℝ) ^ (2 * q)) := by ring
      linarith [(le_div_iff₀ hω_pos).2 hkey]
    refine ⟨q, hq1, (le_max_left T 1).trans_lt ?_⟩
    dsimp only [d]; rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
    exact lt_min hq_sqrt_gt h4_gt
  set chooseQ : ℕ → ℝ → ℕ := fun a T ↦ Classical.choose (hex_q a T) with hchooseQ
  let γ : ℕ → ℕ := recOrliczGamma d chooseQ
  let δ : ℕ → ℝ := fun a ↦ d a (γ a)
  have hγ_spec : ∀ a : ℕ, 1 ≤ γ a ∧
      16 * (((a : ℝ) + 1) + ∑ k ∈ Finset.range a,
        δ k * (2 : ℝ) ^ (γ k) * Real.sqrt (γ k : ℝ)) < δ a * Real.sqrt (γ a : ℝ) := by
    intro a
    let T_a : ℝ := 16 * (((a : ℝ) + 1) + ∑ k ∈ (Finset.range a).attach,
      d k.1 (γ k.1) * (2 : ℝ) ^ (γ k.1) * Real.sqrt (γ k.1 : ℝ))
    have hga : γ a = chooseQ a T_a := by dsimp [γ, T_a]; rw [recOrliczGamma]
    have hspec : 1 ≤ chooseQ a T_a ∧ T_a < d a (chooseQ a T_a) * Real.sqrt (chooseQ a T_a : ℝ) := by
      rw [hchooseQ]; exact Classical.choose_spec (hex_q a T_a)
    rw [← hga] at hspec; dsimp only [T_a] at hspec
    rwa [Finset.sum_attach (Finset.range a)
      (fun k ↦ d k (γ k) * (2 : ℝ) ^ (γ k) * Real.sqrt (γ k : ℝ))] at hspec
  exact ⟨γ, δ, fun a ↦ (hγ_spec a).1, fun a ↦ hd_pos a (γ a) (hγ_spec a).1,
    fun a ↦ hd_le2 a (γ a), fun a ↦ hd_le4 a (γ a) (hγ_spec a).1, fun a ↦ (hγ_spec a).2⟩

private lemma convex_dyadic_sum_le {ω : ℝ → ℝ} (hω : IsOrliczFunction ω) :
    ∀ (K : ℕ) (v : ℕ → ℝ), (∀ i, 0 ≤ v i) →
      ω (∑ i ∈ Finset.range K, ((2 : ℝ) ^ (i + 1))⁻¹ * v i) ≤
        ∑ i ∈ Finset.range K, ((2 : ℝ) ^ (i + 1))⁻¹ * ω (v i) := by
  intro K
  induction K with
  | zero => intro _ _; simp [hω.map_zero]
  | succ K ih =>
    intro v hv
    let S : ℝ := ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1))⁻¹ * v (j + 1)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hv (j + 1))
    have hsplit : (∑ i ∈ Finset.range (K + 1), ((2 : ℝ) ^ (i + 1))⁻¹ * v i) =
        (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * S := by
      rw [Finset.sum_range_succ']
      have hmul : (1 / 2 : ℝ) * S =
          ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1 + 1))⁻¹ * v (j + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_inv]; ring
      rw [hmul]; ring
    have hc := hω.convexOn.2 (mem_Ici.2 (hv 0)) (mem_Ici.2 hS_nn)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [hsplit]
    refine hc.trans ?_
    have hih := ih (fun j ↦ v (j + 1)) (fun j ↦ hv (j + 1))
    have hrhs : (∑ i ∈ Finset.range (K + 1), ((2 : ℝ) ^ (i + 1))⁻¹ * ω (v i)) =
        (1 / 2 : ℝ) * ω (v 0) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1))⁻¹ * ω (v (j + 1)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have hcongr : (∑ j ∈ Finset.range K, ((2 : ℝ) ^ (j + 1 + 1))⁻¹ * ω (v (j + 1))) =
          ∑ j ∈ Finset.range K, (1 / 2 : ℝ) * (((2 : ℝ) ^ (j + 1))⁻¹ * ω (v (j + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_inv]; ring
      rw [hcongr]; ring
    rw [hrhs]
    linarith [mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma ofReal_orlicz_tsum_le_of_summable {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    {γ : ℕ → ℕ} {δ : ℕ → ℝ} {u : ℕ → ℝ}
    (hγ : ∀ a, 1 ≤ γ a)
    (hδ : ∀ a, 0 < δ a ∧ δ a ≤ ((2 : ℝ) ^ (a + 1))⁻¹)
    (hu : ∀ a, |u a| ≤ (2 : ℝ) ^ (γ a) * Real.sqrt (γ a : ℝ))
    (hsum : Summable (fun a : ℕ ↦ δ a * |u a|)) :
    ENNReal.ofReal (ω |∑' a : ℕ, δ a * u a|) ≤
      ∑' a : ℕ, ENNReal.ofReal
        (δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a)) * |u a|) := by
  let c : ℕ → ℝ := fun a ↦ δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a))
  have hc_nn : ∀ a, 0 ≤ c a := fun a ↦
    mul_nonneg (hδ a).1.le (div_nonneg (hω.nonneg (by positivity)) (by positivity))
  have hpow2 : ∀ a, |u a| ≤ (2 : ℝ) ^ (2 * γ a) := fun a ↦ by
    have hγ1 : (1 : ℝ) ≤ (γ a : ℝ) := by exact_mod_cast hγ a
    have hsqrt : Real.sqrt (γ a : ℝ) ≤ (2 : ℝ) ^ (γ a) :=
      (Real.sqrt_le_iff.2 ⟨zero_le_one.trans hγ1, by nlinarith⟩).trans
        (by exact_mod_cast (Nat.lt_two_pow_self (n := γ a)).le)
    calc |u a| ≤ (2 : ℝ) ^ (γ a) * Real.sqrt (γ a : ℝ) := hu a
      _ ≤ (2 : ℝ) ^ (γ a) * (2 : ℝ) ^ (γ a) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2 : ℝ) ^ (2 * γ a) := by rw [two_mul, pow_add]
  have hsigned : Summable (fun a : ℕ ↦ δ a * u a) :=
    hsum.of_norm_bounded fun a ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ a).1]
  have habs_le : |∑' a : ℕ, δ a * u a| ≤ ∑' a : ℕ, δ a * |u a| := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ _).1] using
      norm_tsum_le_tsum_norm hsigned.norm
  have hK_le : ∀ K : ℕ,
      ENNReal.ofReal (ω (∑ a ∈ Finset.range K, δ a * |u a|)) ≤
        ∑' a : ℕ, ENNReal.ofReal (c a * |u a|) := fun K ↦ by
    let v : ℕ → ℝ := fun a ↦ (2 : ℝ) ^ (a + 1) * δ a * |u a|
    have hsum_eq : (∑ a ∈ Finset.range K, δ a * |u a|) =
        ∑ a ∈ Finset.range K, ((2 : ℝ) ^ (a + 1))⁻¹ * v a :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp [v]; field_simp
    have hjensen := convex_dyadic_sum_le hω K v
      (fun a ↦ mul_nonneg (mul_nonneg (by positivity) (hδ a).1.le) (abs_nonneg _))
    rw [← hsum_eq] at hjensen
    have hterm : ∀ a ∈ Finset.range K,
        ((2 : ℝ) ^ (a + 1))⁻¹ * ω (v a) ≤ c a * |u a| := fun a _ ↦ by
      have hθ0 : 0 ≤ (2 : ℝ) ^ (a + 1) * δ a := mul_nonneg (by positivity) (hδ a).1.le
      have hθ1 : (2 : ℝ) ^ (a + 1) * δ a ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left (hδ a).2 (by positivity : (0 : ℝ) ≤ 2 ^ (a + 1))
        rwa [mul_inv_cancel₀ (by positivity)] at h
      have hm1 := hω.map_mul_le hθ0 hθ1 (abs_nonneg (u a))
      have hm2 := hω.apply_le_div_mul (abs_nonneg (u a)) (hpow2 a) (by positivity)
      calc ((2 : ℝ) ^ (a + 1))⁻¹ * ω (v a)
          ≤ ((2 : ℝ) ^ (a + 1))⁻¹ * (((2 : ℝ) ^ (a + 1) * δ a) * ω |u a|) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = δ a * ω |u a| := by field_simp
        _ ≤ δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a) * |u a|) :=
            mul_le_mul_of_nonneg_left hm2 (hδ a).1.le
        _ = c a * |u a| := by dsimp [c]; ring
    calc ENNReal.ofReal (ω (∑ a ∈ Finset.range K, δ a * |u a|))
        ≤ ENNReal.ofReal (∑ a ∈ Finset.range K, c a * |u a|) :=
          ENNReal.ofReal_le_ofReal (hjensen.trans (Finset.sum_le_sum hterm))
      _ = ∑ a ∈ Finset.range K, ENNReal.ofReal (c a * |u a|) :=
          ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg (hc_nn a) (abs_nonneg _)
      _ ≤ ∑' a : ℕ, ENNReal.ofReal (c a * |u a|) := sum_le_tsum (Finset.range K)
  have htend_ω : Tendsto (fun K ↦ ENNReal.ofReal (ω (∑ a ∈ Finset.range K, δ a * |u a|)))
      atTop (𝓝 (ENNReal.ofReal (ω (∑' a : ℕ, δ a * |u a|)))) := by
    have hcont := ENNReal.continuous_ofReal.comp (continuous_comp_max_zero hω)
    have hnn_tsum : 0 ≤ ∑' a : ℕ, δ a * |u a| :=
      tsum_nonneg fun a ↦ mul_nonneg (hδ a).1.le (abs_nonneg _)
    have hlim := (hcont.tendsto (∑' a : ℕ, δ a * |u a|)).comp hsum.hasSum.tendsto_sum_nat
    have htarget : (ENNReal.ofReal ∘ fun r : ℝ ↦ ω (max r 0)) (∑' a : ℕ, δ a * |u a|) =
        ENNReal.ofReal (ω (∑' a : ℕ, δ a * |u a|)) := by
      dsimp only [Function.comp_apply]; rw [max_eq_left hnn_tsum]
    rw [htarget] at hlim
    exact hlim.congr fun K ↦ by
      dsimp only [Function.comp_apply]
      rw [max_eq_left (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hδ a).1.le (abs_nonneg _))]
  exact (ENNReal.ofReal_le_ofReal (hω.monotoneOn_Ici (abs_nonneg _)
    ((abs_nonneg _).trans habs_le) habs_le)).trans (le_of_tendsto' htend_ω hK_le)

/-- Series membership in the Orlicz class `L_ω([0, 1))` for weighted sums `∑' a, δ a * W a x` of
block functions satisfying unit `L¹([0, 1))` bounds, dyadic `L^∞([0, 1))` bounds, and geometric
Orlicz weight decay. -/
theorem IsOrliczFunction.memOrliczClass_tsum_of_blockBounds {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    {γ : ℕ → ℕ} {δ : ℕ → ℝ} {W : ℕ → ℝ → ℝ}
    (hγ : ∀ a, 1 ≤ γ a)
    (hδ : ∀ a, 0 < δ a ∧ δ a ≤ ((2 : ℝ) ^ (a + 1))⁻¹)
    (hδω : ∀ a, δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a)) ≤ ((4 : ℝ) ^ (a + 1))⁻¹)
    (hW_meas : ∀ a, Measurable (W a))
    (hW_L1 : ∀ a, ∫ x in Set.Ico (0 : ℝ) 1, |W a x| ≤ 1)
    (hW_sup : ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, |W a x| ≤ (2 : ℝ) ^ (γ a) * Real.sqrt (γ a : ℝ)) :
    Measurable (fun x ↦ ∑' a : ℕ, δ a * W a x) ∧
      Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |δ a * W a x|) ∧
      IntegrableOn (fun x ↦ ∑' a : ℕ, δ a * W a x) (Set.Ico (0 : ℝ) 1) volume ∧
      MemOrliczClass ω (fun x ↦ ∑' a : ℕ, δ a * W a x) := by
  let s : Set ℝ := Set.Ico (0 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Ico
  have hs_lt : volume s < ∞ := by dsimp [s]; rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hf_meas : Measurable (fun x ↦ ∑' a : ℕ, δ a * W a x) :=
    Measurable.tsum fun a ↦ (hW_meas a).const_mul (δ a)
  have hW_int : ∀ a, IntegrableOn (fun x ↦ |W a x|) s volume := fun a ↦ by
    refine (integrableOn_const (C := (2 : ℝ) ^ (γ a) * Real.sqrt (γ a : ℝ))
      (hs := hs_lt.ne)).mono' (continuous_abs.measurable.comp (hW_meas a)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs_meas] with x hx
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hW_sup a x hx
  have hterm_int_le : ∀ a, ∫ x in s, |δ a * W a x| ≤ (1 / 2 : ℝ) ^ (a + 1) := fun a ↦ by
    have heq : (fun x ↦ |δ a * W a x|) = fun x ↦ δ a * |W a x| :=
      funext fun x ↦ by rw [abs_mul, abs_of_pos (hδ a).1]
    rw [heq, MeasureTheory.integral_const_mul]
    calc δ a * ∫ x in s, |W a x| ≤ δ a * 1 := mul_le_mul_of_nonneg_left (hW_L1 a) (hδ a).1.le
      _ ≤ ((2 : ℝ) ^ (a + 1))⁻¹ := by linarith [(hδ a).2]
      _ = (1 / 2 : ℝ) ^ (a + 1) := by rw [one_div, inv_pow]
  have hsum_L1 : Summable (fun a ↦ ∫ x in s, |δ a * W a x|) :=
    Summable.of_nonneg_of_le (fun a ↦ setIntegral_nonneg hs_meas fun _ _ ↦ abs_nonneg _)
      hterm_int_le ((summable_geometric_two.mul_right (1 / 2 : ℝ)).congr fun a ↦ by rw [pow_succ])
  have hlint_tsum_lt : ∫⁻ x in s, ∑' a : ℕ, ‖δ a * W a x‖ₑ < ∞ := by
    rw [lintegral_tsum fun a ↦ ((hW_meas a).const_mul (δ a)).eNorm.aemeasurable]
    have hle : ∀ a, (∫⁻ x in s, ‖δ a * W a x‖ₑ) ≤
        ENNReal.ofReal (∫ x in s, |δ a * W a x|) := fun a ↦ by
      have hint_a : IntegrableOn (fun x ↦ |δ a * W a x|) s volume := by
        have heq : (fun x ↦ |δ a * W a x|) = fun x ↦ δ a * |W a x| :=
          funext fun x ↦ by rw [abs_mul, abs_of_pos (hδ a).1]
        exact heq ▸ (hW_int a).const_mul (δ a)
      rw [ofReal_integral_eq_lintegral_ofReal hint_a (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact (lintegral_congr fun x ↦ by rw [← Real.norm_eq_abs, ofReal_norm]).le
    refine lt_of_le_of_lt (tsum_le_tsum hle) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ setIntegral_nonneg hs_meas fun _ _ ↦ abs_nonneg _) hsum_L1]
    exact ENNReal.ofReal_lt_top
  have hf_int : IntegrableOn (fun x ↦ ∑' a : ℕ, δ a * W a x) s volume :=
    ⟨hf_meas.aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm) hlint_tsum_lt⟩
  have hae_sum : ∀ᵐ x ∂volume.restrict s, Summable (fun a : ℕ ↦ δ a * |W a x|) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun a ↦
      ((hW_meas a).const_mul (δ a)).eNorm) hlint_tsum_lt.ne] with x hx
    exact (tsum_eNorm_ne_top_iff_summable_norm.1 hx.ne).congr fun a ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ a).1]
  let c : ℕ → ℝ := fun a ↦ δ a * (ω ((2 : ℝ) ^ (2 * γ a)) / (2 : ℝ) ^ (2 * γ a))
  have hc_nn : ∀ a, 0 ≤ c a := fun a ↦
    mul_nonneg (hδ a).1.le (div_nonneg (hω.nonneg (by positivity)) (by positivity))
  have hae_orlicz : ∀ᵐ x ∂volume.restrict s,
      ENNReal.ofReal (ω |∑' a : ℕ, δ a * W a x|) ≤
        ∑' a : ℕ, ENNReal.ofReal (c a * |W a x|) := by
    filter_upwards [hae_sum, ae_restrict_mem hs_meas] with x hx_sum hx_mem
    exact ofReal_orlicz_tsum_le_of_summable hω hγ hδ (fun a ↦ hW_sup a x hx_mem) hx_sum
  have hmem_orlicz : MemOrliczClass ω (fun x ↦ ∑' a : ℕ, δ a * W a x) := by
    refine ⟨hf_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono_ae hae_orlicz) ?_⟩
    have hm_a : ∀ a, Measurable (fun x ↦ ENNReal.ofReal (c a * |W a x|)) := fun a ↦ by fun_prop
    have hm_abs : ∀ a, Measurable (fun x ↦ ENNReal.ofReal |W a x|) := fun a ↦ by fun_prop
    rw [lintegral_tsum fun a ↦ (hm_a a).aemeasurable]
    have hle4 : ∀ a, (∫⁻ x in s, ENNReal.ofReal (c a * |W a x|)) ≤
        ENNReal.ofReal (((4 : ℝ) ^ (a + 1))⁻¹) := fun a ↦ by
      have hconst : (∫⁻ x in s, ENNReal.ofReal (c a * |W a x|)) =
          ENNReal.ofReal (c a) * ∫⁻ x in s, ENNReal.ofReal |W a x| := by
        simp_rw [ENNReal.ofReal_mul (hc_nn a)]
        exact lintegral_const_mul _ (hm_abs a)
      rw [hconst, ← ofReal_integral_eq_lintegral_ofReal (hW_int a)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      calc ENNReal.ofReal (c a) * ENNReal.ofReal (∫ x in s, |W a x|)
          ≤ ENNReal.ofReal (((4 : ℝ) ^ (a + 1))⁻¹) * ENNReal.ofReal 1 :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (hδω a)) (ENNReal.ofReal_le_ofReal (hW_L1 a))
              zero_le zero_le
        _ = ENNReal.ofReal (((4 : ℝ) ^ (a + 1))⁻¹) := by simp
    have hgeom4 : Summable (fun a : ℕ ↦ ((4 : ℝ) ^ (a + 1))⁻¹) :=
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_right (1 / 4 : ℝ)).congr fun a ↦ by
          rw [← pow_succ, one_div, inv_pow]
    refine lt_of_le_of_lt (tsum_le_tsum hle4) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom4]
    exact ENNReal.ofReal_lt_top
  exact ⟨hf_meas, hsum_L1, hf_int, hmem_orlicz⟩

end SubcriticalParamsAndSeries

section OrliczWitnessesAndBorderline

/-- The absolute-value function `abs : ℝ → ℝ` is an Orlicz function, generating `L¹([0, 1))`. -/
theorem isOrliczFunction_abs : IsOrliczFunction abs :=
  ⟨continuous_abs.continuousOn,
    (convexOn_id (convex_Ici (0 : ℝ))).congr fun _ hx ↦ (abs_of_nonneg hx).symm,
    abs_zero, fun _ hu ↦ abs_pos.2 hu.ne', tendsto_abs_atTop_atTop⟩

/-- The linear Orlicz profile `abs` satisfies `abs(t) = o(t √(log t))` as `t → +∞`. -/
theorem abs_isLittleO_mul_sqrt_log :
    (abs : ℝ → ℝ) =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp ((c⁻¹) ^ 2)))] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hlog_ge : (c⁻¹) ^ 2 ≤ Real.log t :=
    (Real.log_exp ((c⁻¹) ^ 2)).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht))
  have hsqrt_ge : c⁻¹ ≤ Real.sqrt (Real.log t) :=
    (Real.sqrt_sq (inv_nonneg.2 hc.le)).symm.trans_le (Real.sqrt_le_sqrt hlog_ge)
  rw [Real.norm_eq_abs, abs_abs, abs_of_pos ht_pos,
    Real.norm_of_nonneg (mul_nonneg ht_pos.le (Real.sqrt_nonneg _))]
  calc t = c * (t * c⁻¹) := by field_simp [hc.ne']
    _ ≤ c * (t * Real.sqrt (Real.log t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_ge ht_pos.le) hc.le

/-- Negative witness: the identically zero function fails `IsOrliczFunction`. -/
theorem not_isOrliczFunction_zero : ¬ IsOrliczFunction (fun _ ↦ 0) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.pos zero_lt_one)

private lemma continuous_log_one_add_max_rpow {α : ℝ} (hα : 0 < α) :
    Continuous (fun s : ℝ ↦ Real.log (1 + max s 0) ^ α) := by
  have hbase : Continuous (fun s : ℝ ↦ Real.log (1 + max s 0)) :=
    Real.continuousOn_log.comp_continuous
      (continuous_const.add (continuous_id.max continuous_const))
      fun s ↦ ne_of_gt (by linarith [le_max_right s 0] : 0 < 1 + max s 0)
  exact hbase.rpow_const fun _ ↦ Or.inr hα.le

private lemma isNFunctionDensity_inv_mul_log_rpow {α : ℝ} (hα : 0 < α) :
    IsNFunctionDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ α) := by
  have hlog_cont := continuous_log_one_add_max_rpow hα
  have hmul_eq : ∀ s : ℝ, 0 < s →
      s * (s⁻¹ * Real.log (1 + max s 0) ^ α) = Real.log (1 + max s 0) ^ α :=
    fun s hs ↦ by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine isNFunctionDensity_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx).mul hlog_cont.continuousOn
  · intro t ht
    exact mul_pos (inv_pos.2 ht)
      (Real.rpow_pos_of_pos (Real.log_pos (by rw [max_eq_left ht.le]; linarith)) α)
  · intro a ha b hb hab
    dsimp only; rw [hmul_eq a ha, hmul_eq b hb]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith [le_max_right a 0]))
      (Real.log_le_log (by linarith [le_max_right a 0]) (by linarith [max_le_max_right 0 hab]))
      hα.le
  · rw [tendsto_congr' (eventually_nhdsWithin_of_forall fun s hs ↦ hmul_eq s hs)]
    simpa [Real.zero_rpow hα.ne'] using (hlog_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ hmul_eq s hs)]
    refine Filter.tendsto_atTop.2 fun B ↦ ?_
    let M : ℝ := max B 1 ^ α⁻¹
    refine eventually_atTop.2 ⟨Real.exp M, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (Real.exp_pos M).le.trans ht
    have hlog : M ≤ Real.log (1 + max t 0) := by
      rw [max_eq_left ht0, ← Real.log_exp M]
      exact Real.log_le_log (Real.exp_pos M) (by linarith)
    have hM_nn : 0 ≤ M := Real.rpow_nonneg (zero_le_one.trans (le_max_right B 1)) _
    calc B ≤ max B 1 := le_max_left B 1
      _ = M ^ α := by
          dsimp [M]; rw [← Real.rpow_mul (zero_le_one.trans (le_max_right B 1)),
            inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ Real.log (1 + max t 0) ^ α := Real.rpow_le_rpow hM_nn hlog hα.le

private lemma nFunctionOfDensity_inv_mul_log_rpow_bounds {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : 0 ≤ t) :
    t / 2 * Real.log (1 + t / 2) ^ α ≤
        nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ α) t ∧
      nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ α) t ≤
        t * Real.log (1 + t) ^ α := by
  have hlog_cont := continuous_log_one_add_max_rpow hα
  have ht2 : 0 ≤ t / 2 := by linarith
  rw [nFunctionOfDensity_of_nonneg _ ht]
  have hcongr : (∫ s in (0 : ℝ)..t, s * (s⁻¹ * Real.log (1 + max s 0) ^ α)) =
      ∫ s in (0 : ℝ)..t, Real.log (1 + max s 0) ^ α := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [Real.zero_rpow hα.ne']
    · rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  rw [hcongr]
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Real.log (1 + max a 0) ^ α ≤ Real.log (1 + max b 0) ^ α := fun ha hab ↦ by
    rw [max_eq_left ha, max_eq_left (ha.trans hab)]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) (by linarith)) hα.le
  have hup : (∫ s in (0 : ℝ)..t, Real.log (1 + max s 0) ^ α) ≤ t * Real.log (1 + t) ^ α := by
    have hle := intervalIntegral.integral_mono_on ht (hlog_cont.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable _ volume _ _) fun s hs ↦ by
        simpa [max_eq_left ht] using hmono hs.1 hs.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hlo : t / 2 * Real.log (1 + t / 2) ^ α ≤
      ∫ s in (0 : ℝ)..t, Real.log (1 + max s 0) ^ α := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t / 2) (c := t)
      (hlog_cont.intervalIntegrable _ _) (hlog_cont.intervalIntegrable _ _)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), Real.log (1 + max s 0) ^ α :=
      intervalIntegral.integral_nonneg ht2 fun s _ ↦
        Real.rpow_nonneg (Real.log_nonneg (by linarith [le_max_right s 0])) α
    have h2 : t / 2 * Real.log (1 + t / 2) ^ α ≤
        ∫ s in (t / 2)..t, Real.log (1 + max s 0) ^ α := by
      have hle := intervalIntegral.integral_mono_on (half_le_self ht)
        (intervalIntegrable_const : IntervalIntegrable _ volume _ _)
        (hlog_cont.intervalIntegrable _ _) fun s hs ↦ by
          simpa [max_eq_left ht2] using hmono ht2 hs.1
      have hconst : (∫ _ in (t / 2)..t, Real.log (1 + t / 2) ^ α) =
          t / 2 * Real.log (1 + t / 2) ^ α := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      exact hconst ▸ hle
    linarith
  exact ⟨hlo, hup⟩

/-- Superlinear subcritical Orlicz function `∫_0^{|t|} (log(1 + s))^{1/4} ds`, strictly smaller
than `L¹` at infinity yet strictly below the `t √(log t)` borderline. -/
def subcriticalLogQuarterOrlicz (t : ℝ) : ℝ :=
  nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ (1 / 4 : ℝ)) t
theorem subcriticalLogQuarterOrlicz_def (t : ℝ) :
    subcriticalLogQuarterOrlicz t =
      nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ (1 / 4 : ℝ)) t := (rfl)
/-- `subcriticalLogQuarterOrlicz` is a Krasnosel'skii–Rutickii `N`-function. -/
theorem isNFunction_subcriticalLogQuarterOrlicz : IsNFunction subcriticalLogQuarterOrlicz :=
  (isNFunctionDensity_inv_mul_log_rpow (by norm_num : (0 : ℝ) < 1 / 4)).isNFunction
/-- `subcriticalLogQuarterOrlicz` is an Orlicz function. -/
theorem isOrliczFunction_subcriticalLogQuarterOrlicz :
    IsOrliczFunction subcriticalLogQuarterOrlicz :=
  isNFunction_isOrliczFunction isNFunction_subcriticalLogQuarterOrlicz
/-- Superlinearity `subcriticalLogQuarterOrlicz t / t → +∞` as `t → +∞`. -/
theorem tendsto_subcriticalLogQuarterOrlicz_div_atTop :
    Tendsto (fun t ↦ subcriticalLogQuarterOrlicz t / t) Filter.atTop Filter.atTop :=
  isNFunction_subcriticalLogQuarterOrlicz.tendsto_div_atTop
/-- `subcriticalLogQuarterOrlicz` satisfies the subcritical Orlicz hypothesis
`ω(t) = o(t √(log t))` as `t → +∞`. -/
theorem subcriticalLogQuarterOrlicz_isLittleO_mul_sqrt_log :
    subcriticalLogQuarterOrlicz =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) := by
  rw [isLittleO_iff]
  intro c hc
  let R : ℝ := Real.exp (max 1 ((2 / c) ^ 4))
  filter_upwards [eventually_ge_atTop (max 2 R)] with t ht
  have ht2 : 2 ≤ t := (le_max_left 2 R).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_two ht2
  have hup := (nFunctionOfDensity_inv_mul_log_rpow_bounds (by norm_num : (0 : ℝ) < 1 / 4)
    ht_pos.le).2
  rw [← subcriticalLogQuarterOrlicz_def] at hup
  have hlog_1t : Real.log (1 + t) ≤ 2 * Real.log t := by
    calc Real.log (1 + t) ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log t := by rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_ge : max 1 ((2 / c) ^ 4) ≤ Real.log t :=
    (Real.log_exp (max 1 ((2 / c) ^ 4))).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) ((le_max_right 2 R).trans ht))
  have hlog_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog_ge)
  have hquarter_le : Real.log (1 + t) ^ (1 / 4 : ℝ) ≤ c * Real.sqrt (Real.log t) := by
    have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hbase : 2 / c ≤ Real.log t ^ (1 / 4 : ℝ) := by
      have hpow : ((2 / c) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 2 / c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      exact hpow ▸ Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlog_ge)
        (by norm_num)
    have hmul_c : 2 * Real.log t ^ (1 / 4 : ℝ) ≤ c * Real.sqrt (Real.log t) := by
      have h1 : 2 ≤ c * Real.log t ^ (1 / 4 : ℝ) := by linarith [(div_le_iff₀ hc).1 hbase]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_pos.le (1 / 4 : ℝ))
      have hsq_eq : Real.log t ^ (1 / 4 : ℝ) * Real.log t ^ (1 / 4 : ℝ) =
          Real.sqrt (Real.log t) := by
        rw [← Real.rpow_add hlog_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      rwa [mul_assoc, hsq_eq] at h2
    calc Real.log (1 + t) ^ (1 / 4 : ℝ)
        ≤ (2 * Real.log t) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_1t (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.log t ^ (1 / 4 : ℝ) :=
          Real.mul_rpow zero_le_two hlog_pos.le
      _ ≤ 2 * Real.log t ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hlog_pos.le _)
      _ ≤ c * Real.sqrt (Real.log t) := hmul_c
  rw [Real.norm_of_nonneg (isOrliczFunction_subcriticalLogQuarterOrlicz.nonneg ht_pos.le),
    Real.norm_of_nonneg (mul_nonneg ht_pos.le (Real.sqrt_nonneg _))]
  calc subcriticalLogQuarterOrlicz t ≤ t * Real.log (1 + t) ^ (1 / 4 : ℝ) := hup
    _ ≤ t * (c * Real.sqrt (Real.log t)) := mul_le_mul_of_nonneg_left hquarter_le ht_pos.le
    _ = c * (t * Real.sqrt (Real.log t)) := by ring

/-- The critical logarithmic-square-root borderline Orlicz function
`∫_0^{|t|} √(log(1 + s)) ds` corresponding to the open problem at the `t √(log t)` threshold. -/
def criticalSqrtLogOrlicz (t : ℝ) : ℝ :=
  nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.sqrt (Real.log (1 + max s 0))) t
theorem criticalSqrtLogOrlicz_def (t : ℝ) :
    criticalSqrtLogOrlicz t =
      nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.sqrt (Real.log (1 + max s 0))) t := (rfl)
private lemma criticalSqrtLogOrlicz_eq_rpow :
    criticalSqrtLogOrlicz =
      nFunctionOfDensity (fun s : ℝ ↦ s⁻¹ * Real.log (1 + max s 0) ^ (1 / 2 : ℝ)) := by
  ext t; rw [criticalSqrtLogOrlicz_def]; congr 1; ext s; rw [Real.sqrt_eq_rpow]
/-- `criticalSqrtLogOrlicz` is a Krasnosel'skii–Rutickii `N`-function. -/
theorem isNFunction_criticalSqrtLogOrlicz : IsNFunction criticalSqrtLogOrlicz := by
  rw [criticalSqrtLogOrlicz_eq_rpow]
  exact (isNFunctionDensity_inv_mul_log_rpow (by norm_num : (0 : ℝ) < 1 / 2)).isNFunction
/-- `criticalSqrtLogOrlicz` is an Orlicz function. -/
theorem isOrliczFunction_criticalSqrtLogOrlicz : IsOrliczFunction criticalSqrtLogOrlicz :=
  isNFunction_isOrliczFunction isNFunction_criticalSqrtLogOrlicz
/-- Two-sided asymptotic comparison `(1 / 4) * t * √(log t) ≤ criticalSqrtLogOrlicz t ≤
2 * t * √(log t)` for all `t ≥ 4`. -/
theorem criticalSqrtLogOrlicz_bounds {t : ℝ} (ht : 4 ≤ t) :
    (1 / 4 : ℝ) * t * Real.sqrt (Real.log t) ≤ criticalSqrtLogOrlicz t ∧
      criticalSqrtLogOrlicz t ≤ 2 * t * Real.sqrt (Real.log t) := by
  have ht0 : 0 ≤ t := by linarith
  have hb := nFunctionOfDensity_inv_mul_log_rpow_bounds (by norm_num : (0 : ℝ) < 1 / 2) ht0
  rw [← congrFun criticalSqrtLogOrlicz_eq_rpow t, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hb
  constructor
  · have hlog_half : (1 / 4 : ℝ) * Real.log t ≤ Real.log (1 + t / 2) := by
      have h := Real.log_le_log (by linarith) (by nlinarith : t ≤ (1 + t / 2) ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h; linarith [Real.log_pos (by linarith : 1 < t)]
    have hsqrt_half : (1 / 2 : ℝ) * Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log (1 + t / 2)) := by
      calc (1 / 2 : ℝ) * Real.sqrt (Real.log t)
          = Real.sqrt ((1 / 4 : ℝ) * Real.log t) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
              rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ ≤ Real.sqrt (Real.log (1 + t / 2)) := Real.sqrt_le_sqrt hlog_half
    calc (1 / 4 : ℝ) * t * Real.sqrt (Real.log t)
        = t / 2 * ((1 / 2 : ℝ) * Real.sqrt (Real.log t)) := by ring
      _ ≤ t / 2 * Real.sqrt (Real.log (1 + t / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_half (by linarith)
      _ ≤ criticalSqrtLogOrlicz t := hb.1
  · have hlog_up : Real.log (1 + t) ≤ 4 * Real.log t := by
      have h := Real.log_le_log (by linarith) (by nlinarith : 1 + t ≤ t ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h; linarith [Real.log_pos (by linarith : 1 < t)]
    have hsqrt_up : Real.sqrt (Real.log (1 + t)) ≤ 2 * Real.sqrt (Real.log t) := by
      calc Real.sqrt (Real.log (1 + t)) ≤ Real.sqrt (4 * Real.log t) := Real.sqrt_le_sqrt hlog_up
        _ = 2 * Real.sqrt (Real.log t) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    calc criticalSqrtLogOrlicz t ≤ t * Real.sqrt (Real.log (1 + t)) := hb.2
      _ ≤ t * (2 * Real.sqrt (Real.log t)) := mul_le_mul_of_nonneg_left hsqrt_up ht0
      _ = 2 * t * Real.sqrt (Real.log t) := by ring
/-- Exact asymptotic growth `criticalSqrtLogOrlicz =Θ[atTop] (t ↦ t * √(log t))`. -/
theorem criticalSqrtLogOrlicz_isTheta_mul_sqrt_log :
    criticalSqrtLogOrlicz =Θ[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t)) := by
  refine ⟨IsBigO.of_bound 2 (eventually_atTop.2 ⟨4, fun t ht ↦ ?_⟩),
    IsBigO.of_bound 4 (eventually_atTop.2 ⟨4, fun t ht ↦ ?_⟩)⟩
  · rw [Real.norm_of_nonneg (isOrliczFunction_criticalSqrtLogOrlicz.nonneg (by linarith)),
      Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
    linarith [(criticalSqrtLogOrlicz_bounds ht).2]
  · rw [Real.norm_of_nonneg (isOrliczFunction_criticalSqrtLogOrlicz.nonneg (by linarith)),
      Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
    linarith [(criticalSqrtLogOrlicz_bounds ht).1]
/-- `criticalSqrtLogOrlicz` lies outside the subcritical `o(t √(log t))` regime. -/
theorem not_criticalSqrtLogOrlicz_isLittleO_mul_sqrt_log :
    ¬ (criticalSqrtLogOrlicz =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t))) := by
  intro ho
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ho.bound (by norm_num : (0 : ℝ) < 1 / 8))
  let t : ℝ := max T 4
  have ht4 : 4 ≤ t := le_max_right T 4
  have h1 := hT t (le_max_left T 4)
  have hpos : 0 < t * Real.sqrt (Real.log t) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos (by linarith)))
  rw [Real.norm_of_nonneg (isOrliczFunction_criticalSqrtLogOrlicz.nonneg (by linarith)),
    Real.norm_of_nonneg hpos.le] at h1
  linarith [(criticalSqrtLogOrlicz_bounds ht4).1]

end OrliczWitnessesAndBorderline

end Papers.arxiv_2605_05135
