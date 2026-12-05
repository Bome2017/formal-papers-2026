module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.DiscountExplosion
public import Papers.arxiv_2601_01447.RuinProbability
public import Papers.arxiv_2601_01447.SurvivalCandidate

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
import TauCeti.Probability.BrownianMotion.Girsanov
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Pathwise Asymptotic Limit of the Stopped Survival Candidate $G(X^u_{T \wedge \tau^u})$

Formalization of the almost-sure pathwise convergence
$G(X^u_{T \wedge \tau^u}) \to \mathbf{1}_{\{\tau^u = \infty\}}$ as $T \to \infty$ for $u > 0$
and $\gamma > 1$ from Section 3, Lemma 4 (lines 363–377) of Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.ae_tendsto_survivalCandidate_reserveProcess`

## Source correspondence

* Section 3 (Lemma 4, lines 363–377): `ae_tendsto_survivalCandidate_reserveProcess`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447

section PathExplosion

private def dyadicLin (n : ℕ) (w : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  let k : ℕ := Nat.floor ((t : ℝ) * 2 ^ n)
  let α : ℝ := (t : ℝ) * 2 ^ n - (k : ℝ)
  let q₀ : ℚ≥0 := (k : ℚ≥0) / (2 : ℚ≥0) ^ n
  let q₁ : ℚ≥0 := ((k + 1 : ℕ) : ℚ≥0) / (2 : ℚ≥0) ^ n
  (1 - α) * w q₀ + α * w q₁

private def dyadicW (w : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ dyadicLin n w t) atTop

private lemma measurable_dyadicLin_prod (n : ℕ) :
    Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ dyadicLin n q.1 q.2) := by
  let k : ℝ≥0 → ℕ := fun t ↦ Nat.floor ((t : ℝ) * 2 ^ n)
  have hk_meas : Measurable k :=
    (NNReal.continuous_coe.measurable.mul measurable_const).nat_floor
  let α : ℝ≥0 → ℝ := fun t ↦ (t : ℝ) * 2 ^ n - (k t : ℝ)
  have hα_meas : Measurable α :=
    (NNReal.continuous_coe.measurable.mul measurable_const).sub
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hk_meas)
  let ev : ℕ → (ℚ≥0 → ℝ) → ℝ := fun m w ↦ w ((m : ℚ≥0) / (2 : ℚ≥0) ^ n)
  have hev_meas (m : ℕ) : Measurable (ev m) := measurable_pi_apply _
  have hcomp0 : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ ev (k q.2) q.1) := by
    intro S hS
    rw [show (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ ev (k q.2) q.1) ⁻¹' S =
        ⋃ m : ℕ, (ev m ⁻¹' S) ×ˢ (k ⁻¹' {m}) by ext ⟨w, t⟩; simp]
    exact MeasurableSet.iUnion fun m ↦ (hev_meas m hS).prod (hk_meas (measurableSet_singleton m))
  have hcomp1 : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ ev (k q.2 + 1) q.1) := by
    intro S hS
    rw [show (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ ev (k q.2 + 1) q.1) ⁻¹' S =
        ⋃ m : ℕ, (ev (m + 1) ⁻¹' S) ×ˢ (k ⁻¹' {m}) by ext ⟨w, t⟩; simp]
    exact MeasurableSet.iUnion fun m ↦
      (hev_meas (m + 1) hS).prod (hk_meas (measurableSet_singleton m))
  have hα_prod : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ α q.2) := hα_meas.comp measurable_snd
  exact ((measurable_const.sub hα_prod).mul hcomp0).add (hα_prod.mul hcomp1)

private lemma measurable_dyadicW_prod :
    Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ dyadicW q.1 q.2) :=
  Measurable.liminf fun n ↦ measurable_dyadicLin_prod n

private lemma dyadicW_eq_of_continuous {W : ℝ≥0 → ℝ} (hW : Continuous W) (t : ℝ≥0) :
    dyadicW (fun q : ℚ≥0 ↦ W (q : ℝ≥0)) t = W t := by
  have hlim : Tendsto (fun n : ℕ ↦ dyadicLin n (fun q : ℚ≥0 ↦ W (q : ℝ≥0)) t) atTop (𝓝 (W t)) := by
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((t : ℝ) * 2 ^ n)
    let α : ℕ → ℝ := fun n ↦ (t : ℝ) * 2 ^ n - (k n : ℝ)
    let q₀ : ℕ → ℝ≥0 := fun n ↦ (((k n : ℚ≥0) / (2 : ℚ≥0) ^ n : ℚ≥0) : ℝ≥0)
    let q₁ : ℕ → ℝ≥0 := fun n ↦ ((((k n + 1 : ℕ) : ℚ≥0) / (2 : ℚ≥0) ^ n : ℚ≥0) : ℝ≥0)
    have hq₀_coe (n : ℕ) : (q₀ n : ℝ) = (k n : ℝ) / 2 ^ n := by
      dsimp only [q₀]; push_cast; rfl
    have hq₁_coe (n : ℕ) : (q₁ n : ℝ) = ((k n : ℝ) + 1) / 2 ^ n := by
      dsimp only [q₁]; push_cast; rfl
    have hq₀_lim : Tendsto q₀ atTop (𝓝 t) := by
      refine NNReal.tendsto_coe.mp ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ (t : ℝ) - (1 / 2 : ℝ) ^ n) (h := fun _ ↦ (t : ℝ)) ?_
        tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
      · simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      · rw [hq₀_coe n]
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        rw [le_div_iff₀ hpos, sub_mul, one_div_pow, div_mul_cancel₀ (1 : ℝ) hpos.ne']
        linarith [Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)]
      · rw [hq₀_coe n]
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        rw [div_le_iff₀ hpos]
        exact Nat.floor_le (by positivity)
    have hq₁_lim : Tendsto q₁ atTop (𝓝 t) := by
      refine NNReal.tendsto_coe.mp ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ ↦ (t : ℝ)) (h := fun n : ℕ ↦ (t : ℝ) + (1 / 2 : ℝ) ^ n)
        tendsto_const_nhds ?_ (fun n ↦ ?_) (fun n ↦ ?_)
      · simpa using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      · rw [hq₁_coe n]
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        rw [le_div_iff₀ hpos]
        exact (Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)).le
      · rw [hq₁_coe n]
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        rw [div_le_iff₀ hpos, add_mul, one_div_pow, div_mul_cancel₀ (1 : ℝ) hpos.ne']
        linarith [Nat.floor_le (a := (t : ℝ) * 2 ^ n) (by positivity)]
    have hdiff_lim : Tendsto (fun n ↦ |W (q₁ n) - W (q₀ n)|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ W (q₁ n) - W (q₀ n)) atTop (𝓝 0) := by
        simpa using ((hW.tendsto t).comp hq₁_lim).sub ((hW.tendsto t).comp hq₀_lim)
      simpa using h0.abs
    have hmul_lim : Tendsto (fun n ↦ α n * (W (q₁ n) - W (q₀ n))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n ↦ -|W (q₁ n) - W (q₀ n)|) (h := fun n ↦ |W (q₁ n) - W (q₀ n)|)
        (by simpa using hdiff_lim.neg) hdiff_lim (fun n ↦ ?_) (fun n ↦ ?_)
      · dsimp only [α, k]
        have h0 : 0 ≤ (t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (by positivity))
        have h1 : (t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ) ≤ 1 := by
          linarith [Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)]
        have habs : |((t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ)) *
            (W (q₁ n) - W (q₀ n))| ≤ |W (q₁ n) - W (q₀ n)| := by
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_left (abs_nonneg _) h1
        exact (neg_le_neg habs).trans (neg_abs_le _)
      · dsimp only [α, k]
        have h0 : 0 ≤ (t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ) :=
          sub_nonneg.mpr (Nat.floor_le (by positivity))
        have h1 : (t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ) ≤ 1 := by
          linarith [Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)]
        have habs : |((t : ℝ) * 2 ^ n - (Nat.floor ((t : ℝ) * 2 ^ n) : ℝ)) *
            (W (q₁ n) - W (q₀ n))| ≤ |W (q₁ n) - W (q₀ n)| := by
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_left (abs_nonneg _) h1
        exact (le_abs_self _).trans habs
    have hrew : (fun n : ℕ ↦ dyadicLin n (fun q : ℚ≥0 ↦ W (q : ℝ≥0)) t) =
        fun n : ℕ ↦ W (q₀ n) + α n * (W (q₁ n) - W (q₀ n)) := by
      ext n; dsimp only [dyadicLin, α, q₀, q₁, k]; ring
    rw [hrew]
    simpa using ((hW.tendsto t).comp hq₀_lim).add hmul_lim
  exact hlim.liminf_eq

private def dyadicZ (p : AnnuityParams) (w : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp ((p.drift - p.vol ^ 2 / 2) * (t : ℝ) + p.vol * dyadicW w t)

private lemma dyadicZ_pos (p : AnnuityParams) (w : ℚ≥0 → ℝ) (t : ℝ≥0) :
    0 < dyadicZ p w t := Real.exp_pos _

private lemma dyadicZ_eq_discountBase_of_continuous (p : AnnuityParams) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (t : ℝ≥0) :
    dyadicZ p (fun q : ℚ≥0 ↦ W (q : ℝ≥0)) t =
      Real.exp ((p.drift - p.vol ^ 2 / 2) * (t : ℝ) + p.vol * W t) := by
  simp [dyadicZ, dyadicW_eq_of_continuous hW t]

private lemma measurable_dyadicZ_prod (p : AnnuityParams) :
    Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ dyadicZ p q.1 q.2) :=
  Real.continuous_exp.measurable.comp
    ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd)).add
      (measurable_const.mul measurable_dyadicW_prod))

private abbrev FinBoxMeasure :=
  {μ : Measure (ℝ≥0 × ℝ) // ∀ n : ℕ, μ (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞}

private def badPathC0 (p : AnnuityParams) (t₀ : ℝ≥0) (w : ℚ≥0 → ℝ) : ℝ :=
  ∫ s in Ioc 0 t₀, (dyadicZ p w s)⁻¹ ∂nnvolume

private def badPathC1 (p : AnnuityParams) (t₀ : ℝ≥0) (w : ℚ≥0 → ℝ) : ℝ :=
  (∫⁻ s in Ioi t₀, ENNReal.ofReal ((dyadicZ p w s)⁻¹) ∂nnvolume).toReal

private def badPathCAll (p : AnnuityParams) (w : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((dyadicZ p w s)⁻¹) ∂nnvolume

private def badPathJAll (p : AnnuityParams) (w : ℚ≥0 → ℝ) (μ : Measure (ℝ≥0 × ℝ)) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
    ENNReal.ofReal ((dyadicZ p w q.1)⁻¹ * max q.2 0) ∂μ

private def BadPath (p : AnnuityParams) (u : ℝ) (t₀ : ℝ≥0)
    (w : ℚ≥0 → ℝ) (μ : Measure (ℝ≥0 × ℝ)) : Prop :=
  μ (Iic t₀ ×ˢ (univ : Set ℝ)) = 0 ∧
    0 < u - p.c * badPathC0 p t₀ w ∧
    badPathCAll p w < ∞ ∧
    badPathJAll p w μ < ∞ ∧
    u - p.c * (badPathC0 p t₀ w + badPathC1 p t₀ w) + (badPathJAll p w μ).toReal = 0

private lemma measurable_box_lintegral_indicator {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B)
    (hB_fin : ∀ μ : FinBoxMeasure, μ.1 B < ∞)
    {E : Set ((ℚ≥0 → ℝ) × (ℝ≥0 × ℝ))} (hE : MeasurableSet E) :
    Measurable (fun pair : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
      ∫⁻ q in B, E.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1) := by
  let C : Set (Set ((ℚ≥0 → ℝ) × (ℝ≥0 × ℝ))) :=
    {E₀ | ∃ (U : Set (ℚ≥0 → ℝ)) (V : Set (ℝ≥0 × ℝ)),
      MeasurableSet U ∧ MeasurableSet V ∧ E₀ = U ×ˢ V}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨U₁, V₁, hU₁, hV₁, rfl⟩ _ ⟨U₂, V₂, hU₂, hV₂, rfl⟩ _
    exact ⟨U₁ ∩ U₂, V₁ ∩ V₂, hU₁.inter hU₂, hV₁.inter hV₂, prod_inter_prod⟩
  have hgen : (inferInstance : MeasurableSpace ((ℚ≥0 → ℝ) × (ℝ≥0 × ℝ))) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · rw [show (inferInstance : MeasurableSpace ((ℚ≥0 → ℝ) × (ℝ≥0 × ℝ))) =
          MeasurableSpace.generateFrom
            (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t}) from
          generateFrom_prod.symm]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨U, hU, V, hV, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨U, V, hU, hV, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨U, V, hU, hV, rfl⟩
      exact hU.prod hV
  refine MeasurableSpace.induction_on_inter hgen hC_pi ?_ ?_ ?_ ?_ E hE
  · have hzero : (fun pair : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
        ∫⁻ q in B, (∅ : Set ((ℚ≥0 → ℝ) × (ℝ≥0 × ℝ))).indicator
          (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1) =
        fun _ ↦ 0 := by ext pair; simp
    rw [hzero]; exact measurable_const
  · rintro _ ⟨U, V, hU, hV, rfl⟩
    have heq : (fun pair : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
        ∫⁻ q in B, (U ×ˢ V).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1) =
        fun pair ↦ U.indicator (fun _ ↦ (1 : ℝ≥0∞)) pair.1 * pair.2.1 (V ∩ B) := by
      ext ⟨w, μ⟩
      by_cases hw : w ∈ U
      · have hslice : (fun q : ℝ≥0 × ℝ ↦
            (U ×ˢ V).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) =
            V.indicator 1 := by
          ext q; by_cases hq : q ∈ V <;> simp [hw, hq]
        rw [hslice, lintegral_indicator hV]
        simp [Measure.restrict_apply hV, indicator_of_mem hw]
      · simp [hw]
    rw [heq]
    exact ((measurable_const.indicator hU).comp measurable_fst).mul
      (((Measure.measurable_coe (hV.inter hB)).comp (Measurable.subtype_val measurable_id)).comp
        measurable_snd)
  · intro E₀ hE₀ ih
    have hdiff : (fun pair : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
          ∫⁻ q in B, E₀ᶜ.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1) =
        fun pair ↦ pair.2.1 B -
          ∫⁻ q in B, E₀.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1 := by
      ext ⟨w, μ⟩
      have hsub_meas : Measurable (fun q : ℝ≥0 × ℝ ↦
          E₀.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) :=
        (measurable_const.indicator hE₀).comp (measurable_const.prodMk measurable_id)
      have hfin : (∫⁻ q in B, E₀.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q) ∂μ.1) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ (hB_fin μ))
        calc (∫⁻ q in B, E₀.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q) ∂μ.1)
            ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂μ.1 := setLIntegral_mono' hB fun q _ ↦ by
              by_cases hq : (w, q) ∈ E₀ <;> simp [hq]
          _ = μ.1 B := by simp
      have hsub_eq : (∫⁻ q in B, E₀ᶜ.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q) ∂μ.1) =
          ∫⁻ q in B,
            ((1 : ℝ≥0∞) - E₀.indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) ∂μ.1 := by
        refine setLIntegral_congr_fun hB fun q _ ↦ ?_
        by_cases hq : (w, q) ∈ E₀ <;> simp [hq]
      rw [hsub_eq, lintegral_sub hsub_meas hfin
        (.of_forall fun q ↦ by by_cases hq : (w, q) ∈ E₀ <;> simp [hq])]
      simp
    rw [hdiff]
    exact (((Measure.measurable_coe hB).comp (Measurable.subtype_val measurable_id)).comp
      measurable_snd).sub ih
  · intro f hdisj hf_m ih
    have hsum : (fun pair : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
        ∫⁻ q in B, (⋃ n, f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1) =
        fun pair ↦ ∑' n : ℕ,
          ∫⁻ q in B, (f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (pair.1, q) ∂pair.2.1 := by
      ext ⟨w, μ⟩
      have hpt :
          (fun q : ℝ≥0 × ℝ ↦ (⋃ n, f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) =
          fun q ↦ ∑' n : ℕ, (f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q) := by
        ext q
        by_cases hq : (w, q) ∈ ⋃ n, f n
        · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hq
          rw [indicator_of_mem hq, tsum_eq_single n₀]
          · simp [hn₀]
          · intro n hn
            have hnot : (w, q) ∉ f n := fun hmem ↦
              Set.disjoint_left.mp (hdisj hn) hmem hn₀
            simp [hnot]
        · have hzero : (fun n : ℕ ↦
              (f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) = 0 := by
            ext n
            have hnot : (w, q) ∉ f n := fun hmem ↦ hq (mem_iUnion.mpr ⟨n, hmem⟩)
            simp [hnot]
          rw [indicator_of_notMem hq, hzero]
          exact tsum_zero.symm
      change
        (∫⁻ q, (⋃ n, f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q) ∂(μ.1.restrict B)) = _
      rw [hpt, lintegral_tsum (f := fun n (q : ℝ≥0 × ℝ) ↦
          (f n).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, q)) fun n ↦
        ((measurable_const.indicator (hf_m n)).comp
          (measurable_const.prodMk measurable_id)).aemeasurable]
    rw [hsum]
    exact Measurable.tsum ih

private lemma measurableSet_badPath_finBox (p : AnnuityParams) (u : ℝ) (t₀ : ℝ≥0) :
    MeasurableSet {q : (ℚ≥0 → ℝ) × FinBoxMeasure | BadPath p u t₀ q.1 q.2.1} := by
  have hC0_meas : Measurable (badPathC0 p t₀) := by
    have hmeas_prod : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦ (dyadicZ p q.1 q.2)⁻¹) :=
      (measurable_dyadicZ_prod p).inv
    exact (hmeas_prod.stronglyMeasurable.integral_prod_right'
      (ν := nnvolume.restrict (Ioc 0 t₀))).measurable
  have hC1_meas : Measurable (badPathC1 p t₀) := by
    have hmeas_prod : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦
        ENNReal.ofReal ((dyadicZ p q.1 q.2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp (measurable_dyadicZ_prod p).inv
    exact (hmeas_prod.lintegral_prod_right' (ν := nnvolume.restrict (Ioi t₀))).ennreal_toReal
  have hCAll_meas : Measurable (badPathCAll p) := by
    have hmeas_prod : Measurable (fun q : (ℚ≥0 → ℝ) × ℝ≥0 ↦
        ENNReal.ofReal ((dyadicZ p q.1 q.2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp (measurable_dyadicZ_prod p).inv
    exact hmeas_prod.lintegral_prod_right' (ν := nnvolume.restrict (Ioi (0 : ℝ≥0)))
  let F : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞ := fun a ↦
    ENNReal.ofReal ((dyadicZ p a.1 a.2.1)⁻¹ * max a.2.2 0)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp
    (((measurable_dyadicZ_prod p).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inv.mul
      ((measurable_snd.comp measurable_snd).max measurable_const))
  have hJAll_meas : Measurable (fun q : (ℚ≥0 → ℝ) × FinBoxMeasure ↦
      badPathJAll p q.1 q.2.1) := by
    dsimp only [badPathJAll]
    refine Measurable.tsum fun n ↦ ?_
    let B : Set (ℝ≥0 × ℝ) := Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ)
    have hB : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
    have hB_fin (μ : FinBoxMeasure) : μ.1 B < ∞ :=
      lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Iic_self Subset.rfl)) (μ.2 (n + 1))
    have heq : (fun q : (ℚ≥0 → ℝ) × FinBoxMeasure ↦ ∫⁻ x in B, F (q.1, x) ∂q.2.1) =
        fun q ↦ ⨆ k : ℕ, ∫⁻ x in B, SimpleFunc.eapprox F k (q.1, x) ∂q.2.1 := by
      ext ⟨w, μ⟩
      refine (iSup_eq_of_tendsto (fun _ _ hkl ↦ lintegral_mono fun x ↦
          SimpleFunc.monotone_eapprox F hkl (w, x))
        (lintegral_tendsto_of_tendsto_of_monotone
          (fun k ↦ ((SimpleFunc.eapprox F k).measurable.comp
            (measurable_const.prodMk measurable_id)).aemeasurable)
          (.of_forall fun x _ _ hkl ↦ SimpleFunc.monotone_eapprox F hkl (w, x))
          (.of_forall fun x ↦ SimpleFunc.tendsto_eapprox hF_meas (w, x)))).symm
    rw [heq]
    refine Measurable.iSup fun k ↦ ?_
    let s := SimpleFunc.eapprox F k
    have hs_eq : (fun q : (ℚ≥0 → ℝ) × FinBoxMeasure ↦ ∫⁻ x in B, s (q.1, x) ∂q.2.1) =
        fun q ↦ ∑ c ∈ s.range, c *
          ∫⁻ x in B, (s ⁻¹' {c}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (q.1, x) ∂q.2.1 := by
      ext ⟨w, μ⟩
      have hpt : (fun x : ℝ≥0 × ℝ ↦ s (w, x)) =
          fun x ↦ ∑ c ∈ s.range, c *
            (s ⁻¹' {c}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, x) := by
        ext x
        rw [Finset.sum_eq_single (s (w, x))]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro hnot; exact absurd (SimpleFunc.mem_range_self s (w, x)) hnot
      rw [hpt]
      induction s.range using Finset.induction_on with
      | empty => simp
      | insert c S hc ih =>
        have hsum_ins : (fun x : ℝ≥0 × ℝ ↦ ∑ d ∈ insert c S, d *
              (s ⁻¹' {d}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, x)) =
            fun x ↦ c * (s ⁻¹' {c}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, x) +
              ∑ d ∈ S, d * (s ⁻¹' {d}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, x) := by
          ext x; exact Finset.sum_insert hc
        have hmeas_ind : Measurable (fun a : ℝ≥0 × ℝ ↦
            (s ⁻¹' {c}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, a)) :=
          (measurable_const.indicator (s.measurableSet_preimage {c})).comp
            (measurable_const.prodMk measurable_id)
        rw [hsum_ins, Finset.sum_insert hc,
          lintegral_add_left (f := fun a : ℝ≥0 × ℝ ↦
              c * (s ⁻¹' {c}).indicator (1 : (ℚ≥0 → ℝ) × (ℝ≥0 × ℝ) → ℝ≥0∞) (w, a))
            (measurable_const.mul hmeas_ind), ih,
          lintegral_const_mul _ hmeas_ind]
    rw [hs_eq]
    refine Finset.measurable_sum _ fun c _ ↦ measurable_const.mul
      (measurable_box_lintegral_indicator hB hB_fin (s.measurableSet_preimage {c}))
  let S1 : Set ((ℚ≥0 → ℝ) × FinBoxMeasure) :=
    {q | q.2.1 (Iic t₀ ×ˢ (univ : Set ℝ)) = 0}
  let S2 : Set ((ℚ≥0 → ℝ) × FinBoxMeasure) :=
    {q | 0 < u - p.c * badPathC0 p t₀ q.1}
  let S3 : Set ((ℚ≥0 → ℝ) × FinBoxMeasure) :=
    {q | badPathCAll p q.1 < ∞}
  let S4 : Set ((ℚ≥0 → ℝ) × FinBoxMeasure) :=
    {q | badPathJAll p q.1 q.2.1 < ∞}
  let S5 : Set ((ℚ≥0 → ℝ) × FinBoxMeasure) :=
    {q | u - p.c * (badPathC0 p t₀ q.1 + badPathC1 p t₀ q.1) +
      (badPathJAll p q.1 q.2.1).toReal = 0}
  have h1 : MeasurableSet S1 :=
    measurableSet_eq_fun (((Measure.measurable_coe (measurableSet_Iic.prod MeasurableSet.univ)).comp
      (Measurable.subtype_val measurable_id)).comp measurable_snd) measurable_const
  have h2 : MeasurableSet S2 :=
    measurableSet_lt measurable_const
      (measurable_const.sub (measurable_const.mul (hC0_meas.comp measurable_fst)))
  have h3 : MeasurableSet S3 :=
    measurableSet_lt (hCAll_meas.comp measurable_fst) measurable_const
  have h4 : MeasurableSet S4 :=
    measurableSet_lt hJAll_meas measurable_const
  have h5 : MeasurableSet S5 :=
    measurableSet_eq_fun ((measurable_const.sub (measurable_const.mul
      ((hC0_meas.comp measurable_fst).add (hC1_meas.comp measurable_fst)))).add
      hJAll_meas.ennreal_toReal) measurable_const
  have hcomb : {q : (ℚ≥0 → ℝ) × FinBoxMeasure | BadPath p u t₀ q.1 q.2.1} =
      S1 ∩ S2 ∩ S3 ∩ S4 ∩ S5 := by
    ext q
    simp only [S1, S2, S3, S4, S5, BadPath, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hcomb]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma badPath_disjoint_of_ne {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    (u : ℝ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    {μ : Measure (ℝ≥0 × ℝ)} {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂)
    (hb₁ : BadPath p u t₀ (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ₁ * (min (q : ℝ≥0) t₀ : ℝ≥0)) μ)
    (hb₂ : BadPath p u t₀ (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ₂ * (min (q : ℝ≥0) t₀ : ℝ≥0)) μ) :
    False := by
  let Z₀ : ℝ≥0 → ℝ := fun s ↦ Real.exp ((p.drift - p.vol ^ 2 / 2) * (s : ℝ) + p.vol * W s)
  have hZ₀_pos (s : ℝ≥0) : 0 < Z₀ s := Real.exp_pos _
  have hZ₀_cont : Continuous Z₀ := by dsimp only [Z₀]; fun_prop
  have hZ_shift (θ : ℝ) (s : ℝ≥0) :
      dyadicZ p (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) s =
        Z₀ s * Real.exp (-(p.vol * θ) * (min s t₀ : ℝ≥0)) := by
    have hcont_s :
        Continuous (fun r : ℝ≥0 ↦ W r - θ * (min r t₀ : ℝ≥0)) :=
      hW.sub (continuous_const.mul
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
    rw [dyadicZ_eq_discountBase_of_continuous p hcont_s s]
    dsimp only [Z₀]
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_inv (a b : ℝ) : (Real.exp (-a * b))⁻¹ = Real.exp (a * b) := by
    rw [← Real.exp_neg]; congr 1; ring
  have hC0_eq (θ : ℝ) :
      badPathC0 p t₀ (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) =
        ∫ s in Ioc 0 t₀, Real.exp ((p.vol * θ) * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume := by
    dsimp only [badPathC0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hZ_shift θ s, min_eq_left hs.2, mul_inv, hexp_inv, mul_comm]
  let C₁ : ℝ := (∫⁻ s in Ioi t₀, ENNReal.ofReal ((Z₀ s)⁻¹) ∂nnvolume).toReal
  have hC1_eq (θ : ℝ) :
      badPathC1 p t₀ (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) =
        Real.exp ((p.vol * θ) * (t₀ : ℝ)) * C₁ := by
    dsimp only [badPathC1, C₁]
    have hcongr : (∫⁻ s in Ioi t₀, ENNReal.ofReal
        ((dyadicZ p (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) s)⁻¹) ∂nnvolume) =
        ENNReal.ofReal (Real.exp ((p.vol * θ) * (t₀ : ℝ))) *
          ∫⁻ s in Ioi t₀, ENNReal.ofReal ((Z₀ s)⁻¹) ∂nnvolume := by
      have hm_inv : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal ((Z₀ s)⁻¹)) :=
        ENNReal.measurable_ofReal.comp (hZ₀_cont.measurable.inv)
      rw [← lintegral_const_mul _ hm_inv]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : t₀ < s) ↦ ?_
      rw [hZ_shift θ s, min_eq_right hs.le, mul_inv, hexp_inv,
        mul_comm (Z₀ s)⁻¹, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [hcongr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  let J₀ : ℝ≥0∞ := ∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
    ENNReal.ofReal ((Z₀ q.1)⁻¹ * max q.2 0) ∂μ
  have hJ_eq (θ : ℝ) (hno : μ (Iic t₀ ×ˢ (univ : Set ℝ)) = 0) :
      badPathJAll p (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) μ =
        ENNReal.ofReal (Real.exp ((p.vol * θ) * (t₀ : ℝ))) * J₀ := by
    dsimp only [badPathJAll, J₀]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    let B : Set (ℝ≥0 × ℝ) := Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ)
    have hm_integrand : Measurable (fun q : ℝ≥0 × ℝ ↦
        ENNReal.ofReal ((Z₀ q.1)⁻¹ * max q.2 0)) :=
      ENNReal.measurable_ofReal.comp
        (((hZ₀_cont.measurable.comp measurable_fst).inv).mul
          (measurable_snd.max measurable_const))
    rw [← lintegral_const_mul _ hm_integrand]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    have hae : ∀ᵐ q : ℝ≥0 × ℝ ∂μ, t₀ < q.1 := by
      rw [ae_iff, show {q : ℝ≥0 × ℝ | ¬ t₀ < q.1} = Iic t₀ ×ˢ (univ : Set ℝ) by
        ext q; simp]
      exact hno
    refine hae.mono fun q (hq : t₀ < q.1) ↦ ?_
    dsimp only
    rw [hZ_shift θ q.1, min_eq_right hq.le, mul_inv, hexp_inv,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  have hrel (θ : ℝ) (hb : BadPath p u t₀
      (fun q : ℚ≥0 ↦ W (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) μ) :
      Real.exp (-(p.vol * θ) * (t₀ : ℝ)) *
        (u - p.c * ∫ s in Ioc 0 t₀, Real.exp ((p.vol * θ) * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) =
        p.c * C₁ - J₀.toReal := by
    obtain ⟨hno, _, _, _, heq⟩ := hb
    rw [hC0_eq θ, hC1_eq θ, hJ_eq θ hno, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at heq
    have hexp_mul : Real.exp (-(p.vol * θ) * (t₀ : ℝ)) *
        Real.exp ((p.vol * θ) * (t₀ : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul := congrArg (fun x ↦ Real.exp (-(p.vol * θ) * (t₀ : ℝ)) * x) heq
    simp only [mul_zero] at hmul
    calc Real.exp (-(p.vol * θ) * (t₀ : ℝ)) *
          (u - p.c * ∫ s in Ioc 0 t₀, Real.exp ((p.vol * θ) * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume)
        = Real.exp (-(p.vol * θ) * (t₀ : ℝ)) *
            (u - p.c * ((∫ s in Ioc 0 t₀, Real.exp ((p.vol * θ) * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) +
              Real.exp ((p.vol * θ) * (t₀ : ℝ)) * C₁) +
              Real.exp ((p.vol * θ) * (t₀ : ℝ)) * J₀.toReal) +
            (Real.exp (-(p.vol * θ) * (t₀ : ℝ)) * Real.exp ((p.vol * θ) * (t₀ : ℝ))) *
              (p.c * C₁ - J₀.toReal) := by ring
      _ = p.c * C₁ - J₀.toReal := by rw [hmul, hexp_mul]; ring
  let f : ℝ → ℝ := fun β ↦ Real.exp (-β * (t₀ : ℝ)) *
    (u - p.c * ∫ s in Ioc 0 t₀, Real.exp (β * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume)
  have hf_eq : f (p.vol * θ₁) = f (p.vol * θ₂) := (hrel θ₁ hb₁).trans (hrel θ₂ hb₂).symm
  have hvol_ne : p.vol ≠ 0 := by rw [AnnuityParams.vol_def]; exact hp.vol_ne_zero
  have hβ_ne : p.vol * θ₁ ≠ p.vol * θ₂ := fun h ↦ hne (mul_left_cancel₀ hvol_ne h)
  have hstrict_anti {β₁ β₂ : ℝ} (hβ : β₁ < β₂)
      (hpos₂ : 0 < u - p.c * ∫ s in Ioc 0 t₀, Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) :
      f β₂ < f β₁ := by
    have hint1 : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (β₁ * (s : ℝ)) * (Z₀ s)⁻¹)
        (Ioc 0 t₀) nnvolume :=
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (hZ₀_cont.inv₀ fun s ↦ (hZ₀_pos s).ne')).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹)
        (Ioc 0 t₀) nnvolume :=
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (hZ₀_cont.inv₀ fun s ↦ (hZ₀_pos s).ne')).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_lt : (∫ s in Ioc 0 t₀, Real.exp (β₁ * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) <
        ∫ s in Ioc 0 t₀, Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume := by
      have hdiff_pos : 0 < ∫ s in Ioc 0 t₀,
          (Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹ - Real.exp (β₁ * (s : ℝ)) * (Z₀ s)⁻¹) ∂nnvolume := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ sub_nonneg.mpr
            (mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ.le s.coe_nonneg))
              (inv_nonneg.mpr (hZ₀_pos s).le))))
          (hint2.sub hint1)]
        have hsub : Ioc (0 : ℝ≥0) t₀ ⊆
            Function.support (fun s : ℝ≥0 ↦ Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹ -
              Real.exp (β₁ * (s : ℝ)) * (Z₀ s)⁻¹) ∩ Ioc 0 t₀ := by
          intro s hs
          refine ⟨ne_of_gt (sub_pos.mpr (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
            (mul_lt_mul_of_pos_right hβ (NNReal.coe_pos.mpr hs.1)))
            (inv_pos.mpr (hZ₀_pos s)))), hs⟩
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [nnvolume_Ioc, tsub_zero, ENNReal.coe_pos]; exact ht₀
      rw [integral_sub hint2 hint1] at hdiff_pos
      linarith
    have hbr_lt : u - p.c * (∫ s in Ioc 0 t₀, Real.exp (β₂ * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) <
        u - p.c * (∫ s in Ioc 0 t₀, Real.exp (β₁ * (s : ℝ)) * (Z₀ s)⁻¹ ∂nnvolume) := by
      linarith [mul_lt_mul_of_pos_left hint_lt hp.c_pos]
    have hexp_lt : Real.exp (-β₂ * (t₀ : ℝ)) < Real.exp (-β₁ * (t₀ : ℝ)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hβ) (NNReal.coe_pos.mpr ht₀))
    exact mul_lt_mul'' hexp_lt hbr_lt (Real.exp_pos _).le hpos₂.le
  rcases lt_or_gt_of_ne hβ_ne with hlt | hgt
  · have hpos₂ := hb₂.2.1
    rw [hC0_eq θ₂] at hpos₂
    exact (hstrict_anti hlt hpos₂).ne hf_eq.symm
  · have hpos₁ := hb₁.2.1
    rw [hC0_eq θ₁] at hpos₁
    exact (hstrict_anti hgt hpos₁).ne hf_eq

private lemma ae_not_badPath {Ω : Type*} [MeasurableSpace Ω] {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) (u : ℝ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ∀ᵐ ω ∂m.P, ¬ BadPath p u t₀ (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) (m.jumpMeasure ω) := by
  have := hν.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  have hfin_box : ∀ᵐ ω ∂m.P, ∀ n : ℕ, m.jumpMeasure ω (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞ :=
    ae_all_iff.mpr fun n ↦ hm.isPoissonRandomMeasure.ae_lt_top
      (measurableSet_Iic.prod MeasurableSet.univ) (by
        rw [Measure.prod_prod, smul_apply, smul_eq_mul, nnvolume_Iic, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  let FinBoxSet : Set (Measure (ℝ≥0 × ℝ)) :=
    {μ | ∀ n : ℕ, μ (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞}
  have hFinBoxSet : MeasurableSet FinBoxSet := by
    have heq : FinBoxSet = ⋂ n : ℕ, {μ : Measure (ℝ≥0 × ℝ) |
        μ (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞} := by ext μ; simp [FinBoxSet]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt
      (Measure.measurable_coe (measurableSet_Iic.prod MeasurableSet.univ)) measurable_const
  let E_good : Set ((ℚ≥0 → ℝ) × Measure (ℝ≥0 × ℝ)) :=
    (fun q : (ℚ≥0 → ℝ) × FinBoxMeasure ↦ (q.1, q.2.1)) ''
      ({q : (ℚ≥0 → ℝ) × FinBoxMeasure | BadPath p u t₀ q.1 q.2.1} : Set _)
  have hE_eq : E_good = {q : (ℚ≥0 → ℝ) × Measure (ℝ≥0 × ℝ) |
      q.2 ∈ FinBoxSet ∧ BadPath p u t₀ q.1 q.2} := by
    ext ⟨w, μ⟩
    simp only [E_good, FinBoxSet, mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨w', μ', hbox, hbad, heq⟩
      cases heq
      exact ⟨hbox, hbad⟩
    · rintro ⟨hbox, hbad⟩
      exact ⟨w, μ, hbox, hbad, rfl⟩
  have hE_meas : MeasurableSet E_good := by
    let φ : (ℚ≥0 → ℝ) × FinBoxMeasure → (ℚ≥0 → ℝ) × Measure (ℝ≥0 × ℝ) :=
      fun q ↦ (q.1, q.2.1)
    have hφ_emb : MeasurableEmbedding φ :=
      MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hFinBoxSet)
    exact hφ_emb.measurableSet_image.mpr (measurableSet_badPath_finBox p u t₀)
  let S : ℝ → Set Ω := fun θ ↦
    {ω | (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω - θ * (min (q : ℝ≥0) t₀ : ℝ≥0), m.jumpMeasure ω) ∈ E_good}
  have hS_meas (θ : ℝ) : MeasurableSet (S θ) := by
    have hmap_m : Measurable (fun ω ↦
        (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω - θ * (min (q : ℝ≥0) t₀ : ℝ≥0), m.jumpMeasure ω)) :=
      (measurable_pi_iff.mpr fun q : ℚ≥0 ↦ ((hm.isFilteredPreBrownian.adapted (q : ℝ≥0)).mono
        (m.ℱ.le (q : ℝ≥0)) le_rfl).sub measurable_const).prodMk
        hm.isPoissonRandomMeasure.measurable
    exact hmap_m hE_meas
  have hQ_eq (θ : ℝ) :
      (m.P.tilted (fun ω ↦ θ * m.W t₀ ω)).real (S θ) = m.P.real (S 0) := by
    let Q := m.P.tilted (fun ω ↦ θ * m.W t₀ ω)
    let Wθ : ℝ≥0 → Ω → ℝ := fun t ω ↦ m.W t ω - θ * (min t t₀ : ℝ≥0)
    have hWθ_bm : IsBrownianReal Wθ Q :=
      hm.isFilteredPreBrownian.isBrownianReal_sub_mul_min_tilted_mul_eval
        (.of_forall hm.continuous_W) θ t₀
    have hmap_W : Q.map (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) =
        m.P.map (fun ω (q : ℚ≥0) ↦ m.W (q : ℝ≥0) ω) :=
      hWθ_bm.toIsPreBrownianReal.map_ratPath_eq hm.isFilteredPreBrownian.toIsPreBrownianReal
    have hQ_dens : Q = m.P.withDensity fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω) :=
      hm.isFilteredPreBrownian.toIsPreBrownianReal.tilted_mul_eval_eq_withDensity θ t₀
    have hJ_meas : Measurable m.jumpMeasure := hm.isPoissonRandomMeasure.measurable
    have hdens_meas : Measurable (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) := by
      have heq : (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) =
          fun ω ↦ ENNReal.ofReal (Real.exp (θ * m.W t₀ ω - θ ^ 2 * (t₀ : ℝ) / 2)) := by
        ext ω; simp [exponentialMartingale_def]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul
          ((hm.isFilteredPreBrownian.adapted t₀).mono (m.ℱ.le t₀) le_rfl)).sub measurable_const))
    have hint_1 : (∫⁻ ω, ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω) ∂m.P) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hm.isFilteredPreBrownian.toIsPreBrownianReal.integrable_exponentialMartingale θ t₀)
        (.of_forall fun ω ↦ (exponentialMartingale_pos θ m.W t₀ ω).le),
        hm.isFilteredPreBrownian.toIsPreBrownianReal.integral_exponentialMartingale θ t₀,
        ENNReal.ofReal_one]
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      rw [hQ_dens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hint_1]
    have hW_meas : Measurable (fun ω (t : ℝ≥0) ↦ m.W t ω) :=
      measurable_pi_iff.mpr fun t ↦ (hm.isFilteredPreBrownian.adapted t).mono (m.ℱ.le t) le_rfl
    have hQ_J : Q.map m.jumpMeasure = m.P.map m.jumpMeasure := by
      ext U hU
      rw [Measure.map_apply hJ_meas hU, Measure.map_apply hJ_meas hU, hQ_dens,
        withDensity_apply _ (hJ_meas hU), ← lintegral_indicator (hJ_meas hU)]
      have hprod_eq : (fun ω ↦ (m.jumpMeasure ⁻¹' U).indicator
            (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) ω) =
          fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω) *
            (m.jumpMeasure ⁻¹' U).indicator (1 : Ω → ℝ≥0∞) ω := by
        ext ω; by_cases hω : ω ∈ m.jumpMeasure ⁻¹' U <;> simp [hω]
      rw [hprod_eq]
      have hd_mW : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ m.W t ω) inferInstance]
          (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) := by
        have hcomp : (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) =
            (fun g : ℝ≥0 → ℝ ↦ ENNReal.ofReal (Real.exp (θ * g t₀ - θ ^ 2 * (t₀ : ℝ) / 2))) ∘
              (fun ω t ↦ m.W t ω) := by
          ext ω; simp [exponentialMartingale_def]
        rw [hcomp]
        exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (measurable_pi_apply t₀)).sub measurable_const))).comp
          (comap_measurable _)
      have hi_mJ : Measurable[MeasurableSpace.comap m.jumpMeasure inferInstance]
          ((m.jumpMeasure ⁻¹' U).indicator (1 : Ω → ℝ≥0∞)) :=
        (measurable_const.indicator hU).comp (comap_measurable _)
      have hle_W :
          MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ m.W t ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
        MeasurableSpace.comap_le_iff_le_map.mpr hW_meas
      have hle_J : MeasurableSpace.comap m.jumpMeasure inferInstance ≤ ‹MeasurableSpace Ω› :=
        MeasurableSpace.comap_le_iff_le_map.mpr hJ_meas
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        hle_W hle_J hm.indepFun_jumpMeasure_W.symm hd_mW hi_mJ, hint_1, one_mul,
        lintegral_indicator (hJ_meas hU)]
      simp
    have hWθ_meas : Measurable (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) :=
      measurable_pi_iff.mpr fun q : ℚ≥0 ↦ ((hm.isFilteredPreBrownian.adapted (q : ℝ≥0)).mono
        (m.ℱ.le (q : ℝ≥0)) le_rfl).sub measurable_const
    have hind_Q : IndepFun (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) m.jumpMeasure Q := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro A B hA hB
      have hA_W : MeasurableSet ((fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A) := hWθ_meas hA
      have hB_J : MeasurableSet (m.jumpMeasure ⁻¹' B) := hJ_meas hB
      have hQB_eq : Q (m.jumpMeasure ⁻¹' B) = m.P (m.jumpMeasure ⁻¹' B) := by
        rw [← Measure.map_apply hJ_meas hB, hQ_J, Measure.map_apply hJ_meas hB]
      rw [hQB_eq, hQ_dens, withDensity_apply _ (hA_W.inter hB_J), withDensity_apply _ hA_W,
        ← lintegral_indicator (hA_W.inter hB_J)]
      let fA : Ω → ℝ≥0∞ := ((fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A).indicator
        (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω))
      let gB : Ω → ℝ≥0∞ := (m.jumpMeasure ⁻¹' B).indicator (1 : Ω → ℝ≥0∞)
      have hfA_mW :
          Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ m.W t ω) inferInstance] fA := by
        let G : (ℝ≥0 → ℝ) → ℝ≥0∞ :=
          ((fun (g : ℝ≥0 → ℝ) (q : ℚ≥0) ↦
              g (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) ⁻¹' A).indicator
            (fun g ↦ ENNReal.ofReal (Real.exp (θ * g t₀ - θ ^ 2 * t₀ / 2)))
        have hpre_m : MeasurableSet
            ((fun (g : ℝ≥0 → ℝ) (q : ℚ≥0) ↦ g (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) ⁻¹' A) :=
          (measurable_pi_iff.mpr fun q : ℚ≥0 ↦
            (measurable_pi_apply (q : ℝ≥0)).sub measurable_const) hA
        have hG_m : Measurable G :=
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (measurable_pi_apply t₀)).sub measurable_const))).indicator
            hpre_m
        have hcomp : fA = G ∘ (fun ω t ↦ m.W t ω) := by
          ext ω
          by_cases hω : (fun q : ℚ≥0 ↦ Wθ (q : ℝ≥0) ω) ∈ A
          · have h1 : ω ∈ (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A := hω
            have h2 : (fun t ↦ m.W t ω) ∈
                (fun (g : ℝ≥0 → ℝ) (q : ℚ≥0) ↦
                  g (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) ⁻¹' A := hω
            dsimp only [Function.comp_apply, fA, G]
            rw [indicator_of_mem h1, indicator_of_mem h2, exponentialMartingale_def]
          · have h1 : ω ∉ (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A := hω
            have h2 : (fun t ↦ m.W t ω) ∉
                (fun (g : ℝ≥0 → ℝ) (q : ℚ≥0) ↦
                  g (q : ℝ≥0) - θ * (min (q : ℝ≥0) t₀ : ℝ≥0)) ⁻¹' A := hω
            dsimp only [Function.comp_apply, fA, G]
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
        rw [hcomp]; exact hG_m.comp (comap_measurable _)
      have hgB_mJ : Measurable[MeasurableSpace.comap m.jumpMeasure inferInstance] gB :=
        (measurable_const.indicator hB).comp (comap_measurable _)
      have hfg_eq : (((fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A) ∩ (m.jumpMeasure ⁻¹' B)).indicator
          (fun ω ↦ ENNReal.ofReal (exponentialMartingale θ m.W t₀ ω)) =
          fun ω ↦ fA ω * gB ω := by
        ext ω
        by_cases h1 : ω ∈ (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω) ⁻¹' A <;>
          by_cases h2 : ω ∈ m.jumpMeasure ⁻¹' B <;> simp [fA, gB, h1, h2]
      have hle_W :
          MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ m.W t ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
        MeasurableSpace.comap_le_iff_le_map.mpr hW_meas
      have hle_J : MeasurableSpace.comap m.jumpMeasure inferInstance ≤ ‹MeasurableSpace Ω› :=
        MeasurableSpace.comap_le_iff_le_map.mpr hJ_meas
      rw [hfg_eq,
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          hle_W hle_J hm.indepFun_jumpMeasure_W.symm hfA_mW hgB_mJ,
        lintegral_indicator hA_W, lintegral_indicator hB_J]
      simp
    have hind_P : IndepFun (fun ω (q : ℚ≥0) ↦ m.W (q : ℝ≥0) ω) m.jumpMeasure m.P :=
      hm.indepFun_jumpMeasure_W.symm.comp
        (f := fun ω t ↦ m.W t ω) (g := m.jumpMeasure)
        (φ := fun g (q : ℚ≥0) ↦ g (q : ℝ≥0)) (ψ := id)
        (measurable_pi_iff.mpr fun q : ℚ≥0 ↦ measurable_pi_apply (q : ℝ≥0)) measurable_id
    have hW0_meas : Measurable (fun ω (q : ℚ≥0) ↦ m.W (q : ℝ≥0) ω) :=
      measurable_pi_iff.mpr fun q : ℚ≥0 ↦
        (hm.isFilteredPreBrownian.adapted (q : ℝ≥0)).mono (m.ℱ.le (q : ℝ≥0)) le_rfl
    have hmap_pair : Q.map (fun ω ↦ (fun q : ℚ≥0 ↦ Wθ (q : ℝ≥0) ω, m.jumpMeasure ω)) =
        m.P.map (fun ω ↦ (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω, m.jumpMeasure ω)) := by
      have : IsProbabilityMeasure (Q.map (fun ω (q : ℚ≥0) ↦ Wθ (q : ℝ≥0) ω)) :=
        ⟨by rw [Measure.map_apply hWθ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (Q.map m.jumpMeasure) :=
        ⟨by rw [Measure.map_apply hJ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (m.P.map (fun ω (q : ℚ≥0) ↦ m.W (q : ℝ≥0) ω)) :=
        ⟨by rw [Measure.map_apply hW0_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (m.P.map m.jumpMeasure) :=
        ⟨by rw [Measure.map_apply hJ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map
            hWθ_meas.aemeasurable hJ_meas.aemeasurable).mp hind_Q,
        (indepFun_iff_map_prod_eq_prod_map_map
            hW0_meas.aemeasurable hJ_meas.aemeasurable).mp hind_P,
        hmap_W, hQ_J]
    have hSθ_eq : S θ = (fun ω ↦ (fun q : ℚ≥0 ↦ Wθ (q : ℝ≥0) ω, m.jumpMeasure ω)) ⁻¹' E_good := rfl
    have hS0_eq : S 0 = (fun ω ↦ (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω, m.jumpMeasure ω)) ⁻¹' E_good := by
      ext ω; simp [S]
    change Q.real (S θ) = m.P.real (S 0)
    simp only [Measure.real_def]
    congr 1
    rw [hSθ_eq, ← Measure.map_apply (hWθ_meas.prodMk hJ_meas) hE_meas, hmap_pair,
      Measure.map_apply (hW0_meas.prodMk hJ_meas) hE_meas, hS0_eq]
  have hCS {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
      m.P.real (S 0) ^ 2 ≤ Real.exp (t₀ : ℝ) * m.P.real (S θ) := by
    let D_θ : Ω → ℝ := exponentialMartingale θ m.W t₀
    have hD_int : Integrable D_θ m.P :=
      hm.isFilteredPreBrownian.toIsPreBrownianReal.integrable_exponentialMartingale θ t₀
    have hD_sq_eq : ∀ ω, D_θ ω ^ 2 = Real.exp (θ ^ 2 * (t₀ : ℝ)) *
        exponentialMartingale (2 * θ) m.W t₀ ω := by
      intro ω
      have hrp := rpow_exponentialMartingale θ 2 m.W t₀ ω
      rw [Real.rpow_two] at hrp
      convert hrp using 2; norm_num; ring
    have hD_sq_int : Integrable (fun ω ↦ D_θ ω ^ 2) m.P := by
      simp_rw [hD_sq_eq]
      exact (hm.isFilteredPreBrownian.toIsPreBrownianReal.integrable_exponentialMartingale
        (2 * θ) t₀).const_mul _
    have hD_sq_val : (∫ ω, D_θ ω ^ 2 ∂m.P) = Real.exp (θ ^ 2 * (t₀ : ℝ)) := by
      simp_rw [hD_sq_eq]
      rw [integral_const_mul,
        hm.isFilteredPreBrownian.toIsPreBrownianReal.integral_exponentialMartingale (2 * θ) t₀,
        mul_one]
    have hQ_int : m.P.real (S 0) = ∫ ω, (S θ).indicator D_θ ω ∂m.P := by
      have hind_ofReal : (S θ).indicator (fun ω ↦ ENNReal.ofReal (D_θ ω)) =
          fun ω ↦ ENNReal.ofReal ((S θ).indicator D_θ ω) := by
        ext ω; by_cases hω : ω ∈ S θ <;> simp [hω]
      rw [← hQ_eq θ, Measure.real_def,
        hm.isFilteredPreBrownian.toIsPreBrownianReal.tilted_mul_eval_eq_withDensity θ t₀,
        withDensity_apply _ (hS_meas θ), ← lintegral_indicator (hS_meas θ),
        hind_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (hD_int.indicator (hS_meas θ))
          (.of_forall fun ω ↦ indicator_nonneg
            (fun ω' _ ↦ (exponentialMartingale_pos θ m.W t₀ ω').le) ω),
        ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ indicator_nonneg
          (fun ω' _ ↦ (exponentialMartingale_pos θ m.W t₀ ω').le) ω)]
    have hCS_raw : (∫ ω, (S θ).indicator D_θ ω ∂m.P) ^ 2 ≤
        (∫ ω, (S θ).indicator (1 : Ω → ℝ) ω ^ 2 ∂m.P) * ∫ ω, D_θ ω ^ 2 ∂m.P := by
      let f₁ : Ω → ℝ := fun ω ↦ (S θ).indicator (1 : Ω → ℝ) ω ^ 2
      let f₂ : Ω → ℝ := fun ω ↦ (S θ).indicator (1 : Ω → ℝ) ω * D_θ ω
      let f₃ : Ω → ℝ := fun ω ↦ D_θ ω ^ 2
      have h1 : Integrable f₁ m.P := by
        have heq : f₁ = (S θ).indicator (1 : Ω → ℝ) := by
          ext ω; by_cases hω : ω ∈ S θ <;> simp [f₁, hω]
        rw [heq]; exact (integrable_const (1 : ℝ)).indicator (hS_meas θ)
      have h2 : Integrable f₂ m.P := by
        have heq : f₂ = (S θ).indicator D_θ := by
          ext ω; by_cases hω : ω ∈ S θ <;> simp [f₂, hω]
        rw [heq]; exact hD_int.indicator (hS_meas θ)
      have hquad (r : ℝ) : 0 ≤ ∫ ω, (f₁ ω + (2 * r * f₂ ω + r ^ 2 * f₃ ω)) ∂m.P := by
        refine integral_nonneg fun ω ↦ ?_
        have hsq : f₁ ω + (2 * r * f₂ ω + r ^ 2 * f₃ ω) =
            ((S θ).indicator (1 : Ω → ℝ) ω + r * D_θ ω) ^ 2 := by
          dsimp only [f₁, f₂, f₃]; ring
        rw [hsq]; exact sq_nonneg _
      have hexp (r : ℝ) :
          (∫ ω, (f₁ ω + (2 * r * f₂ ω + r ^ 2 * f₃ ω)) ∂m.P) =
            (∫ ω, f₁ ω ∂m.P) + 2 * r * (∫ ω, f₂ ω ∂m.P) + r ^ 2 * (∫ ω, f₃ ω ∂m.P) := by
        have hlin1 : (∫ ω, (f₁ ω + (2 * r * f₂ ω + r ^ 2 * f₃ ω)) ∂m.P) =
            (∫ ω, f₁ ω ∂m.P) + ∫ ω, (2 * r * f₂ ω + r ^ 2 * f₃ ω) ∂m.P :=
          integral_add h1 ((h2.const_mul (2 * r)).add (hD_sq_int.const_mul (r ^ 2)))
        have hlin2 : (∫ ω, (2 * r * f₂ ω + r ^ 2 * f₃ ω) ∂m.P) =
            (∫ ω, 2 * r * f₂ ω ∂m.P) + ∫ ω, r ^ 2 * f₃ ω ∂m.P :=
          integral_add (h2.const_mul (2 * r)) (hD_sq_int.const_mul (r ^ 2))
        rw [hlin1, hlin2, integral_const_mul, integral_const_mul]
        ring
      let A : ℝ := ∫ ω, f₁ ω ∂m.P
      let B : ℝ := ∫ ω, f₂ ω ∂m.P
      let C : ℝ := ∫ ω, f₃ ω ∂m.P
      have hC_pos : 0 < C := by dsimp only [C, f₃]; rw [hD_sq_val]; exact Real.exp_pos _
      have h0 := hquad (-B / C)
      rw [hexp (-B / C)] at h0
      have hident : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hC_pos.ne']; ring
      rw [hident] at h0
      have heq_B : B = ∫ ω, (S θ).indicator D_θ ω ∂m.P := by
        dsimp only [B, f₂]; congr 1; ext ω; by_cases hω : ω ∈ S θ <;> simp [hω]
      rw [heq_B] at h0
      have hdiv : (∫ ω, (S θ).indicator D_θ ω ∂m.P) ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hC_pos).mp hdiv
    have hA_val : (∫ ω, (S θ).indicator (1 : Ω → ℝ) ω ^ 2 ∂m.P) = m.P.real (S θ) := by
      have heq : (fun ω ↦ (S θ).indicator (1 : Ω → ℝ) ω ^ 2) =
          (S θ).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ S θ <;> simp [hω]
      rw [heq, integral_indicator_const (1 : ℝ) (hS_meas θ), smul_eq_mul, mul_one]
    have hθ_sq : θ ^ 2 ≤ 1 := by nlinarith
    have hexp_le : Real.exp (θ ^ 2 * (t₀ : ℝ)) ≤ Real.exp (t₀ : ℝ) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left t₀.coe_nonneg hθ_sq)
    rw [hQ_int]
    calc (∫ ω, (S θ).indicator D_θ ω ∂m.P) ^ 2
        ≤ m.P.real (S θ) * Real.exp (θ ^ 2 * (t₀ : ℝ)) := by
          rwa [hA_val, hD_sq_val] at hCS_raw
      _ ≤ m.P.real (S θ) * Real.exp (t₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_le measureReal_nonneg
      _ = Real.exp (t₀ : ℝ) * m.P.real (S θ) := mul_comm _ _
  have hS0_zero : m.P.real (S 0) = 0 := by
    by_contra hne0
    have hpos0 : 0 < m.P.real (S 0) ^ 2 := sq_pos_of_ne_zero hne0
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (t₀ : ℝ) / m.P.real (S 0) ^ 2)
    have hN_pos : 1 ≤ N := by
      by_contra hlt; push Not at hlt
      have hN0 : N = 0 := Nat.lt_one_iff.mp hlt
      subst hN0
      have hpos_div : 0 < Real.exp (t₀ : ℝ) / m.P.real (S 0) ^ 2 :=
        div_pos (Real.exp_pos _) hpos0
      simp at hN; linarith
    let I : Finset ℕ := Finset.Icc 1 N
    let S' : ℕ → Set Ω := fun k ↦ S ((k : ℝ) / N)
    have hdisj : (I : Set ℕ).PairwiseDisjoint S' := by
      intro k₁ hk₁ k₂ hk₂ hne_k
      rw [Function.onFun, Set.disjoint_left]
      intro ω hω₁ hω₂
      have hθ_ne : ((k₁ : ℝ) / N) ≠ ((k₂ : ℝ) / N) := by
        intro hq
        have hN_ne : (N : ℝ) ≠ 0 := by positivity
        have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ hN_ne).mp hq
        exact hne_k (Nat.cast_injective hk_eq)
      have hmem₁ : (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω - ((k₁ : ℝ) / N) * (min (q : ℝ≥0) t₀ : ℝ≥0),
          m.jumpMeasure ω) ∈ E_good := hω₁
      have hmem₂ : (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω - ((k₂ : ℝ) / N) * (min (q : ℝ≥0) t₀ : ℝ≥0),
          m.jumpMeasure ω) ∈ E_good := hω₂
      rw [hE_eq] at hmem₁ hmem₂
      exact badPath_disjoint_of_ne hp u ht₀ (hm.continuous_W ω) hθ_ne hmem₁.2 hmem₂.2
    have hsum_le : (∑ k ∈ I, m.P.real (S' k)) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj (fun k _ ↦ hS_meas _)]
      exact measureReal_le_one
    have hN_bound : (N : ℝ) * m.P.real (S 0) ^ 2 ≤ Real.exp (t₀ : ℝ) := by
      have hsum_cs : (∑ k ∈ I, m.P.real (S 0) ^ 2) ≤
          Real.exp (t₀ : ℝ) * ∑ k ∈ I, m.P.real (S' k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact hCS (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hk.2))
      have hcard : (I.card : ℝ) = (N : ℝ) := by simp [I]
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_cs
      exact hsum_cs.trans (mul_le_of_le_one_right (Real.exp_pos _).le hsum_le)
    have hlt_N : Real.exp (t₀ : ℝ) < (N : ℝ) * m.P.real (S 0) ^ 2 :=
      (div_lt_iff₀ hpos0).mp hN
    linarith
  have hS0_null : m.P (S 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top m.P (S 0))).mp hS0_zero
  filter_upwards [hfin_box, compl_mem_ae_iff.mpr hS0_null] with ω hbox hnot_S0 hbad
  apply hnot_S0
  have hmem : (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω, m.jumpMeasure ω) ∈ E_good := by
    rw [hE_eq]; exact ⟨hbox, hbad⟩
  simpa [S] using hmem

private lemma ae_not_ruinTime_top_and_limit_zero {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (u : ℝ) :
    ∀ᵐ ω ∂m.P, ¬ (ruinTime p m.W m.jumpMeasure u ω = ⊤ ∧
      (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) < ∞ ∧
      (∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
        ENNReal.ofReal ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω)) < ∞ ∧
      u - p.c *
          (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume).toReal +
        (∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal
            ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω)).toReal = 0) := by
  have := hν.isProbabilityMeasure
  have hsf_lam : SigmaFinite (ENNReal.ofReal p.lam • nnvolume) :=
    ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
      rw [smul_apply, smul_eq_mul, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top, by
      ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, by exact_mod_cast hn⟩⟩⟩⟩
  let t_seq : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (1 / ((k : ℝ) + 1))
  have ht_pos (k : ℕ) : 0 < t_seq k := Real.toNNReal_pos.mpr (by positivity)
  filter_upwards [ae_forall_jumpTime_pos_lt_top hp hν hm,
    (hm.isPoissonRandomMeasure).ae_isIntegerValued,
    ae_all_iff.mpr fun k ↦ ae_not_badPath hp hν hm u (ht_pos k)] with ω hT hint hnot_bad
  rintro ⟨hτ_top, hC_fin, hJ_fin, hlim0⟩
  obtain ⟨hT0_pos, hT0_lt⟩ := hT 0
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (jumpTime m.jumpMeasure 0 ω).toReal)
  have hT0_real_pos : 0 < (jumpTime m.jumpMeasure 0 ω).toReal :=
    ENNReal.toReal_pos hT0_pos.ne' hT0_lt.ne
  have htk_lt : (t_seq k : ℝ≥0∞) < jumpTime m.jumpMeasure 0 ω := by
    rw [← ENNReal.coe_toNNReal hT0_lt.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    have h1 : (t_seq k : ℝ) = 1 / ((k : ℝ) + 1) := Real.coe_toNNReal _ (by positivity)
    have h2 : ((jumpTime m.jumpMeasure 0 ω).toNNReal : ℝ) =
        (jumpTime m.jumpMeasure 0 ω).toReal := rfl
    rw [h1, h2]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have hk' := (div_lt_iff₀ hT0_real_pos).mp hk
    linarith
  have hfst_zero : ((m.jumpMeasure ω).map Prod.fst) (Iic (t_seq k)) = 0 := by
    by_contra hne
    exact htk_lt.not_ge (((m.jumpMeasure ω).map Prod.fst).occurrenceTime_le_of_le
      (by simpa using (hint.map (f := Prod.fst)).one_le_apply hne))
  have hno_jump : m.jumpMeasure ω (Iic (t_seq k) ×ˢ (univ : Set ℝ)) = 0 := by
    rwa [Measure.map_apply measurable_fst measurableSet_Iic,
      show Prod.fst ⁻¹' Iic (t_seq k) = Iic (t_seq k) ×ˢ (univ : Set ℝ) by ext q; simp] at hfst_zero
  have hX_pos : 0 < reserveProcess p m.W m.jumpMeasure u (t_seq k) ω := by
    by_contra hle; push Not at hle
    have hhit : ruinTime p m.W m.jumpMeasure u ω ≤ (t_seq k : ℝ≥0∞) :=
      hittingAfter_le_of_mem bot_le hle
    rw [hτ_top] at hhit
    exact (WithTop.coe_lt_top (t_seq k)).not_ge hhit
  have hno_Ioc : m.jumpMeasure ω (Ioc 0 (t_seq k) ×ˢ (univ : Set ℝ)) = 0 :=
    measure_mono_null (prod_mono Ioc_subset_Iic_self Subset.rfl) hno_jump
  rw [reserveProcess_eq_reserveHat_of_no_jump_zero p m.W m.jumpMeasure u hno_Ioc,
    reserveHat_apply] at hX_pos
  have hC0_pos : 0 < u - p.c * ∫ s in Ioc 0 (t_seq k), (discountBase p m.W s ω)⁻¹ ∂nnvolume :=
    pos_of_mul_pos_right hX_pos (discountBase_nonneg p m.W (t_seq k) ω)
  have hZ_eq (s : ℝ≥0) : dyadicZ p (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) s = discountBase p m.W s ω := by
    rw [dyadicZ_eq_discountBase_of_continuous p (hm.continuous_W ω) s, discountBase_apply]
  have hC0_eq : badPathC0 p (t_seq k) (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) =
      ∫ s in Ioc 0 (t_seq k), (discountBase p m.W s ω)⁻¹ ∂nnvolume := by
    dsimp only [badPathC0]; simp_rw [hZ_eq]
  have hCAll_eq : badPathCAll p (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume := by
    dsimp only [badPathCAll]; simp_rw [hZ_eq]
  have hJAll_eq : badPathJAll p (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) (m.jumpMeasure ω) =
      ∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
        ENNReal.ofReal ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω) := by
    dsimp only [badPathJAll]; simp_rw [hZ_eq]
  have hC_split :
      (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume).toReal =
      (∫ s in Ioc 0 (t_seq k), (discountBase p m.W s ω)⁻¹ ∂nnvolume) +
        badPathC1 p (t_seq k) (fun q : ℚ≥0 ↦ m.W (q : ℝ≥0) ω) := by
    have hunion : Ioi (0 : ℝ≥0) = Ioc 0 (t_seq k) ∪ Ioi (t_seq k) :=
      (Ioc_union_Ioi_eq_Ioi (zero_le : (0 : ℝ≥0) ≤ t_seq k)).symm
    have hadd_lint :
        (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) =
        (∫⁻ s in Ioc 0 (t_seq k), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) +
          (∫⁻ s in Ioi (t_seq k), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) := by
      rw [hunion]
      exact lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same
    have hofReal_0 : ENNReal.ofReal (∫ s in Ioc 0 (t_seq k), (discountBase p m.W s ω)⁻¹ ∂nnvolume) =
        ∫⁻ s in Ioc 0 (t_seq k), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume :=
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_inv_discountBase p (hm.continuous_W ω) (t_seq k))
        (.of_forall fun s ↦ inv_nonneg.mpr (discountBase_nonneg p m.W s ω))
    have hfin1 :
        (∫⁻ s in Ioc 0 (t_seq k), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) ≠ ∞ := by
      rw [← hofReal_0]; exact ENNReal.ofReal_ne_top
    have hfin2 :
        (∫⁻ s in Ioi (t_seq k), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi zero_le)) hC_fin)
    rw [hadd_lint, ENNReal.toReal_add hfin1 hfin2, ← hofReal_0,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        inv_nonneg.mpr (discountBase_nonneg p m.W s ω))]
    dsimp only [badPathC1]; simp_rw [hZ_eq]
  refine hnot_bad k ⟨hno_jump, ?_, ?_, ?_, ?_⟩
  · rwa [hC0_eq]
  · rwa [hCAll_eq]
  · rwa [hJAll_eq]
  · rw [hC0_eq, hJAll_eq, ← hC_split]; exact hlim0

private lemma finite_measure_eq_finset_dirac {μ : Measure (ℝ≥0 × ℝ)}
    (hμ_fin : μ univ < ∞) (hμ_iv : μ.IsIntegerValued) :
    ∃ (m_cnt : ℕ) (e : ℕ → Option (ℝ≥0 × ℝ)),
      (∀ i, e i = none ↔ μ univ ≤ i) ∧
      μ = ∑ i ∈ Finset.range m_cnt, (e i).elim 0 Measure.dirac := by
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  obtain ⟨m_cnt, hm_cnt⟩ := hμ_iv.exists_eq_natCast MeasurableSet.univ hμ_fin
  obtain ⟨e, _, he_none, he_sum⟩ :=
    (measurable_const : Measurable (fun _ : Unit ↦ μ)).exists_finite_occurrence_enumeration
      (fun _ ↦ ⟨hμ_fin⟩) (fun _ ↦ hμ_iv)
  refine ⟨m_cnt, e (), he_none (), ?_⟩
  rw [he_sum ()]; ext S hS
  rw [Measure.sum_apply _ hS, tsum_eq_sum (s := Finset.range m_cnt)]
  · clear hS
    induction Finset.range m_cnt using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  · intro i hi
    have hle_i : (m_cnt : ℝ≥0∞) ≤ (i : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    simp [(he_none () i).mpr (hm_cnt.trans_le hle_i)]

/-- Almost-sure convergence of $G(X^u_{T \wedge \tau^u})$ to $\mathbf{1}_{\{\tau^u = \infty\}}$ as
$T \to \infty$ for any initial reserve $u \in \mathbb{R}$ when $\gamma > 1$. -/
theorem ae_tendsto_survivalCandidate_reserveProcess {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    ∀ᵐ ω ∂m.P, Tendsto (fun T : ℝ≥0 ↦ survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω))
      atTop (𝓝 (if ruinTime p m.W m.jumpMeasure u ω = ⊤ then 1 else 0)) := by
  have := hν.isProbabilityMeasure
  have hsf_lam : SigmaFinite (ENNReal.ofReal p.lam • nnvolume) :=
    ⟨⟨⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
      rw [smul_apply, smul_eq_mul, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top, by
      ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, by exact_mod_cast hn⟩⟩⟩⟩
  have hnonneg_marks : ∀ᵐ ω ∂m.P, m.jumpMeasure ω ((univ : Set ℝ≥0) ×ˢ Iio 0) = 0 := by
    let A : Set (ℝ≥0 × ℝ) := (univ : Set ℝ≥0) ×ˢ Iio 0
    have hA : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Iio
    have hΛ : ((ENNReal.ofReal p.lam • nnvolume).prod ν) A = 0 := by
      rw [Measure.prod_prod, measure_mono_null (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0)
        hν.measure_Iic_zero, mul_zero]
    have hlaw := (hm.isPoissonRandomMeasure).hasLaw hA (by rw [hΛ]; exact ENNReal.zero_lt_top)
    rw [hΛ] at hlaw
    have hzero : m.P {ω | m.jumpMeasure ω A ≠ 0} = 0 := by
      have hmeas : Measurable (fun ω ↦ m.jumpMeasure ω A) :=
        (Measure.measurable_coe hA).comp hm.isPoissonRandomMeasure.measurable
      have hpre : {ω | m.jumpMeasure ω A ≠ 0} = (fun ω ↦ m.jumpMeasure ω A) ⁻¹' {0}ᶜ := rfl
      rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ≥0∞)).compl,
        hlaw.map_eq]
      simp
    exact ae_iff.mpr hzero
  have hfin_box : ∀ᵐ ω ∂m.P, ∀ n : ℕ, m.jumpMeasure ω (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞ :=
    ae_all_iff.mpr fun n ↦ hm.isPoissonRandomMeasure.ae_lt_top
      (measurableSet_Iic.prod MeasurableSet.univ) (by
        rw [Measure.prod_prod, smul_apply, smul_eq_mul, nnvolume_Iic, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hfin_int_on_box : ∀ (ω : Ω), (m.jumpMeasure ω).IsIntegerValued →
      (∀ n : ℕ, m.jumpMeasure ω (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ)) < ∞) →
      ∀ (T : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ),
        IntegrableOn f (Ioc 0 T ×ˢ (univ : Set ℝ)) (m.jumpMeasure ω) := by
    intro ω hint_ω hbox_ω T f
    let k : ℕ := ⌈(T : ℝ)⌉₊
    have hTk : T ≤ (k : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil (T : ℝ)
    let μ_T : Measure (ℝ≥0 × ℝ) := (m.jumpMeasure ω).restrict (Ioc 0 T ×ˢ (univ : Set ℝ))
    have hμ_T_fin : μ_T univ < ∞ := by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (prod_mono
        (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hTk)) Subset.rfl)) (hbox_ω k)
    obtain ⟨m_cnt, e, _, hμ_eq⟩ := finite_measure_eq_finset_dirac hμ_T_fin hint_ω.restrict
    change Integrable f μ_T
    rw [hμ_eq]
    induction Finset.range m_cnt using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hterm : Integrable f ((e a).elim 0 Measure.dirac) := by
        cases e a with
        | none => exact integrable_zero_measure
        | some q =>
          dsimp only [Option.elim_some]
          refine ⟨aestronglyMeasurable_const.congr (ae_eq_dirac f).symm, ?_⟩
          rw [hasFiniteIntegral_iff_norm, lintegral_dirac]; exact ENNReal.coe_lt_top
      exact hterm.add_measure ih
  filter_upwards [discountBase_ae_tendsto_atTop hp hm hγ,
    (hm.isPoissonRandomMeasure).ae_isIntegerValued,
    hnonneg_marks, hfin_box,
    ae_not_ruinTime_top_and_limit_zero hp hν hm u] with
    ω ⟨hZ_top, hZ_inv_int⟩ hint hnonneg hbox hnot_lim0
  by_cases hτ : ruinTime p m.W m.jumpMeasure u ω = ⊤
  · rw [ite_eq_left hτ]
    have hstop_eq (T : ℝ≥0) :
        stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω = reserveProcess p m.W m.jumpMeasure u T ω :=
      stoppedProcess_eq_of_le (hτ ▸ le_top)
    simp_rw [hstop_eq]
    refine (tendsto_survivalCandidate_atTop hp hν hγ hu₀).comp ?_
    let C : ℝ≥0 → ℝ := fun T ↦ ∫ s in Ioc 0 T, (discountBase p m.W s ω)⁻¹ ∂nnvolume
    let J : ℝ≥0 → ℝ := fun T ↦
      ∫ q in (Ioc 0 T ×ˢ (univ : Set ℝ)), (discountBase p m.W q.1 ω)⁻¹ * q.2 ∂(m.jumpMeasure ω)
    have hJ_nonneg_ae : ∀ᵐ q : ℝ≥0 × ℝ ∂(m.jumpMeasure ω),
        0 ≤ (discountBase p m.W q.1 ω)⁻¹ * q.2 := by
      have hae : ∀ᵐ q : ℝ≥0 × ℝ ∂(m.jumpMeasure ω), 0 ≤ q.2 := by
        rw [ae_iff, show {q : ℝ≥0 × ℝ | ¬ 0 ≤ q.2} = (univ : Set ℝ≥0) ×ˢ Iio (0 : ℝ) by ext q; simp]
        exact hnonneg
      exact hae.mono fun q hq ↦ mul_nonneg (inv_nonneg.mpr (discountBase_nonneg p m.W q.1 ω)) hq
    have hJ_eq_max (T : ℝ≥0) : J T =
        ∫ q in (Ioc 0 T ×ˢ (univ : Set ℝ)),
          (discountBase p m.W q.1 ω)⁻¹ * max q.2 0 ∂(m.jumpMeasure ω) := by
      refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ) ?_
      have hae : ∀ᵐ q : ℝ≥0 × ℝ ∂(m.jumpMeasure ω), 0 ≤ q.2 := by
        rw [ae_iff, show {q : ℝ≥0 × ℝ | ¬ 0 ≤ q.2} = (univ : Set ℝ≥0) ×ˢ Iio (0 : ℝ) by ext q; simp]
        exact hnonneg
      exact hae.mono fun q hq _ ↦ by rw [max_eq_left hq]
    have hJ_mono : Monotone J := by
      intro T₁ T₂ hT
      exact setIntegral_mono_set
        (hfin_int_on_box ω hint hbox T₂ _)
        (ae_restrict_of_ae hJ_nonneg_ae)
        (Eventually.of_forall fun _ h ↦ prod_mono (Ioc_subset_Ioc_right hT) Subset.rfl h)
    have hC_mono : Monotone C := fun T₁ T₂ hT ↦
      setIntegral_mono_set
        (integrableOn_inv_discountBase p (hm.continuous_W ω) T₂)
        (.of_forall fun s ↦ inv_nonneg.mpr (discountBase_nonneg p m.W s ω))
        (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right hT h)
    let C_inf_enn : ℝ≥0∞ :=
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal ((discountBase p m.W s ω)⁻¹) ∂nnvolume
    have hC_inf_lt : C_inf_enn < ∞ := by
      have hfin : (∫⁻ s in Ioi (0 : ℝ≥0), ‖(discountBase p m.W s ω)⁻¹‖ₑ ∂nnvolume) < ∞ :=
        hZ_inv_int.2
      have heq : C_inf_enn = ∫⁻ s in Ioi (0 : ℝ≥0), ‖(discountBase p m.W s ω)⁻¹‖ₑ ∂nnvolume := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (inv_nonneg.mpr (discountBase_nonneg p m.W s ω))]
      rwa [heq]
    let C_inf : ℝ := C_inf_enn.toReal
    have hC_le_inf (T : ℝ≥0) : C T ≤ C_inf := by
      have h1 : ENNReal.ofReal (C T) ≤ C_inf_enn := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (integrableOn_inv_discountBase p (hm.continuous_W ω) T)
          (.of_forall fun s ↦ inv_nonneg.mpr (discountBase_nonneg p m.W s ω))]
        exact lintegral_mono_set Ioc_subset_Ioi_self
      have h2 := ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hC_inf_lt.ne |>.mpr h1
      rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
        inv_nonneg.mpr (discountBase_nonneg p m.W s ω))] at h2
    let J_inf_enn : ℝ≥0∞ := ∑' n : ℕ, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
      ENNReal.ofReal ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω)
    have hJ_nat_eq (K : ℕ) : ENNReal.ofReal (J (K : ℝ≥0)) =
        ∑ n ∈ Finset.range K, ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
          ENNReal.ofReal ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω) := by
      rw [hJ_eq_max (K : ℝ≥0), ofReal_integral_eq_lintegral_ofReal
        (hfin_int_on_box ω hint hbox (K : ℝ≥0) _)
        (.of_forall fun q ↦ mul_nonneg (inv_nonneg.mpr (discountBase_nonneg p m.W q.1 ω))
          (le_max_right _ _))]
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hunion : Ioc (0 : ℝ≥0) ((K + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ) =
            (Ioc (0 : ℝ≥0) (K : ℝ≥0) ×ˢ (univ : Set ℝ)) ∪
              (Ioc (K : ℝ≥0) ((K + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ)) := by
          rw [← union_prod, @Ioc_union_Ioc_eq_Ioc ℝ≥0 _ 0 (K : ℝ≥0) ((K + 1 : ℕ) : ℝ≥0)
            zero_le (Nat.cast_le.mpr (Nat.le_succ K))]
        rw [hunion]
        exact lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ)
          (Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
    have hA_pos (T : ℝ≥0) : 0 < u - p.c * C T + J T := by
      by_contra hle; push Not at hle
      have hX_le : reserveProcess p m.W m.jumpMeasure u T ω ≤ 0 := by
        rw [reserveProcess_apply]
        exact mul_nonpos_of_nonneg_of_nonpos (discountBase_nonneg p m.W T ω) hle
      have hhit : ruinTime p m.W m.jumpMeasure u ω ≤ (T : ℝ≥0∞) :=
        hittingAfter_le_of_mem bot_le hX_le
      rw [hτ] at hhit
      exact (WithTop.coe_lt_top T).not_ge hhit
    have hA_lim_top : Tendsto (fun T : ℝ≥0 ↦ u - p.c * C T + J T) atTop atTop ∨
        ∃ L > 0, Tendsto (fun T : ℝ≥0 ↦ u - p.c * C T + J T) atTop (𝓝 L) := by
      by_cases hJ_top : J_inf_enn = ∞
      · left
        rw [tendsto_atTop]
        intro B
        let M : ℝ := max (B + p.c * C_inf - u + 1) 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hsum_top : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K,
            ∫⁻ q in Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
              ENNReal.ofReal ((discountBase p m.W q.1 ω)⁻¹ * max q.2 0) ∂(m.jumpMeasure ω))
            atTop (𝓝 ∞) := by
          rw [← hJ_top]; exact ENNReal.tendsto_nat_tsum _
        obtain ⟨K, hK⟩ := (ENNReal.tendsto_nhds_top_iff_nnreal.mp hsum_top) (Real.toNNReal M)
          |>.exists
        rw [← hJ_nat_eq K, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hM_pos.le,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM_pos.le] at hK
        rw [eventually_atTop]
        refine ⟨(K : ℝ≥0), fun T hT ↦ ?_⟩
        have hJT : M < J T := hK.trans_le (hJ_mono hT)
        have hCT : C T ≤ C_inf := hC_le_inf T
        have hpc : p.c * C T ≤ p.c * C_inf := mul_le_mul_of_nonneg_left hCT hp.c_pos.le
        have hM1 : B + p.c * C_inf - u + 1 ≤ M := le_max_left _ _
        linarith
      · right
        have hJ_fin : J_inf_enn < ∞ := lt_top_iff_ne_top.mpr hJ_top
        have hJ_le_inf (T : ℝ≥0) : J T ≤ J_inf_enn.toReal := by
          let K : ℕ := ⌈(T : ℝ)⌉₊
          have hTK : T ≤ (K : ℝ≥0) := by
            rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil (T : ℝ)
          have h1 : ENNReal.ofReal (J (K : ℝ≥0)) ≤ J_inf_enn := by
            rw [hJ_nat_eq K]
            exact sum_le_tsum (Finset.range K)
          have h2 := ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hJ_fin.ne |>.mpr h1
          rw [ENNReal.toReal_ofReal (setIntegral_nonneg_ae
            (measurableSet_Ioc.prod MeasurableSet.univ)
            (hJ_nonneg_ae.mono fun q hq _ ↦ hq))] at h2
          exact (hJ_mono hTK).trans h2
        have hC_lim : Tendsto C atTop (𝓝 C_inf) := by
          have hbdd : BddAbove (range C) := ⟨C_inf, by rintro _ ⟨T, rfl⟩; exact hC_le_inf T⟩
          have hsup := tendsto_atTop_ciSup hC_mono hbdd
          have hnat : Tendsto (fun K : ℕ ↦ C (K : ℝ≥0)) atTop (𝓝 C_inf) := by
            have henn : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (C (K : ℝ≥0))) atTop (𝓝 C_inf_enn) := by
              have h_eq (K : ℕ) : ENNReal.ofReal (C (K : ℝ≥0)) =
                  ∫⁻ s in Ioi (0 : ℝ≥0), (Ioc (0 : ℝ≥0) (K : ℝ≥0)).indicator
                    (fun r ↦ ENNReal.ofReal ((discountBase p m.W r ω)⁻¹)) s ∂nnvolume := by
                rw [lintegral_indicator measurableSet_Ioc,
                  Measure.restrict_restrict measurableSet_Ioc,
                  inter_eq_left.mpr Ioc_subset_Ioi_self,
                  ofReal_integral_eq_lintegral_ofReal
                    (integrableOn_inv_discountBase p (hm.continuous_W ω) (K : ℝ≥0))
                    (.of_forall fun s ↦ inv_nonneg.mpr (discountBase_nonneg p m.W s ω))]
              simp_rw [h_eq]
              refine tendsto_lintegral_filter_of_dominated_convergence
                (fun r ↦ ENNReal.ofReal ((discountBase p m.W r ω)⁻¹))
                (.of_forall fun K ↦ (ENNReal.measurable_ofReal.comp
                  ((continuous_discountBase p (hm.continuous_W ω)).inv₀
                    (discountBase_ne_zero p m.W · ω)).measurable).indicator
                  measurableSet_Ioc)
                (.of_forall fun K ↦ .of_forall fun r ↦ by
                  by_cases hr : r ∈ Ioc (0 : ℝ≥0) (K : ℝ≥0) <;> simp [hr])
                hC_inf_lt.ne
                (by
                  rw [ae_restrict_iff' measurableSet_Ioi]
                  refine .of_forall fun r (hr : r ∈ Ioi (0 : ℝ≥0)) ↦ ?_
                  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (r : ℝ)
                  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩)
                  dsimp only
                  have hmem_K : r ∈ Ioc (0 : ℝ≥0) (K : ℝ≥0) := ⟨hr, by
                    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
                    exact hK₀.trans (Nat.cast_le.mpr hK)⟩
                  rw [indicator_of_mem hmem_K])
            have htoR := (ENNReal.continuousAt_toReal hC_inf_lt.ne).tendsto.comp henn
            refine htoR.congr fun K ↦ ?_
            dsimp only [Function.comp_apply]
            exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
              inv_nonneg.mpr (discountBase_nonneg p m.W s ω))
          have hsub : Tendsto (fun K : ℕ ↦ C (K : ℝ≥0)) atTop (𝓝 (⨆ T, C T)) :=
            hsup.comp tendsto_natCast_atTop_atTop
          rw [tendsto_nhds_unique hsub hnat] at hsup
          exact hsup
        have hJ_lim : Tendsto J atTop (𝓝 J_inf_enn.toReal) := by
          have hbdd : BddAbove (range J) :=
            ⟨J_inf_enn.toReal, by rintro _ ⟨T, rfl⟩; exact hJ_le_inf T⟩
          have hsup := tendsto_atTop_ciSup hJ_mono hbdd
          have hnat : Tendsto (fun K : ℕ ↦ J (K : ℝ≥0)) atTop (𝓝 J_inf_enn.toReal) := by
            have henn : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (J (K : ℝ≥0))) atTop (𝓝 J_inf_enn) := by
              simp_rw [hJ_nat_eq]; exact ENNReal.tendsto_nat_tsum _
            have htoR := (ENNReal.continuousAt_toReal hJ_fin.ne).tendsto.comp henn
            refine htoR.congr fun K ↦ ?_
            dsimp only [Function.comp_apply]
            exact ENNReal.toReal_ofReal (setIntegral_nonneg_ae
              (measurableSet_Ioc.prod MeasurableSet.univ)
              (hJ_nonneg_ae.mono fun q hq _ ↦ hq))
          have hsub : Tendsto (fun K : ℕ ↦ J (K : ℝ≥0)) atTop (𝓝 (⨆ T, J T)) :=
            hsup.comp tendsto_natCast_atTop_atTop
          rw [tendsto_nhds_unique hsub hnat] at hsup
          exact hsup
        let L : ℝ := u - p.c * C_inf + J_inf_enn.toReal
        have hL_lim : Tendsto (fun T : ℝ≥0 ↦ u - p.c * C T + J T) atTop (𝓝 L) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul hC_lim)).add hJ_lim
        have hL_nonneg : 0 ≤ L :=
          ge_of_tendsto' hL_lim fun T ↦ (hA_pos T).le
        have hL_ne : L ≠ 0 := fun h0 ↦ hnot_lim0 ⟨hτ, hC_inf_lt, hJ_fin, h0⟩
        exact ⟨L, lt_of_le_of_ne hL_nonneg hL_ne.symm, hL_lim⟩
    have heq_prod : (fun T : ℝ≥0 ↦ reserveProcess p m.W m.jumpMeasure u T ω) =
        fun T : ℝ≥0 ↦ discountBase p m.W T ω * (u - p.c * C T + J T) := by
      ext T; simp [reserveProcess_apply, C, J]
    rw [heq_prod]
    rcases hA_lim_top with htop | ⟨L, hL_pos, hL_lim⟩
    · exact Filter.Tendsto.atTop_mul_atTop₀ hZ_top htop
    · rw [tendsto_atTop]
      intro B
      have hev_g : ∀ᶠ T : ℝ≥0 in atTop, L / 2 ≤ u - p.c * C T + J T :=
        hL_lim.eventually (Ici_mem_nhds (half_lt_self hL_pos))
      have hev_f : ∀ᶠ T : ℝ≥0 in atTop, max B 0 / (L / 2) ≤ discountBase p m.W T ω :=
        tendsto_atTop.mp hZ_top (max B 0 / (L / 2))
      filter_upwards [hev_f, hev_g] with T hfT hgT
      have hhalf_pos : 0 < L / 2 := half_pos hL_pos
      calc B ≤ max B 0 := le_max_left _ _
        _ = (max B 0 / (L / 2)) * (L / 2) := (div_mul_cancel₀ _ hhalf_pos.ne').symm
        _ ≤ discountBase p m.W T ω * (u - p.c * C T + J T) :=
          mul_le_mul hfT hgT hhalf_pos.le (discountBase_nonneg p m.W T ω)
  · rw [ite_eq_right hτ]
    obtain ⟨t₀, ht₀_eq⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hτ_coe : ruinTime p m.W m.jumpMeasure u ω = (t₀ : WithTop ℝ≥0) := ht₀_eq.symm
    obtain ⟨k, hk⟩ := exists_nat_gt (t₀ : ℝ)
    have hlt_k : t₀ < (k : ℝ≥0) := by rw [← NNReal.coe_lt_coe]; exact hk
    let μ_k : Measure (ℝ≥0 × ℝ) := (m.jumpMeasure ω).restrict (Iic (k : ℝ≥0) ×ˢ (univ : Set ℝ))
    have hμ_k_fin : μ_k univ < ∞ := by rw [Measure.restrict_apply_univ]; exact hbox k
    obtain ⟨m_cnt, e, _, hμ_eq_sum⟩ := finite_measure_eq_finset_dirac hμ_k_fin hint.restrict
    classical
    let S_gt : Finset ℝ≥0 := (Finset.range m_cnt).biUnion fun i ↦
      match e i with
      | none => ∅
      | some q => if t₀ < q.1 then {q.1} else ∅
    let b₀ : ℝ≥0 := if h : S_gt.Nonempty then min (k : ℝ≥0) (S_gt.min' h) else (k : ℝ≥0)
    have ht₀_lt_b₀ : t₀ < b₀ := by
      dsimp only [b₀]
      split_ifs with hne
      · refine lt_min hlt_k ?_
        have hmem := S_gt.min'_mem hne
        simp only [S_gt, Finset.mem_biUnion, Finset.mem_range] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        cases hei : e i with
        | none => simp [hei] at hi
        | some q =>
          simp only [hei] at hi
          split_ifs at hi with hlt_q
          · rw [Finset.mem_singleton] at hi; rwa [hi]
          · simp at hi
      · exact hlt_k
    let b₁ : ℝ≥0 := (t₀ + b₀) / 2
    have ht₀_lt_b₁ : t₀ < b₁ := by
      dsimp only [b₁]
      rw [← NNReal.coe_lt_coe]; push_cast; linarith [NNReal.coe_lt_coe.mpr ht₀_lt_b₀]
    have hb₁_lt_b₀ : b₁ < b₀ := by
      dsimp only [b₁]
      rw [← NNReal.coe_lt_coe]; push_cast; linarith [NNReal.coe_lt_coe.mpr ht₀_lt_b₀]
    have hb₀_le_k : b₀ ≤ (k : ℝ≥0) := by
      dsimp only [b₀]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hno_jump : m.jumpMeasure ω (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) = 0 := by
      have hres_eq : m.jumpMeasure ω (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) =
          μ_k (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) := by
        dsimp only [μ_k]
        rw [Measure.restrict_apply (measurableSet_Ioc.prod MeasurableSet.univ),
          inter_eq_left.mpr (prod_mono
            (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (hb₁_lt_b₀.le.trans hb₀_le_k)))
            Subset.rfl)]
      rw [hres_eq, hμ_eq_sum]
      have hsum_eq : (∑ i ∈ Finset.range m_cnt, (e i).elim 0 Measure.dirac)
          (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) =
          ∑ i ∈ Finset.range m_cnt, (e i).elim 0 Measure.dirac (Ioc t₀ b₁ ×ˢ (univ : Set ℝ)) := by
        induction Finset.range m_cnt using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      rw [hsum_eq]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      cases hei : e i with
      | none => simp
      | some q =>
        dsimp only [Option.elim_some]
        rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ)]
        refine indicator_of_notMem (fun hmem ↦ ?_) _
        have hq_mem : q.1 ∈ S_gt := by
          simp only [S_gt, Finset.mem_biUnion, Finset.mem_range]
          refine ⟨i, Finset.mem_range.mp hi, ?_⟩
          simp [hei, hmem.1.1]
        have hne_S : S_gt.Nonempty := ⟨q.1, hq_mem⟩
        have hb₀_le_q : b₀ ≤ q.1 := by
          simp only [b₀, hne_S, ↓reduceDIte]
          exact (min_le_right _ _).trans (S_gt.min'_le q.1 hq_mem)
        exact (hb₁_lt_b₀.trans_le hb₀_le_q).not_ge hmem.1.2
    have hrc : ContinuousWithinAt
        (fun s ↦ reserveProcess p m.W m.jumpMeasure u s ω) (Ici t₀) t₀ := by
      let f : ℝ≥0 → ℝ := fun s ↦ reserveProcess p m.W m.jumpMeasure u s ω
      let J₀ : ℝ := ∫ q in (Ioc 0 t₀ ×ˢ (univ : Set ℝ)),
        (discountBase p m.W q.1 ω)⁻¹ * q.2 ∂(m.jumpMeasure ω)
      let g : ℝ≥0 → ℝ := fun s ↦ reserveHat p m.W u s ω + discountBase p m.W s ω * J₀
      have hg_cont : Continuous g :=
        (continuous_reserveHat p u (hm.continuous_W ω)).add
          ((continuous_discountBase p (hm.continuous_W ω)).mul continuous_const)
      have hfg_eq : f =ᶠ[𝓝[Ici t₀] t₀] g := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt_b₁), self_mem_nhdsWithin] with
          s (hsb : s < b₁) (ht₀s : t₀ ≤ s)
        dsimp only [f, g, J₀]
        rw [reserveProcess_eq_reserveHat_add p m.W m.jumpMeasure u s ω,
          jumpIntegral_eq_of_no_jump p m.W m.jumpMeasure ht₀s ω
            (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hsb.le) Subset.rfl) hno_jump)]
      have hgr : f t₀ = g t₀ := by
        dsimp only [f, g, J₀]
        rw [reserveProcess_eq_reserveHat_add p m.W m.jumpMeasure u t₀ ω,
          jumpIntegral_eq_of_no_jump p m.W m.jumpMeasure le_rfl ω
            (measure_mono_null (prod_mono (Ioc_subset_Ioc_right ht₀_lt_b₁.le) Subset.rfl) hno_jump)]
      exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hfg_eq hgr
    let S_hit : Set ℝ≥0 := {j : ℝ≥0 | 0 ≤ j ∧ reserveProcess p m.W m.jumpMeasure u j ω ≤ 0}
    have hXt₀_nonpos : reserveProcess p m.W m.jumpMeasure u t₀ ω ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
        (hrc.eventually (Ioi_mem_nhds hpos))
      have hex_j : ∃ j : ℝ≥0, 0 ≤ j ∧ reserveProcess p m.W m.jumpMeasure u j ω ≤ 0 := by
        by_contra hj
        have htop : ruinTime p m.W m.jumpMeasure u ω = ⊤ := by
          simp only [ruinTime_apply, hittingAfter_def, mem_Iic]
          split_ifs with hex
          · exact absurd hex hj
          · rfl
        exact hτ htop
      have ht₀_inf : sInf S_hit = t₀ := by
        have h1 : ruinTime p m.W m.jumpMeasure u ω = ((sInf S_hit : ℝ≥0) : WithTop ℝ≥0) := by
          simp only [ruinTime_apply, hittingAfter_def, mem_Iic]
          split_ifs with hex
          · rfl
          · exact absurd hex_j hex
        rw [hτ_coe] at h1; exact (WithTop.coe_injective h1).symm
      have hbdd_S : BddBelow S_hit := ⟨0, fun _ h ↦ h.1⟩
      obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff hbdd_S hex_j).mp
        (by rw [ht₀_inf]; exact lt_add_of_pos_right t₀ (Real.toNNReal_pos.mpr hδ_pos))
      have ht₀_le_s : t₀ ≤ s := by
        rw [← ht₀_inf]; exact csInf_le hbdd_S hs_mem
      have hdist : dist s t₀ < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀_le_s))]
        have h1 : (s : ℝ) < (t₀ : ℝ) + (Real.toNNReal δ : ℝ) := NNReal.coe_lt_coe.mpr hs_lt
        rw [Real.coe_toNNReal _ hδ_pos.le] at h1; linarith
      exact (hδ_mem ⟨hdist, ht₀_le_s⟩).not_ge hs_mem.2
    have hG_zero : survivalCandidate p hp hν hγ hu₀
        (reserveProcess p m.W m.jumpMeasure u t₀ ω) = 0 :=
      survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hXt₀_nonpos
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun T hT ↦ ?_⟩)
    have hstop_ge :
        stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (fun ω' ↦ (ruinTime p m.W m.jumpMeasure u ω' : WithTop ℝ≥0)) T ω =
          reserveProcess p m.W m.jumpMeasure u t₀ ω := by
      refine (stoppedProcess_eq_of_ge ?_).trans ?_
      · rw [hτ_coe]; exact WithTop.coe_le_coe.mpr hT
      · have huntop : ((ruinTime p m.W m.jumpMeasure u ω : WithTop ℝ≥0)).untopA = t₀ := by
          rw [hτ_coe]; rfl
        rw [huntop]
    have heq_0 : survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (ruinTime p m.W m.jumpMeasure u) T ω) = 0 := by
      change survivalCandidate p hp hν hγ hu₀
        (stoppedProcess (reserveProcess p m.W m.jumpMeasure u)
          (fun ω' ↦ (ruinTime p m.W m.jumpMeasure u ω' : WithTop ℝ≥0)) T ω) = 0
      exact (congrArg (survivalCandidate p hp hν hγ hu₀) hstop_ge).trans hG_zero
    exact heq_0.symm

end PathExplosion

end Papers.arxiv_2601_01447

end
