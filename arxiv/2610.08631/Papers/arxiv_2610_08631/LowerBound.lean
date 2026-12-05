module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08631.CandidateStrategy
public import Papers.arxiv_2610_08631.ExponentialMoment

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exponential Moment Upper Bounds for the Candidate Strategy (Sections 8 and 9)

This module formalizes Sections 8 and 9 (`\label{sec:8}`, equations (8.1)–(8.6)
and (9.1)–(9.4)) and the combined exponential moment estimate (10.1) of Balázs Hoffmann and
Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"*
(`arXiv:2610.08631v1`), under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2610_08631.goodEventConvex`: the good event
  $A_T = \{\omega \mid |\int_0^{T/2} X_t(\omega)\,dt| \le \frac{1}{16} |\mu| T^2\}$ for the
  convex regime $1/2 \le \beta < 1$ (Section 8).
* `Papers.arxiv_2610_08631.goodEventNonconvex`: the good event
  $G_T = \{\omega \mid \frac{(|\mu|/8)^{\beta+1}}{16} T^{\beta+2} \le
  \int_0^{T/2} |S_t(\omega)|^{\beta+1}\,dt\}$ for the non-convex regime $0 < \beta < 1/2$
  (Section 9).

## Main Results

* `Papers.arxiv_2610_08631.exp_moment_upper_convex`: exponential moment upper bound (8.6)
  $\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le C \exp(-b T^{2\beta+1})$
  for $1/2 \le \beta < 1$.
* `Papers.arxiv_2610_08631.exp_moment_upper_nonconvex`: exponential moment upper bound (9.4)
  $\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le C \exp(-b T^{2\beta+1})$ for $0 < \beta < 1/2$.
* `Papers.arxiv_2610_08631.exp_moment_upper`: unified exponential moment upper bound (10.1)
  valid for all $0 < \beta < 1$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

section GoodEvents

variable {Ω : Type*}

/-- Good event $A_T := \{\omega \mid |\int_0^{T/2} X_t(\omega)\,dt| \le \frac{1}{16}|\mu| T^2\}$
from Section 8 ($\eta = 1/16$). -/
@[expose] noncomputable def goodEventConvex (μ : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ≤ (1 / 16) * |μ| * (T : ℝ) ^ 2}

/-- Definitional unfolding lemma for `goodEventConvex`. -/
theorem goodEventConvex_def (μ : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    goodEventConvex μ X T =
      {ω | |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ≤ (1 / 16) * |μ| * (T : ℝ) ^ 2} := rfl

@[simp]
theorem mem_goodEventConvex_iff (μ : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ω ∈ goodEventConvex μ X T ↔
      |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ≤ (1 / 16) * |μ| * (T : ℝ) ^ 2 := Iff.rfl

/-- Good event
$G_T := \{\omega \mid \frac{(|\mu|/8)^{\beta+1}}{16} T^{\beta+2} \le
\int_0^{T/2} |S_t(\omega)|^{\beta+1}\,dt\}$ from Section 9. -/
@[expose] noncomputable def goodEventNonconvex (β μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ((|μ| / 8) ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2) ≤
    ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume}

/-- Definitional unfolding lemma for `goodEventNonconvex`. -/
theorem goodEventNonconvex_def (β μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    goodEventNonconvex β μ S T =
      {ω | ((|μ| / 8) ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2) ≤
        ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume} := rfl

@[simp]
theorem mem_goodEventNonconvex_iff (β μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ω ∈ goodEventNonconvex β μ S T ↔
      ((|μ| / 8) ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2) ≤
        ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume := Iff.rfl

end GoodEvents

/-! ### Private Integral, Power-Mean, and Event-Contribution Helpers -/

section Helpers

private lemma integrableOn_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (a b : ℝ≥0) :
    IntegrableOn f (Ioc a b) nnvolume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma nnvolume_real_Ioc_zero (L : ℝ≥0) :
    nnvolume.real (Ioc 0 L) = (L : ℝ) := by
  simp [Measure.real, TauCeti.nnvolume_Ioc]

private lemma rpow_abs_integral_le {p : ℝ} (hp : 1 ≤ p) {L : ℝ≥0} (hL : 0 < L)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    (L : ℝ) * |(1 / (L : ℝ)) * ∫ t in Ioc 0 L, f t ∂nnvolume| ^ p ≤
      ∫ t in Ioc 0 L, |f t| ^ p ∂nnvolume := by
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [Real.rpow_one, abs_mul, one_div, abs_inv, abs_of_pos hL_pos]
    rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    exact norm_integral_le_integral_norm f
  · let R : ℝ := ∫ t in Ioc 0 L, |f t| ^ p ∂nnvolume
    have hR_nonneg : 0 ≤ R :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hfp_cont : Continuous (fun t : ℝ≥0 ↦ |f t| ^ p) :=
      (Real.continuous_rpow_const (by positivity)).comp (continuous_abs.comp hf)
    have hfp_int : IntegrableOn (fun t : ℝ≥0 ↦ |f t| ^ p) (Ioc 0 L) nnvolume :=
      integrableOn_Ioc_of_continuous hfp_cont 0 L
    rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
    · have hae0 : (fun t : ℝ≥0 ↦ |f t| ^ p) =ᵐ[nnvolume.restrict (Ioc 0 L)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hfp_int).mp hR0.symm
      have hae_f : f =ᵐ[nnvolume.restrict (Ioc 0 L)] 0 := by
        refine hae0.mono fun t ht ↦ ?_
        have h1 : |f t| ^ p = 0 := ht
        have h2 : |f t| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p).ne' h1
        exact abs_eq_zero.mp h2
      rw [integral_eq_zero_of_ae hae_f, mul_zero, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero]
      exact hR0.le
    · let M : ℝ := (R / (L : ℝ)) ^ (1 / p)
      have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hR_pos hL_pos) _
      let q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
      have hYoung : ∀ t : ℝ≥0,
          |f t| / M ≤ |f t| ^ p / (p * M ^ p) + 1 / q := fun t ↦ by
        have hy := Real.young_inequality_of_nonneg
          (div_nonneg (abs_nonneg (f t)) hM_pos.le) zero_le_one hpq
        have hpow : (|f t| / M) ^ p / p = |f t| ^ p / (p * M ^ p) := by
          rw [Real.div_rpow (abs_nonneg _) hM_pos.le]
          ring
        simpa only [mul_one, Real.one_rpow, hpow] using hy
      have hint1 : IntegrableOn (fun t : ℝ≥0 ↦ |f t| / M) (Ioc 0 L) nnvolume :=
        integrableOn_Ioc_of_continuous ((continuous_abs.comp hf).div_const M) 0 L
      have hint2 : IntegrableOn (fun t : ℝ≥0 ↦ |f t| ^ p / (p * M ^ p) + 1 / q)
          (Ioc 0 L) nnvolume :=
        (hfp_int.div_const _).add (integrableOn_const (by simp [TauCeti.nnvolume_Ioc]))
      have hint_le :
          ∫ t in Ioc 0 L, |f t| / M ∂nnvolume ≤
            ∫ t in Ioc 0 L, (|f t| ^ p / (p * M ^ p) + 1 / q) ∂nnvolume :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t _ ↦ hYoung t
      have hMp : M ^ p = R / (L : ℝ) := by
        dsimp [M]
        rw [← Real.rpow_mul (div_nonneg hR_nonneg hL_pos.le), one_div_mul_cancel hp_pos.ne',
          Real.rpow_one]
      have hrhs_eval :
          ∫ t in Ioc 0 L, (|f t| ^ p / (p * M ^ p) + 1 / q) ∂nnvolume = (L : ℝ) := by
        rw [integral_add (hfp_int.div_const _)
          (integrableOn_const (by simp [TauCeti.nnvolume_Ioc])),
          integral_div, setIntegral_const, nnvolume_real_Ioc_zero, smul_eq_mul, hMp]
        have hsum : 1 / p + 1 / q = 1 := by
          simpa only [one_div] using hpq.inv_add_inv_eq_one
        calc
          R / (p * (R / (L : ℝ))) + (L : ℝ) * (1 / q)
              = (L : ℝ) * (1 / p + 1 / q) := by
                  field_simp [hR_pos.ne', hL_pos.ne', hp_pos.ne']
          _ = (L : ℝ) := by rw [hsum, mul_one]
      rw [integral_div] at hint_le
      have habs_le_M : |(1 / (L : ℝ)) * ∫ t in Ioc 0 L, f t ∂nnvolume| ≤ M := by
        have h1 : (∫ t in Ioc 0 L, |f t| ∂nnvolume) ≤ M * (L : ℝ) := by
          have h1' := (div_le_iff₀ hM_pos).mp (hint_le.trans_eq hrhs_eval)
          linarith
        have h2 : |∫ t in Ioc 0 L, f t ∂nnvolume| ≤ M * (L : ℝ) :=
          (norm_integral_le_integral_norm f).trans h1
        simp only [abs_mul, one_div, abs_inv, abs_of_pos hL_pos]
        rw [inv_mul_le_iff₀ hL_pos]
        linarith
      have hrpow_le :
          |(1 / (L : ℝ)) * ∫ t in Ioc 0 L, f t ∂nnvolume| ^ p ≤ R / (L : ℝ) :=
        (Real.rpow_le_rpow (abs_nonneg _) habs_le_M hp_pos.le).trans_eq hMp
      exact (le_div_iff₀' hL_pos).mp hrpow_le

private lemma setIntegral_Ioc_coe_nnvolume (L : ℝ≥0) :
    ∫ t in Ioc 0 L, (t : ℝ) ∂nnvolume = (L : ℝ) ^ 2 / 2 := by
  have hpre : Ioc (0 : ℝ≥0) L = ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (L : ℝ) := by
    ext t; simp [NNReal.coe_pos]
  rw [hpre]
  change ∫ t in ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (L : ℝ), (fun x : ℝ ↦ x) (t : ℝ) ∂nnvolume = _
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map (fun x : ℝ ↦ x),
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Ioc (0 : ℝ) (L : ℝ) ∩ Ici (0 : ℝ) = Ioc (0 : ℝ) (L : ℝ) :=
    inter_eq_left.mpr fun _ hx ↦ le_of_lt hx.1
  rw [hinter, ← intervalIntegral.integral_of_le L.coe_nonneg, integral_id]
  ring

private lemma setIntegral_Ioc_riskyPrice_eq (μ : ℝ) {X : ℝ≥0 → ℝ} (hX : Continuous X) (T : ℝ≥0) :
    ∫ t in Ioc 0 (T / 2), (μ * (t : ℝ) + X t) ∂nnvolume =
      μ * (T : ℝ) ^ 2 / 8 + ∫ t in Ioc 0 (T / 2), X t ∂nnvolume := by
  have h1 : IntegrableOn (fun t : ℝ≥0 ↦ μ * (t : ℝ)) (Ioc 0 (T / 2)) nnvolume :=
    integrableOn_Ioc_of_continuous (continuous_const.mul NNReal.continuous_coe) 0 (T / 2)
  have h2 : IntegrableOn X (Ioc 0 (T / 2)) nnvolume := integrableOn_Ioc_of_continuous hX 0 (T / 2)
  rw [integral_add h1 h2, integral_const_mul, setIntegral_Ioc_coe_nnvolume (T / 2)]
  push_cast
  ring

private lemma measurableSet_goodEventConvex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (μ : ℝ) (T : ℝ≥0) :
    MeasurableSet (goodEventConvex μ X T) := by
  have hpred : IsStronglyPredictable ℱ X :=
    hX_adap.isStronglyPredictable_of_continuous hX_cont
  have hmeas : Measurable (fun ω ↦ ∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc hpred).stronglyAdapted (T / 2)).measurable.mono
      (ℱ.le (T / 2)) le_rfl
  exact measurableSet_le (measurable_norm.comp hmeas) measurable_const

private lemma measurableSet_goodEventNonconvex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {β : ℝ} (hβ0 : 0 < β) (μ : ℝ) (T : ℝ≥0) :
    MeasurableSet (goodEventNonconvex β μ (riskyPrice μ X) T) := by
  have hS_adap := stronglyAdapted_riskyPrice μ hX_adap
  have hS_cont := continuous_riskyPrice μ hX_cont
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ (β + 1)) :=
    (Real.continuous_rpow_const (by positivity)).comp continuous_abs
  have hpred : IsStronglyPredictable ℱ
      (fun t ω ↦ |riskyPrice μ X t ω| ^ (β + 1)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ hcont.comp_stronglyMeasurable (hS_adap t))
      (fun ω ↦ hcont.comp (hS_cont ω))
  have hmeas : Measurable
      (fun ω ↦ ∫ t in Ioc 0 (T / 2), |riskyPrice μ X t ω| ^ (β + 1) ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc hpred).stronglyAdapted (T / 2)).measurable.mono
      (ℱ.le (T / 2)) le_rfl
  exact measurableSet_le measurable_const hmeas

private lemma candidateI1_ge_of_rpow_integral_ge {Ω : Type*} {β ε κ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    {S : ℝ≥0 → Ω → ℝ} {ω : Ω} (hS_cont : Continuous (fun t ↦ S t ω))
    {T : ℝ≥0} (hT1 : 1 ≤ (T : ℝ))
    (hS_int : κ * (T : ℝ) ^ (β + 2) ≤
      ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume) :
    (β / (β + 1) * (2 : ℝ) ^ (β - 1) * κ) * (T : ℝ) ^ (2 * β + 1) -
      (β * (2 : ℝ) ^ (β - 2) * smoothBoundK β ε) * (T : ℝ) ^ β ≤
      candidateI1 β ε T S ω := by
  have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
  have hhalf_le : T / 2 ≤ T :=
    NNReal.coe_le_coe.mp (by push_cast; linarith)
  have hF_cont : Continuous (smoothedPrimitive β ε) :=
    (contDiff_smoothedPrimitive hε).continuous
  let w (t : ℝ≥0) : ℝ := (max 1 ((T : ℝ) + 1 - (t : ℝ))) ^ (β - 1)
  have hw_cont : Continuous w :=
    (continuous_const.max (continuous_const.sub NNReal.continuous_coe)).rpow_const
      fun _ ↦ Or.inl (by positivity)
  have hw_eq : ∀ t ∈ Ioc (0 : ℝ≥0) T, w t = ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) := fun t ht ↦ by
    have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
    dsimp [w]
    rw [max_eq_right (by linarith)]
  have hg_cont : Continuous (fun t : ℝ≥0 ↦ w t * smoothedPrimitive β ε (S t ω)) :=
    hw_cont.mul (hF_cont.comp hS_cont)
  have hg_nonneg : ∀ t ∈ Ioc (0 : ℝ≥0) T,
      0 ≤ ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) := fun t ht ↦ by
    have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (smoothedPrimitive_nonneg hβ0 hβ1 hε _)
  have hmono_set :
      ∫ t in Ioc 0 (T / 2),
        ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume ≤
      ∫ t in Ioc 0 T,
        ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume := by
    have heq1 :
        ∫ t in Ioc 0 (T / 2),
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume =
        ∫ t in Ioc 0 (T / 2), w t * smoothedPrimitive β ε (S t ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hw_eq t ⟨ht.1, ht.2.trans hhalf_le⟩]
    have heq2 :
        ∫ t in Ioc 0 T,
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume =
        ∫ t in Ioc 0 T, w t * smoothedPrimitive β ε (S t ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hw_eq t ht]
    rw [heq1, heq2]
    refine setIntegral_mono_set (integrableOn_Ioc_of_continuous hg_cont 0 T)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      (.of_forall (Ioc_subset_Ioc_right hhalf_le))
    dsimp only
    rw [hw_eq t ht]
    exact hg_nonneg t ht
  have h2T_pos : 0 < 2 * (T : ℝ) := by linarith
  have hw_lb : ∀ t ∈ Ioc (0 : ℝ≥0) (T / 2),
      (2 * (T : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ≤
        ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) := fun t ht ↦ by
    have ht0 : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
    have hbase_pos : 0 < (T : ℝ) + 1 - (t : ℝ) := by
      have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (ht.2.trans hhalf_le)
      linarith
    have hbase_le : (T : ℝ) + 1 - (t : ℝ) ≤ 2 * (T : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by linarith))
      (smoothedPrimitive_nonneg hβ0 hβ1 hε _)
  have hstep1 :
      (2 * (T : ℝ)) ^ (β - 1) * ∫ t in Ioc 0 (T / 2), smoothedPrimitive β ε (S t ω) ∂nnvolume ≤
        ∫ t in Ioc 0 (T / 2),
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume := by
    rw [← integral_const_mul]
    have heq1 :
        ∫ t in Ioc 0 (T / 2),
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume =
        ∫ t in Ioc 0 (T / 2), w t * smoothedPrimitive β ε (S t ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hw_eq t ⟨ht.1, ht.2.trans hhalf_le⟩]
    rw [heq1]
    refine setIntegral_mono_on
      (integrableOn_Ioc_of_continuous (continuous_const.mul (hF_cont.comp hS_cont)) 0 (T / 2))
      (integrableOn_Ioc_of_continuous hg_cont 0 (T / 2))
      measurableSet_Ioc fun t ht ↦ ?_
    rw [hw_eq t ⟨ht.1, ht.2.trans hhalf_le⟩]
    exact hw_lb t ht
  have hpow_cont : Continuous (fun t : ℝ≥0 ↦ |S t ω| ^ (β + 1)) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_abs.comp hS_cont)
  have hpow_int : IntegrableOn (fun t : ℝ≥0 ↦ |S t ω| ^ (β + 1)) (Ioc 0 (T / 2)) nnvolume :=
    integrableOn_Ioc_of_continuous hpow_cont 0 (T / 2)
  have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ smoothBoundK β ε) (Ioc 0 (T / 2)) nnvolume :=
    integrableOn_Ioc_of_continuous continuous_const 0 (T / 2)
  have hF_lb :
      (1 / (β + 1)) * (∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume) -
        smoothBoundK β ε * ((T : ℝ) / 2) ≤
      ∫ t in Ioc 0 (T / 2), smoothedPrimitive β ε (S t ω) ∂nnvolume := by
    have h1 :
        ∫ t in Ioc 0 (T / 2),
          (|S t ω| ^ (β + 1) / (β + 1) - smoothBoundK β ε) ∂nnvolume ≤
        ∫ t in Ioc 0 (T / 2), smoothedPrimitive β ε (S t ω) ∂nnvolume :=
      setIntegral_mono_on
        ((hpow_int.div_const _).sub hconst_int)
        (integrableOn_Ioc_of_continuous (hF_cont.comp hS_cont) 0 (T / 2))
        measurableSet_Ioc
        fun t _ ↦ smoothedPrimitive_ge_rpow_sub hβ0 hβ1 hε (S t ω)
    rw [integral_sub (hpow_int.div_const _) hconst_int,
      integral_div, setIntegral_const, nnvolume_real_Ioc_zero, smul_eq_mul] at h1
    have hcoe_half : ((T / 2 : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by push_cast; rfl
    rw [hcoe_half, div_eq_inv_mul] at h1
    simp only [one_div] at h1 ⊢
    linarith
  have hF_lb2 :
      (1 / (β + 1)) * (κ * (T : ℝ) ^ (β + 2)) - smoothBoundK β ε * ((T : ℝ) / 2) ≤
        ∫ t in Ioc 0 (T / 2), smoothedPrimitive β ε (S t ω) ∂nnvolume := by
    have hmul : (1 / (β + 1)) * (κ * (T : ℝ) ^ (β + 2)) ≤
        (1 / (β + 1)) * ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume :=
      mul_le_mul_of_nonneg_left hS_int (by positivity)
    linarith
  have h2T_rpow : (2 * (T : ℝ)) ^ (β - 1) = (2 : ℝ) ^ (β - 1) * (T : ℝ) ^ (β - 1) :=
    Real.mul_rpow zero_le_two hT_pos.le
  have hexp1 : (T : ℝ) ^ (β - 1) * (T : ℝ) ^ (β + 2) = (T : ℝ) ^ (2 * β + 1) := by
    rw [← Real.rpow_add hT_pos]
    congr 1; ring
  have hexp2 : (T : ℝ) ^ (β - 1) * (T : ℝ) = (T : ℝ) ^ β := by
    rw [← Real.rpow_add_one hT_pos.ne']
    congr 1; ring
  have h2_pow : (2 : ℝ) ^ (β - 1) / 2 = (2 : ℝ) ^ (β - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [candidateI1_def]
  have hcomb :
      β * ((2 * (T : ℝ)) ^ (β - 1) *
        ((1 / (β + 1)) * (κ * (T : ℝ) ^ (β + 2)) - smoothBoundK β ε * ((T : ℝ) / 2))) ≤
      β * ∫ t in Ioc 0 T,
        ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hF_lb2 (Real.rpow_nonneg h2T_pos.le _)).trans
        (hstep1.trans hmono_set))
      hβ0.le
  have h_alg :
      β * ((2 * (T : ℝ)) ^ (β - 1) *
        ((1 / (β + 1)) * (κ * (T : ℝ) ^ (β + 2)) - smoothBoundK β ε * ((T : ℝ) / 2))) =
      (β / (β + 1) * (2 : ℝ) ^ (β - 1) * κ) * (T : ℝ) ^ (2 * β + 1) -
        (β * (2 : ℝ) ^ (β - 2) * smoothBoundK β ε) * (T : ℝ) ^ β := by
    rw [h2T_rpow]
    calc
      β * ((2 : ℝ) ^ (β - 1) * (T : ℝ) ^ (β - 1) *
          ((1 / (β + 1)) * (κ * (T : ℝ) ^ (β + 2)) - smoothBoundK β ε * ((T : ℝ) / 2)))
          = (β / (β + 1) * (2 : ℝ) ^ (β - 1) * κ) * ((T : ℝ) ^ (β - 1) * (T : ℝ) ^ (β + 2)) -
              (β * ((2 : ℝ) ^ (β - 1) / 2) * smoothBoundK β ε) *
                ((T : ℝ) ^ (β - 1) * (T : ℝ)) := by
              ring
      _ = (β / (β + 1) * (2 : ℝ) ^ (β - 1) * κ) * (T : ℝ) ^ (2 * β + 1) -
            (β * (2 : ℝ) ^ (β - 2) * smoothBoundK β ε) * (T : ℝ) ^ β := by
            rw [hexp1, hexp2, h2_pow]
  linarith [hcomb, h_alg]

private lemma integrable_exp_neg_gainsProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ ω, Continuous (fun t ↦ B t ω))
    {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (μ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Integrable (fun ω ↦
      Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
        (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω)) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  let θ := marketPriceOfRisk α β μ X
  let H := candidateStrategy β ε T S
  have hX_adap := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hθ_pred := isStronglyPredictable_marketPriceOfRisk (α := α) hβ0 μ hX_adap hX_cont
  obtain ⟨hAdm, _, _, hLow⟩ :=
    lem_6_1_terminal_wealth_and_admissibility hB hcB hα hβ0 hβ1 hε μ hT
  have hV_ito := isItoProcess_gainsProcess hB (.of_forall hcB) hθ_pred hAdm.1
  have hV_meas : Measurable (fun ω ↦ gainsProcess hB θ T H T ω) :=
    (hV_ito.isStronglyPredictable_X.stronglyAdapted T).measurable.mono (ℱ.le T) le_rfl
  have hexp_meas : Measurable (fun ω ↦ Real.exp (-gainsProcess hB θ T H T ω)) :=
    Real.measurable_exp.comp hV_meas.neg
  refine Integrable.of_bound hexp_meas.aestronglyMeasurable
    (Real.exp (candidateConstantB β ε * (T : ℝ) ^ (β + 1))) ?_
  filter_upwards [hLow] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hT_le := hω T le_rfl
  linarith

private lemma setIntegral_exp_neg_gains_good_le {β ε κ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ a T₀ : ℝ, 0 < a ∧ 1 ≤ T₀ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        (hB : IsFilteredPreBrownianReal ℱ B P) →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ {α μ : ℝ}, 0 < α →
        ∀ (T : ℝ≥0) (E : Set Ω),
          T₀ ≤ (T : ℝ) →
          MeasurableSet E →
          E ⊆ {ω | κ * (T : ℝ) ^ (β + 2) ≤
            ∫ t in Ioc 0 (T / 2),
              |riskyPrice μ (weakMeanRevFactor α β B) t ω| ^ (β + 1) ∂nnvolume} →
          ∫ ω in E,
            Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
              (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω) ∂P ≤
            Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) := by
  let c₁ : ℝ := β / (β + 1) * (2 : ℝ) ^ (β - 1) * κ
  let c₂ : ℝ := β * (2 : ℝ) ^ (β - 2) * smoothBoundK β ε
  let Bε : ℝ := candidateConstantB β ε
  have hc₁ : 0 < c₁ := by
    have : 0 < (2 : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos zero_lt_two _
    positivity
  have hc₂ : 0 ≤ c₂ := by
    have : 0 ≤ (2 : ℝ) ^ (β - 2) := Real.rpow_nonneg zero_le_two _
    have := (smoothBoundK_pos hβ0 hε).le
    positivity
  have hBε : 0 < Bε := candidateConstantB_pos hβ0 hε
  let a : ℝ := c₁ / 2
  let M : ℝ := 2 * (c₂ + Bε) / c₁
  let T₀ : ℝ := max 1 (M ^ (1 / β))
  refine ⟨a, T₀, half_pos hc₁, le_max_left 1 _,
    fun {Ω mΩ ℱ B P} hB hcB {α μ} hα T E hT hE hsub ↦ ?_⟩
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hT1 : 1 ≤ (T : ℝ) := (le_max_left 1 _).trans hT
  have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
  have hT_nnpos : 0 < T := NNReal.coe_pos.mp hT_pos
  have hT_beta : M ≤ (T : ℝ) ^ β := by
    have hM_nonneg : 0 ≤ M := by positivity
    have hle : M ^ (1 / β) ≤ (T : ℝ) := (le_max_right 1 _).trans hT
    calc
      M = (M ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hM_nonneg, one_div_mul_cancel hβ0.ne', Real.rpow_one]
      _ ≤ (T : ℝ) ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg _) hle hβ0.le
  have hdom : (c₂ + Bε) * (T : ℝ) ^ (β + 1) ≤ (c₁ / 2) * (T : ℝ) ^ (2 * β + 1) := by
    have h1 : (c₂ + Bε) * (T : ℝ) ^ (β + 1) ≤ (c₁ / 2 * (T : ℝ) ^ β) * (T : ℝ) ^ (β + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT_pos.le _)
      have : c₂ + Bε = c₁ / 2 * M := by dsimp [M]; field_simp [hc₁.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hT_beta (by positivity)
    have hexp : (T : ℝ) ^ β * (T : ℝ) ^ (β + 1) = (T : ℝ) ^ (2 * β + 1) := by
      rw [← Real.rpow_add hT_pos]
      congr 1; ring
    linarith [h1, show (c₁ / 2 * (T : ℝ) ^ β) * (T : ℝ) ^ (β + 1) =
      (c₁ / 2) * (T : ℝ) ^ (2 * β + 1) by rw [mul_assoc, hexp]]
  have hT_beta_le : (T : ℝ) ^ β ≤ (T : ℝ) ^ (β + 1) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  let θ := marketPriceOfRisk α β μ X
  let H := candidateStrategy β ε T S
  have hS_cont := continuous_riskyPrice μ (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  obtain ⟨_, hTerm, hI2, _⟩ :=
    lem_6_1_terminal_wealth_and_admissibility hB hcB hα hβ0 hβ1 hε μ hT_nnpos
  have hint_full := integrable_exp_neg_gainsProcess hB hcB hα hβ0 hβ1 hε μ hT_nnpos
  have hae_le :
      (fun ω ↦ Real.exp (-gainsProcess hB θ T H T ω)) ≤ᵐ[P.restrict E]
        fun _ ↦ Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) := by
    rw [EventuallyLE, ae_restrict_iff' hE]
    filter_upwards [hTerm] with ω hω hωE
    rw [Real.exp_le_exp]
    have hI1 := candidateI1_ge_of_rpow_integral_ge hβ0 hβ1 hε (hS_cont ω) hT1 (hsub hωE)
    have hI2_le : candidateI2 β ε T S ω ≤ Bε * (T : ℝ) ^ (β + 1) :=
      (le_abs_self _).trans (hI2 ω)
    have hc2_le : c₂ * (T : ℝ) ^ β ≤ c₂ * (T : ℝ) ^ (β + 1) :=
      mul_le_mul_of_nonneg_left hT_beta_le hc₂
    have hV_ge : a * (T : ℝ) ^ (2 * β + 1) ≤ gainsProcess hB θ T H T ω := by
      dsimp [a, c₁, c₂, Bε] at hI1 hI2_le hc2_le hdom ⊢
      linarith [hω]
    linarith
  have hPE : P.real E ≤ 1 := by
    have h1 : P E ≤ P univ := measure_mono (subset_univ E)
    rw [measure_univ] at h1
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top h1
  calc
    ∫ ω in E, Real.exp (-gainsProcess hB θ T H T ω) ∂P
        ≤ ∫ _ in E, Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) ∂P :=
          integral_mono_ae hint_full.integrableOn (integrableOn_const (by simp)) hae_le
    _ = P.real E * Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) := by
          rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) :=
          mul_le_mul_of_nonneg_right hPE (Real.exp_pos _).le
    _ = Real.exp (-a * (T : ℝ) ^ (2 * β + 1)) := one_mul _

private lemma setIntegral_exp_neg_gains_bad_le {α β ε γ : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ C' b' T₂ : ℝ, 0 < C' ∧ 0 < b' ∧ 1 ≤ T₂ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        (hB : IsFilteredPreBrownianReal ℱ B P) →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ (μ : ℝ) (T : ℝ≥0) (F : Set Ω),
          T₂ ≤ (T : ℝ) →
          MeasurableSet F →
          F ⊆ {ω | γ * (T : ℝ) ^ (2 * β + 1) ≤
            occupationFunctional β (weakMeanRevFactor α β B) (T / 2) ω} →
          ∫ ω in F,
            Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
              (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω) ∂P ≤
            C' * Real.exp (-b' * (T : ℝ) ^ (2 * β + 1)) := by
  obtain ⟨δ₀, c₀, C₀, hδ₀, hc₀, hC₀, htail⟩ := lem_7_1_tail_bound hα hβ0 hβ1
  let Bε : ℝ := candidateConstantB β ε
  have hBε : 0 < Bε := candidateConstantB_pos hβ0 hε
  let b' : ℝ := δ₀ * γ / 2
  have hb' : 0 < b' := by positivity
  let M : ℝ := 2 * (c₀ / 2 + Bε) / (δ₀ * γ)
  let T₂ : ℝ := max 1 (M ^ (1 / β))
  refine ⟨C₀, b', T₂, hC₀, hb', le_max_left 1 _,
    fun {Ω mΩ ℱ B P} hB hcB μ T F hT hF hsub ↦ ?_⟩
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hT1 : 1 ≤ (T : ℝ) := (le_max_left 1 _).trans hT
  have hT_pos : 0 < (T : ℝ) := zero_lt_one.trans_le hT1
  have hT_nnpos : 0 < T := NNReal.coe_pos.mp hT_pos
  have hT_beta : M ≤ (T : ℝ) ^ β := by
    have hM_nonneg : 0 ≤ M := by positivity
    have hle : M ^ (1 / β) ≤ (T : ℝ) := (le_max_right 1 _).trans hT
    calc
      M = (M ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hM_nonneg, one_div_mul_cancel hβ0.ne', Real.rpow_one]
      _ ≤ (T : ℝ) ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg _) hle hβ0.le
  have hdom : (c₀ / 2 + Bε) * (T : ℝ) ^ (β + 1) ≤ b' * (T : ℝ) ^ (2 * β + 1) := by
    have h1 : (c₀ / 2 + Bε) * (T : ℝ) ^ (β + 1) ≤ (b' * (T : ℝ) ^ β) * (T : ℝ) ^ (β + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT_pos.le _)
      have : c₀ / 2 + Bε = b' * M := by dsimp [b', M]; field_simp [hδ₀.ne', hγ.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hT_beta hb'.le
    have hexp : (T : ℝ) ^ β * (T : ℝ) ^ (β + 1) = (T : ℝ) ^ (2 * β + 1) := by
      rw [← Real.rpow_add hT_pos]
      congr 1; ring
    linarith [h1, show (b' * (T : ℝ) ^ β) * (T : ℝ) ^ (β + 1) =
      b' * (T : ℝ) ^ (2 * β + 1) by rw [mul_assoc, hexp]]
  have hT_lin_le : (T : ℝ) ≤ (T : ℝ) ^ (β + 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : (1 : ℝ) ≤ β + 1)
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  let θ := marketPriceOfRisk α β μ X
  let H := candidateStrategy β ε T S
  obtain ⟨_, _, _, hLow⟩ :=
    lem_6_1_terminal_wealth_and_admissibility hB hcB hα hβ0 hβ1 hε μ hT_nnpos
  have hint_full := integrable_exp_neg_gainsProcess hB hcB hα hβ0 hβ1 hε μ hT_nnpos
  have hae_le :
      (fun ω ↦ Real.exp (-gainsProcess hB θ T H T ω)) ≤ᵐ[P.restrict F]
        fun _ ↦ Real.exp (Bε * (T : ℝ) ^ (β + 1)) := by
    rw [EventuallyLE, ae_restrict_iff' hF]
    filter_upwards [hLow] with ω hω _
    rw [Real.exp_le_exp]
    have hT_le := hω T le_rfl
    dsimp [Bε]
    linarith
  have hF_prob : P.real F ≤
      C₀ * Real.exp (c₀ * ((T / 2 : ℝ≥0) : ℝ) - δ₀ * (γ * (T : ℝ) ^ (2 * β + 1))) :=
    (measureReal_mono hsub).trans (htail hB hcB (T / 2) (γ * (T : ℝ) ^ (2 * β + 1))).2.2
  have hexp_bound :
      Bε * (T : ℝ) ^ (β + 1) +
        (c₀ * ((T / 2 : ℝ≥0) : ℝ) - δ₀ * (γ * (T : ℝ) ^ (2 * β + 1))) ≤
      -b' * (T : ℝ) ^ (2 * β + 1) := by
    have hcoe_half : ((T / 2 : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by push_cast; rfl
    rw [hcoe_half]
    have hlin : c₀ * ((T : ℝ) / 2) ≤ (c₀ / 2) * (T : ℝ) ^ (β + 1) := by
      have : c₀ * ((T : ℝ) / 2) = (c₀ / 2) * (T : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hT_lin_le (half_pos hc₀).le
    have hgb : δ₀ * (γ * (T : ℝ) ^ (2 * β + 1)) = 2 * b' * (T : ℝ) ^ (2 * β + 1) := by
      dsimp [b']; ring
    linarith [hlin, hgb, hdom]
  calc
    ∫ ω in F, Real.exp (-gainsProcess hB θ T H T ω) ∂P
        ≤ ∫ _ in F, Real.exp (Bε * (T : ℝ) ^ (β + 1)) ∂P :=
          integral_mono_ae hint_full.integrableOn (integrableOn_const (by simp)) hae_le
    _ = P.real F * Real.exp (Bε * (T : ℝ) ^ (β + 1)) := by
          rw [setIntegral_const, smul_eq_mul]
    _ ≤ (C₀ * Real.exp (c₀ * ((T / 2 : ℝ≥0) : ℝ) - δ₀ * (γ * (T : ℝ) ^ (2 * β + 1)))) *
          Real.exp (Bε * (T : ℝ) ^ (β + 1)) :=
          mul_le_mul_of_nonneg_right hF_prob (Real.exp_pos _).le
    _ = C₀ * Real.exp (Bε * (T : ℝ) ^ (β + 1) +
          (c₀ * ((T / 2 : ℝ≥0) : ℝ) - δ₀ * (γ * (T : ℝ) ^ (2 * β + 1)))) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
    _ ≤ C₀ * Real.exp (-b' * (T : ℝ) ^ (2 * β + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hC₀.le

private lemma combine_good_bad_exp_moment {a b' C' T₀ T₂ : ℝ}
    (hC' : 0 < C') (hT₀ : 1 ≤ T₀)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hint : Integrable f P)
    {T : ℝ} (hT : max T₀ T₂ ≤ T) {β : ℝ}
    (hgood : ∫ ω in E, f ω ∂P ≤ Real.exp (-a * T ^ (2 * β + 1)))
    (hbad : ∫ ω in Eᶜ, f ω ∂P ≤ C' * Real.exp (-b' * T ^ (2 * β + 1))) :
    ∫ ω, f ω ∂P ≤ (1 + C') * Real.exp (-min a b' * T ^ (2 * β + 1)) := by
  have hT_pos : 0 < T := zero_lt_one.trans_le (hT₀.trans ((le_max_left T₀ T₂).trans hT))
  have hTp_nonneg : 0 ≤ T ^ (2 * β + 1) := Real.rpow_nonneg hT_pos.le _
  have hsplit : ∫ ω, f ω ∂P = (∫ ω in E, f ω ∂P) + ∫ ω in Eᶜ, f ω ∂P :=
    (integral_add_compl hE hint).symm
  have h1 : Real.exp (-a * T ^ (2 * β + 1)) ≤ Real.exp (-min a b' * T ^ (2 * β + 1)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b')) hTp_nonneg
  have h2 : C' * Real.exp (-b' * T ^ (2 * β + 1)) ≤
      C' * Real.exp (-min a b' * T ^ (2 * β + 1)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC'.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b')) hTp_nonneg
  linarith [hsplit, hgood, hbad, h1, h2]

/-! ### Section 8 Helpers ($1/2 \le \beta < 1$) -/

private lemma goodEventConvex_rpow_bound {Ω : Type*} {β μ : ℝ}
    (hβ0 : 0 < β) (hμ : μ ≠ 0)
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX_cont : Continuous (fun t ↦ X t ω))
    {T : ℝ≥0} (hT : 0 < T) (hω : ω ∈ goodEventConvex μ X T) :
    ((1 / 2) * (|μ| / 8) ^ (β + 1)) * (T : ℝ) ^ (β + 2) ≤
      ∫ t in Ioc 0 (T / 2), |riskyPrice μ X t ω| ^ (β + 1) ∂nnvolume := by
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hhalf_pos : 0 < T / 2 := half_pos hT
  have hhalf_coe : ((T / 2 : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by push_cast; rfl
  have hS_int_eq :
      ∫ t in Ioc 0 (T / 2), riskyPrice μ X t ω ∂nnvolume =
        μ * (T : ℝ) ^ 2 / 8 + ∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume :=
    setIntegral_Ioc_riskyPrice_eq μ hX_cont T
  have hX_abs : |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ≤ (1 / 16) * |μ| * (T : ℝ) ^ 2 :=
    (mem_goodEventConvex_iff μ X T ω).mp hω
  have hS_abs :
      (|μ| / 16) * (T : ℝ) ^ 2 ≤ |∫ t in Ioc 0 (T / 2), riskyPrice μ X t ω ∂nnvolume| := by
    rw [hS_int_eq]
    have htri : |μ * (T : ℝ) ^ 2 / 8| - |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ≤
        |μ * (T : ℝ) ^ 2 / 8 + ∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| := by
      simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub (μ * (T : ℝ) ^ 2 / 8)
        (-∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume)
    have hlin_abs : |μ * (T : ℝ) ^ 2 / 8| = |μ| * (T : ℝ) ^ 2 / 8 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (T : ℝ)),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have havg_lb :
      (|μ| / 8) * (T : ℝ) ≤
        |(1 / ((T / 2 : ℝ≥0) : ℝ)) * ∫ t in Ioc 0 (T / 2), riskyPrice μ X t ω ∂nnvolume| := by
    rw [hhalf_coe, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((T : ℝ) / 2))]
    have hmul := mul_le_mul_of_nonneg_left hS_abs (by positivity : 0 ≤ 1 / ((T : ℝ) / 2))
    have hsimp : (1 / ((T : ℝ) / 2)) * ((|μ| / 16) * (T : ℝ) ^ 2) = (|μ| / 8) * (T : ℝ) := by
      field_simp [hT_pos.ne']; ring
    linarith
  have hrpow_lb :
      ((|μ| / 8) * (T : ℝ)) ^ (β + 1) ≤
        |(1 / ((T / 2 : ℝ≥0) : ℝ)) *
          ∫ t in Ioc 0 (T / 2), riskyPrice μ X t ω ∂nnvolume| ^ (β + 1) :=
    Real.rpow_le_rpow (by positivity) havg_lb (by linarith)
  have hjensen := rpow_abs_integral_le (by linarith : 1 ≤ β + 1) hhalf_pos
    (continuous_riskyPrice μ (fun _ ↦ hX_cont) ω)
  have hmul_half :
      ((T : ℝ) / 2) * ((|μ| / 8) * (T : ℝ)) ^ (β + 1) ≤
        ∫ t in Ioc 0 (T / 2), |riskyPrice μ X t ω| ^ (β + 1) ∂nnvolume := by
    have h1 := mul_le_mul_of_nonneg_left hrpow_lb (by positivity : 0 ≤ (T : ℝ) / 2)
    rw [← hhalf_coe] at h1
    exact h1.trans hjensen
  have h_alg :
      ((T : ℝ) / 2) * ((|μ| / 8) * (T : ℝ)) ^ (β + 1) =
        ((1 / 2) * (|μ| / 8) ^ (β + 1)) * (T : ℝ) ^ (β + 2) := by
    rw [Real.mul_rpow (by positivity) hT_pos.le]
    have hexp : (T : ℝ) * (T : ℝ) ^ (β + 1) = (T : ℝ) ^ (β + 2) := by
      rw [mul_comm, ← Real.rpow_add_one hT_pos.ne']
      congr 1; ring
    calc
      ((T : ℝ) / 2) * ((|μ| / 8) ^ (β + 1) * (T : ℝ) ^ (β + 1))
          = ((1 / 2) * (|μ| / 8) ^ (β + 1)) * ((T : ℝ) * (T : ℝ) ^ (β + 1)) := by ring
      _ = ((1 / 2) * (|μ| / 8) ^ (β + 1)) * (T : ℝ) ^ (β + 2) := by rw [hexp]
  linarith [hmul_half, h_alg]

private lemma goodEventConvex_compl_subset {Ω : Type*} {β μ : ℝ}
    (hβ_half : 1 / 2 ≤ β) (hμ : μ ≠ 0)
    {X : ℝ≥0 → Ω → ℝ} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {T : ℝ≥0} (hT : 0 < T) :
    (goodEventConvex μ X T)ᶜ ⊆
      {ω | ((1 / 2) * (|μ| / 8) ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) ≤
        occupationFunctional β X (T / 2) ω} := by
  intro ω hω
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hhalf_pos : 0 < T / 2 := half_pos hT
  have hhalf_coe : ((T / 2 : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by push_cast; rfl
  have hX_gt : (1 / 16) * |μ| * (T : ℝ) ^ 2 < |∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| :=
    lt_of_not_ge hω
  have havg_ge :
      (|μ| / 8) * (T : ℝ) ≤
        |(1 / ((T / 2 : ℝ≥0) : ℝ)) * ∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| := by
    rw [hhalf_coe, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((T : ℝ) / 2))]
    have hmul := mul_le_mul_of_nonneg_left hX_gt.le (by positivity : 0 ≤ 1 / ((T : ℝ) / 2))
    have hsimp :
        (1 / ((T : ℝ) / 2)) * ((1 / 16) * |μ| * (T : ℝ) ^ 2) = (|μ| / 8) * (T : ℝ) := by
      field_simp [hT_pos.ne']; ring
    linarith
  have hrpow_le :
      ((|μ| / 8) * (T : ℝ)) ^ (2 * β) ≤
        |(1 / ((T / 2 : ℝ≥0) : ℝ)) * ∫ t in Ioc 0 (T / 2), X t ω ∂nnvolume| ^ (2 * β) :=
    Real.rpow_le_rpow (by positivity) havg_ge (by linarith)
  have hjensen := rpow_abs_integral_le (by linarith : 1 ≤ 2 * β) hhalf_pos (hX_cont ω)
  have hmul_half :
      ((T : ℝ) / 2) * ((|μ| / 8) * (T : ℝ)) ^ (2 * β) ≤
        occupationFunctional β X (T / 2) ω := by
    rw [occupationFunctional_apply]
    have h1 := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ (T : ℝ) / 2)
    rw [← hhalf_coe] at h1
    exact h1.trans hjensen
  have h_alg :
      ((T : ℝ) / 2) * ((|μ| / 8) * (T : ℝ)) ^ (2 * β) =
        ((1 / 2) * (|μ| / 8) ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) := by
    rw [Real.mul_rpow (by positivity) hT_pos.le]
    have hexp : (T : ℝ) * (T : ℝ) ^ (2 * β) = (T : ℝ) ^ (2 * β + 1) := by
      rw [mul_comm, ← Real.rpow_add_one hT_pos.ne']
    calc
      ((T : ℝ) / 2) * ((|μ| / 8) ^ (2 * β) * (T : ℝ) ^ (2 * β))
          = ((1 / 2) * (|μ| / 8) ^ (2 * β)) * ((T : ℝ) * (T : ℝ) ^ (2 * β)) := by ring
      _ = ((1 / 2) * (|μ| / 8) ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) := by rw [hexp]
  exact h_alg.symm.trans_le hmul_half

/-! ### Section 9 Helpers ($0 < \beta < 1/2$) -/

private lemma goodEventNonconvex_compl_subset {Ω : Type*} {β μ : ℝ}
    (hβ0 : 0 < β) (hμ : μ ≠ 0)
    {X : ℝ≥0 → Ω → ℝ} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {T : ℝ≥0} (hT : 0 < T) :
    (goodEventNonconvex β μ (riskyPrice μ X) T)ᶜ ⊆
      {ω | ((3 / 16) * (|μ| / 8) ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) ≤
        occupationFunctional β X (T / 2) ω} := by
  intro ω hω
  let S := riskyPrice μ X
  have hS_cont : Continuous (fun t ↦ S t ω) := continuous_riskyPrice μ hX_cont ω
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  let q : ℝ := |μ| / 8
  have hq_pos : 0 < q := by positivity
  have hqT_pos : 0 < q * (T : ℝ) := mul_pos hq_pos hT_pos
  have hS_lt :
      ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume <
        (q ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2) :=
    lt_of_not_ge hω
  let J : Set ℝ≥0 := Ioc (T / 4) (T / 2)
  let D : Set ℝ≥0 := {t : ℝ≥0 | q * (T : ℝ) < |S t ω|}
  have hJ_meas : MeasurableSet J := measurableSet_Ioc
  have hD_meas : MeasurableSet D :=
    (isOpen_lt continuous_const (continuous_abs.comp hS_cont)).measurableSet
  have hJ_sub : J ⊆ Ioc 0 (T / 2) := fun t ht ↦ ⟨bot_le.trans_lt ht.1, ht.2⟩
  have hhalf_fin : nnvolume (Ioc 0 (T / 2)) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  have hquarter_fin : nnvolume (Ioc 0 (T / 4)) ≠ ⊤ := by
    rw [TauCeti.nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  have hJ_fin : nnvolume J ≠ ⊤ :=
    ne_top_of_le_ne_top hhalf_fin (measure_mono hJ_sub)
  have hJ_real : nnvolume.real J = (T : ℝ) / 4 := by
    have hle : T / 4 ≤ T / 2 := NNReal.coe_le_coe.mp (by push_cast; linarith)
    have hunion_set : Ioc 0 (T / 4) ∪ J = Ioc 0 (T / 2) :=
      Ioc_union_Ioc_eq_Ioc bot_le hle
    have hdisj : Disjoint (Ioc 0 (T / 4)) J :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
    have hunion_m :
        nnvolume.real (Ioc 0 (T / 4)) + nnvolume.real J = nnvolume.real (Ioc 0 (T / 2)) := by
      rw [← measureReal_union hdisj measurableSet_Ioc hquarter_fin hJ_fin,
        hunion_set]
    rw [nnvolume_real_Ioc_zero, nnvolume_real_Ioc_zero] at hunion_m
    push_cast at hunion_m
    linarith
  have hpow_cont : Continuous (fun t : ℝ≥0 ↦ |S t ω| ^ (β + 1)) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_abs.comp hS_cont)
  have hpow_int : IntegrableOn (fun t : ℝ≥0 ↦ |S t ω| ^ (β + 1)) (Ioc 0 (T / 2)) nnvolume :=
    integrableOn_Ioc_of_continuous hpow_cont 0 (T / 2)
  have hJD_fin : nnvolume (J ∩ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hJ_fin (measure_mono inter_subset_left)
  have hJD_int_le :
      nnvolume.real (J ∩ D) * (q * (T : ℝ)) ^ (β + 1) ≤
        ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume := by
    have h1 :
        ∫ _ in J ∩ D, (q * (T : ℝ)) ^ (β + 1) ∂nnvolume ≤
          ∫ t in J ∩ D, |S t ω| ^ (β + 1) ∂nnvolume :=
      setIntegral_mono_on
        (integrableOn_const hJD_fin)
        (hpow_int.mono_set (inter_subset_left.trans hJ_sub))
        (hJ_meas.inter hD_meas)
        fun t ht ↦ Real.rpow_le_rpow hqT_pos.le ht.2.le (by linarith)
    have h2 :
        ∫ t in J ∩ D, |S t ω| ^ (β + 1) ∂nnvolume ≤
          ∫ t in Ioc 0 (T / 2), |S t ω| ^ (β + 1) ∂nnvolume :=
      setIntegral_mono_set hpow_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (.of_forall (inter_subset_left.trans hJ_sub))
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans h2
  have hJD_lt : nnvolume.real (J ∩ D) < (T : ℝ) / 16 := by
    have h_eq :
        (q ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2) =
          ((T : ℝ) / 16) * (q * (T : ℝ)) ^ (β + 1) := by
      rw [Real.mul_rpow hq_pos.le hT_pos.le]
      have hexp : (T : ℝ) * (T : ℝ) ^ (β + 1) = (T : ℝ) ^ (β + 2) := by
        rw [mul_comm, ← Real.rpow_add_one hT_pos.ne']
        congr 1; ring
      calc
        (q ^ (β + 1) / 16) * (T : ℝ) ^ (β + 2)
            = (q ^ (β + 1) / 16) * ((T : ℝ) * (T : ℝ) ^ (β + 1)) := by rw [hexp]
        _ = ((T : ℝ) / 16) * (q ^ (β + 1) * (T : ℝ) ^ (β + 1)) := by ring
    have hmul_lt :
        nnvolume.real (J ∩ D) * (q * (T : ℝ)) ^ (β + 1) <
          ((T : ℝ) / 16) * (q * (T : ℝ)) ^ (β + 1) := by
      linarith [hJD_int_le, hS_lt, h_eq]
    exact (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hqT_pos _)).mp hmul_lt
  have hJdiff_gt : (3 / 16) * (T : ℝ) < nnvolume.real (J \ D) := by
    have hJdiff_fin : nnvolume (J \ D) ≠ ⊤ :=
      ne_top_of_le_ne_top hJ_fin (measure_mono sdiff_subset)
    have hunion : nnvolume.real J = nnvolume.real (J ∩ D) + nnvolume.real (J \ D) := by
      rw [← measureReal_union disjoint_inf_sdiff (hJ_meas.diff hD_meas) hJD_fin hJdiff_fin,
        inter_union_sdiff]
    linarith [hJ_real, hunion, hJD_lt]
  have hX_lb_on : ∀ t ∈ J \ D, (q * (T : ℝ)) ^ (2 * β) ≤ |X t ω| ^ (2 * β) := fun t ht ↦ by
    have htJ : t ∈ J := ht.1
    have htD : ¬ q * (T : ℝ) < |S t ω| := ht.2
    push Not at htD
    have ht_ge : (T : ℝ) / 4 ≤ (t : ℝ) := by
      have : ((T / 4 : ℝ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr htJ.1.le
      simpa using this
    have hX_eq : X t ω = S t ω - μ * (t : ℝ) := by
      dsimp [S]
      rw [riskyPrice_def]
      ring
    have hX_abs : q * (T : ℝ) ≤ |X t ω| := by
      rw [hX_eq]
      have htri : |μ * (t : ℝ)| - |S t ω| ≤ |μ * (t : ℝ) - S t ω| :=
        abs_sub_abs_le_abs_sub (μ * (t : ℝ)) (S t ω)
      rw [abs_sub_comm] at htri
      rw [abs_mul, abs_of_nonneg t.coe_nonneg] at htri
      have hμt : |μ| * ((T : ℝ) / 4) ≤ |μ| * (t : ℝ) :=
        mul_le_mul_of_nonneg_left ht_ge hμ_pos.le
      dsimp [q] at htri htD ⊢
      linarith
    exact Real.rpow_le_rpow hqT_pos.le hX_abs (by positivity)
  have hXpow_cont : Continuous (fun t : ℝ≥0 ↦ |X t ω| ^ (2 * β)) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_abs.comp (hX_cont ω))
  have hXpow_int : IntegrableOn (fun t : ℝ≥0 ↦ |X t ω| ^ (2 * β)) (Ioc 0 (T / 2)) nnvolume :=
    integrableOn_Ioc_of_continuous hXpow_cont 0 (T / 2)
  have hJdiff_fin : nnvolume (J \ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hJ_fin (measure_mono sdiff_subset)
  have hXi_lb :
      nnvolume.real (J \ D) * (q * (T : ℝ)) ^ (2 * β) ≤
        occupationFunctional β X (T / 2) ω := by
    rw [occupationFunctional_apply]
    have h1 :
        ∫ _ in J \ D, (q * (T : ℝ)) ^ (2 * β) ∂nnvolume ≤
          ∫ t in J \ D, |X t ω| ^ (2 * β) ∂nnvolume :=
      setIntegral_mono_on
        (integrableOn_const hJdiff_fin)
        (hXpow_int.mono_set (sdiff_subset.trans hJ_sub))
        (hJ_meas.diff hD_meas)
        hX_lb_on
    have h2 :
        ∫ t in J \ D, |X t ω| ^ (2 * β) ∂nnvolume ≤
          ∫ t in Ioc 0 (T / 2), |X t ω| ^ (2 * β) ∂nnvolume :=
      setIntegral_mono_set hXpow_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (.of_forall (sdiff_subset.trans hJ_sub))
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans h2
  have h_alg :
      ((3 / 16) * (T : ℝ)) * (q * (T : ℝ)) ^ (2 * β) =
        ((3 / 16) * q ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) := by
    rw [Real.mul_rpow hq_pos.le hT_pos.le]
    have hexp : (T : ℝ) * (T : ℝ) ^ (2 * β) = (T : ℝ) ^ (2 * β + 1) := by
      rw [mul_comm, ← Real.rpow_add_one hT_pos.ne']
    calc
      ((3 / 16) * (T : ℝ)) * (q ^ (2 * β) * (T : ℝ) ^ (2 * β))
          = ((3 / 16) * q ^ (2 * β)) * ((T : ℝ) * (T : ℝ) ^ (2 * β)) := by ring
      _ = ((3 / 16) * q ^ (2 * β)) * (T : ℝ) ^ (2 * β + 1) := by rw [hexp]
  have hmul_gt :
      ((3 / 16) * (T : ℝ)) * (q * (T : ℝ)) ^ (2 * β) ≤
        nnvolume.real (J \ D) * (q * (T : ℝ)) ^ (2 * β) :=
    mul_le_mul_of_nonneg_right hJdiff_gt.le (Real.rpow_nonneg hqT_pos.le _)
  dsimp [q] at hmul_gt h_alg
  exact h_alg.symm.trans_le (hmul_gt.trans hXi_lb)

end Helpers

/-! ### Main Exponential Moment Upper Bounds (Sections 8, 9, and Equation (10.1)) -/

section MainResults

/-- **Section 8 exponential moment upper bound** (`\label{sec:8}`, equations (8.1)–(8.6)):
for $0 < \alpha$, $1/2 \le \beta < 1$, $\varepsilon > 0$, and $\mu \ne 0$, there exist constants
$C, b > 0$ and $T_0 \ge 1$ (independent of the filtered Brownian motion) such that for every
horizon $T \ge T_0$,
$\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le C \exp(-b T^{2\beta + 1})$. -/
theorem exp_moment_upper_convex {α β ε μ : ℝ} (hα : 0 < α) (hβ_half : 1 / 2 ≤ β)
    (hβ1 : β < 1) (hε : 0 < ε) (hμ : μ ≠ 0) :
    ∃ C b T₀ : ℝ, 0 < C ∧ 0 < b ∧ 1 ≤ T₀ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        (hB : IsFilteredPreBrownianReal ℱ B P) →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ T : ℝ≥0, T₀ ≤ (T : ℝ) →
          Integrable (fun ω ↦
            Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
              (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω)) P ∧
          ∫ ω, Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
            (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω) ∂P ≤
            C * Real.exp (-b * (T : ℝ) ^ (2 * β + 1)) := by
  have hβ0 : 0 < β := by linarith
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  let κ : ℝ := (1 / 2) * (|μ| / 8) ^ (β + 1)
  let γ : ℝ := (1 / 2) * (|μ| / 8) ^ (2 * β)
  have hκ : 0 < κ := by positivity
  have hγ : 0 < γ := by positivity
  obtain ⟨a, T_good, ha, hT_good, hgood_est⟩ :=
    setIntegral_exp_neg_gains_good_le hβ0 hβ1 hε hκ
  obtain ⟨C', b', T_bad, hC', hb', hT_bad, hbad_est⟩ :=
    setIntegral_exp_neg_gains_bad_le hα hβ0 hβ1 hε hγ
  refine ⟨1 + C', min a b', max T_good T_bad, by linarith, lt_min ha hb',
    le_trans hT_good (le_max_left _ _),
    fun {Ω mΩ ℱ B P} hB hcB T hT ↦ ?_⟩
  have hT1 : 1 ≤ (T : ℝ) := (le_trans hT_good (le_max_left _ _)).trans hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp (zero_lt_one.trans_le hT1)
  let X := weakMeanRevFactor α β B
  have hX_adap := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hA_meas : MeasurableSet (goodEventConvex μ X T) :=
    measurableSet_goodEventConvex hX_adap hX_cont μ T
  have hint := integrable_exp_neg_gainsProcess hB hcB hα hβ0 hβ1 hε μ hT_pos
  have hgood := hgood_est hB hcB hα T (goodEventConvex μ X T)
    ((le_max_left _ _).trans hT) hA_meas
    (fun _ hω ↦ goodEventConvex_rpow_bound hβ0 hμ (hX_cont _) hT_pos hω)
  have hbad := hbad_est hB hcB μ T (goodEventConvex μ X T)ᶜ
    ((le_max_right _ _).trans hT) hA_meas.compl
    (goodEventConvex_compl_subset hβ_half hμ hX_cont hT_pos)
  exact ⟨hint, combine_good_bad_exp_moment hC' hT_good hA_meas hint hT hgood hbad⟩

/-- **Section 9 exponential moment upper bound** (`\label{sec:9}`, equations (9.1)–(9.4)):
for $0 < \alpha$, $0 < \beta < 1/2$, $\varepsilon > 0$, and $\mu \ne 0$, there exist constants
$C, b > 0$ and $T_1 \ge 1$ (independent of the filtered Brownian motion) such that for every
horizon $T \ge T_1$,
$\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le C \exp(-b T^{2\beta + 1})$. -/
theorem exp_moment_upper_nonconvex {α β ε μ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ_half : β < 1 / 2) (hε : 0 < ε) (hμ : μ ≠ 0) :
    ∃ C b T₁ : ℝ, 0 < C ∧ 0 < b ∧ 1 ≤ T₁ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        (hB : IsFilteredPreBrownianReal ℱ B P) →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ T : ℝ≥0, T₁ ≤ (T : ℝ) →
          Integrable (fun ω ↦
            Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
              (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω)) P ∧
          ∫ ω, Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
            (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω) ∂P ≤
            C * Real.exp (-b * (T : ℝ) ^ (2 * β + 1)) := by
  have hβ1 : β < 1 := by linarith
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  let κ : ℝ := (|μ| / 8) ^ (β + 1) / 16
  let γ : ℝ := (3 / 16) * (|μ| / 8) ^ (2 * β)
  have hκ : 0 < κ := by positivity
  have hγ : 0 < γ := by positivity
  obtain ⟨a₁, T_good, ha₁, hT_good, hgood_est⟩ :=
    setIntegral_exp_neg_gains_good_le hβ0 hβ1 hε hκ
  obtain ⟨C', b', T_bad, hC', hb', hT_bad, hbad_est⟩ :=
    setIntegral_exp_neg_gains_bad_le hα hβ0 hβ1 hε hγ
  refine ⟨1 + C', min a₁ b', max T_good T_bad, by linarith, lt_min ha₁ hb',
    le_trans hT_good (le_max_left _ _),
    fun {Ω mΩ ℱ B P} hB hcB T hT ↦ ?_⟩
  have hT1 : 1 ≤ (T : ℝ) := (le_trans hT_good (le_max_left _ _)).trans hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp (zero_lt_one.trans_le hT1)
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  have hX_adap := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hG_meas : MeasurableSet (goodEventNonconvex β μ S T) :=
    measurableSet_goodEventNonconvex hX_adap hX_cont hβ0 μ T
  have hint := integrable_exp_neg_gainsProcess hB hcB hα hβ0 hβ1 hε μ hT_pos
  have hgood := hgood_est hB hcB hα T (goodEventNonconvex β μ S T)
    ((le_max_left _ _).trans hT) hG_meas
    (fun _ hω ↦ hω)
  have hbad := hbad_est hB hcB μ T (goodEventNonconvex β μ S T)ᶜ
    ((le_max_right _ _).trans hT) hG_meas.compl
    (goodEventNonconvex_compl_subset hβ0 hμ hX_cont hT_pos)
  exact ⟨hint, combine_good_bad_exp_moment hC' hT_good hG_meas hint hT hgood hbad⟩

/-- **Unified exponential moment upper bound** (`\label{sec:10}`, equation (10.1)):
combining Sections 8 and 9, for all $0 < \alpha$, $0 < \beta < 1$, $\varepsilon > 0$, and
$\mu \ne 0$, there exist constants $C, b > 0$ and $T_0 \ge 1$ such that for all $T \ge T_0$,
$\mathbb{E}[\exp(-V_T^{\beta,\varepsilon})] \le C \exp(-b T^{2\beta + 1})$. -/
theorem exp_moment_upper {α β ε μ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε : 0 < ε) (hμ : μ ≠ 0) :
    ∃ C b T₀ : ℝ, 0 < C ∧ 0 < b ∧ 1 ≤ T₀ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        (hB : IsFilteredPreBrownianReal ℱ B P) →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ T : ℝ≥0, T₀ ≤ (T : ℝ) →
          Integrable (fun ω ↦
            Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
              (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω)) P ∧
          ∫ ω, Real.exp (-gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
            (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω) ∂P ≤
            C * Real.exp (-b * (T : ℝ) ^ (2 * β + 1)) := by
  rcases le_or_gt (1 / 2) β with hge | hlt
  · exact exp_moment_upper_convex hα hge hβ1 hε hμ
  · exact exp_moment_upper_nonconvex hα hβ0 hlt hε hμ

end MainResults

end Papers.arxiv_2610_08631
