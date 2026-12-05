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

public import Papers.arxiv_2610_08631.Model

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Candidate Trading Strategy, Itô Decomposition, and Admissibility (Section 6)

This module formalizes Section 6 (`\label{lem:6.1}`, equations (6.1)–(6.8)) of Balázs Hoffmann and
Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"*
(`arXiv:2610.08631v1`), using standard Lean axioms.

Given parameters $0 < \beta < 1$, $\varepsilon > 0$, and horizon $T > 0$, the candidate strategy
$$H_t^{\beta,\varepsilon,T} := w_T(t)\varphi_\varepsilon(S_t),
\qquad w_T(t) := (T + 1 - t)^\beta - 1,$$
satisfies $H^{\beta,\varepsilon,T} \in \mathcal{A}_T$ and admits the terminal wealth decomposition
$$V_T^{\beta,\varepsilon} = I_1(T) - I_2(T),$$
where $I_1(T) \ge 0$ and $|I_2(T)| \le B_\varepsilon T^{\beta + 1}$.

## Main Definitions

* `Papers.arxiv_2610_08631.candidateWeight`: the weight $w_T(t) = (T + 1 - t)^\beta - 1$ (6.2).
* `Papers.arxiv_2610_08631.candidateStrategy`: the strategy
  $H_t^{\beta,\varepsilon,T} = w_T(t)\varphi_\varepsilon(S_t)$ (6.1).
* `Papers.arxiv_2610_08631.candidateI1`, `Papers.arxiv_2610_08631.candidateI2`: the integrals
  $I_1(T)$ (6.4) and $I_2(T)$ (6.5).
* `Papers.arxiv_2610_08631.candidateConstantB`: the constant
  $B_\varepsilon = \frac{1}{2(\beta + 1)} M_\varepsilon$ (6.6).

## Main Results

* `Papers.arxiv_2610_08631.candidateI1_nonneg`: nonnegativity $I_1(T) \ge 0$.
* `Papers.arxiv_2610_08631.abs_candidateI2_le`: upper bound
  $|I_2(T)| \le B_\varepsilon T^{\beta + 1}$ (6.6).
* `Papers.arxiv_2610_08631.candidateStrategy_isSIntegrableOn`: predictability and
  $S$-integrability of $H^{\beta,\varepsilon,T}$ on $[0, T]$.
* `Papers.arxiv_2610_08631.gainsProcess_candidateStrategy_eq_ae`: Itô decomposition (6.7) of
  $(H^{\beta,\varepsilon,T} \cdot S)_r$ for $0 \le r \le T$.
* `lem_6_1_terminal_wealth_and_admissibility`: Lemma 6.1, combining admissibility
  $H^{\beta,\varepsilon,T} \in \mathcal{A}_T$,
  terminal decomposition (6.3), bound (6.6), and uniform lower bound (6.8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### Definitions (6.1), (6.2), (6.4), (6.5), and (6.6) -/

/-- Time-decaying weight $w_T(t) := (T + 1 - t)^\beta - 1$ from (6.2). -/
noncomputable def candidateWeight (β T t : ℝ) : ℝ :=
  (T + 1 - t) ^ β - 1

/-- Definitional unfolding lemma for `candidateWeight`. -/
theorem candidateWeight_def (β T t : ℝ) :
    candidateWeight β T t = (T + 1 - t) ^ β - 1 := rfl

@[simp]
theorem candidateWeight_self (β T : ℝ) :
    candidateWeight β T T = 0 := by
  simp [candidateWeight]

theorem candidateWeight_nonneg {β T t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ T) :
    0 ≤ candidateWeight β T t := by
  rw [candidateWeight_def]
  have h1 : 1 ≤ T + 1 - t := by linarith
  exact sub_nonneg.mpr (Real.one_le_rpow h1 hβ)

/-- Candidate trading strategy $H_t^{\beta,\varepsilon,T} := w_T(t)\varphi_\varepsilon(S_t)$
from (6.1) and (3.3). -/
noncomputable def candidateStrategy (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  candidateWeight β (T : ℝ) (t : ℝ) * smoothedPower β ε (S t ω)

/-- Definitional unfolding lemma for `candidateStrategy`. -/
theorem candidateStrategy_def (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) :
    candidateStrategy β ε T S = fun (t : ℝ≥0) ω ↦
      candidateWeight β (T : ℝ) (t : ℝ) * smoothedPower β ε (S t ω) := rfl

/-- Drift integral $I_1(T) := \beta \int_0^T (T + 1 - t)^{\beta - 1} F_\varepsilon(S_t)\,dt$
from (6.4). -/
noncomputable def candidateI1 (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  β * ∫ t in Ioc 0 T,
    ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume

/-- Definitional unfolding lemma for `candidateI1`. -/
theorem candidateI1_def (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) :
    candidateI1 β ε T S = fun ω ↦
      β * ∫ (t : ℝ≥0) in Ioc 0 T,
        ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * smoothedPrimitive β ε (S t ω) ∂nnvolume := rfl

/-- Quadratic-variation integral
$I_2(T) := \frac{1}{2} \int_0^T w_T(t) F_\varepsilon''(S_t)\,dt$ from (6.5). -/
noncomputable def candidateI2 (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / 2) * ∫ t in Ioc 0 T,
    candidateWeight β (T : ℝ) (t : ℝ) * deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume

/-- Definitional unfolding lemma for `candidateI2`. -/
theorem candidateI2_def (β ε : ℝ) (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) :
    candidateI2 β ε T S = fun ω ↦
      (1 / 2) * ∫ (t : ℝ≥0) in Ioc 0 T,
        candidateWeight β (T : ℝ) (t : ℝ) *
          deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume := rfl

/-- Constant $B_\varepsilon := \frac{1}{2(\beta + 1)} M_\varepsilon$ from (6.6). -/
noncomputable def candidateConstantB (β ε : ℝ) : ℝ :=
  1 / (2 * (β + 1)) * smoothBoundM β ε

/-- Definitional unfolding lemma for `candidateConstantB`. -/
theorem candidateConstantB_def (β ε : ℝ) :
    candidateConstantB β ε = 1 / (2 * (β + 1)) * smoothBoundM β ε := rfl

theorem candidateConstantB_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    0 < candidateConstantB β ε := by
  rw [candidateConstantB_def]
  exact mul_pos (div_pos zero_lt_one (by linarith)) (smoothBoundM_pos hβ hε)

/-! ### Nonnegativity of $I_1(T)$ and upper bound (6.6) on $|I_2(T)|$ -/

/-- Nonnegativity $I_1(T) \ge 0$ for $0 < \beta < 1$ and $\varepsilon > 0$. -/
theorem candidateI1_nonneg {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (T : ℝ≥0) (S : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ candidateI1 β ε T S ω := by
  rw [candidateI1_def]
  refine mul_nonneg hβ0.le (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
  have hbase : 0 ≤ (T : ℝ) + 1 - (t : ℝ) := by
    have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
    linarith
  exact mul_nonneg (Real.rpow_nonneg hbase _) (smoothedPrimitive_nonneg hβ0 hβ1 hε (S t ω))

private lemma one_add_rpow_le_one_add {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) :
    (1 + s) ^ β ≤ 1 + s ^ β := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [Real.zero_rpow hβ0.ne']
  · have h1s : 0 < 1 + s := by linarith
    have hsplit : (1 + s) ^ β = (1 + s) ^ (β - 1) + s * (1 + s) ^ (β - 1) := by
      have h1 : (1 + s) ^ β = (1 + s) ^ (β - 1) * (1 + s) := by
        rw [← Real.rpow_add_one h1s.ne' (β - 1)]
        ring_nf
      linarith
    have hb1 : (1 + s) ^ (β - 1) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + s)
        (by linarith : β - 1 ≤ 0)
      simpa using h
    have hb2 : s * (1 + s) ^ (β - 1) ≤ s ^ β := by
      have h := Real.rpow_le_rpow_of_nonpos hs' (by linarith : s ≤ 1 + s)
        (by linarith : β - 1 ≤ 0)
      calc
        s * (1 + s) ^ (β - 1) ≤ s * s ^ (β - 1) :=
          mul_le_mul_of_nonneg_left h hs'.le
        _ = s ^ (β - 1) * s := mul_comm _ _
        _ = s ^ β := by
          rw [← Real.rpow_add_one hs'.ne' (β - 1)]
          ring_nf
    linarith

private lemma setIntegral_Ioc_candidateWeight_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (r T : ℝ≥0) (hrT : r ≤ T) :
    ∫ t in Ioc 0 r, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume ≤
      (T : ℝ) ^ (β + 1) / (β + 1) := by
  have hw_cont : Continuous (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ)) := by
    unfold candidateWeight
    refine (Continuous.rpow_const ?_ (fun _ ↦ Or.inr hβ0.le)).sub continuous_const
    exact continuous_const.sub NNReal.continuous_coe
  have hw_int : IntegrableOn (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ))
      (Ioc 0 T) nnvolume :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono_set :
      ∫ t in Ioc 0 r, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume ≤
        ∫ t in Ioc 0 T, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume := by
    refine setIntegral_mono_set hw_int ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hrT))
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      candidateWeight_nonneg hβ0.le (NNReal.coe_le_coe.mpr ht.2)
  have hrew :
      ∫ t in Ioc 0 T, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume =
        ∫ s in (0 : ℝ)..(T : ℝ), ((1 + s) ^ β - 1) := by
    have hpre : Ioc (0 : ℝ≥0) T = ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) := by
      ext t; simp [NNReal.coe_pos]
    rw [hpre, ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map,
      TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) (T : ℝ) ∩ Ici (0 : ℝ) = Ioc (0 : ℝ) (T : ℝ) :=
      inter_eq_left.mpr fun _ hx ↦ le_of_lt hx.1
    rw [hinter, ← intervalIntegral.integral_of_le T.coe_nonneg]
    simp_rw [candidateWeight_def]
    have hsub := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := (T : ℝ)) (fun u : ℝ ↦ (1 + u) ^ β - 1) (T : ℝ)
    have hcongr2 :
        ∫ x in (0 : ℝ)..(T : ℝ), ((1 + ((T : ℝ) - x)) ^ β - 1) =
          ∫ t in (0 : ℝ)..(T : ℝ), (((T : ℝ) + 1 - t) ^ β - 1) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 2
      ring
    rw [← hcongr2, hsub]
    simp
  have h_int1 : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ β - 1) volume 0 (T : ℝ) := by
    refine Continuous.intervalIntegrable ?_ 0 (T : ℝ)
    exact ((continuous_const.add continuous_id).rpow_const
      (fun _ ↦ Or.inr hβ0.le)).sub continuous_const
  have h_int2 : IntervalIntegrable (fun s : ℝ ↦ s ^ β) volume 0 (T : ℝ) :=
    (continuous_id.rpow_const (fun _ ↦ Or.inr hβ0.le)).intervalIntegrable 0 (T : ℝ)
  have hle_int :
      ∫ s in (0 : ℝ)..(T : ℝ), ((1 + s) ^ β - 1) ≤
        ∫ s in (0 : ℝ)..(T : ℝ), s ^ β := by
    refine intervalIntegral.integral_mono_on T.coe_nonneg h_int1 h_int2 fun s hs ↦ ?_
    linarith [one_add_rpow_le_one_add hβ0 hβ1 hs.1]
  have hrpow_eval : ∫ s in (0 : ℝ)..(T : ℝ), s ^ β = (T : ℝ) ^ (β + 1) / (β + 1) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β)), Real.zero_rpow (by linarith),
      sub_zero]
  linarith [hmono_set, hrew, hle_int, hrpow_eval]

private lemma abs_half_integral_candidateWeight_deriv2_le {β ε : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS_cont : Continuous (fun t ↦ S t ω)) {r T : ℝ≥0} (hrT : r ≤ T) :
    |(1 / 2) * ∫ t in Ioc 0 r,
      candidateWeight β (T : ℝ) (t : ℝ) * deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume| ≤
      candidateConstantB β ε * (T : ℝ) ^ (β + 1) := by
  have hw_cont : Continuous (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ)) := by
    unfold candidateWeight
    refine (Continuous.rpow_const ?_ (fun _ ↦ Or.inr hβ0.le)).sub continuous_const
    exact continuous_const.sub NNReal.continuous_coe
  have hF2_cont : Continuous (deriv (deriv (smoothedPrimitive β ε))) := by
    rw [deriv2_smoothedPrimitive hε]
    exact (contDiff_smoothedPowerDeriv hε).continuous
  have hint_prod :
      IntegrableOn (fun t : ℝ≥0 ↦
        candidateWeight β (T : ℝ) (t : ℝ) * deriv (deriv (smoothedPrimitive β ε)) (S t ω))
        (Ioc 0 r) nnvolume :=
    (hw_cont.mul (hF2_cont.comp hS_cont)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_rhs :
      IntegrableOn (fun t : ℝ≥0 ↦ smoothBoundM β ε * candidateWeight β (T : ℝ) (t : ℝ))
        (Ioc 0 r) nnvolume :=
    (continuous_const.mul hw_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have habs_int :
      |∫ t in Ioc 0 r,
        candidateWeight β (T : ℝ) (t : ℝ) *
          deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume| ≤
        smoothBoundM β ε *
          ∫ t in Ioc 0 r, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume := by
    calc
      |∫ t in Ioc 0 r,
          candidateWeight β (T : ℝ) (t : ℝ) *
            deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume|
        ≤ ∫ t in Ioc 0 r,
            |candidateWeight β (T : ℝ) (t : ℝ) *
              deriv (deriv (smoothedPrimitive β ε)) (S t ω)| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ) *
                deriv (deriv (smoothedPrimitive β ε)) (S t ω))
      _ ≤ ∫ t in Ioc 0 r,
            smoothBoundM β ε * candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume := by
          refine setIntegral_mono_on hint_prod.norm hint_rhs measurableSet_Ioc fun t ht ↦ ?_
          have hw_nn : 0 ≤ candidateWeight β (T : ℝ) (t : ℝ) :=
            candidateWeight_nonneg hβ0.le (NNReal.coe_le_coe.mpr (ht.2.trans hrT))
          rw [abs_mul, abs_of_nonneg hw_nn, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (abs_deriv2_smoothedPrimitive_le hβ0 hβ1 hε (S t ω)) hw_nn
      _ = smoothBoundM β ε *
            ∫ t in Ioc 0 r, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume :=
          integral_const_mul _ _
  have hw_bound := setIntegral_Ioc_candidateWeight_le hβ0 hβ1.le r T hrT
  have hM_nn : 0 ≤ smoothBoundM β ε := (smoothBoundM_pos hβ0 hε).le
  have hβ_ne : β + 1 ≠ 0 := by linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), candidateConstantB_def]
  calc
    1 / 2 *
        |∫ t in Ioc 0 r,
          candidateWeight β (T : ℝ) (t : ℝ) *
            deriv (deriv (smoothedPrimitive β ε)) (S t ω) ∂nnvolume|
      ≤ 1 / 2 *
          (smoothBoundM β ε *
            ∫ t in Ioc 0 r, candidateWeight β (T : ℝ) (t : ℝ) ∂nnvolume) :=
        mul_le_mul_of_nonneg_left habs_int (by norm_num)
    _ ≤ 1 / 2 * (smoothBoundM β ε * ((T : ℝ) ^ (β + 1) / (β + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_bound hM_nn) (by norm_num)
    _ = 1 / (2 * (β + 1)) * smoothBoundM β ε * (T : ℝ) ^ (β + 1) := by
        field_simp [hβ_ne]

/-- Equation (6.6): $|I_2(T)| \le B_\varepsilon T^{\beta + 1}$ for every trajectory with
continuous $S_\cdot(\omega)$. -/
theorem abs_candidateI2_le {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (T : ℝ≥0) {S : ℝ≥0 → Ω → ℝ} {ω : Ω} (hS_cont : Continuous (fun t : ℝ≥0 ↦ S t ω)) :
    |candidateI2 β ε T S ω| ≤ candidateConstantB β ε * (T : ℝ) ^ (β + 1) := by
  rw [candidateI2_def]
  exact abs_half_integral_candidateWeight_deriv2_le hβ0 hβ1 hε hS_cont le_rfl

/-! ### Predictability and $S$-integrability of $H^{\beta,\varepsilon,T}$ -/

private lemma continuous_candidateStrategy (β ε : ℝ) (hβ0 : 0 < β) (hε : 0 < ε)
    (T : ℝ≥0) {S : ℝ≥0 → Ω → ℝ} (hS_cont : ∀ ω, Continuous (fun t ↦ S t ω)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ candidateStrategy β ε T S t ω) := by
  have hw_cont : Continuous (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ)) := by
    unfold candidateWeight
    refine (Continuous.rpow_const ?_ (fun _ ↦ Or.inr hβ0.le)).sub continuous_const
    exact continuous_const.sub NNReal.continuous_coe
  exact hw_cont.mul ((contDiff_smoothedPower hε).continuous.comp (hS_cont ω))

private lemma stronglyAdapted_candidateStrategy (β ε : ℝ) (hε : 0 < ε)
    (T : ℝ≥0) {S : ℝ≥0 → Ω → ℝ} (hS_adap : StronglyAdapted ℱ S) :
    StronglyAdapted ℱ (candidateStrategy β ε T S) := fun t ↦
  stronglyMeasurable_const.mul
    ((contDiff_smoothedPower hε).continuous.comp_stronglyMeasurable (hS_adap t))

/-- The candidate strategy $H^{\beta,\varepsilon,T}$ is predictable and $S$-integrable on
$[0, T]$. -/
theorem candidateStrategy_isSIntegrableOn (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε : 0 < ε) (μ : ℝ) (T : ℝ≥0) :
    IsSIntegrableOn ℱ P (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
      (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) := by
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  let θ := marketPriceOfRisk α β μ X
  let H := candidateStrategy β ε T S
  have hX_cont := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hX_adap := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hS_cont := continuous_riskyPrice μ hX_cont
  have hS_adap := stronglyAdapted_riskyPrice μ hX_adap
  have hH_cont := continuous_candidateStrategy β ε hβ0 hε T hS_cont
  have hH_adap := stronglyAdapted_candidateStrategy β ε hε T hS_adap
  have hθ_cont := continuous_marketPriceOfRisk (α := α) hβ0 μ hX_cont
  refine ⟨hH_adap.isStronglyPredictable_of_continuous hH_cont,
    .of_forall fun ω ↦
      ((hH_cont ω).mul (hθ_cont ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    .of_forall fun ω ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hH_cont ω).continuousOn
  exact MemLp.of_bound (hH_cont ω).aestronglyMeasurable C
    (by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)

/-! ### Smooth extension of $w_T$ and Itô decomposition (6.3), (6.7), and (6.8) -/

private lemma hasDerivAt_piecewise_at {f₁ f₂ : ℝ → ℝ} {a d : ℝ}
    (hval : f₁ a = f₂ a) (hd1 : HasDerivAt f₁ d a) (hd2 : HasDerivAt f₂ d a) :
    HasDerivAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) d a := by
  have hleft : HasDerivWithinAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) d (Iic a) a :=
    (hd1.hasDerivWithinAt (s := Iic a)).congr (fun x hx ↦ ite_eq_left hx) (ite_eq_left le_rfl)
  have hright : HasDerivWithinAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) d (Ici a) a := by
    refine (hd2.hasDerivWithinAt (s := Ici a)).congr (fun x hx ↦ ?_) ?_
    · rcases eq_or_lt_of_le hx with rfl | hgt'
      · rw [ite_eq_left le_rfl, hval]
      · exact ite_eq_right (not_le_of_gt hgt')
    · rw [ite_eq_left le_rfl, hval]
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private noncomputable def weightBaseExt (T t : ℝ) : ℝ :=
  if t ≤ T then T + 1 - t
  else if t ≤ T + 1 then 1 / 2 + 1 / 2 * (T + 1 - t) ^ 2
  else 1 / 2

private noncomputable def weightBaseExtDeriv (T t : ℝ) : ℝ :=
  if t ≤ T then -1
  else if t ≤ T + 1 then -(T + 1 - t)
  else 0

private lemma half_le_weightBaseExt (T t : ℝ) :
    1 / 2 ≤ weightBaseExt T t := by
  unfold weightBaseExt
  split_ifs with h1 h2
  · linarith
  · have hsq : 0 ≤ (T + 1 - t) ^ 2 := sq_nonneg _
    linarith
  · exact le_rfl

private lemma weightBaseExt_of_le {T t : ℝ} (ht : t ≤ T) :
    weightBaseExt T t = T + 1 - t := by
  simp [weightBaseExt, ht]

private lemma weightBaseExtDeriv_of_le {T t : ℝ} (ht : t ≤ T) :
    weightBaseExtDeriv T t = -1 := by
  simp [weightBaseExtDeriv, ht]

private lemma continuous_weightBaseExtDeriv (T : ℝ) :
    Continuous (weightBaseExtDeriv T) := by
  unfold weightBaseExtDeriv
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ?_ continuous_const continuous_id continuous_const ?_
    · exact (continuous_const.sub continuous_id).neg
    · intro x hx; linarith
  · intro x hx; rw [ite_eq_left (by linarith)]; linarith

private lemma hasDerivAt_weightBaseExt (T t : ℝ) :
    HasDerivAt (weightBaseExt T) (weightBaseExtDeriv T t) t := by
  let f1 : ℝ → ℝ := fun x ↦ T + 1 - x
  let f2 : ℝ → ℝ := fun x ↦ 1 / 2 + 1 / 2 * (T + 1 - x) ^ 2
  let f3 : ℝ → ℝ := fun _ ↦ 1 / 2
  let g23 : ℝ → ℝ := fun x ↦ if x ≤ T + 1 then f2 x else f3 x
  have hf1_deriv : ∀ x : ℝ, HasDerivAt f1 (-1) x := fun x ↦ by
    convert ((hasDerivAt_const x (T + 1)).sub (hasDerivAt_id x)) using 1
    · ext y; simp [f1]
    · ring
  have hf2_deriv : ∀ x : ℝ, HasDerivAt f2 (-(T + 1 - x)) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ T + 1 - y) (-1) x := by
      convert ((hasDerivAt_const x (T + 1)).sub (hasDerivAt_id x)) using 1
      · ext y; simp
      · ring
    have hpow := hsub.pow 2
    have hmul := (hpow.const_mul (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
    convert hmul using 1
    ring
  have hf3_deriv : ∀ x : ℝ, HasDerivAt f3 0 x := fun x ↦ hasDerivAt_const x (1 / 2)
  have hg23_deriv : ∀ x : ℝ, HasDerivAt g23 (if x ≤ T + 1 then -(T + 1 - x) else 0) x := by
    intro x
    rcases lt_trichotomy x (T + 1) with hlt | heq | hgt
    · have hev : g23 =ᶠ[𝓝 x] f2 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ite_eq_left (le_of_lt hy)
      rw [ite_eq_left hlt.le]
      exact (hf2_deriv x).congr_of_eventuallyEq hev
    · rw [heq, ite_eq_left le_rfl]
      have hd2 : HasDerivAt f2 (-(T + 1 - (T + 1))) (T + 1) := hf2_deriv (T + 1)
      have hd3 : HasDerivAt f3 (-(T + 1 - (T + 1))) (T + 1) := by
        simpa using hf3_deriv (T + 1)
      exact hasDerivAt_piecewise_at (by simp [f2, f3]) hd2 hd3
    · have hev : g23 =ᶠ[𝓝 x] f3 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ ite_eq_right (not_le_of_gt hy)
      rw [ite_eq_right (not_le_of_gt hgt)]
      exact (hf3_deriv x).congr_of_eventuallyEq hev
  have heq_ext : weightBaseExt T = fun x ↦ if x ≤ T then f1 x else g23 x := rfl
  rw [heq_ext]
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hev : (fun x ↦ if x ≤ T then f1 x else g23 x) =ᶠ[𝓝 t] f1 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ite_eq_left (le_of_lt hy)
    have hd : weightBaseExtDeriv T t = -1 := weightBaseExtDeriv_of_le hlt.le
    rw [hd]
    exact (hf1_deriv t).congr_of_eventuallyEq hev
  · have hd : weightBaseExtDeriv T T = -1 := weightBaseExtDeriv_of_le le_rfl
    rw [heq, hd]
    have hg23_at_T : HasDerivAt g23 (-1) T := by
      have h := hg23_deriv T
      rw [ite_eq_left (by linarith : T ≤ T + 1)] at h
      simpa using h
    exact hasDerivAt_piecewise_at
      (by simp [f1, g23, f2, (by linarith : T ≤ T + 1)]; ring)
      (hf1_deriv T) hg23_at_T
  · have hev : (fun x ↦ if x ≤ T then f1 x else g23 x) =ᶠ[𝓝 t] g23 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ ite_eq_right (not_le_of_gt hy)
    have hd : weightBaseExtDeriv T t = if t ≤ T + 1 then -(T + 1 - t) else 0 := by
      simp [weightBaseExtDeriv, not_le_of_gt hgt]
    rw [hd]
    exact (hg23_deriv t).congr_of_eventuallyEq hev

private noncomputable def candidateWeightExt (β T t : ℝ) : ℝ :=
  weightBaseExt T t ^ β - 1

private noncomputable def candidateWeightExtDeriv (β T t : ℝ) : ℝ :=
  β * weightBaseExt T t ^ (β - 1) * weightBaseExtDeriv T t

private lemma candidateWeightExt_of_le {β T t : ℝ} (ht : t ≤ T) :
    candidateWeightExt β T t = candidateWeight β T t := by
  dsimp only [candidateWeightExt]
  rw [weightBaseExt_of_le ht, candidateWeight_def]

private lemma candidateWeightExtDeriv_of_le {β T t : ℝ} (ht : t ≤ T) :
    candidateWeightExtDeriv β T t = -β * (T + 1 - t) ^ (β - 1) := by
  dsimp only [candidateWeightExtDeriv]
  rw [weightBaseExt_of_le ht, weightBaseExtDeriv_of_le ht]
  ring

private lemma hasDerivAt_candidateWeightExt (β T t : ℝ) :
    HasDerivAt (candidateWeightExt β T) (candidateWeightExtDeriv β T t) t := by
  have hpos : 0 < weightBaseExt T t := lt_of_lt_of_le (by norm_num) (half_le_weightBaseExt T t)
  have hpow := (hasDerivAt_weightBaseExt T t).rpow_const (p := β) (Or.inl hpos.ne')
  convert hpow.sub_const (1 : ℝ) using 1
  · rfl
  · dsimp only [candidateWeightExtDeriv]
    ring

private lemma continuous_candidateWeightExtDeriv (β T : ℝ) :
    Continuous (candidateWeightExtDeriv β T) := by
  unfold candidateWeightExtDeriv
  have hbase_cont : Continuous (weightBaseExt T) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_weightBaseExt T t).continuousAt
  have hne : ∀ t : ℝ, weightBaseExt T t ≠ 0 := fun t ↦
    (lt_of_lt_of_le (by norm_num) (half_le_weightBaseExt T t)).ne'
  exact (continuous_const.mul (hbase_cont.rpow_const fun t ↦ Or.inl (hne t))).mul
    (continuous_weightBaseExtDeriv T)

/-- Equation (6.7): Itô pathwise decomposition of the gains process
$(H^{\beta,\varepsilon,T} \cdot S)_r$ on $0 \le r \le T$. -/
theorem gainsProcess_candidateStrategy_eq_ae (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε : 0 < ε) (μ : ℝ) {T : ℝ≥0} (_hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, r ≤ T →
      gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
        (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) r ω =
      candidateWeight β (T : ℝ) (r : ℝ) *
          smoothedPrimitive β ε (riskyPrice μ (weakMeanRevFactor α β B) r ω) +
        β * (∫ t in Ioc 0 r,
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) *
            smoothedPrimitive β ε (riskyPrice μ (weakMeanRevFactor α β B) t ω) ∂nnvolume) -
        (1 / 2) * (∫ t in Ioc 0 r,
          candidateWeight β (T : ℝ) (t : ℝ) *
            deriv (deriv (smoothedPrimitive β ε))
              (riskyPrice μ (weakMeanRevFactor α β B) t ω) ∂nnvolume) := by
  let X := weakMeanRevFactor α β B
  let S := riskyPrice μ X
  let θ := marketPriceOfRisk α β μ X
  let H := candidateStrategy β ε T S
  let F := smoothedPrimitive β ε
  let φ := smoothedPower β ε
  let wExt := candidateWeightExt β (T : ℝ)
  let wExt' := candidateWeightExtDeriv β (T : ℝ)
  have hS_ito := isItoProcess_riskyPrice hB hcB hα hβ0 hβ1 μ
  have hF_c2 : ContDiff ℝ 2 F := (contDiff_smoothedPrimitive hε).of_le (by norm_num)
  have hF_ito := hS_ito.comp_contDiff hF_c2
  have hw_ito : IsItoProcess ℱ B P (fun t _ ↦ wExt (t : ℝ)) (fun t _ ↦ wExt' (t : ℝ)) 0 :=
    isItoProcess_det_time hB (.of_forall hcB) (hasDerivAt_candidateWeightExt β (T : ℝ))
      (continuous_candidateWeightExtDeriv β (T : ℝ))
  have hu_ito := isItoProcess_mul hw_ito hF_ito
  let diffU : ℝ≥0 → Ω → ℝ := fun t ω ↦
    wExt (t : ℝ) * (deriv F (S t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) + F (S t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω
  have hdiffU_eq : diffU = fun (t : ℝ≥0) ω ↦ wExt (t : ℝ) * φ (S t ω) := by
    ext t ω
    simp [diffU, F, φ, deriv_smoothedPrimitive hε]
  have htr_eq : truncateHorizon T H = truncateHorizon T diffU := by
    ext t ω
    by_cases ht : t ≤ T
    · have ht' : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
      rw [truncateHorizon_def, truncateHorizon_def]
      dsimp only
      rw [ite_eq_left ht, ite_eq_left ht, hdiffU_eq]
      dsimp only [H, candidateStrategy, wExt, φ]
      rw [candidateWeightExt_of_le ht']
    · rw [truncateHorizon_def, truncateHorizon_def]
      dsimp only
      rw [ite_eq_right ht, ite_eq_right ht]
  have hgains_eq : gainsProcess hB θ T H = gainsProcess hB θ T diffU := by
    ext t ω
    rw [gainsProcess_def, gainsProcess_def]
    dsimp only
    rw [htr_eq]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hs.2.trans (min_le_right t T))
    rw [hdiffU_eq]
    dsimp only [H, candidateStrategy, wExt, φ]
    rw [candidateWeightExt_of_le hsT]
  have hX_cont := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hS_cont := continuous_riskyPrice μ hX_cont
  have hθ_cont := continuous_marketPriceOfRisk (α := α) hβ0 μ hX_cont
  have hF_cont : Continuous F := (contDiff_smoothedPrimitive hε).continuous
  have hF2_cont : Continuous (deriv (deriv F)) := by
    dsimp only [F]
    rw [deriv2_smoothedPrimitive hε]
    exact (contDiff_smoothedPowerDeriv hε).continuous
  have hw_cont : Continuous (fun t : ℝ≥0 ↦ candidateWeight β (T : ℝ) (t : ℝ)) := by
    unfold candidateWeight
    refine (Continuous.rpow_const ?_ (fun _ ↦ Or.inr hβ0.le)).sub continuous_const
    exact continuous_const.sub NNReal.continuous_coe
  have hgains_diffU :=
    gainsProcess_eq_ae_of_locallyBrownianIntegrable hB (.of_forall hcB) θ (T := T)
      hu_ito.locallyBrownianIntegrable_diff
  filter_upwards [hu_ito.eq_indist, hgains_diffU] with ω hu hg r hrT
  have hrT' : (r : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hrT
  have hU0 : wExt ((0 : ℝ≥0) : ℝ) * F (S 0 ω) = 0 := by
    have hS0 : S 0 ω = 0 := riskyPrice_zero μ (weakMeanRevFactor_zero hα hβ0 hβ1 hcB ω)
    simp [F, hS0]
  have hUr : wExt (r : ℝ) * F (S r ω) = candidateWeight β (T : ℝ) (r : ℝ) * F (S r ω) := by
    dsimp only [wExt]
    rw [candidateWeightExt_of_le hrT']
  have hdiffU_on :
      ∫ t in Ioc 0 r, diffU t ω * θ t ω ∂nnvolume =
        ∫ t in Ioc 0 r, H t ω * θ t ω ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (ht.2.trans hrT)
    rw [hdiffU_eq]
    dsimp only [H, candidateStrategy, wExt, φ]
    rw [candidateWeightExt_of_le htT]
  let fA : ℝ≥0 → ℝ := fun t ↦ H t ω * θ t ω
  let fB : ℝ≥0 → ℝ := fun t ↦
    (1 / 2) * (candidateWeight β (T : ℝ) (t : ℝ) * deriv (deriv F) (S t ω))
  let fC : ℝ≥0 → ℝ := fun t ↦ β * (((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * F (S t ω))
  have hfA_int : IntegrableOn fA (Ioc 0 r) nnvolume := by
    have hH_cont := continuous_candidateStrategy β ε hβ0 hε T hS_cont ω
    exact ((hH_cont.mul (hθ_cont ω)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hfB_int : IntegrableOn fB (Ioc 0 r) nnvolume :=
    ((continuous_const.mul
      (hw_cont.mul (hF2_cont.comp (hS_cont ω)))).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hfC_int : IntegrableOn fC (Ioc 0 r) nnvolume := by
    have hpow_cont :
        ContinuousOn (fun t : ℝ≥0 ↦ ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1)) (Icc 0 r) := by
      refine ContinuousOn.rpow_const
        (continuous_const.sub NNReal.continuous_coe).continuousOn fun t ht ↦ Or.inl ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (ht.2.trans hrT)
      linarith
    exact ((continuousOn_const.mul
      (hpow_cont.mul (hF_cont.comp (hS_cont ω)).continuousOn)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hdrift_eq :
      ∫ t in Ioc 0 r,
        (wExt (t : ℝ) *
            (deriv F (S t ω) * θ t ω +
              1 / 2 * deriv (deriv F) (S t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω ^ 2) +
          F (S t ω) * wExt' (t : ℝ) +
          (0 : ℝ≥0 → Ω → ℝ) t ω * (deriv F (S t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω)) ∂nnvolume =
      (∫ t in Ioc 0 r, H t ω * θ t ω ∂nnvolume) +
        (1 / 2) * (∫ t in Ioc 0 r,
          candidateWeight β (T : ℝ) (t : ℝ) * deriv (deriv F) (S t ω) ∂nnvolume) -
        β * (∫ t in Ioc 0 r,
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) * F (S t ω) ∂nnvolume) := by
    have hcongr :
        ∫ t in Ioc 0 r,
          (wExt (t : ℝ) *
              (deriv F (S t ω) * θ t ω +
                1 / 2 * deriv (deriv F) (S t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω ^ 2) +
            F (S t ω) * wExt' (t : ℝ) +
            (0 : ℝ≥0 → Ω → ℝ) t ω * (deriv F (S t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω)) ∂nnvolume =
        ∫ t in Ioc 0 r, (fA t + fB t - fC t) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (ht.2.trans hrT)
      have hderivF : deriv F (S t ω) = φ (S t ω) := by
        dsimp only [F, φ]
        rw [deriv_smoothedPrimitive hε]
      have hw1 : wExt (t : ℝ) = candidateWeight β (T : ℝ) (t : ℝ) :=
        candidateWeightExt_of_le htT
      have hw2 : wExt' (t : ℝ) = -β * ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) :=
        candidateWeightExtDeriv_of_le htT
      simp only [Pi.one_apply, Pi.zero_apply, fA, fB, fC, H, candidateStrategy]
      rw [hderivF, hw1, hw2]
      ring
    have hsub := integral_sub (hfA_int.add hfB_int) hfC_int
    have hadd := integral_add hfA_int hfB_int
    dsimp only [Pi.add_apply] at hsub
    rw [hcongr, hsub, hadd]
    dsimp only [fA, fB, fC]
    rw [integral_const_mul, integral_const_mul]
  have hu_r := hu r
  have hg_r :
      gainsProcess hB θ T H r ω =
        (∫ t in Ioc 0 r, H t ω * θ t ω ∂nnvolume) + hB.localItoIntegral diffU r ω := by
    rw [hgains_eq, hg r hrT, hdiffU_on]
  dsimp only [X, S, θ, H, F] at hU0 hUr hdrift_eq hg_r ⊢
  linarith [hu_r, hU0, hUr, hdrift_eq, hg_r]

/-- **Lemma 6.1 (Terminal wealth decomposition and admissibility)** (`\label{lem:6.1}`,
equations (6.1)–(6.8)): for $0 < \alpha$, $0 < \beta < 1$, $\varepsilon > 0$, and $T > 0$,
the candidate strategy $H^{\beta,\varepsilon,T}$ lies in $\mathcal{A}_T$, satisfies
$V_T^{\beta,\varepsilon} = I_1(T) - I_2(T)$, obeys $|I_2(T)| \le B_\varepsilon T^{\beta + 1}$,
and satisfies $(H^{\beta,\varepsilon,T} \cdot S)_r \ge -B_\varepsilon T^{\beta + 1}$ for all
$0 \le r \le T$. -/
theorem lem_6_1_terminal_wealth_and_admissibility (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β ε : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hε : 0 < ε) (μ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsAdmissibleStrategy hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
        (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) ∧
      (∀ᵐ ω ∂P,
        gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
          (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω =
        candidateI1 β ε T (riskyPrice μ (weakMeanRevFactor α β B)) ω -
          candidateI2 β ε T (riskyPrice μ (weakMeanRevFactor α β B)) ω) ∧
      (∀ ω,
        |candidateI2 β ε T (riskyPrice μ (weakMeanRevFactor α β B)) ω| ≤
          candidateConstantB β ε * (T : ℝ) ^ (β + 1)) ∧
      (∀ᵐ ω ∂P, ∀ r : ℝ≥0, r ≤ T →
        -candidateConstantB β ε * (T : ℝ) ^ (β + 1) ≤
          gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
            (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) r ω) := by
  have hS_cont :
      ∀ ω, Continuous (fun t ↦ riskyPrice μ (weakMeanRevFactor α β B) t ω) :=
    continuous_riskyPrice μ (continuous_weakMeanRevFactor hα hβ0 hβ1 hcB)
  have hDecomp := gainsProcess_candidateStrategy_eq_ae hB hcB hα hβ0 hβ1 hε μ hT
  have hTerm :
      ∀ᵐ ω ∂P,
        gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
          (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) T ω =
        candidateI1 β ε T (riskyPrice μ (weakMeanRevFactor α β B)) ω -
          candidateI2 β ε T (riskyPrice μ (weakMeanRevFactor α β B)) ω := by
    filter_upwards [hDecomp] with ω hω
    have hT_eq := hω T le_rfl
    rw [candidateWeight_self, zero_mul, zero_add] at hT_eq
    simpa only [candidateI1_def, candidateI2_def] using hT_eq
  have hLow :
      ∀ᵐ ω ∂P, ∀ r : ℝ≥0, r ≤ T →
        -candidateConstantB β ε * (T : ℝ) ^ (β + 1) ≤
          gainsProcess hB (marketPriceOfRisk α β μ (weakMeanRevFactor α β B)) T
            (candidateStrategy β ε T (riskyPrice μ (weakMeanRevFactor α β B))) r ω := by
    filter_upwards [hDecomp] with ω hω r hrT
    have h1 :
        0 ≤ candidateWeight β (T : ℝ) (r : ℝ) *
          smoothedPrimitive β ε (riskyPrice μ (weakMeanRevFactor α β B) r ω) :=
      mul_nonneg (candidateWeight_nonneg hβ0.le (NNReal.coe_le_coe.mpr hrT))
        (smoothedPrimitive_nonneg hβ0 hβ1 hε _)
    have h2 :
        0 ≤ β * (∫ t in Ioc 0 r,
          ((T : ℝ) + 1 - (t : ℝ)) ^ (β - 1) *
            smoothedPrimitive β ε
              (riskyPrice μ (weakMeanRevFactor α β B) t ω) ∂nnvolume) := by
      refine mul_nonneg hβ0.le (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
      have hbase : 0 ≤ (T : ℝ) + 1 - (t : ℝ) := by
        have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (ht.2.trans hrT)
        linarith
      exact mul_nonneg (Real.rpow_nonneg hbase _) (smoothedPrimitive_nonneg hβ0 hβ1 hε _)
    have h3 :
        (1 / 2) * (∫ t in Ioc 0 r,
          candidateWeight β (T : ℝ) (t : ℝ) *
            deriv (deriv (smoothedPrimitive β ε))
              (riskyPrice μ (weakMeanRevFactor α β B) t ω) ∂nnvolume) ≤
        candidateConstantB β ε * (T : ℝ) ^ (β + 1) :=
      (le_abs_self _).trans
        (abs_half_integral_candidateWeight_deriv2_le hβ0 hβ1 hε (hS_cont ω) hrT)
    linarith [hω r hrT, h1, h2, h3]
  exact ⟨⟨candidateStrategy_isSIntegrableOn hB hcB hα hβ0 hβ1 hε μ T,
    candidateConstantB β ε * (T : ℝ) ^ (β + 1), by simpa [neg_mul] using hLow⟩,
    hTerm,
    fun ω ↦ abs_candidateI2_le hβ0 hβ1 hε T (hS_cont ω),
    hLow⟩

end Papers.arxiv_2610_08631
