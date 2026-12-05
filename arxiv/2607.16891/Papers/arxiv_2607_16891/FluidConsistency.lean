module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Aswin Chandrasekaran,
  "Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
  Relocating, Clock-Constrained Resources",
  arXiv:2607.16891 (v1), https://arxiv.org/abs/2607.16891v1.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2607_16891/README.md.
-/

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.CertifiedGaps
public import Papers.arxiv_2607_16891.FluidLP
public import Papers.arxiv_2607_16891.ArrivalConcentration
public import Papers.arxiv_2607_16891.DualStability
public import Papers.arxiv_2607_16891.FleetCoupling
public import Papers.arxiv_2607_16891.OccupancyTracking
public import Papers.arxiv_2607_16891.ValueLedger
public import Papers.arxiv_2607_16891.FluidExpectations

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic


/-!
# Subcritical Fluid Consistency of the Soft-Margin Dual-Price Policy

This module formalizes Appendix A.6 (Proposition 2) and Section 5.2
(Theorem 2) of Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for
Real-Time Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"*
(`arXiv:2607.16891v1`), using standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Appendix A.6, Proposition 2**:
  `integral_abs_policyValue_compl_E1_le`, `integral_abs_policyValue_compl_E2_le`,
  `integral_policyValue_good_ge`, `expectedPolicyValue_ge_fluid_sub_oK`.
* **Section 5.2, Theorem 2**: `subcritical_fluid_consistency`.
* **End-to-end training-to-evaluation corollary**:
  `eventually_measureReal_compl_goodTable_le_from_training_poisson`,
  `subcritical_fluid_consistency_from_training_poisson`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Part 3: Appendix A.6, Proposition 2 -/

section ValueLedgerExpectation

variable {M L Ω_tr Ω_ev : Type*} {T : ℕ}

private lemma exists_arrivalRate_bound [Finite L] (net : FluidNetworkData M L T)
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    ∃ lamMax : ℝ, 0 < lamMax ∧ ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax := by
  have : Fintype L := Fintype.ofFinite L
  refine ⟨(∑ l : L, ∑ h : Fin T, net.arrivalRate l h) + 1, ?_, fun l h ↦ ?_⟩
  · linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ hnonneg l h]
  · have h1 : net.arrivalRate l h ≤ ∑ h' : Fin T, net.arrivalRate l h' :=
      Finset.single_le_sum (f := fun h' : Fin T ↦ net.arrivalRate l h')
        (fun h' _ ↦ hnonneg l h') (Finset.mem_univ h)
    have h2 : (∑ h' : Fin T, net.arrivalRate l h') ≤
        ∑ l' : L, ∑ h' : Fin T, net.arrivalRate l' h' :=
      Finset.single_le_sum (f := fun l' : L ↦ ∑ h' : Fin T, net.arrivalRate l' h')
        (fun l' _ ↦ Finset.sum_nonneg fun h' _ ↦ hnonneg l' h') (Finset.mem_univ l)
    linarith

/-- Proposition 2, Step 1 (Cauchy–Schwarz tail truncation on `E_1^c`):
`∫_{Ω_tr × E_1^c} |V^{π^ε}| ≤ √(2 (rMax^2 C_{N,2} + (|ω| VMax)^2)) · √(2 |L|) = O(1)` whenever
`K ≥ 1` and `Pr(E_1^c) ≤ 2 |L| / K^2`. -/
theorem integral_abs_policyValue_compl_E1_le [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) {K : ℕ} (hK : 1 ≤ K) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    {lamMax rMax VMax : ℝ}
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax)
    (hlam : 0 ≤ lamMax) (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev))
    (hE1_prob : μ_ev.real (arrivalConcEvent net K Y_ev lamMax)ᶜ ≤
      2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2) :
    let C_N2 : ℝ := (Fintype.card L : ℝ) ^ 2 * ((lamMax * (T : ℝ)) ^ 2 + lamMax * (T : ℝ))
    ∫ p in Set.univ ×ˢ (arrivalConcEvent net K Y_ev lamMax)ᶜ,
        |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev) ≤
      Real.sqrt (2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2)) *
        Real.sqrt (2 * (Fintype.card L : ℝ)) := by
  dsimp only
  set C_N2 : ℝ := (Fintype.card L : ℝ) ^ 2 * ((lamMax * (T : ℝ)) ^ 2 + lamMax * (T : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hmem : MemLp (policyValue net initMarket evalStream lamHat What eps K) 2 (μ_tr.prod μ_ev) :=
    memLp_two_policyValue net K Y_ev initMarket evalStream lamHat What eps hY_ev hnonneg hrMax
      hrew_bd hV_bd hstream hmeas
  have hcs := setIntegral_abs_le_sqrt_mul_sqrt
    (S := Set.univ ×ˢ (arrivalConcEvent net K Y_ev lamMax)ᶜ) hmem
  have hmeas_prod : (μ_tr.prod μ_ev).real (Set.univ ×ˢ (arrivalConcEvent net K Y_ev lamMax)ᶜ) =
      μ_ev.real (arrivalConcEvent net K Y_ev lamMax)ᶜ := by
    simp [Measure.real, Measure.prod_prod]
  have hsq_bd :
      ∫ p, (policyValue net initMarket evalStream lamHat What eps K p) ^ 2 ∂(μ_tr.prod μ_ev) ≤
        2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2) * (K : ℝ) ^ 2 := by
    have htot_mem : MemLp (fun p : Ω_tr × Ω_ev ↦ totalArrivalCount net K Y_ev p.2) 2
        (μ_tr.prod μ_ev) :=
      (memLp_two_totalArrivalCount net K Y_ev hY_ev hnonneg).comp_measurePreserving
        (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev))
    have htot_sq_int : Integrable (fun p : Ω_tr × Ω_ev ↦
        (totalArrivalCount net K Y_ev p.2) ^ 2) (μ_tr.prod μ_ev) := htot_mem.integrable_sq
    have hrhs_int : Integrable (fun p : Ω_tr × Ω_ev ↦
        2 * (rMax ^ 2 * (totalArrivalCount net K Y_ev p.2) ^ 2 +
          (|net.omega| * VMax * (K : ℝ)) ^ 2)) (μ_tr.prod μ_ev) :=
      ((htot_sq_int.const_mul (rMax ^ 2)).add (integrable_const _)).const_mul 2
    have hae_sq :
        (fun p ↦ (policyValue net initMarket evalStream lamHat What eps K p) ^ 2)
          ≤ᵐ[μ_tr.prod μ_ev]
        fun p ↦ 2 * (rMax ^ 2 * (totalArrivalCount net K Y_ev p.2) ^ 2 +
          (|net.omega| * VMax * (K : ℝ)) ^ 2) := by
      filter_upwards [ae_abs_policyValue_le net K Y_ev initMarket evalStream lamHat What eps hrMax
        hrew_bd hV_bd hstream] with p hbd
      set a := rMax * totalArrivalCount net K Y_ev p.2
      set b := |net.omega| * VMax * (K : ℝ)
      have hp_sq :
          (policyValue net initMarket evalStream lamHat What eps K p) ^ 2 ≤ (a + b) ^ 2 := by
        rw [← sq_abs (policyValue net initMarket evalStream lamHat What eps K p)]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      have h2ab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have ha_sq : a ^ 2 = rMax ^ 2 * (totalArrivalCount net K Y_ev p.2) ^ 2 := by
        dsimp [a]; ring
      linarith
    have htot_sq_prod :
        ∫ p : Ω_tr × Ω_ev, (totalArrivalCount net K Y_ev p.2) ^ 2 ∂(μ_tr.prod μ_ev) =
          ∫ ω_ev, (totalArrivalCount net K Y_ev ω_ev) ^ 2 ∂μ_ev := by
      rw [MeasureTheory.integral_prod _ htot_sq_int]
      simp
    have hN2 := integral_sq_totalArrivalCount_le_of_le net K Y_ev hY_ev hnonneg hle
    have hN2_K2 : (Fintype.card L : ℝ) ^ 2 *
        (((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 + (K : ℝ) * (lamMax * (T : ℝ))) ≤
        C_N2 * (K : ℝ) ^ 2 := by
      dsimp only [C_N2]
      have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hterm : (K : ℝ) * (lamMax * (T : ℝ)) ≤ (K : ℝ) ^ 2 * (lamMax * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_le_K2 (by positivity)
      have hmul := mul_le_mul_of_nonneg_left
        (show ((K : ℝ) * (lamMax * (T : ℝ))) ^ 2 + (K : ℝ) * (lamMax * (T : ℝ)) ≤
            ((lamMax * (T : ℝ)) ^ 2 + lamMax * (T : ℝ)) * (K : ℝ) ^ 2 by nlinarith)
        (sq_nonneg (Fintype.card L : ℝ))
      linarith
    calc
      ∫ p, (policyValue net initMarket evalStream lamHat What eps K p) ^ 2 ∂(μ_tr.prod μ_ev)
        ≤ ∫ p, 2 * (rMax ^ 2 * (totalArrivalCount net K Y_ev p.2) ^ 2 +
            (|net.omega| * VMax * (K : ℝ)) ^ 2) ∂(μ_tr.prod μ_ev) :=
          MeasureTheory.integral_mono_ae hmem.integrable_sq hrhs_int hae_sq
      _ = 2 * (rMax ^ 2 * (∫ ω_ev, (totalArrivalCount net K Y_ev ω_ev) ^ 2 ∂μ_ev) +
            (|net.omega| * VMax * (K : ℝ)) ^ 2) := by
          rw [integral_const_mul,
            integral_add (htot_sq_int.const_mul (rMax ^ 2)) (integrable_const _),
            integral_const_mul, htot_sq_prod, integral_const, probReal_univ, one_smul]
      _ ≤ 2 * (rMax ^ 2 * (C_N2 * (K : ℝ) ^ 2) + (|net.omega| * VMax * (K : ℝ)) ^ 2) := by
          have h1 := le_trans hN2 hN2_K2
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg rMax)
          linarith
      _ = 2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2) * (K : ℝ) ^ 2 := by ring
  have hC_nn : 0 ≤ 2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2) := by positivity
  calc
    ∫ p in Set.univ ×ˢ (arrivalConcEvent net K Y_ev lamMax)ᶜ,
        |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev)
      ≤ Real.sqrt (∫ p, (policyValue net initMarket evalStream lamHat What eps K p) ^ 2
          ∂(μ_tr.prod μ_ev)) *
        Real.sqrt ((μ_tr.prod μ_ev).real (Set.univ ×ˢ (arrivalConcEvent net K Y_ev lamMax)ᶜ)) := hcs
    _ ≤ Real.sqrt (2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2) * (K : ℝ) ^ 2) *
        Real.sqrt (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2) := by
        rw [hmeas_prod]
        exact mul_le_mul (Real.sqrt_le_sqrt hsq_bd) (Real.sqrt_le_sqrt hE1_prob)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2)) *
        Real.sqrt (2 * (Fintype.card L : ℝ)) := by
        rw [Real.sqrt_mul hC_nn, Real.sqrt_div (by positivity), Real.sqrt_sq hKpos.le]
        field_simp [hKpos.ne']

/-- Proposition 2, Step 2 (independence / Fubini tail truncation on `E_2^c`):
`∫_{E_2^c × Ω_ev} |V^{π^ε}| ≤ Pr(E_2^c) · (rMax K ∑_l μ_l(T) + |ω| VMax K)`. -/
theorem integral_abs_policyValue_compl_E2_le [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (E2 : Set Ω_tr) {rMax VMax : ℝ}
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev)) :
    ∫ p in E2ᶜ ×ˢ Set.univ,
        |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev) ≤
      μ_tr.real E2ᶜ *
        (rMax * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) +
          |net.omega| * VMax * (K : ℝ)) := by
  have hint_pol : Integrable (fun p ↦ |policyValue net initMarket evalStream lamHat What eps K p|)
      (μ_tr.prod μ_ev) :=
    (integrable_policyValue net K Y_ev initMarket evalStream lamHat What eps hY_ev hnonneg hrMax
      hrew_bd hV_bd hstream hmeas).abs
  have hint_tot_ev : Integrable (fun ω_ev ↦ rMax * totalArrivalCount net K Y_ev ω_ev +
      |net.omega| * VMax * (K : ℝ)) μ_ev :=
    ((integrable_totalArrivalCount net K Y_ev hY_ev hnonneg).const_mul rMax).add
      (integrable_const _)
  have hint_rhs : Integrable (fun p : Ω_tr × Ω_ev ↦ rMax * totalArrivalCount net K Y_ev p.2 +
      |net.omega| * VMax * (K : ℝ)) (μ_tr.prod μ_ev) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hint_tot_ev).comp_measurePreserving
        (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev)))
  have hae_res : (fun p ↦ |policyValue net initMarket evalStream lamHat What eps K p|)
      ≤ᵐ[(μ_tr.prod μ_ev).restrict (E2ᶜ ×ˢ Set.univ)]
      fun p ↦ rMax * totalArrivalCount net K Y_ev p.2 + |net.omega| * VMax * (K : ℝ) :=
    ae_restrict_of_ae (ae_abs_policyValue_le net K Y_ev initMarket evalStream lamHat What eps hrMax
      hrew_bd hV_bd hstream)
  have hprod_eq : (μ_tr.prod μ_ev).restrict (E2ᶜ ×ˢ Set.univ) =
      (μ_tr.restrict E2ᶜ).prod μ_ev :=
    (Measure.restrict_prod_eq_prod_univ E2ᶜ).symm
  calc
    ∫ p in E2ᶜ ×ˢ Set.univ,
        |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev)
      ≤ ∫ p in E2ᶜ ×ˢ Set.univ,
          (rMax * totalArrivalCount net K Y_ev p.2 + |net.omega| * VMax * (K : ℝ))
          ∂(μ_tr.prod μ_ev) :=
        MeasureTheory.integral_mono_ae hint_pol.integrableOn hint_rhs.integrableOn hae_res
    _ = ∫ _ω_tr, (∫ ω_ev,
          (rMax * totalArrivalCount net K Y_ev ω_ev + |net.omega| * VMax * (K : ℝ)) ∂μ_ev)
          ∂(μ_tr.restrict E2ᶜ) := by
        have hint_rhs_res : Integrable (fun p : Ω_tr × Ω_ev ↦
            rMax * totalArrivalCount net K Y_ev p.2 + |net.omega| * VMax * (K : ℝ))
            ((μ_tr.restrict E2ᶜ).prod μ_ev) := by
          rw [← hprod_eq]; exact hint_rhs.integrableOn
        rw [hprod_eq, MeasureTheory.integral_prod _ hint_rhs_res]
    _ = μ_tr.real E2ᶜ *
          (rMax * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) +
            |net.omega| * VMax * (K : ℝ)) := by
        have hinner : ∫ ω_ev, (rMax * totalArrivalCount net K Y_ev ω_ev +
              |net.omega| * VMax * (K : ℝ)) ∂μ_ev =
            rMax * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) +
              |net.omega| * VMax * (K : ℝ) := by
          rw [integral_add ((integrable_totalArrivalCount net K Y_ev hY_ev hnonneg).const_mul rMax)
              (integrable_const _),
            integral_const_mul, integral_totalArrivalCount net K Y_ev hY_ev hnonneg,
            integral_const, probReal_univ, one_smul]
          ring
        rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hinner]
        rfl

/-- Proposition 2, Step 3 (good-event integral lower bound on `E_good = E_2 × E_1`). -/
theorem integral_policyValue_good_ge [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (E2 : Set Ω_tr) {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta deltaK initErr lamMax rMax VMax : ℝ}
    (hvalid : IsValidFluidNetwork net) (hd : IsFluidDualFeasible net d)
    (hcs : SatisfiesFluidCompSlack net u d) (hsub : IsSubcriticalFluid net u zMin)
    (hsep : ThresholdSeparation net u d eta)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hE2_good : ∀ ω_tr ∈ E2, IsGoodTableEvent net d (lamHat K ω_tr) (What K ω_tr) deltaK)
    (hdeltaK : 0 ≤ deltaK)
    (hrew : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤ deltaK)
    (hmarg_low : 3 * deltaK ≤ eps K) (hmarg_high : 2 * deltaK + eps K < eta)
    (hinit : (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hbig : 4 * (Fintype.card L : ℝ) * (T : ℝ) * arrivalConcThreshold lamMax T K + initErr <
      zMin * (K : ℝ) / 2)
    (hminK : 1 ≤ zMin * (K : ℝ) / 2)
    (hrMax : 0 ≤ rMax) (hVMax : 0 ≤ VMax)
    (hmean_bd : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hE2_meas : NullMeasurableSet E2 μ_tr)
    (hpol_int : Integrable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev)) :
    let E_good : Set (Ω_tr × Ω_ev) := E2 ×ˢ arrivalConcEvent net K Y_ev lamMax
    let aK : ℝ := arrivalConcThreshold lamMax T K
    (μ_tr.prod μ_ev).real E_good *
        ((K : ℝ) * fluidObj net u -
          (2 * (Fintype.card L : ℝ) * (T : ℝ) * (rMax + 2 * |net.omega| * VMax)) * aK -
          |net.omega| * VMax * initErr) -
        deltaK * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) ≤
      ∫ p in E_good, policyValue net initMarket evalStream lamHat What eps K p
        ∂(μ_tr.prod μ_ev) := by
  dsimp only
  set E1 : Set Ω_ev := arrivalConcEvent net K Y_ev lamMax
  set E_good : Set (Ω_tr × Ω_ev) := E2 ×ˢ E1
  set aK : ℝ := arrivalConcThreshold lamMax T K
  set C0 : ℝ := (K : ℝ) * fluidObj net u -
    (2 * (Fintype.card L : ℝ) * (T : ℝ) * (rMax + 2 * |net.omega| * VMax)) * aK -
    |net.omega| * VMax * initErr
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hE1_meas : NullMeasurableSet E1 μ_ev :=
    (measurableSet_arrivalConcEvent net K Y_ev lamMax hY_ev hvalid'.2.2.1).nullMeasurableSet
  have hEgood_meas : NullMeasurableSet E_good (μ_tr.prod μ_ev) :=
    (hE2_meas.preimage (MeasureTheory.measurePreserving_fst (μ := μ_tr)
      (ν := μ_ev)).quasiMeasurePreserving).inter
      (hE1_meas.preimage (MeasureTheory.measurePreserving_snd (μ := μ_tr)
        (ν := μ_ev)).quasiMeasurePreserving)
  have hae_ev : ∀ᵐ ω_ev ∂μ_ev,
      (∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) ∧
      ((evalStream K ω_ev).1 : ℝ) = totalArrivalCount net K Y_ev ω_ev :=
    hstream.and (ae_arrivalCount_eq_totalArrivalCount net K Y_ev evalStream hstream)
  have hae_prod : ∀ᵐ p : Ω_tr × Ω_ev ∂(μ_tr.prod μ_ev),
      (∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        streamLaneArrivals (evalStream K p.2).2 l t = laneCount net K Y_ev l t p.2) ∧
      ((evalStream K p.2).1 : ℝ) = totalArrivalCount net K Y_ev p.2 :=
    (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev)).quasiMeasurePreserving.ae hae_ev
  have hae_good : (fun p : Ω_tr × Ω_ev ↦ C0 - deltaK * totalArrivalCount net K Y_ev p.2)
      ≤ᵐ[(μ_tr.prod μ_ev).restrict E_good]
      policyValue net initMarket evalStream lamHat What eps K := by
    filter_upwards [ae_restrict_of_ae hae_prod,
      ae_restrict_mem₀ hEgood_meas] with p ⟨hstr_p, hN_p⟩ ⟨hE2_p, hE1_p⟩
    have hE1_stream : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
        |streamLaneArrivals (evalStream K p.2).2 l t -
          (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK := fun l t ht ↦ by
      rw [hstr_p l t ht, ← fluidCumArrival_def]
      exact (mem_arrivalConcEvent_iff net K Y_ev lamMax p.2).mp hE1_p l t ht
    have hge := jointPlanValue_streamDualPricePolicy_ge_of_good net (initMarket K)
      (evalStream K p.2).2 hvalid hd hcs hsub hsep hpos (hE2_good p.1 hE2_p) (hrew p.2)
      hmarg_low hmarg_high (arrivalConcThreshold_nonneg lamMax T K) hE1_stream hinit hbig hminK
      hrMax hVMax hmean_bd hV_bd
    rw [hN_p] at hge
    rw [policyValue_apply]
    dsimp only [C0]
    linarith
  have htot_int : Integrable (fun p : Ω_tr × Ω_ev ↦ deltaK * totalArrivalCount net K Y_ev p.2)
      (μ_tr.prod μ_ev) := by
    have h1 : Integrable (fun ω_ev ↦ deltaK * totalArrivalCount net K Y_ev ω_ev) μ_ev :=
      (integrable_totalArrivalCount net K Y_ev hY_ev hvalid'.2.2.1).const_mul deltaK
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr h1).comp_measurePreserving
        (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev)))
  have htot_nn : ∀ p : Ω_tr × Ω_ev, 0 ≤ deltaK * totalArrivalCount net K Y_ev p.2 := fun p ↦
    mul_nonneg hdeltaK (nonneg_totalArrivalCount net K Y_ev hY_ev hvalid'.2.2.1 p.2)
  have htot_res_le : ∫ p in E_good, deltaK * totalArrivalCount net K Y_ev p.2 ∂(μ_tr.prod μ_ev) ≤
      deltaK * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) := by
    calc
      ∫ p in E_good, deltaK * totalArrivalCount net K Y_ev p.2 ∂(μ_tr.prod μ_ev)
        ≤ ∫ p, deltaK * totalArrivalCount net K Y_ev p.2 ∂(μ_tr.prod μ_ev) :=
          setIntegral_le_integral htot_int (Filter.Eventually.of_forall htot_nn)
      _ = ∫ ω_ev, deltaK * totalArrivalCount net K Y_ev ω_ev ∂μ_ev := by
          rw [MeasureTheory.integral_prod _ htot_int]; simp
      _ = deltaK * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) := by
          rw [integral_const_mul, integral_totalArrivalCount net K Y_ev hY_ev hvalid'.2.2.1]; ring
  have hlow_int :
      IntegrableOn (fun p : Ω_tr × Ω_ev ↦ C0 - deltaK * totalArrivalCount net K Y_ev p.2)
        E_good (μ_tr.prod μ_ev) :=
    (integrable_const C0).integrableOn.sub htot_int.integrableOn
  have hmono := MeasureTheory.integral_mono_ae hlow_int hpol_int.integrableOn hae_good
  rw [integral_sub (integrable_const C0).integrableOn htot_int.integrableOn,
    integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hmono
  change (μ_tr.prod μ_ev).real E_good * C0 -
      ∫ p in E_good, deltaK * totalArrivalCount net K Y_ev p.2 ∂(μ_tr.prod μ_ev) ≤
      ∫ p in E_good, policyValue net initMarket evalStream lamHat What eps K p
        ∂(μ_tr.prod μ_ev) at hmono
  linarith

/-- Appendix A.6, Proposition 2: under subcriticality (A1), threshold
separation (A3'), vanishing dispersion `δ_K → 0`, admissible soft margins `3 δ_K ≤ ε_K` and
`2 δ_K + ε_K < η`, and good frozen tables with `Pr(E_2^c) → 0`, the online dual-price policy
satisfies `V^{π^ε}(K) ≥ K v_fluid - o(K)`. -/
theorem expectedPolicyValue_ge_fluid_sub_oK [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (E2 : ℕ → Set Ω_tr) {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta initErr : ℝ} {delta : ℕ → ℝ}
    (hvalid : IsValidFluidNetwork net) (hd : IsFluidDualFeasible net d)
    (hcs : SatisfiesFluidCompSlack net u d) (hsub : IsSubcriticalFluid net u zMin)
    (hsep : ThresholdSeparation net u d eta)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hstream : ∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hdelta_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta K)
    (hdelta_tend : Tendsto delta Filter.atTop (𝓝 0))
    (hrew : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤ delta K)
    (heps_low : ∀ᶠ K : ℕ in Filter.atTop, 3 * delta K ≤ eps K)
    (heps_high : ∀ᶠ K : ℕ in Filter.atTop, 2 * delta K + eps K < eta)
    (hinit : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hE2_meas : ∀ᶠ K : ℕ in Filter.atTop, NullMeasurableSet (E2 K) μ_tr)
    (hE2_good : ∀ᶠ K : ℕ in Filter.atTop, ∀ ω_tr ∈ E2 K,
      IsGoodTableEvent net d (lamHat K ω_tr) (What K ω_tr) (delta K))
    (hE2_prob : Tendsto (fun K : ℕ ↦ μ_tr.real (E2 K)ᶜ) Filter.atTop (𝓝 0))
    (hmeas_pol : ∀ K : ℕ, AEStronglyMeasurable
      (policyValue net initMarket evalStream lamHat What eps K) (μ_tr.prod μ_ev)) :
    ∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) * fluidObj net u - ε * (K : ℝ) ≤
        expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K := by
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hsub' := (isSubcriticalFluid_def net u zMin).1 hsub
  obtain ⟨lamMax, hlam_pos, hlam_le⟩ := exists_arrivalRate_bound net hvalid'.2.2.1
  let VMax : ℝ := ∑ m : M, |net.termVal m|
  have hVMax : 0 ≤ VMax := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hV_bd : ∀ m : M, |net.termVal m| ≤ VMax := fun m ↦
    Finset.single_le_sum (f := fun m' : M ↦ |net.termVal m'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m)
  let rMax : ℝ := (∑ l : L, ∑ h : Fin T, |net.meanReward l h|) + 1
  have hrMax : 0 ≤ rMax := by
    dsimp [rMax]
    linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ abs_nonneg (net.meanReward l h)]
  have hmean_bd_sub : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax - 1 := fun l h ↦ by
    dsimp [rMax]
    have h1 : |net.meanReward l h| ≤ ∑ h' : Fin T, |net.meanReward l h'| :=
      Finset.single_le_sum (f := fun h' : Fin T ↦ |net.meanReward l h'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ h)
    have h2 : (∑ h' : Fin T, |net.meanReward l h'|) ≤
        ∑ l' : L, ∑ h' : Fin T, |net.meanReward l' h'| :=
      Finset.single_le_sum (f := fun l' : L ↦ ∑ h' : Fin T, |net.meanReward l' h'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    linarith
  have hmean_bd : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax := fun l h ↦ by
    linarith [hmean_bd_sub l h]
  let C_arr : ℝ := ∑ l : L, fluidCumArrival net l (T : ℝ)
  let C_a : ℝ := 2 * (Fintype.card L : ℝ) * (T : ℝ) * (rMax + 2 * |net.omega| * VMax)
  let C_N2 : ℝ := (Fintype.card L : ℝ) ^ 2 * ((lamMax * (T : ℝ)) ^ 2 + lamMax * (T : ℝ))
  let C_tail1 : ℝ :=
    Real.sqrt (2 * (rMax ^ 2 * C_N2 + (|net.omega| * VMax) ^ 2)) *
      Real.sqrt (2 * (Fintype.card L : ℝ))
  let C_tail2 : ℝ := rMax * C_arr + |net.omega| * VMax
  have hinitErr_nn : 0 ≤ initErr := by
    obtain ⟨K0, hK0⟩ := hinit.exists
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hK0
  have haK_div_tend : Tendsto (fun K : ℕ ↦ arrivalConcThreshold lamMax T K / (K : ℝ))
      Filter.atTop (𝓝 0) := tendsto_arrivalConcThreshold_div lamMax T hlam_pos.le
  have hE1_tail_tend : Tendsto (fun K : ℕ ↦ 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
    have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hpow
  have hbig_ev : ∀ᶠ K : ℕ in Filter.atTop,
      4 * (Fintype.card L : ℝ) * (T : ℝ) * arrivalConcThreshold lamMax T K + initErr <
        zMin * (K : ℝ) / 2 := by
    have hlt_tend : Tendsto (fun K : ℕ ↦
        4 * (Fintype.card L : ℝ) * (T : ℝ) * (arrivalConcThreshold lamMax T K / (K : ℝ)) +
          initErr / (K : ℝ)) Filter.atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ ↦
          4 * (Fintype.card L : ℝ) * (T : ℝ) * (arrivalConcThreshold lamMax T K / (K : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa using haK_div_tend.const_mul (4 * (Fintype.card L : ℝ) * (T : ℝ))
      have h2 : Tendsto (fun K : ℕ ↦ initErr / (K : ℝ)) Filter.atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    filter_upwards [hlt_tend.eventually (Iio_mem_nhds (half_pos hsub'.1)),
      eventually_ge_atTop (1 : ℕ)] with K hlt hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hmul := mul_lt_mul_of_pos_right hlt hKpos
    have hrew_lhs : (4 * (Fintype.card L : ℝ) * (T : ℝ) *
          (arrivalConcThreshold lamMax T K / (K : ℝ)) + initErr / (K : ℝ)) * (K : ℝ) =
        4 * (Fintype.card L : ℝ) * (T : ℝ) * arrivalConcThreshold lamMax T K + initErr := by
      field_simp [hKpos.ne']
    linarith
  have hminK_ev : ∀ᶠ K : ℕ in Filter.atTop, 1 ≤ zMin * (K : ℝ) / 2 := by
    have htend : Tendsto (fun K : ℕ ↦ (2 / zMin) / (K : ℝ)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Iio_mem_nhds zero_lt_one),
      eventually_ge_atTop (1 : ℕ)] with K hlt hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have h2 : 2 / zMin < (K : ℝ) := (div_lt_one hKpos).mp hlt
    have h3 : 2 < zMin * (K : ℝ) := by
      have := mul_lt_mul_of_pos_left h2 hsub'.1
      rwa [mul_div_cancel₀ _ hsub'.1.ne'] at this
    linarith
  have hdelta_le1 : ∀ᶠ K : ℕ in Filter.atTop, delta K ≤ 1 :=
    (hdelta_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hE1_ev := eventually_measureReal_compl_arrivalConcEvent_le net Y_ev hY_ev hvalid'.1
    hlam_pos hvalid'.2.2.1 hlam_le
  intro ε hε
  let errRate : ℕ → ℝ := fun K ↦
    (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ) * |fluidObj net u| +
      C_a * (arrivalConcThreshold lamMax T K / (K : ℝ)) +
      (|net.omega| * VMax * initErr + C_tail1) / (K : ℝ) +
      delta K * C_arr +
      μ_tr.real (E2 K)ᶜ * C_tail2
  have herr_tend : Tendsto errRate Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦
        (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ) * |fluidObj net u|)
        Filter.atTop (𝓝 0) := by
      simpa using (hE1_tail_tend.add hE2_prob).mul_const |fluidObj net u|
    have h2 : Tendsto (fun K : ℕ ↦ C_a * (arrivalConcThreshold lamMax T K / (K : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using haK_div_tend.const_mul C_a
    have h3 : Tendsto (fun K : ℕ ↦ (|net.omega| * VMax * initErr + C_tail1) / (K : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun K : ℕ ↦ delta K * C_arr) Filter.atTop (𝓝 0) := by
      simpa using hdelta_tend.mul_const C_arr
    have h5 : Tendsto (fun K : ℕ ↦ μ_tr.real (E2 K)ᶜ * C_tail2) Filter.atTop (𝓝 0) := by
      simpa using hE2_prob.mul_const C_tail2
    simpa [errRate] using (((h1.add h2).add h3).add h4).add h5
  filter_upwards [hdelta_nn, hdelta_le1, heps_low, heps_high, hinit, hE2_meas, hE2_good, hE1_ev,
    hbig_ev, hminK_ev, eventually_ge_atTop (1 : ℕ), herr_tend.eventually (Iio_mem_nhds hε)] with
    K hδ_nn hδ_1 hml hmh hinitK hE2m hE2g hE1p hbigK hminKK hK1 herrK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax := fun ω_ev i ↦ by
    have h1 := hrew K ω_ev i
    have h2 := hmean_bd_sub ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)
    have h3 := abs_add_le
      ((evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
      (net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
    rw [sub_add_cancel] at h3
    linarith
  have hpol_int : Integrable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev) :=
    integrable_policyValue net K Y_ev initMarket evalStream lamHat What eps hY_ev hvalid'.2.2.1
      hrMax hrew_bd hV_bd (hstream K) (hmeas_pol K)
  set E1 : Set Ω_ev := arrivalConcEvent net K Y_ev lamMax
  set E_good : Set (Ω_tr × Ω_ev) := E2 K ×ˢ E1
  have hE1_meas : NullMeasurableSet E1 μ_ev :=
    (measurableSet_arrivalConcEvent net K Y_ev lamMax hY_ev hvalid'.2.2.1).nullMeasurableSet
  have hEgood_meas : NullMeasurableSet E_good (μ_tr.prod μ_ev) :=
    (hE2m.preimage (MeasureTheory.measurePreserving_fst (μ := μ_tr)
      (ν := μ_ev)).quasiMeasurePreserving).inter
      (hE1_meas.preimage (MeasureTheory.measurePreserving_snd (μ := μ_tr)
        (ν := μ_ev)).quasiMeasurePreserving)
  have hsplit : expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K =
      (∫ p in E_good, policyValue net initMarket evalStream lamHat What eps K p
        ∂(μ_tr.prod μ_ev)) +
      (∫ p in E_goodᶜ, policyValue net initMarket evalStream lamHat What eps K p
        ∂(μ_tr.prod μ_ev)) := by
    rw [expectedPolicyValue_def, MeasureTheory.integral_add_compl₀ hEgood_meas hpol_int]
  have hcompl_eq : E_goodᶜ = ((E2 K)ᶜ ×ˢ Set.univ) ∪ (E2 K ×ˢ E1ᶜ) := by
    ext ⟨a, b⟩
    simp only [E_good, Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ, and_true,
      not_and]
    by_cases ha : a ∈ E2 K <;> simp [ha]
  have hdisj : Disjoint ((E2 K)ᶜ ×ˢ (Set.univ : Set Ω_ev)) (E2 K ×ˢ E1ᶜ) :=
    Set.disjoint_left.mpr fun ⟨a, _⟩ h1 h2 ↦ h1.1 h2.1
  have hpart2_meas : NullMeasurableSet (E2 K ×ˢ E1ᶜ) (μ_tr.prod μ_ev) :=
    (hE2m.preimage (MeasureTheory.measurePreserving_fst (μ := μ_tr)
      (ν := μ_ev)).quasiMeasurePreserving).inter
      (hE1_meas.compl.preimage (MeasureTheory.measurePreserving_snd (μ := μ_tr)
        (ν := μ_ev)).quasiMeasurePreserving)
  have hcompl_abs :
      ∫ p in E_goodᶜ, |policyValue net initMarket evalStream lamHat What eps K p|
          ∂(μ_tr.prod μ_ev) ≤
        C_tail1 + μ_tr.real (E2 K)ᶜ * C_tail2 * (K : ℝ) := by
    rw [hcompl_eq, MeasureTheory.setIntegral_union₀ hdisj.aedisjoint hpart2_meas
      hpol_int.abs.integrableOn hpol_int.abs.integrableOn]
    have hstep2 := integral_abs_policyValue_compl_E2_le net K Y_ev initMarket evalStream lamHat
      What eps (E2 K) hY_ev hvalid'.2.2.1 hrMax hrew_bd hV_bd (hstream K) (hmeas_pol K)
    have hstep1 := integral_abs_policyValue_compl_E1_le net hK1 Y_ev initMarket evalStream lamHat
      What eps hY_ev hvalid'.2.2.1 hlam_le hlam_pos.le hrMax hrew_bd hV_bd (hstream K)
      (hmeas_pol K) hE1p
    have hmono1 : ∫ p in E2 K ×ˢ E1ᶜ,
        |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev) ≤
        ∫ p in Set.univ ×ˢ E1ᶜ,
          |policyValue net initMarket evalStream lamHat What eps K p| ∂(μ_tr.prod μ_ev) :=
      MeasureTheory.setIntegral_mono_set hpol_int.abs.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun ⟨_, hb⟩ h ↦ ⟨Set.mem_univ _, h.2⟩)
    have hstep2' : μ_tr.real (E2 K)ᶜ * (rMax * (K : ℝ) * C_arr + |net.omega| * VMax * (K : ℝ)) =
        μ_tr.real (E2 K)ᶜ * C_tail2 * (K : ℝ) := by
      dsimp only [C_tail2]; ring
    linarith
  have hcompl_ge :
      -(C_tail1 + μ_tr.real (E2 K)ᶜ * C_tail2 * (K : ℝ)) ≤
        ∫ p in E_goodᶜ, policyValue net initMarket evalStream lamHat What eps K p
          ∂(μ_tr.prod μ_ev) := by
    have habs := abs_integral_le_integral_abs
      (f := policyValue net initMarket evalStream lamHat What eps K)
      (μ := (μ_tr.prod μ_ev).restrict E_goodᶜ)
    linarith [(abs_le.mp habs).1]
  have hgood_ge := integral_policyValue_good_ge net K Y_ev initMarket evalStream lamHat What eps
    (E2 K) hvalid hd hcs hsub hsep hpos hY_ev hE2g hδ_nn (hrew K) hml hmh hinitK hbigK hminKK
    hrMax hVMax hmean_bd hV_bd (hstream K) hE2m hpol_int
  have hprob_add : (μ_tr.prod μ_ev).real E_good + (μ_tr.prod μ_ev).real E_goodᶜ = 1 := by
    have h1 := measureReal_add_measureReal_compl₀ hEgood_meas (μ := μ_tr.prod μ_ev)
    rwa [probReal_univ] at h1
  have hprob_good_le1 : (μ_tr.prod μ_ev).real E_good ≤ 1 := by
    linarith [measureReal_nonneg (μ := μ_tr.prod μ_ev) (s := E_goodᶜ)]
  have hprob_compl_le : (μ_tr.prod μ_ev).real E_goodᶜ ≤
      2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ := by
    have hsub_u : E_goodᶜ ⊆ (Set.univ ×ˢ E1ᶜ) ∪ ((E2 K)ᶜ ×ˢ Set.univ) := by
      rintro ⟨a, b⟩ h
      rw [hcompl_eq] at h
      rcases h with h2 | h1
      · exact Or.inr h2
      · exact Or.inl ⟨Set.mem_univ _, h1.2⟩
    have h1 := MeasureTheory.measureReal_mono (μ := μ_tr.prod μ_ev) hsub_u
    have h2 := MeasureTheory.measureReal_union_le (μ := μ_tr.prod μ_ev)
      (Set.univ ×ˢ E1ᶜ) ((E2 K)ᶜ ×ˢ Set.univ)
    have hp1 : (μ_tr.prod μ_ev).real (Set.univ ×ˢ E1ᶜ) = μ_ev.real E1ᶜ := by
      simp [Measure.real, Measure.prod_prod]
    have hp2 : (μ_tr.prod μ_ev).real ((E2 K)ᶜ ×ˢ Set.univ) = μ_tr.real (E2 K)ᶜ := by
      simp [Measure.real, Measure.prod_prod]
    linarith
  have hmain_term : (K : ℝ) * fluidObj net u -
      (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ) * |fluidObj net u| * (K : ℝ) ≤
      (μ_tr.prod μ_ev).real E_good * ((K : ℝ) * fluidObj net u) := by
    have heq : (μ_tr.prod μ_ev).real E_good * ((K : ℝ) * fluidObj net u) =
        (K : ℝ) * fluidObj net u - (μ_tr.prod μ_ev).real E_goodᶜ * ((K : ℝ) * fluidObj net u) := by
      rw [show (μ_tr.prod μ_ev).real E_good = 1 - (μ_tr.prod μ_ev).real E_goodᶜ by linarith]; ring
    rw [heq]
    have h1 : (μ_tr.prod μ_ev).real E_goodᶜ * ((K : ℝ) * fluidObj net u) ≤
        (μ_tr.prod μ_ev).real E_goodᶜ * ((K : ℝ) * |fluidObj net u|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) hKpos.le) measureReal_nonneg
    have h2 : (μ_tr.prod μ_ev).real E_goodᶜ * ((K : ℝ) * |fluidObj net u|) ≤
        (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ) *
          ((K : ℝ) * |fluidObj net u|) :=
      mul_le_mul_of_nonneg_right hprob_compl_le (mul_nonneg hKpos.le (abs_nonneg _))
    linarith
  have hpen_nn : 0 ≤ C_a * arrivalConcThreshold lamMax T K + |net.omega| * VMax * initErr := by
    have hCa_nn : 0 ≤ C_a := by dsimp [C_a]; positivity
    have ha_nn : 0 ≤ arrivalConcThreshold lamMax T K := arrivalConcThreshold_nonneg _ _ _
    have h1 : 0 ≤ C_a * arrivalConcThreshold lamMax T K := mul_nonneg hCa_nn ha_nn
    have h2 : 0 ≤ |net.omega| * VMax * initErr := by positivity
    linarith
  have hpen_le : (μ_tr.prod μ_ev).real E_good *
      (C_a * arrivalConcThreshold lamMax T K + |net.omega| * VMax * initErr) ≤
      C_a * arrivalConcThreshold lamMax T K + |net.omega| * VMax * initErr := by
    nlinarith
  have herr_mul : errRate K * (K : ℝ) ≤ ε * (K : ℝ) := (mul_lt_mul_of_pos_right herrK hKpos).le
  have herr_eq : errRate K * (K : ℝ) =
      (2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 + μ_tr.real (E2 K)ᶜ) * |fluidObj net u| * (K : ℝ) +
        C_a * arrivalConcThreshold lamMax T K +
        (|net.omega| * VMax * initErr + C_tail1) +
        delta K * (K : ℝ) * C_arr +
        μ_tr.real (E2 K)ᶜ * C_tail2 * (K : ℝ) := by
    dsimp only [errRate]; field_simp [hKpos.ne']
  have hgood_expand : (μ_tr.prod μ_ev).real E_good *
      ((K : ℝ) * fluidObj net u - C_a * arrivalConcThreshold lamMax T K -
        |net.omega| * VMax * initErr) =
      (μ_tr.prod μ_ev).real E_good * ((K : ℝ) * fluidObj net u) -
      (μ_tr.prod μ_ev).real E_good *
        (C_a * arrivalConcThreshold lamMax T K + |net.omega| * VMax * initErr) := by ring
  linarith

end ValueLedgerExpectation

/-! ### Part 4: Section 5.2, Theorem 2 — Subcritical Fluid Consistency -/

section SubcriticalFluidConsistency

variable {M L Ω_tr Ω_ev : Type*} {T : ℕ}

/-- Section 5.2, Theorem 2: subcritical fluid consistency of the frozen-table
soft-margin dual-price policy `π^ε`. Establishes:
1. `V^{π^ε}(K) ≥ K v_fluid - o(K)`,
2. `V*(K) ≤ K v_fluid + o(K)`,
3. `V^{π^ε}(K) / K → v_fluid`,
4. `V*(K) / K → v_fluid`,
5. `V^{π^ε}(K) / V*(K) → 1`. -/
theorem subcritical_fluid_consistency [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (E2 : ℕ → Set Ω_tr) {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta initErr : ℝ} {delta : ℕ → ℝ}
    (hvalid : IsValidFluidNetwork net) (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hobj_pos : 0 < fluidObj net u)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hstream : ∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hdelta_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta K)
    (hdelta_tend : Tendsto delta Filter.atTop (𝓝 0))
    (hrew : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤ delta K)
    (heps_low : ∀ᶠ K : ℕ in Filter.atTop, 3 * delta K ≤ eps K)
    (heps_high : ∀ᶠ K : ℕ in Filter.atTop, 2 * delta K + eps K < eta)
    (hinit : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hE2_meas : ∀ᶠ K : ℕ in Filter.atTop, NullMeasurableSet (E2 K) μ_tr)
    (hE2_good : ∀ᶠ K : ℕ in Filter.atTop, ∀ ω_tr ∈ E2 K,
      IsGoodTableEvent net d (lamHat K ω_tr) (What K ω_tr) (delta K))
    (hE2_prob : Tendsto (fun K : ℕ ↦ μ_tr.real (E2 K)ᶜ) Filter.atTop (𝓝 0))
    (hmeas_opt : ∀ K : ℕ, AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev)
    (hmeas_pol : ∀ K : ℕ, AEStronglyMeasurable
      (policyValue net initMarket evalStream lamHat What eps K) (μ_tr.prod μ_ev)) :
    (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) * fluidObj net u - ε * (K : ℝ) ≤
        expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K) ∧
    (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      expectedOptValue net μ_ev initMarket evalStream K ≤
        (K : ℝ) * fluidObj net u + ε * (K : ℝ)) ∧
    Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) ∧
    Tendsto (fun K : ℕ ↦
      expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) ∧
    Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K /
        expectedOptValue net μ_ev initMarket evalStream K)
      Filter.atTop (𝓝 1) := by
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hlow := expectedPolicyValue_ge_fluid_sub_oK net Y_ev initMarket evalStream lamHat What eps
    E2 hvalid hd hcs hsub hsep hpos hY_ev hstream hdelta_nn hdelta_tend hrew heps_low heps_high
    hinit hE2_meas hE2_good hE2_prob hmeas_pol
  have hhigh := expectedOptValue_le_fluid_add_oK net Y_ev initMarket evalStream hvalid hu hd hcs
    hsub hY_ev hstream hdelta_nn hdelta_tend hrew hinit hmeas_opt
  let VMax : ℝ := ∑ m : M, |net.termVal m|
  have hV_bd : ∀ m : M, |net.termVal m| ≤ VMax := fun m ↦
    Finset.single_le_sum (f := fun m' : M ↦ |net.termVal m'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m)
  let rMax : ℝ := (∑ l : L, ∑ h : Fin T, |net.meanReward l h|) + 1
  have hrMax : 0 ≤ rMax := by
    dsimp [rMax]
    linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ abs_nonneg (net.meanReward l h)]
  have hmean_bd_sub : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax - 1 := fun l h ↦ by
    dsimp [rMax]
    have h1 : |net.meanReward l h| ≤ ∑ h' : Fin T, |net.meanReward l h'| :=
      Finset.single_le_sum (f := fun h' : Fin T ↦ |net.meanReward l h'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ h)
    have h2 : (∑ h' : Fin T, |net.meanReward l h'|) ≤
        ∑ l' : L, ∑ h' : Fin T, |net.meanReward l' h'| :=
      Finset.single_le_sum (f := fun l' : L ↦ ∑ h' : Fin T, |net.meanReward l' h'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    linarith
  have hle_ev : ∀ᶠ K : ℕ in Filter.atTop,
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K ≤
        expectedOptValue net μ_ev initMarket evalStream K := by
    filter_upwards [hdelta_tend.eventually (Iio_mem_nhds zero_lt_one)] with K hδ1
    have hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
        |(evalStream K ω_ev).2.reward i| ≤ rMax := fun ω_ev i ↦ by
      have h1 := hrew K ω_ev i
      have h2 := hmean_bd_sub ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)
      have h3 := abs_add_le
        ((evalStream K ω_ev).2.reward i -
          net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
        (net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
      rw [sub_add_cancel] at h3
      linarith
    exact expectedPolicyValue_le_expectedOptValue net initMarket evalStream lamHat What eps K
      (integrable_policyValue net K Y_ev initMarket evalStream lamHat What eps hY_ev hvalid'.2.2.1
        hrMax hrew_bd hV_bd (hstream K) (hmeas_pol K))
      (integrable_evalOptValue net K Y_ev initMarket evalStream hY_ev hvalid'.2.2.1
        hrMax hrew_bd hV_bd (hstream K) (hmeas_opt K))
  have htend_pol : Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlow (ε / 2) (half_pos hε), hhigh (ε / 2) (half_pos hε), hle_ev,
      eventually_ge_atTop (1 : ℕ)] with K hK_low hK_high hK_le hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [Real.dist_eq, abs_lt]
    have h1 : fluidObj net u - ε / 2 ≤
        expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]; linarith
    have h2 : expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K / (K : ℝ) ≤
        fluidObj net u + ε / 2 := by
      rw [div_le_iff₀ hKpos]; linarith
    exact ⟨by linarith, by linarith⟩
  have htend_opt : Tendsto (fun K : ℕ ↦
      expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlow (ε / 2) (half_pos hε), hhigh (ε / 2) (half_pos hε), hle_ev,
      eventually_ge_atTop (1 : ℕ)] with K hK_low hK_high hK_le hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [Real.dist_eq, abs_lt]
    have h1 : fluidObj net u - ε / 2 ≤
        expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]; linarith
    have h2 : expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ) ≤
        fluidObj net u + ε / 2 := by
      rw [div_le_iff₀ hKpos]; linarith
    exact ⟨by linarith, by linarith⟩
  have htend_ratio : Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K /
        expectedOptValue net μ_ev initMarket evalStream K)
      Filter.atTop (𝓝 1) := by
    have hdiv : Tendsto (fun K : ℕ ↦
        (expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K / (K : ℝ)) /
          (expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ)))
        Filter.atTop (𝓝 (fluidObj net u / fluidObj net u)) :=
      htend_pol.div htend_opt hobj_pos.ne'
    rw [div_self hobj_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    exact div_div_div_cancel_right₀ hKpos.ne' _ _
  exact ⟨hlow, hhigh, htend_pol, htend_opt, htend_ratio⟩

end SubcriticalFluidConsistency

/-! ### Part 5: End-to-End Training-to-Evaluation Corollary -/

section TrainingToEvaluation

variable {M L Ω_tr Ω_ev : Type*} {T : ℕ}

private lemma isGoodTableEvent_of_training_inBall [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta delta_tr : ℝ} {lamHat rHat : L → Fin T → ℝ}
    {d_tr : FluidDualVars M L T} {trainGridLoads : List (GridLoad M)}
    (hvalid : IsValidFluidNetwork net) (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hball : InBasisStabilityBall net zMin eta lamHat rHat)
    (hdelta_tr : 0 ≤ delta_tr)
    (hrHat : ∀ l : L, ∀ h : Fin T, |rHat l h - net.meanReward l h| ≤ delta_tr)
    (hd_tr_feas : IsFluidDualFeasible (perturbedNetwork net lamHat rHat) d_tr)
    (hd_tr_opt : ∃ u_tr : L → Fin T → ℝ,
      IsFluidPrimalFeasible (perturbedNetwork net lamHat rHat) u_tr ∧
        fluidDualObj (perturbedNetwork net lamHat rHat) d_tr =
          fluidObj (perturbedNetwork net lamHat rHat) u_tr)
    (hloads : ∀ gl ∈ trainGridLoads, gl.depTime < T → 0 < gl.travelSteps →
      ∃ (l : L) (h : Fin T) (r thetaHat : ℝ),
        net.origin l = gl.origin ∧ net.dest l = gl.dest ∧
        gl.netReward = r - loadDualRent r thetaHat ∧
        |thetaHat - fluidThreshold (perturbedNetwork net lamHat rHat) d_tr l h| ≤ delta_tr) :
    IsGoodTableEvent net d d_tr.loadDual (aggValueToGo T net.omega net.termVal trainGridLoads)
      (max delta_tr (2 * (T : ℝ) * delta_tr)) := by
  set netHat := perturbedNetwork net lamHat rHat
  set uHat := sameBasisPrimal u lamHat
  obtain ⟨_, huHat, hdHat, _, heqHat⟩ :=
    dual_basis_stability_of_inBall hvalid harr hcs hsub hsep hball
  obtain ⟨u_tr, hu_tr_feas, hu_tr_eq⟩ := hd_tr_opt
  have hd_tr_eq : fluidDualObj netHat d_tr = fluidObj netHat uHat := by
    have h1 : fluidObj netHat uHat ≤ fluidDualObj netHat d_tr :=
      fluidObj_le_fluidDualObj huHat hd_tr_feas
    have h2 : fluidObj netHat u_tr ≤ fluidDualObj netHat (pinnedPerturbedDual net rHat) :=
      fluidObj_le_fluidDualObj hu_tr_feas hdHat
    linarith
  obtain ⟨_, hthresh, hload⟩ := optimal_dual_eq_pinned_of_inBall hvalid harr hd hcs hsub hsep
    hball hd_tr_feas hd_tr_eq
  have hpin : IsPinnedGridStream T net.omega net.termVal delta_tr trainGridLoads := by
    refine isPinnedGridStream_of_loadDualRent T net.omega net.termVal delta_tr trainGridLoads ?_
    intro gl hgl hdep htt
    obtain ⟨l, h, r, thetaHat, horig, hdest, hnet, hth⟩ := hloads gl hgl hdep htt
    refine ⟨r, thetaHat, hnet, ?_⟩
    rw [(hthresh l h).2, pinnedThreshold_def, horig, hdest] at hth
    exact hth
  rw [isGoodTableEvent_iff]
  refine ⟨fun l h ↦ ((isFluidDualFeasible_def netHat d_tr).1 hd_tr_feas).1 l h, fun l h ↦ ?_,
    fun l h ↦ ?_⟩
  · exact le_trans (le_trans (hload l h).2 (hrHat l h)) (le_max_left _ _)
  · exact le_trans (abs_spatialGradient_add_fluidThreshold_le hsub hcs hdelta_tr hpin l h)
      (le_max_right _ _)

/-- Training-side good-table event probability bound combining Lemma 3(a) (`DualStability.lean`)
and Lemma 7 (`\label{lem:wcons}`, `FleetCoupling.lean`): for all sufficiently large `K`, the
frozen training tables `(d_tr.loadDual, aggValueToGo ...)` satisfy `IsGoodTableEvent` with
failure probability at most `2 |L| / K^2`. -/
theorem eventually_measureReal_compl_goodTable_le_from_training_poisson
    [Fintype M] [DecidableEq M] [Fintype L]
    [MeasurableSpace Ω_tr] {μ_tr : Measure Ω_tr} [IsProbabilityMeasure μ_tr]
    (net : FluidNetworkData M L T) (Y_tr : L → ℝ → Ω_tr → ℝ)
    (rHat_tr : ℕ → Ω_tr → L → Fin T → ℝ) (d_tr : ℕ → Ω_tr → FluidDualVars M L T)
    (trainGridLoads : ℕ → Ω_tr → List (GridLoad M))
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin eta : ℝ} {delta_tr : ℕ → ℝ}
    (hvalid : IsValidFluidNetwork net) (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hY_tr : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_tr (Y_tr l))
    (hdelta_tr_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta_tr K)
    (hdelta_tr_tend : Tendsto delta_tr Filter.atTop (𝓝 0))
    (hrHat_tr : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ l : L, ∀ h : Fin T,
      |rHat_tr K ω_tr l h - net.meanReward l h| ≤ delta_tr K)
    (hd_tr_feas : ∀ K : ℕ, ∀ ω_tr : Ω_tr,
      IsFluidDualFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr))
    (hd_tr_opt : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∃ u_tr : L → Fin T → ℝ,
      IsFluidPrimalFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr ∧
      fluidDualObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr) =
      fluidObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr)
    (hloads : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ gl ∈ trainGridLoads K ω_tr,
      gl.depTime < T → 0 < gl.travelSteps →
      ∃ (l : L) (h : Fin T) (r thetaHat : ℝ),
        net.origin l = gl.origin ∧ net.dest l = gl.dest ∧
        gl.netReward = r - loadDualRent r thetaHat ∧
        |thetaHat - fluidThreshold
          (perturbedNetwork net (fun l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
            (rHat_tr K ω_tr)) (d_tr K ω_tr) l h| ≤ delta_tr K) :
    ∀ᶠ K : ℕ in Filter.atTop,
      μ_tr.real {ω_tr : Ω_tr |
        IsGoodTableEvent net d (fun l h ↦ (d_tr K ω_tr).loadDual l h)
          (aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr))
          (max (delta_tr K) (2 * (T : ℝ) * delta_tr K))}ᶜ ≤
        2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 := by
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hsub' := (isSubcriticalFluid_def net u zMin).1 hsub
  have hsep' := (thresholdSeparation_def net u d eta).1 hsep
  obtain ⟨lamMax, hlam_pos, hlam_le⟩ := exists_arrivalRate_bound net hvalid'.2.2.1
  have hball_ev := eventually_measureReal_empiricalArrivalMass_inBall net Y_tr
    (fun K l h ω_tr ↦ rHat_tr K ω_tr l h) (lamMax := lamMax) (zMin := zMin) (eta := eta)
    hY_tr hvalid'.1 hlam_pos hsub'.1 harr hlam_le
  filter_upwards [hball_ev, hdelta_tr_nn,
    hdelta_tr_tend.eventually (Iio_mem_nhds hsep'.1)] with K hballK hδ_nn hδ_lt
  have hemp : {ω_tr : Ω_tr | ¬ ∀ l : L, ∀ h : Fin T,
      |rHat_tr K ω_tr l h - net.meanReward l h| < eta} = ∅ := by
    ext ω_tr
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact fun l h ↦ lt_of_le_of_lt (hrHat_tr K ω_tr l h) hδ_lt
  rw [hemp, measureReal_empty, add_zero] at hballK
  have hsub_compl :
      {ω_tr : Ω_tr | IsGoodTableEvent net d (fun l h ↦ (d_tr K ω_tr).loadDual l h)
        (aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr))
        (max (delta_tr K) (2 * (T : ℝ) * delta_tr K))}ᶜ ⊆
      {ω_tr : Ω_tr | InBasisStabilityBall net zMin eta
        (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr)}ᶜ := by
    intro ω_tr hnot hball
    exact hnot (isGoodTableEvent_of_training_inBall hvalid harr hd hcs hsub hsep hball hδ_nn
      (hrHat_tr K ω_tr) (hd_tr_feas K ω_tr) (hd_tr_opt K ω_tr) (hloads K ω_tr))
  exact le_trans (MeasureTheory.measureReal_mono hsub_compl) hballK

/-- End-to-end training-to-evaluation Theorem 2: starting from an independent
training Poisson family `Y_tr`, realized training empirical cell rewards `rHat_tr`, optimal
training duals `d_tr`, and `aggValueToGo` computed from training dual-netted grid loads, all five
fluid-consistency conclusions hold automatically on the independent evaluation Poisson family
`Y_ev`. -/
theorem subcritical_fluid_consistency_from_training_poisson
    [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T)
    (Y_tr : L → ℝ → Ω_tr → ℝ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (rHat_tr : ℕ → Ω_tr → L → Fin T → ℝ) (d_tr : ℕ → Ω_tr → FluidDualVars M L T)
    (trainGridLoads : ℕ → Ω_tr → List (GridLoad M)) (eps : ℕ → ℝ)
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta initErr : ℝ} {delta_tr delta_ev : ℕ → ℝ}
    (hvalid : IsValidFluidNetwork net) (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hobj_pos : 0 < fluidObj net u)
    (hY_tr : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_tr (Y_tr l))
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hstream : ∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hdelta_tr_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta_tr K)
    (hdelta_tr_tend : Tendsto delta_tr Filter.atTop (𝓝 0))
    (hdelta_ev_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta_ev K)
    (hdelta_ev_tend : Tendsto delta_ev Filter.atTop (𝓝 0))
    (hrHat_tr : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ l : L, ∀ h : Fin T,
      |rHat_tr K ω_tr l h - net.meanReward l h| ≤ delta_tr K)
    (hd_tr_feas : ∀ K : ℕ, ∀ ω_tr : Ω_tr,
      IsFluidDualFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr))
    (hd_tr_opt : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∃ u_tr : L → Fin T → ℝ,
      IsFluidPrimalFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr ∧
      fluidDualObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr) =
      fluidObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr)
    (hloads : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ gl ∈ trainGridLoads K ω_tr,
      gl.depTime < T → 0 < gl.travelSteps →
      ∃ (l : L) (h : Fin T) (r thetaHat : ℝ),
        net.origin l = gl.origin ∧ net.dest l = gl.dest ∧
        gl.netReward = r - loadDualRent r thetaHat ∧
        |thetaHat - fluidThreshold
          (perturbedNetwork net (fun l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
            (rHat_tr K ω_tr)) (d_tr K ω_tr) l h| ≤ delta_tr K)
    (hrew_ev : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤
        delta_ev K)
    (heps_low : ∀ᶠ K : ℕ in Filter.atTop,
      3 * max (delta_ev K) (max (delta_tr K) (2 * (T : ℝ) * delta_tr K)) ≤ eps K)
    (heps_high : ∀ᶠ K : ℕ in Filter.atTop,
      2 * max (delta_ev K) (max (delta_tr K) (2 * (T : ℝ) * delta_tr K)) + eps K < eta)
    (hinit : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hmeas_opt : ∀ K : ℕ, AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev)
    (hmeas_pol : ∀ K : ℕ, AEStronglyMeasurable
      (policyValue net initMarket evalStream (fun K ω_tr l h ↦ (d_tr K ω_tr).loadDual l h)
        (fun K ω_tr ↦ aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr)) eps K)
      (μ_tr.prod μ_ev)) :
    let lamHat_tr : ℕ → Ω_tr → L → Fin T → ℝ := fun K ω_tr l h ↦ (d_tr K ω_tr).loadDual l h
    let What_tr : ℕ → Ω_tr → M → ℕ → ℝ :=
      fun K ω_tr ↦ aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr)
    (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) * fluidObj net u - ε * (K : ℝ) ≤
        expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K) ∧
    (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      expectedOptValue net μ_ev initMarket evalStream K ≤
        (K : ℝ) * fluidObj net u + ε * (K : ℝ)) ∧
    Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) ∧
    Tendsto (fun K : ℕ ↦
      expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ))
      Filter.atTop (𝓝 (fluidObj net u)) ∧
    Tendsto (fun K : ℕ ↦
      expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K /
        expectedOptValue net μ_ev initMarket evalStream K)
      Filter.atTop (𝓝 1) := by
  dsimp only
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hsub' := (isSubcriticalFluid_def net u zMin).1 hsub
  have hsep' := (thresholdSeparation_def net u d eta).1 hsep
  obtain ⟨lamMax, hlam_pos, hlam_le⟩ := exists_arrivalRate_bound net hvalid'.2.2.1
  let delta : ℕ → ℝ := fun K ↦ max (delta_ev K) (max (delta_tr K) (2 * (T : ℝ) * delta_tr K))
  let E2 : ℕ → Set Ω_tr := fun K ↦ arrivalConcEvent net K Y_tr lamMax
  have hdelta_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta K := by
    filter_upwards [hdelta_ev_nn] with K hnn
    exact le_trans hnn (le_max_left _ _)
  have hdelta_tend : Tendsto delta Filter.atTop (𝓝 0) := by
    have h2T : Tendsto (fun K : ℕ ↦ 2 * (T : ℝ) * delta_tr K) Filter.atTop (𝓝 0) := by
      simpa using hdelta_tr_tend.const_mul (2 * (T : ℝ))
    have htr : Tendsto (fun K : ℕ ↦ max (delta_tr K) (2 * (T : ℝ) * delta_tr K))
        Filter.atTop (𝓝 0) := by
      simpa using hdelta_tr_tend.max h2T
    simpa [delta] using hdelta_ev_tend.max htr
  have hrew : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤
        delta K :=
    fun K ω_ev i ↦ le_trans (hrew_ev K ω_ev i) (le_max_left _ _)
  have hE2_meas : ∀ᶠ K : ℕ in Filter.atTop, NullMeasurableSet (E2 K) μ_tr :=
    Filter.Eventually.of_forall fun K ↦
      (measurableSet_arrivalConcEvent net K Y_tr lamMax hY_tr hvalid'.2.2.1).nullMeasurableSet
  have haK_rad_tend : Tendsto (fun K : ℕ ↦ 2 * arrivalConcThreshold lamMax T K / (K : ℝ))
      Filter.atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_arrivalConcThreshold_div lamMax T hlam_pos.le).const_mul 2
  have hev_arr : ∀ᶠ K : ℕ in Filter.atTop, ∀ l : L, ∀ h : Fin T,
      2 * arrivalConcThreshold lamMax T K / (K : ℝ) < net.arrivalRate l h := by
    filter_upwards [Filter.eventually_all.mpr fun p : L × Fin T ↦
      haK_rad_tend.eventually (Iio_mem_nhds (hpos p.1 p.2))] with K hK l h
    exact hK (l, h)
  have hev_idle : ∀ᶠ K : ℕ in Filter.atTop,
      4 * (T : ℝ) * (Fintype.card L : ℝ) *
        (2 * arrivalConcThreshold lamMax T K / (K : ℝ)) < zMin :=
    (by simpa using haK_rad_tend.const_mul (4 * (T : ℝ) * (Fintype.card L : ℝ)) :
      Tendsto (fun K : ℕ ↦ 4 * (T : ℝ) * (Fintype.card L : ℝ) *
        (2 * arrivalConcThreshold lamMax T K / (K : ℝ))) Filter.atTop (𝓝 0)).eventually
      (Iio_mem_nhds hsub'.1)
  have hE2_good : ∀ᶠ K : ℕ in Filter.atTop, ∀ ω_tr ∈ E2 K,
      IsGoodTableEvent net d (fun l h ↦ (d_tr K ω_tr).loadDual l h)
        (aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr)) (delta K) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hev_arr, hev_idle, hdelta_tr_nn,
      hdelta_tr_tend.eventually (Iio_mem_nhds hsep'.1)] with K hK1 harrK hidleK hδ_nn hδ_lt ω_tr hω
    have hball := inBasisStabilityBall_of_mem_arrivalConcEvent net hK1 Y_tr hω harrK hidleK
      (fun l h ↦ lt_of_le_of_lt (hrHat_tr K ω_tr l h) hδ_lt)
    have hgood := isGoodTableEvent_of_training_inBall hvalid hpos hd hcs hsub hsep hball hδ_nn
      (hrHat_tr K ω_tr) (hd_tr_feas K ω_tr) (hd_tr_opt K ω_tr) (hloads K ω_tr)
    rw [isGoodTableEvent_iff] at hgood ⊢
    refine ⟨hgood.1, fun l h ↦ le_trans (hgood.2.1 l h) (le_max_right _ _),
      fun l h ↦ le_trans (hgood.2.2 l h) (le_max_right _ _)⟩
  have hE2_prob : Tendsto (fun K : ℕ ↦ μ_tr.real (E2 K)ᶜ) Filter.atTop (𝓝 0) := by
    have hzero : Tendsto (fun K : ℕ ↦ 2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2)
        Filter.atTop (𝓝 0) := by
      have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hpow
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_measureReal_compl_arrivalConcEvent_le net Y_tr hY_tr hvalid'.1 hlam_pos
        hvalid'.2.2.1 hlam_le) hzero
  exact subcritical_fluid_consistency net Y_ev initMarket evalStream
    (fun K ω_tr l h ↦ (d_tr K ω_tr).loadDual l h)
    (fun K ω_tr ↦ aggValueToGo T net.omega net.termVal (trainGridLoads K ω_tr))
    eps E2 hvalid hu hd hcs hsub hsep hpos hobj_pos hY_ev hstream hdelta_nn hdelta_tend hrew
    heps_low heps_high hinit hE2_meas hE2_good hE2_prob hmeas_opt hmeas_pol

end TrainingToEvaluation

end Papers.arxiv_2607_16891

end
