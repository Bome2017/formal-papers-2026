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

public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.FluidLP
public import Papers.arxiv_2607_16891.DantzigWolfe
public import Papers.arxiv_2607_16891.ArrivalConcentration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Stability, Bucket-Averaged Load Duals, and Chain-Packing Equivalence

Formalization of Section 5.2, Lemma 3 and Remarks
`\label{rem:heterogeneous}`, and `\label{rem:granularity}` of
Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance
with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`).
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* **Lemma 3(a)**: `dual_basis_stability_of_inBall`, `optimal_dual_eq_pinned_of_inBall`,
  `eventually_measureReal_empiricalArrivalMass_inBall`.
* **Lemma 3(b)**: `avgLoadDual`, `abs_avgLoadDual_sub_fluid_le`,
  `measureReal_avgLoadDual_sub_expected_ge_le`, `measureReal_avgLoadDual_fitted_sub_expected_ge_le`.
* **Lemma 3(c)**: `IsClockRenewingScenario`, `UnitResourceFlow`, `chainMix_to_unitFlow`,
  `exists_chainDecomposition_of_unitFlow`, `arcFlow_sup_eq_chainPacking_sup`,
  `isOptimalDual_arcFlow_iff_lagrangian`.
* **Remarks**: `meanRent_eq_posPart_of_constant`, `meanRent_strictly_pos_of_contested`,
  `portability_of_two_paths_inBall`, `pooledOriginRent`, `marketHourPool_bias_eq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_16891
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Part 1: Lemma 3(a) — Realized Arc-Flow LP Basis Stability and Exact Potential Pinning -/
section BasisStability
variable {M L : Type*} {T : ℕ}

/-- Fluid network obtained from `net` by replacing arrival rates with `lamHat` and mean rewards
with `rHat`. -/
def perturbedNetwork (net : FluidNetworkData M L T) (lamHat rHat : L → Fin T → ℝ) :
    FluidNetworkData M L T :=
  ⟨net.origin, net.dest, net.occTime, lamHat, rHat, net.initMass, net.termVal, net.omega⟩
theorem perturbedNetwork_def (net : FluidNetworkData M L T) (lamHat rHat : L → Fin T → ℝ) :
    perturbedNetwork net lamHat rHat =
      ⟨net.origin, net.dest, net.occTime, lamHat, rHat, net.initMass, net.termVal, net.omega⟩ := by
  rfl
@[simp] theorem perturbedNetwork_origin (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).origin = net.origin := by rfl
@[simp] theorem perturbedNetwork_dest (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).dest = net.dest := by rfl
@[simp] theorem perturbedNetwork_occTime (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).occTime = net.occTime := by rfl
@[simp] theorem perturbedNetwork_arrivalRate (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).arrivalRate = l := by rfl
@[simp] theorem perturbedNetwork_meanReward (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).meanReward = r := by rfl
@[simp] theorem perturbedNetwork_initMass (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).initMass = net.initMass := by rfl
@[simp] theorem perturbedNetwork_termVal (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).termVal = net.termVal := by rfl
@[simp] theorem perturbedNetwork_omega (net : FluidNetworkData M L T) (l r : L → Fin T → ℝ) :
    (perturbedNetwork net l r).omega = net.omega := by rfl
@[simp] theorem pinnedThreshold_perturbedNetwork (net : FluidNetworkData M L T)
    (lamHat rHat : L → Fin T → ℝ) (l : L) :
    pinnedThreshold (perturbedNetwork net lamHat rHat) l = pinnedThreshold net l := by
  rw [pinnedThreshold_def, pinnedThreshold_def]; rfl

/-- The positive-part map `x ↦ max 0 x` is `1`-Lipschitz. -/
theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rw [abs_le]; have := le_abs_self (a - b); have := neg_le_abs (a - b); have := abs_nonneg (a - b)
  simp only [max_def]; split_ifs <;> constructor <;> linarith

/-- Open basis-stability neighborhood around `(net.arrivalRate, net.meanReward)`. -/
def InBasisStabilityBall [Fintype L] (net : FluidNetworkData M L T) (zMin eta : ℝ)
    (lamHat rHat : L → Fin T → ℝ) : Prop :=
  (∀ l : L, ∀ h : Fin T, 0 < lamHat l h) ∧
    (∀ l : L, ∀ h : Fin T,
      4 * (T : ℝ) * (Fintype.card L : ℝ) * |lamHat l h - net.arrivalRate l h| < zMin) ∧
    (∀ l : L, ∀ h : Fin T, |rHat l h - net.meanReward l h| < eta)
@[simp, grind =] theorem inBasisStabilityBall_iff [Fintype L] (net : FluidNetworkData M L T)
    (zMin eta : ℝ) (lamHat rHat : L → Fin T → ℝ) :
    InBasisStabilityBall net zMin eta lamHat rHat ↔
      (∀ l : L, ∀ h : Fin T, 0 < lamHat l h) ∧
        (∀ l : L, ∀ h : Fin T,
          4 * (T : ℝ) * (Fintype.card L : ℝ) * |lamHat l h - net.arrivalRate l h| < zMin) ∧
        (∀ l : L, ∀ h : Fin T, |rHat l h - net.meanReward l h| < eta) := by exact Iff.rfl
/-- Same-basis primal flow on the perturbed network: serves cells with `0 < u l h` at `lamHat`. -/
def sameBasisPrimal (u lamHat : L → Fin T → ℝ) (l : L) (h : Fin T) : ℝ :=
  if 0 < u l h then lamHat l h else 0
theorem sameBasisPrimal_def (u lamHat : L → Fin T → ℝ) (l : L) (h : Fin T) :
    sameBasisPrimal u lamHat l h = if 0 < u l h then lamHat l h else 0 := by rfl
/-- Pinned candidate dual solution for the perturbed network with `w_m ≡ ω V(m)`. -/
def pinnedPerturbedDual (net : FluidNetworkData M L T) (rHat : L → Fin T → ℝ) :
    FluidDualVars M L T :=
  ⟨fun l h ↦ max 0 (rHat l h - pinnedThreshold net l), fun m _ ↦ net.omega * net.termVal m⟩
theorem pinnedPerturbedDual_def (net : FluidNetworkData M L T) (rHat : L → Fin T → ℝ) :
    pinnedPerturbedDual net rHat =
      ⟨fun l h ↦ max 0 (rHat l h - pinnedThreshold net l),
        fun m _ ↦ net.omega * net.termVal m⟩ := by rfl
@[simp] theorem pinnedPerturbedDual_loadDual (net : FluidNetworkData M L T)
    (rHat : L → Fin T → ℝ) (l : L) (h : Fin T) :
    (pinnedPerturbedDual net rHat).loadDual l h = max 0 (rHat l h - pinnedThreshold net l) := by rfl
@[simp] theorem pinnedPerturbedDual_pot (net : FluidNetworkData M L T)
    (rHat : L → Fin T → ℝ) (m : M) (t : ℕ) :
    (pinnedPerturbedDual net rHat).pot m t = net.omega * net.termVal m := by rfl
private lemma abs_sum_ite_sub_le [Fintype L] (P : L → Prop) (Q : L → Fin T → Prop)
    [DecidablePred P] [∀ l, DecidablePred (Q l)] (uHat u : L → Fin T → ℝ) :
    |(∑ l : L, if P l then ∑ h : Fin T, if Q l h then uHat l h else 0 else 0) -
      (∑ l : L, if P l then ∑ h : Fin T, if Q l h then u l h else 0 else 0)| ≤
      ∑ l : L, ∑ h : Fin T, |uHat l h - u l h| := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ ↦ ?_)
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun h _ ↦ by split_ifs <;> simp)
  · simp only [sub_self, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Idle-mass sensitivity bound: perturbing dispatch rates from `u` to `uHat` shifts the discrete
idle mass at any `(m, t)` by at most `2 ∑_{l, h} |uHat l h - u l h|`. -/
theorem abs_fluidIdleMass_perturbed_sub_le [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (lamHat rHat u uHat : L → Fin T → ℝ) (m : M) (t : ℕ) :
    |fluidIdleMass (perturbedNetwork net lamHat rHat) uHat m t - fluidIdleMass net u m t| ≤
      2 * ∑ l : L, ∑ h : Fin T, |uHat l h - u l h| := by
  rw [fluidIdleMass_def, fluidIdleMass_def]
  simp only [perturbedNetwork_initMass, perturbedNetwork_dest, perturbedNetwork_occTime,
    perturbedNetwork_origin]
  set inH := ∑ l : L, if net.dest l = m then
    ∑ h : Fin T, if h.val + net.occTime l < t then uHat l h else 0 else 0
  set inU := ∑ l : L, if net.dest l = m then
    ∑ h : Fin T, if h.val + net.occTime l < t then u l h else 0 else 0
  set outH := ∑ l : L, if net.origin l = m then
    ∑ h : Fin T, if h.val < t then uHat l h else 0 else 0
  set outU := ∑ l : L, if net.origin l = m then
    ∑ h : Fin T, if h.val < t then u l h else 0 else 0
  rw [show (net.initMass m + inH - outH) - (net.initMass m + inU - outU) =
    (inH - inU) - (outH - outU) by ring]
  linarith [abs_sub (inH - inU) (outH - outU),
    abs_sum_ite_sub_le (fun l ↦ net.dest l = m) (fun l h ↦ h.val + net.occTime l < t) uHat u,
    abs_sum_ite_sub_le (fun l ↦ net.origin l = m) (fun _ h ↦ h.val < t) uHat u]

/-- Deterministic LP basis stability (Lemma 3(a)): inside the open
basis-stability ball around a subcritical, threshold-separated fluid optimum `(u, d)`,
`uHat = sameBasisPrimal u lamHat` is subcritical with margin `zMin / 2`, primal-feasible, and
optimal together with `dHat = pinnedPerturbedDual net rHat`. -/
theorem dual_basis_stability_of_inBall [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta : ℝ} {lamHat rHat : L → Fin T → ℝ}
    (hvalid : IsValidFluidNetwork net) (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hcs : SatisfiesFluidCompSlack net u d) (hsub : IsSubcriticalFluid net u zMin)
    (hsep : ThresholdSeparation net u d eta)
    (hball : InBasisStabilityBall net zMin eta lamHat rHat) :
    let netHat := perturbedNetwork net lamHat rHat
    let uHat := sameBasisPrimal u lamHat
    let dHat := pinnedPerturbedDual net rHat
    IsSubcriticalFluid netHat uHat (zMin / 2) ∧ IsFluidPrimalFeasible netHat uHat ∧
      IsFluidDualFeasible netHat dHat ∧ SatisfiesFluidCompSlack netHat uHat dHat ∧
      fluidObj netHat uHat = fluidDualObj netHat dHat := by
  dsimp only
  set netHat := perturbedNetwork net lamHat rHat; set uHat := sameBasisPrimal u lamHat
  set dHat := pinnedPerturbedDual net rHat
  have hvalid' := (isValidFluidNetwork_def net).mp hvalid
  have hsub' := (isSubcriticalFluid_def net u zMin).mp hsub
  have hsep' := (thresholdSeparation_def net u d eta).mp hsep
  have hthresh := fluidThreshold_eq_pinnedThreshold_of_subcritical hsub hcs
  have hcell_diff : ∀ l h, |uHat l h - u l h| ≤ |lamHat l h - net.arrivalRate l h| := fun l h ↦ by
    dsimp only [uHat]; rw [sameBasisPrimal_def]
    rcases hsep'.2 l h with ⟨hu_eq, _⟩ | ⟨hu_zero, _⟩ <;> simp [*, harr l h]
  have hsubHat : IsSubcriticalFluid netHat uHat (zMin / 2) := by
    rw [isSubcriticalFluid_def]; refine ⟨by linarith [hsub'.1], fun m t ht ↦ ?_⟩
    have hsum_le : 2 * ∑ l : L, ∑ h : Fin T, |uHat l h - u l h| ≤ zMin / 2 := by
      by_cases hL : IsEmpty L
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; linarith [hsub'.1]
      · rw [not_isEmpty_iff] at hL
        have hcardL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
        have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hvalid'.1
        have hden : 0 < 4 * (T : ℝ) * (Fintype.card L : ℝ) := by positivity
        calc 2 * ∑ l : L, ∑ h : Fin T, |uHat l h - u l h|
            ≤ 2 * ∑ _l : L, ∑ _h : Fin T, zMin / (4 * (T : ℝ) * (Fintype.card L : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun h _ ↦
                le_trans (hcell_diff l h) ((le_div_iff₀ hden).mpr (by linarith [hball.2.1 l h])))
                (by norm_num)
          _ = zMin / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hT_pos.ne', hcardL_pos.ne']; ring
    linarith [(abs_le.mp (le_trans (abs_fluidIdleMass_perturbed_sub_le net lamHat rHat u uHat m t)
      hsum_le)).1, hsub'.2 m t ht]
  have hsubHat' := (isSubcriticalFluid_def netHat uHat (zMin / 2)).mp hsubHat
  have huHat : IsFluidPrimalFeasible netHat uHat :=
    (isFluidPrimalFeasible_def _ _).mpr ⟨fun l h ↦ by
      dsimp only [uHat]; rw [sameBasisPrimal_def, perturbedNetwork_arrivalRate]
      split_ifs <;> exact ⟨by linarith [hball.1 l h], by linarith [hball.1 l h]⟩,
      fun m t ht ↦ le_trans (by linarith [hsubHat'.1]) (hsubHat'.2 m t ht)⟩
  have hpotExt : ∀ m s, fluidPotExt netHat dHat m s = net.omega * net.termVal m := fun m s ↦ by
    rw [fluidPotExt_def]; split_ifs <;> simp [dHat, netHat]
  have hdHat : IsFluidDualFeasible netHat dHat :=
    (isFluidDualFeasible_def _ _).mpr ⟨fun _ _ ↦ le_max_left _ _, fun l h ↦ by
      rw [hpotExt, pinnedPerturbedDual_loadDual, pinnedPerturbedDual_pot,
        perturbedNetwork_meanReward, perturbedNetwork_origin, perturbedNetwork_dest]
      have hmax := le_max_right (0 : ℝ) (rHat l h - pinnedThreshold net l)
      rw [pinnedThreshold_def] at hmax ⊢; linarith, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hcsHat : SatisfiesFluidCompSlack netHat uHat dHat :=
    (satisfiesFluidCompSlack_def _ _ _).mpr ⟨fun l h ↦ by
      dsimp only [uHat]
      rw [sameBasisPrimal_def, pinnedPerturbedDual_loadDual, perturbedNetwork_arrivalRate]
      rcases hsep'.2 l h with ⟨hu_eq, _⟩ | ⟨hu_zero, hneg⟩
      · simp [hu_eq, harr l h]
      · simp [hu_zero, max_eq_left (show rHat l h - pinnedThreshold net l ≤ 0 by
          linarith [(abs_lt.mp (hball.2.2 l h)).2, hthresh l h])], fun l h ↦ by
      dsimp only [uHat]
      rw [sameBasisPrimal_def, hpotExt, pinnedPerturbedDual_loadDual, pinnedPerturbedDual_pot,
        perturbedNetwork_meanReward, perturbedNetwork_origin, perturbedNetwork_dest]
      rcases hsep'.2 l h with ⟨hu_eq, hsurp⟩ | ⟨hu_zero, _⟩
      · have hpos : 0 < u l h := hu_eq ▸ harr l h
        rw [max_eq_right (by linarith [(abs_lt.mp (hball.2.2 l h)).1, hthresh l h]),
          pinnedThreshold_def]; simp only [hpos, ↓reduceIte]; ring
      · simp [hu_zero], fun _ _ ↦ by simp [dHat], fun _ ↦ by simp [dHat, netHat]⟩
  exact ⟨hsubHat, huHat, hdHat, hcsHat,
    (fluidObj_eq_fluidDualObj_iff_compSlack huHat hdHat).2 hcsHat⟩

/-- Exact uniqueness of optimal duals inside the basis-stability ball (Lemma 3(a)): every
optimal dual `d'` has potentials `ω V(m)`, thresholds
`pinnedThreshold net l`, and load duals `max 0 (rHat l h - pinnedThreshold net l)` within
`|rHat l h - net.meanReward l h|` of `d.loadDual l h`. -/
theorem optimal_dual_eq_pinned_of_inBall [Fintype M] [DecidableEq M] [Fintype L]
    {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta : ℝ} {lamHat rHat : L → Fin T → ℝ}
    (hvalid : IsValidFluidNetwork net) (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hball : InBasisStabilityBall net zMin eta lamHat rHat)
    {d' : FluidDualVars M L T} (hd' : IsFluidDualFeasible (perturbedNetwork net lamHat rHat) d')
    (hopt : fluidDualObj (perturbedNetwork net lamHat rHat) d' =
      fluidObj (perturbedNetwork net lamHat rHat) (sameBasisPrimal u lamHat)) :
    (∀ m : M, ∀ t : ℕ, t ≤ T →
      d'.pot m t = d.pot m t ∧ d'.pot m t = net.omega * net.termVal m) ∧
    (∀ l : L, ∀ h : Fin T,
      fluidThreshold (perturbedNetwork net lamHat rHat) d' l h = fluidThreshold net d l h ∧
      fluidThreshold (perturbedNetwork net lamHat rHat) d' l h = pinnedThreshold net l) ∧
    (∀ l : L, ∀ h : Fin T,
      d'.loadDual l h = max 0 (rHat l h - pinnedThreshold net l) ∧
      |d'.loadDual l h - d.loadDual l h| ≤ |rHat l h - net.meanReward l h|) := by
  set netHat := perturbedNetwork net lamHat rHat; set uHat := sameBasisPrimal u lamHat
  obtain ⟨hsubHat, huHat, _, _, _⟩ := dual_basis_stability_of_inBall hvalid harr hcs hsub hsep hball
  have hcs' := (fluidObj_eq_fluidDualObj_iff_compSlack huHat hd').1 hopt.symm
  have hcs'' := (satisfiesFluidCompSlack_def netHat uHat d').mp hcs'
  have hsep' := (thresholdSeparation_def net u d eta).mp hsep
  have hpot : ∀ m t, t ≤ T → d'.pot m t = d.pot m t ∧ d'.pot m t = net.omega * net.termVal m :=
    fun m t ht ↦
      have h1 : d'.pot m t = net.omega * net.termVal m := by
        simpa [netHat] using pot_eq_omega_mul_termVal_of_subcritical hsubHat hcs' m ht
      ⟨by rw [h1, pot_eq_omega_mul_termVal_of_subcritical hsub hcs m ht], h1⟩
  have hthresh : ∀ l h, fluidThreshold netHat d' l h = fluidThreshold net d l h ∧
      fluidThreshold netHat d' l h = pinnedThreshold net l := fun l h ↦
    have h1 : fluidThreshold netHat d' l h = pinnedThreshold net l := by
      simpa [netHat] using fluidThreshold_eq_pinnedThreshold_of_subcritical hsubHat hcs' l h
    ⟨by rw [h1, fluidThreshold_eq_pinnedThreshold_of_subcritical hsub hcs l h], h1⟩
  refine ⟨hpot, hthresh, fun l h ↦ ?_⟩
  have hth := fluidThreshold_eq_pinnedThreshold_of_subcritical hsub hcs l h
  have hload_eq : d'.loadDual l h = max 0 (rHat l h - pinnedThreshold net l) := by
    rcases hsep'.2 l h with ⟨hu_eq, hsurp⟩ | ⟨hu_zero, hneg⟩
    · have huHat_pos : 0 < uHat l h := by
        dsimp only [uHat]; rw [sameBasisPrimal_def]; simp [hu_eq, harr l h, hball.1 l h]
      rcases mul_eq_zero.mp (hcs''.2.1 l h) with h0 | heq
      · linarith
      · have hdl : d'.loadDual l h = rHat l h - fluidThreshold netHat d' l h := by
          rw [fluidThreshold_def]; simp only [netHat, perturbedNetwork_meanReward,
            perturbedNetwork_origin, perturbedNetwork_dest, perturbedNetwork_occTime] at heq ⊢
          linarith
        rw [hdl, (hthresh l h).2, max_eq_right (by linarith [(abs_lt.mp (hball.2.2 l h)).1])]
    · have hcs_cap := hcs''.1 l h
      simp only [netHat, uHat, sameBasisPrimal_def, perturbedNetwork_arrivalRate, hu_zero,
        lt_self_iff_false, ↓reduceIte, sub_zero] at hcs_cap
      rcases mul_eq_zero.mp hcs_cap with h0 | h0
      · rw [h0, max_eq_left (by linarith [(abs_lt.mp (hball.2.2 l h)).2])]
      · linarith [hball.1 l h]
  refine ⟨hload_eq, ?_⟩
  rw [hload_eq, show d.loadDual l h = max 0 (net.meanReward l h - pinnedThreshold net l) by
    rw [← hth]; exact loadDual_eq_max_zero_sub_threshold hd hcs hsep (harr l h)]
  simpa [sub_sub_sub_cancel_right] using abs_max_zero_sub_max_zero_le
    (rHat l h - pinnedThreshold net l) (net.meanReward l h - pinnedThreshold net l)

/-- Empirical per-resource arrival mass `N_l(h, h + 1) / K` on cell `(l, h)` at scale `K`. -/
def empiricalArrivalMass {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T) (ω : Ω) : ℝ :=
  cellArrivalCount net K Y l h ω / (K : ℝ)
theorem empiricalArrivalMass_def {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T) :
    empiricalArrivalMass net K Y l h = fun ω ↦ cellArrivalCount net K Y l h ω / (K : ℝ) := by rfl
@[simp] theorem empiricalArrivalMass_apply {Ω : Type*} (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T) (ω : Ω) :
    empiricalArrivalMass net K Y l h ω = cellArrivalCount net K Y l h ω / (K : ℝ) := by rfl

/-- On `arrivalConcEvent`, every cell's empirical arrival mass deviates from `net.arrivalRate l h`
by at most `2 a_K / K`. -/
theorem abs_empiricalArrivalMass_sub_le_of_mem_arrivalConcEvent {Ω : Type*}
    (net : FluidNetworkData M L T) {K : ℕ} (hK : 1 ≤ K) (Y : L → ℝ → Ω → ℝ) {lamMax : ℝ}
    {ω : Ω} (hω : ω ∈ arrivalConcEvent net K Y lamMax) (l : L) (h : Fin T) :
    |empiricalArrivalMass net K Y l h ω - net.arrivalRate l h| ≤
      2 * arrivalConcThreshold lamMax T K / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h0 := (mem_arrivalConcEvent_iff net K Y lamMax ω).mp hω l ((h.val : ℕ) : ℝ)
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt h.isLt)⟩
  have h1 := (mem_arrivalConcEvent_iff net K Y lamMax ω).mp hω l ((h.val + 1 : ℕ) : ℝ)
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.isLt⟩
  rw [show empiricalArrivalMass net K Y l h ω - net.arrivalRate l h =
      ((laneCount net K Y l ((h.val + 1 : ℕ) : ℝ) ω -
          (K : ℝ) * fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ)) -
        (laneCount net K Y l (h.val : ℝ) ω -
          (K : ℝ) * fluidCumArrival net l (h.val : ℝ))) / (K : ℝ) by
        rw [empiricalArrivalMass_apply, cellArrivalCount_apply, ← fluidCumArrival_succ_sub net l h]
        field_simp [hKpos.ne']; ring, abs_div, abs_of_pos hKpos]
  exact div_le_div_of_nonneg_right (le_trans (abs_sub _ _) (by linarith)) hKpos.le

/-- Chebyshev `O_p(K^{-1/2})` deviation bound for the empirical cell arrival mass:
`Pr(|N_l(h, h + 1) / K - Λ_l(h)| ≥ c / √K) ≤ Λ_l(h) / c^2` for all `c > 0` and `K ≥ 1`. -/
theorem measureReal_empiricalArrivalMass_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (net : FluidNetworkData M L T) {K : ℕ} (hK : 1 ≤ K)
    (Y : L → ℝ → Ω → ℝ) (l : L) (h : Fin T)
    (hY : ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hnonneg : ∀ j : Fin T, 0 ≤ net.arrivalRate l j) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c / Real.sqrt (K : ℝ) ≤
      |empiricalArrivalMass net K Y l h ω - net.arrivalRate l h|} ≤
      net.arrivalRate l h / c ^ 2 := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hEq : empiricalArrivalMass net K Y l h =
      fun ω ↦ (K : ℝ)⁻¹ * cellArrivalCount net K Y l h ω :=
    funext fun ω ↦ by rw [empiricalArrivalMass_apply, div_eq_inv_mul]
  have hmem : MemLp (empiricalArrivalMass net K Y l h) 2 μ :=
    hEq ▸ (memLp_two_cellArrivalCount net K Y l h hY hnonneg).const_mul (K : ℝ)⁻¹
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem
    (div_pos hc (Real.sqrt_pos.mpr hKpos))
  rw [show μ[empiricalArrivalMass net K Y l h] = net.arrivalRate l h by
        rw [hEq, MeasureTheory.integral_const_mul, integral_cellArrivalCount net K Y l h hY hnonneg]
        field_simp [hKpos.ne'],
      show ProbabilityTheory.variance (empiricalArrivalMass net K Y l h) μ =
        net.arrivalRate l h / (K : ℝ) by
        rw [hEq, ProbabilityTheory.variance_const_mul,
          variance_cellArrivalCount net K Y l h hY hnonneg]; field_simp [hKpos.ne'],
      show (net.arrivalRate l h / (K : ℝ)) / (c / Real.sqrt (K : ℝ)) ^ 2 =
        net.arrivalRate l h / c ^ 2 by
        rw [div_pow, Real.sq_sqrt hKpos.le]; field_simp [hKpos.ne', hc.ne']] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal (div_nonneg (hnonneg h) (sq_nonneg c))] at hreal

/-- Deterministic sufficiency criterion for membership in `InBasisStabilityBall` on
`arrivalConcEvent`. -/
theorem inBasisStabilityBall_of_mem_arrivalConcEvent [Fintype L] {Ω : Type*}
    (net : FluidNetworkData M L T) {K : ℕ} (hK : 1 ≤ K) (Y : L → ℝ → Ω → ℝ)
    {lamMax zMin eta : ℝ} {rHat : L → Fin T → ℝ} {ω : Ω}
    (hω : ω ∈ arrivalConcEvent net K Y lamMax)
    (harr_rad : ∀ l : L, ∀ h : Fin T,
      2 * arrivalConcThreshold lamMax T K / (K : ℝ) < net.arrivalRate l h)
    (hidle_rad : 4 * (T : ℝ) * (Fintype.card L : ℝ) *
        (2 * arrivalConcThreshold lamMax T K / (K : ℝ)) < zMin)
    (hr : ∀ l : L, ∀ h : Fin T, |rHat l h - net.meanReward l h| < eta) :
    InBasisStabilityBall net zMin eta (fun l h ↦ empiricalArrivalMass net K Y l h ω) rHat := by
  refine ⟨fun l h ↦ ?_, fun l h ↦ ?_, hr⟩
  · linarith [(abs_le.mp (abs_empiricalArrivalMass_sub_le_of_mem_arrivalConcEvent
      net hK Y hω l h)).1, harr_rad l h]
  · linarith [mul_le_mul_of_nonneg_left
      (abs_empiricalArrivalMass_sub_le_of_mem_arrivalConcEvent net hK Y hω l h)
      (show 0 ≤ 4 * (T : ℝ) * (Fintype.card L : ℝ) by positivity)]

/-- Probabilistic Lemma 3(a): for all sufficiently large `K`, empirical
arrival masses and perturbed rewards lie in `InBasisStabilityBall` with failure probability at
most `2 |L| / K^2 + Pr(∃ l h, eta ≤ |rHat K l h - r̄_l(h)|)`. -/
theorem eventually_measureReal_empiricalArrivalMass_inBall [Fintype L] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (net : FluidNetworkData M L T)
    (Y : L → ℝ → Ω → ℝ) (rHat : ℕ → L → Fin T → Ω → ℝ) {lamMax zMin eta : ℝ}
    (hY : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l))
    (hT : 0 < T) (hlam : 0 < lamMax) (hz : 0 < zMin)
    (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hle : ∀ l : L, ∀ h : Fin T, net.arrivalRate l h ≤ lamMax) :
    ∀ᶠ K : ℕ in Filter.atTop,
      μ.real {ω | InBasisStabilityBall net zMin eta
        (fun l h ↦ empiricalArrivalMass net K Y l h ω) (fun l h ↦ rHat K l h ω)}ᶜ ≤
      2 * (Fintype.card L : ℝ) / (K : ℝ) ^ 2 +
        μ.real {ω | ¬ ∀ l : L, ∀ h : Fin T, |rHat K l h ω - net.meanReward l h| < eta} := by
  have htend_log : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
  have htend_rad :
      Tendsto (fun K : ℕ ↦ 2 * arrivalConcThreshold lamMax T K / (K : ℝ)) atTop (𝓝 0) := by
    have h0 := ((Real.continuous_sqrt.tendsto _).comp
      (htend_log.const_mul (6 * lamMax * (T : ℝ)))).const_mul 2
    rw [mul_zero, Real.sqrt_zero, mul_zero] at h0
    refine h0.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      dsimp only [Function.comp_apply]
      rw [arrivalConcThreshold_def, show 6 * lamMax * (T : ℝ) * (Real.log (K : ℝ) / (K : ℝ)) =
        (6 * lamMax * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) / (K : ℝ) ^ 2 by
          field_simp [hKpos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hKpos.le]; ring)
  have hev_idle : ∀ᶠ K : ℕ in Filter.atTop, 4 * (T : ℝ) * (Fintype.card L : ℝ) *
      (2 * arrivalConcThreshold lamMax T K / (K : ℝ)) < zMin :=
    (by simpa using htend_rad.const_mul (4 * (T : ℝ) * (Fintype.card L : ℝ)) :
      Tendsto (fun K : ℕ ↦ 4 * (T : ℝ) * (Fintype.card L : ℝ) *
        (2 * arrivalConcThreshold lamMax T K / (K : ℝ))) atTop (𝓝 0)).eventually (Iio_mem_nhds hz)
  have hev_arr : ∀ᶠ K : ℕ in Filter.atTop, ∀ l : L, ∀ h : Fin T,
      2 * arrivalConcThreshold lamMax T K / (K : ℝ) < net.arrivalRate l h := by
    filter_upwards [Filter.eventually_all.mpr fun p : L × Fin T ↦
      htend_rad.eventually (Iio_mem_nhds (harr p.1 p.2))] with K hK l h; exact hK (l, h)
  filter_upwards [eventually_measureReal_compl_arrivalConcEvent_le net Y hY hT hlam
      (fun l h ↦ (harr l h).le) hle, hev_idle, hev_arr, eventually_ge_atTop (1 : ℕ)] with
      K hconc hidle harrK hK
  by_cases hL : IsEmpty L
  · rw [show {ω | InBasisStabilityBall net zMin eta
        (fun l h ↦ empiricalArrivalMass net K Y l h ω) (fun l h ↦ rHat K l h ω)}ᶜ = ∅ by
          ext ω; simp [inBasisStabilityBall_iff], measureReal_empty]
    exact add_nonneg (by positivity) measureReal_nonneg
  · rw [not_isEmpty_iff] at hL; obtain ⟨l₀⟩ := hL
    have : IsProbabilityMeasure μ := (hY l₀).isProbabilityMeasure
    have hsub : {ω | InBasisStabilityBall net zMin eta
          (fun l h ↦ empiricalArrivalMass net K Y l h ω) (fun l h ↦ rHat K l h ω)}ᶜ ⊆
        (arrivalConcEvent net K Y lamMax)ᶜ ∪
          {ω | ¬ ∀ l : L, ∀ h : Fin T, |rHat K l h ω - net.meanReward l h| < eta} := fun ω hω ↦ by
      by_cases hE : ω ∈ arrivalConcEvent net K Y lamMax
      · exact Or.inr fun hr ↦
          hω (inBasisStabilityBall_of_mem_arrivalConcEvent net hK Y hE harrK hidle hr)
      · exact Or.inl hE
    linarith [MeasureTheory.measureReal_mono (μ := μ) hsub,
      MeasureTheory.measureReal_union_le (μ := μ) (arrivalConcEvent net K Y lamMax)ᶜ
        {ω | ¬ ∀ l : L, ∀ h : Fin T, |rHat K l h ω - net.meanReward l h| < eta}]

end BasisStability
/-! ### Part 2: Lemma 3(b) — Bucket-Averaged Load Dual Convergence at `O_p(n^{-1/2})` -/
section BucketLoadDuals

/-- Bucket-averaged load dual `(1 / n) ∑_{i=1}^n max(0, r_i - θ̂)` over `n` load rewards `r` and
fitted acceptance threshold `thetaHat`. -/
def avgLoadDual (n : ℕ) (r : Fin n → ℝ) (thetaHat : ℝ) : ℝ :=
  (∑ i : Fin n, max 0 (r i - thetaHat)) / (n : ℝ)
theorem avgLoadDual_def (n : ℕ) (r : Fin n → ℝ) (thetaHat : ℝ) :
    avgLoadDual n r thetaHat = (∑ i : Fin n, max 0 (r i - thetaHat)) / (n : ℝ) := by rfl

/-- Threshold sensitivity: `avgLoadDual n r` is `1`-Lipschitz in `thetaHat` for `n ≥ 1`. -/
theorem abs_avgLoadDual_sub_le {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (thetaHat theta : ℝ) :
    |avgLoadDual n r thetaHat - avgLoadDual n r theta| ≤ |thetaHat - theta| := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [avgLoadDual_def, avgLoadDual_def, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
  calc |∑ i : Fin n, (max 0 (r i - thetaHat) - max 0 (r i - theta))|
      ≤ ∑ i : Fin n, |max 0 (r i - thetaHat) - max 0 (r i - theta)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, |thetaHat - theta| := Finset.sum_le_sum fun i _ ↦ by
        have h := abs_max_zero_sub_max_zero_le (r i - thetaHat) (r i - theta)
        rwa [show (r i - thetaHat) - (r i - theta) = -(thetaHat - theta) by ring, abs_neg] at h
    _ = |thetaHat - theta| * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Deterministic bounded-dispersion bound (Lemma 3(b)): `avgLoadDual n r thetaHat` deviates from
`max 0 (rBar - theta)` by at most the mean within-cell dispersion plus `|thetaHat - theta|`. -/
theorem abs_avgLoadDual_sub_fluid_le {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (thetaHat theta rBar : ℝ) :
    |avgLoadDual n r thetaHat - max 0 (rBar - theta)| ≤
      (∑ i : Fin n, |r i - rBar|) / (n : ℝ) + |thetaHat - theta| := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : |avgLoadDual n r theta - max 0 (rBar - theta)| ≤
      (∑ i : Fin n, |r i - rBar|) / (n : ℝ) := by
    have hconst : max 0 (rBar - theta) = (∑ _i : Fin n, max 0 (rBar - theta)) / (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne']
    rw [avgLoadDual_def, hconst, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hnR]
    refine div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun i _ ↦ by
        simpa [sub_sub_sub_cancel_right] using
          abs_max_zero_sub_max_zero_le (r i - theta) (rBar - theta))) hnR.le
  have htri := abs_add_le (avgLoadDual n r thetaHat - avgLoadDual n r theta)
    (avgLoadDual n r theta - max 0 (rBar - theta))
  rw [sub_add_sub_cancel] at htri; linarith [abs_avgLoadDual_sub_le hn r thetaHat theta]

/-- Uniform within-cell dispersion corollary: if `|r i - rBar| ≤ delta` for all `i`, then
`|avgLoadDual n r thetaHat - max 0 (rBar - theta)| ≤ delta + |thetaHat - theta|`. -/
theorem abs_avgLoadDual_sub_fluid_le_of_dispersion {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (thetaHat theta rBar delta : ℝ) (hdisp : ∀ i : Fin n, |r i - rBar| ≤ delta) :
    |avgLoadDual n r thetaHat - max 0 (rBar - theta)| ≤ delta + |thetaHat - theta| := by
  have hsum : (∑ i : Fin n, |r i - rBar|) / (n : ℝ) ≤ delta := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact le_trans (Finset.sum_le_sum fun i _ ↦ hdisp i)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
  linarith [abs_avgLoadDual_sub_fluid_le hn r thetaHat theta rBar]

/-- Stochastic `O_p(n^{-1/2})` Chebyshev bound for the bucket-averaged load dual at `theta`
(Lemma 3(b)): for pairwise uncorrelated `L^2` load rewards `R` with
common surplus expectation `muRent` and variance `≤ sigmaSq`,
`Pr(|avgLoadDual n (R · ω) theta - muRent| ≥ c / √n) ≤ sigmaSq / c^2` for all `c > 0`, `n ≥ 1`. -/
theorem measureReal_avgLoadDual_sub_expected_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (R : Fin n → Ω → ℝ) (theta muRent sigmaSq : ℝ)
    (hmem : ∀ i : Fin n, MemLp (fun ω ↦ max 0 (R i ω - theta)) 2 μ)
    (huncorr : ∀ i j : Fin n, i ≠ j → ProbabilityTheory.covariance
      (fun ω ↦ max 0 (R i ω - theta)) (fun ω ↦ max 0 (R j ω - theta)) μ = 0)
    (hmean : ∀ i : Fin n, ∫ ω, max 0 (R i ω - theta) ∂μ = muRent)
    (hvar : ∀ i : Fin n, ProbabilityTheory.variance (fun ω ↦ max 0 (R i ω - theta)) μ ≤ sigmaSq)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c / Real.sqrt (n : ℝ) ≤ |avgLoadDual n (fun i ↦ R i ω) theta - muRent|} ≤
      sigmaSq / c ^ 2 := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ max 0 (R i ω - theta)
  let S : Ω → ℝ := fun ω ↦ avgLoadDual n (fun i ↦ R i ω) theta
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_eq : S = fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, Z i ω) :=
    funext fun ω ↦ by dsimp [S, Z]; rw [avgLoadDual_def, div_eq_inv_mul]
  have hsum_mi : ∀ s : Finset (Fin n),
      MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 μ ∧ ∫ ω, (∑ i ∈ s, Z i ω) ∂μ = ∑ i ∈ s, ∫ ω, Z i ω ∂μ := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hEq : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) = fun ω ↦ Z a ω + ∑ i ∈ s, Z i ω :=
          funext fun ω ↦ Finset.sum_insert ha
        exact ⟨hEq ▸ (hmem a).add ih.1, by
          rw [hEq, MeasureTheory.integral_add ((hmem a).integrable one_le_two)
            (ih.1.integrable one_le_two), ih.2, Finset.sum_insert ha]⟩
  have hS_mem : MemLp S 2 μ := hS_eq ▸ (hsum_mi Finset.univ).1.const_mul (n : ℝ)⁻¹
  have hS_mean : μ[S] = muRent := by
    rw [hS_eq, MeasureTheory.integral_const_mul, (hsum_mi Finset.univ).2,
      Finset.sum_congr rfl fun i _ ↦ hmean i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne']
  have hsum_var : ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, Z i ω) μ =
      ∑ i : Fin n, ProbabilityTheory.variance (Z i) μ := by
    rw [show (fun ω ↦ ∑ i : Fin n, Z i ω) = ∑ i : Fin n, Z i by ext ω; simp,
      ProbabilityTheory.variance_sum hmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ huncorr i j hji.symm)
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
    exact ProbabilityTheory.covariance_self (hmem i).aemeasurable
  have hS_var_le : ProbabilityTheory.variance S μ ≤ sigmaSq / (n : ℝ) := by
    rw [hS_eq, ProbabilityTheory.variance_const_mul, hsum_var]
    have hsum_le : ∑ i : Fin n, ProbabilityTheory.variance (Z i) μ ≤ (n : ℝ) * sigmaSq :=
      le_trans (Finset.sum_le_sum fun i _ ↦ hvar i) (by simp [Finset.sum_const, nsmul_eq_mul])
    exact le_trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
      (by field_simp [hnR.ne']; exact le_rfl)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_mem
    (div_pos hc (Real.sqrt_pos.mpr hnR))
  rw [hS_mean] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg S μ) (sq_nonneg _))]
    at hreal
  exact le_trans hreal (le_trans (div_le_div_of_nonneg_right hS_var_le (sq_nonneg _))
    (by rw [div_pow, Real.sq_sqrt hnR.le]; field_simp [hnR.ne', hc.ne']; exact le_rfl))

/-- Combined `O_p(n^{-1/2})` convergence bound with random threshold estimate `thetaHat`
(Lemma 3(b)): `Pr(|avgLoadDual n (R · ω) (thetaHat ω) - muRent| ≥ c / √n + eps)` is at most
`σ² / c² + Pr(|θ̂ - θ| > eps)`. -/
theorem measureReal_avgLoadDual_fitted_sub_expected_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (R : Fin n → Ω → ℝ) (thetaHat : Ω → ℝ) (theta muRent sigmaSq eps : ℝ)
    (hmem : ∀ i : Fin n, MemLp (fun ω ↦ max 0 (R i ω - theta)) 2 μ)
    (huncorr : ∀ i j : Fin n, i ≠ j → ProbabilityTheory.covariance
      (fun ω ↦ max 0 (R i ω - theta)) (fun ω ↦ max 0 (R j ω - theta)) μ = 0)
    (hmean : ∀ i : Fin n, ∫ ω, max 0 (R i ω - theta) ∂μ = muRent)
    (hvar : ∀ i : Fin n, ProbabilityTheory.variance (fun ω ↦ max 0 (R i ω - theta)) μ ≤ sigmaSq)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c / Real.sqrt (n : ℝ) + eps ≤
      |avgLoadDual n (fun i ↦ R i ω) (thetaHat ω) - muRent|} ≤
      sigmaSq / c ^ 2 + μ.real {ω | eps < |thetaHat ω - theta|} := by
  have hsub : {ω | c / Real.sqrt (n : ℝ) + eps ≤
        |avgLoadDual n (fun i ↦ R i ω) (thetaHat ω) - muRent|} ⊆
      {ω | c / Real.sqrt (n : ℝ) ≤ |avgLoadDual n (fun i ↦ R i ω) theta - muRent|} ∪
        {ω | eps < |thetaHat ω - theta|} := fun ω hω ↦
    if hth : eps < |thetaHat ω - theta| then Or.inr hth else Or.inl (by
      have htri := abs_add_le
        (avgLoadDual n (fun i ↦ R i ω) (thetaHat ω) - avgLoadDual n (fun i ↦ R i ω) theta)
        (avgLoadDual n (fun i ↦ R i ω) theta - muRent)
      rw [sub_add_sub_cancel] at htri
      change c / Real.sqrt (n : ℝ) ≤ |avgLoadDual n (fun i ↦ R i ω) theta - muRent|
      linarith [hω.out, not_lt.mp hth,
        abs_avgLoadDual_sub_le hn (fun i ↦ R i ω) (thetaHat ω) theta])
  linarith [measureReal_avgLoadDual_sub_expected_ge_le (μ := μ) hn R theta muRent sigmaSq
      hmem huncorr hmean hvar hc, MeasureTheory.measureReal_mono (μ := μ) hsub,
    MeasureTheory.measureReal_union_le (μ := μ)
      {ω | c / Real.sqrt (n : ℝ) ≤ |avgLoadDual n (fun i ↦ R i ω) theta - muRent|}
      {ω | eps < |thetaHat ω - theta|}]

/-- Specialization of `measureReal_avgLoadDual_sub_expected_ge_le` for pairwise independent `R`. -/
theorem measureReal_avgLoadDual_sub_expected_ge_le_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (R : Fin n → Ω → ℝ) (theta muRent sigmaSq : ℝ)
    (hmem : ∀ i : Fin n, MemLp (fun ω ↦ max 0 (R i ω - theta)) 2 μ)
    (hindep : ∀ i j : Fin n, i ≠ j → IndepFun (R i) (R j) μ)
    (hmean : ∀ i : Fin n, ∫ ω, max 0 (R i ω - theta) ∂μ = muRent)
    (hvar : ∀ i : Fin n, ProbabilityTheory.variance (fun ω ↦ max 0 (R i ω - theta)) μ ≤ sigmaSq)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c / Real.sqrt (n : ℝ) ≤ |avgLoadDual n (fun i ↦ R i ω) theta - muRent|} ≤
      sigmaSq / c ^ 2 := by
  have hm : Measurable (fun x : ℝ ↦ max (0 : ℝ) (x - theta)) := by fun_prop
  exact measureReal_avgLoadDual_sub_expected_ge_le hn R theta muRent sigmaSq hmem
    (fun i j hij ↦ ((hindep i j hij).comp hm hm).covariance_eq_zero (hmem i) (hmem j))
    hmean hvar hc

end BucketLoadDuals
/-! ### Part 3: Lemma 3(c) — Chain-Packing LP vs. Arc-Flow LP Equivalence under (A2) -/
section ClockRenewingArcFlow
variable {M : Type*} {K N : ℕ}

/-- Assumption (A2) clock-renewal structure on a realized `FleetScenario M K N`: idling leaves
state unchanged, serving `l` relocates to `l.dest` with occupation time `l.travelTime`,
feasibility reduces to market match and time availability, and reward depends only on the load. -/
def IsClockRenewingScenario (sc : FleetScenario M K N) : Prop :=
  (∀ x l, sc.idleStep x l = x) ∧ (∀ x l, (sc.serviceStep x l).market = l.dest) ∧
    (∀ x l, (sc.serviceStep x l).nextAvail = max x.nextAvail l.arrivalTime + l.travelTime) ∧
    (∀ k a s i, sc.feasible (resourceTrajectory sc k a s) (sc.loads i) ↔
      (resourceTrajectory sc k a s).market = (sc.loads i).origin ∧
        (resourceTrajectory sc k a s).nextAvail ≤ (sc.loads i).arrivalTime) ∧
    (∀ x y i, sc.reward x (sc.loads i) = sc.reward y (sc.loads i))

theorem isClockRenewingScenario_def (sc : FleetScenario M K N) :
    IsClockRenewingScenario sc ↔
      (∀ x l, sc.idleStep x l = x) ∧ (∀ x l, (sc.serviceStep x l).market = l.dest) ∧
        (∀ x l, (sc.serviceStep x l).nextAvail = max x.nextAvail l.arrivalTime + l.travelTime) ∧
        (∀ k a s i, sc.feasible (resourceTrajectory sc k a s) (sc.loads i) ↔
          (resourceTrajectory sc k a s).market = (sc.loads i).origin ∧
            (resourceTrajectory sc k a s).nextAvail ≤ (sc.loads i).arrivalTime) ∧
        (∀ x y i, sc.reward x (sc.loads i) = sc.reward y (sc.loads i)) := by exact Iff.rfl

/-- Legal source-to-load DAG arc for resource `k`. -/
def CanStartEdge (sc : FleetScenario M K N) (k : Fin K) (j : Fin N) : Prop :=
  (sc.initState k).market = (sc.loads j).origin ∧
    (sc.initState k).nextAvail ≤ (sc.loads j).arrivalTime
theorem canStartEdge_iff (sc : FleetScenario M K N) (k : Fin K) (j : Fin N) :
    CanStartEdge sc k j ↔ (sc.initState k).market = (sc.loads j).origin ∧
      (sc.initState k).nextAvail ≤ (sc.loads j).arrivalTime := by exact Iff.rfl
/-- Legal load-to-load DAG arc `i → j`. -/
def CanStepEdge (sc : FleetScenario M K N) (i j : Fin N) : Prop :=
  i < j ∧ (sc.loads i).dest = (sc.loads j).origin ∧
    (sc.loads i).arrivalTime + (sc.loads i).travelTime ≤ (sc.loads j).arrivalTime
theorem canStepEdge_iff (sc : FleetScenario M K N) (i j : Fin N) :
    CanStepEdge sc i j ↔ i < j ∧ (sc.loads i).dest = (sc.loads j).origin ∧
      (sc.loads i).arrivalTime + (sc.loads i).travelTime ≤ (sc.loads j).arrivalTime := by
  exact Iff.rfl
/-- Single-resource arc flow on the finite market-time DAG over `Fin N` load nodes. -/
@[ext] structure UnitResourceFlow (N : ℕ) where
  /-- Direct idle flow from source to sink serving no loads. -/
  idle : ℝ
  /-- Flow entering load `j` directly from the resource's initial state. -/
  start : Fin N → ℝ
  /-- Flow transitioning from completed load `i` directly to load `j`. -/
  step : Fin N → Fin N → ℝ
  /-- Flow exiting to the terminal sink after completing load `i`. -/
  finish : Fin N → ℝ
/-- Total source mass `f.idle + ∑_j f.start j` emitted by a single-resource flow `f`. -/
def flowMass (f : UnitResourceFlow N) : ℝ := f.idle + ∑ j : Fin N, f.start j
theorem flowMass_def (f : UnitResourceFlow N) :
    flowMass f = f.idle + ∑ j : Fin N, f.start j := by rfl
/-- Total flow `f.start j + ∑_i f.step i j` passing through load node `j`. -/
def flowLoadUsage (f : UnitResourceFlow N) (j : Fin N) : ℝ := f.start j + ∑ i : Fin N, f.step i j
theorem flowLoadUsage_def (f : UnitResourceFlow N) (j : Fin N) :
    flowLoadUsage f j = f.start j + ∑ i : Fin N, f.step i j := by rfl
/-- Arc-flow reward of a single-resource flow `f` on scenario `sc` for resource `k`. -/
def flowReward (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) : ℝ :=
  f.idle * (sc.omega * sc.termVal (sc.initState k).market) +
    (∑ j : Fin N, f.finish j * (sc.omega * sc.termVal (sc.loads j).dest)) +
    ∑ j : Fin N, flowLoadUsage f j * sc.reward (sc.initState k) (sc.loads j)
theorem flowReward_def (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) :
    flowReward sc k f = f.idle * (sc.omega * sc.termVal (sc.initState k).market) +
      (∑ j : Fin N, f.finish j * (sc.omega * sc.termVal (sc.loads j).dest)) +
      ∑ j : Fin N, flowLoadUsage f j * sc.reward (sc.initState k) (sc.loads j) := by rfl
/-- Nonnegative Kirchhoff flow on the market-time DAG for resource `k`. -/
def IsNonnegResourceFlow (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) : Prop :=
  0 ≤ f.idle ∧ (∀ j : Fin N, 0 ≤ f.start j) ∧ (∀ i j : Fin N, 0 ≤ f.step i j) ∧
    (∀ i : Fin N, 0 ≤ f.finish i) ∧
    (∀ j : Fin N, ¬CanStartEdge sc k j → f.start j = 0) ∧
    (∀ i j : Fin N, ¬CanStepEdge sc i j → f.step i j = 0) ∧
    (∀ j : Fin N, f.start j + ∑ i : Fin N, f.step i j = f.finish j + ∑ m : Fin N, f.step j m)
theorem isNonnegResourceFlow_iff (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) :
    IsNonnegResourceFlow sc k f ↔
      0 ≤ f.idle ∧ (∀ j : Fin N, 0 ≤ f.start j) ∧ (∀ i j : Fin N, 0 ≤ f.step i j) ∧
        (∀ i : Fin N, 0 ≤ f.finish i) ∧ (∀ j : Fin N, ¬CanStartEdge sc k j → f.start j = 0) ∧
        (∀ i j : Fin N, ¬CanStepEdge sc i j → f.step i j = 0) ∧
        (∀ j : Fin N, f.start j + ∑ i : Fin N, f.step i j =
          f.finish j + ∑ m : Fin N, f.step j m) := by exact Iff.rfl
/-- Single-resource unit-flow polyhedron on the market-time DAG. -/
def IsUnitResourceFlow (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) : Prop :=
  IsNonnegResourceFlow sc k f ∧ flowMass f = 1
theorem isUnitResourceFlow_def (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) :
    IsUnitResourceFlow sc k f ↔ IsNonnegResourceFlow sc k f ∧ flowMass f = 1 := by exact Iff.rfl

/-- `{0, 1}` unit flow on the market-time DAG induced by a chain indicator `a : Fin N → Bool`. -/
def chainToFlow (a : Fin N → Bool) : UnitResourceFlow N where
  idle := if ∀ t : Fin N, a t = false then 1 else 0
  start j := if a j = true ∧ ∀ i : Fin N, i < j → a i = false then 1 else 0
  step i j :=
    if i < j ∧ a i = true ∧ a j = true ∧ ∀ m : Fin N, i < m → m < j → a m = false then 1 else 0
  finish i := if a i = true ∧ ∀ j : Fin N, i < j → a j = false then 1 else 0
theorem chainToFlow_idle (a : Fin N → Bool) :
    (chainToFlow a).idle = if ∀ t : Fin N, a t = false then 1 else 0 := by rfl
theorem chainToFlow_start (a : Fin N → Bool) (j : Fin N) :
    (chainToFlow a).start j = if a j = true ∧ ∀ i : Fin N, i < j → a i = false then 1 else 0 := by
  rfl
theorem chainToFlow_step (a : Fin N → Bool) (i j : Fin N) :
    (chainToFlow a).step i j =
      if i < j ∧ a i = true ∧ a j = true ∧ ∀ m : Fin N, i < m → m < j → a m = false
      then 1 else 0 := by rfl
theorem chainToFlow_finish (a : Fin N → Bool) (i : Fin N) :
    (chainToFlow a).finish i = if a i = true ∧ ∀ j : Fin N, i < j → a j = false then 1 else 0 := by
  rfl

private lemma ite10_eq_one {P : Prop} [Decidable P] : (if P then (1 : ℝ) else 0) = 1 ↔ P := by
  split_ifs with h <;> simp [h]
private lemma ite10_eq_zero {P : Prop} [Decidable P] : (if P then (1 : ℝ) else 0) = 0 ↔ ¬P := by
  split_ifs with h <;> simp [h]

private lemma traj_eq_init_of_none_before {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (k : Fin K) (a : Fin N → Bool) (s : Fin (N + 1))
    (hnone : ∀ i : Fin N, i.val < s.val → a i = false) :
    resourceTrajectory sc k a s = sc.initState k := by
  induction s using Fin.induction with
  | zero => exact resourceTrajectory_zero sc k a
  | succ t ih =>
      rw [resourceTrajectory_succ, hnone t (Nat.lt_succ_self t.val)]
      simp only [Bool.false_eq_true, ↓reduceIte, hcr.1]
      exact ih fun i hi ↦ hnone i (Nat.lt_succ_of_lt hi)
private lemma traj_eq_after_last {sc : FleetScenario M K N} (hcr : IsClockRenewingScenario sc)
    (k : Fin K) (a : Fin N → Bool) {i : Fin N} {s : Fin (N + 1)} (his : i.val < s.val)
    (hnone : ∀ m : Fin N, i < m → m.val < s.val → a m = false) :
    resourceTrajectory sc k a s = resourceTrajectory sc k a i.succ := by
  induction s using Fin.induction with
  | zero => simp only [Fin.val_zero] at his; omega
  | succ t ih =>
      by_cases hti : t = i
      · subst hti; rfl
      · have hilt : i < t := Fin.lt_def.mpr (by
          have : t.val ≠ i.val := fun h ↦ hti (Fin.ext h); simp only [Fin.val_succ] at his; omega)
        rw [resourceTrajectory_succ, hnone t hilt (Nat.lt_succ_self t.val)]
        simp only [Bool.false_eq_true, ↓reduceIte, hcr.1]
        exact ih hilt fun m hm1 hm2 ↦ hnone m hm1 (Nat.lt_succ_of_lt hm2)
private lemma sum_ite10_eq_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {x0 : α} (h0 : P x0) (huniq : ∀ x, P x → x = x0) :
    (∑ x : α, if P x then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single x0 (fun x _ hne ↦ ite10_eq_zero.mpr fun hx ↦ hne (huniq x hx))
    (fun hm ↦ absurd (Finset.mem_univ x0) hm)]; exact ite10_eq_one.mpr h0
private lemma exists_min_of_exists {P : Fin N → Prop} (h : ∃ t, P t) :
    ∃ t0, P t0 ∧ ∀ t < t0, ¬P t := by
  classical
  have hs : (Finset.univ.filter P).Nonempty :=
    let ⟨t, ht⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  exact ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2, fun t ht hpt ↦
    not_le_of_gt ht (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩))⟩
private lemma exists_max_of_exists {P : Fin N → Prop} (h : ∃ t, P t) :
    ∃ t0, P t0 ∧ ∀ t, t0 < t → ¬P t := by
  classical
  have hs : (Finset.univ.filter P).Nonempty :=
    let ⟨t, ht⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  exact ⟨_, (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2, fun t ht hpt ↦
    not_le_of_gt ht (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpt⟩))⟩

private lemma chainToFlow_balance (a : Fin N → Bool) :
    flowMass (chainToFlow a) = 1 ∧
      (∀ j : Fin N, flowLoadUsage (chainToFlow a) j = if a j then 1 else 0) ∧
      (∀ j : Fin N, (chainToFlow a).finish j + ∑ m : Fin N, (chainToFlow a).step j m =
        if a j then 1 else 0) := by
  classical
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [flowMass_def]; dsimp only [chainToFlow]
    by_cases hall : ∀ t : Fin N, a t = false
    · simp [hall]
    · push Not at hall
      obtain ⟨j0, hj0, hmin⟩ := exists_min_of_exists (P := fun t ↦ a t = true)
        (let ⟨t, ht⟩ := hall; ⟨t, Bool.eq_true_of_not_eq_false ht⟩)
      rw [ite10_eq_zero.mpr (fun h ↦ by cases hj0.symm.trans (h j0)), zero_add]
      exact sum_ite10_eq_one _ ⟨hj0, fun i hi ↦ Bool.eq_false_iff.mpr (hmin i hi)⟩ fun j ⟨hjt, hp⟩ ↦
        (lt_trichotomy j j0).elim (fun h ↦ absurd hjt (hmin j h)) fun h ↦
          h.elim id fun h ↦ by cases hj0.symm.trans (hp j0 h)
  · rw [flowLoadUsage_def]
    by_cases haj : a j = true
    · simp only [haj, ↓reduceIte]; dsimp only [chainToFlow]
      by_cases hp : ∃ i : Fin N, i < j ∧ a i = true
      · obtain ⟨i0, hi0, hmax⟩ := exists_max_of_exists hp
        rw [ite10_eq_zero.mpr (fun ⟨_, h⟩ ↦ by cases hi0.2.symm.trans (h i0 hi0.1)), zero_add]
        exact sum_ite10_eq_one _ ⟨hi0.1, hi0.2, haj, fun m h1 h2 ↦
          Bool.eq_false_iff.mpr fun hm ↦ hmax m h1 ⟨h2, hm⟩⟩ fun i ⟨hij, hai, _, hg⟩ ↦
            (lt_trichotomy i i0).elim (fun h ↦ by cases hi0.2.symm.trans (hg i0 h hi0.1))
              fun h ↦ h.elim id fun h ↦ absurd ⟨hij, hai⟩ (hmax i h)
      · have hnone : ∀ i < j, a i = false := fun i h ↦ Bool.eq_false_iff.mpr fun ha ↦ hp ⟨i, h, ha⟩
        rw [ite10_eq_one.mpr ⟨haj, hnone⟩, Finset.sum_eq_zero fun i _ ↦
          ite10_eq_zero.mpr (fun ⟨hij, hai, _⟩ ↦ by cases hai.symm.trans (hnone i hij)), add_zero]
    · simp [chainToFlow, Bool.eq_false_iff.mpr haj]
  · by_cases haj : a j = true
    · simp only [haj, ↓reduceIte]; dsimp only [chainToFlow]
      by_cases hq : ∃ m : Fin N, j < m ∧ a m = true
      · obtain ⟨m0, hm0, hmin⟩ := exists_min_of_exists hq
        rw [ite10_eq_zero.mpr (fun ⟨_, h⟩ ↦ by cases hm0.2.symm.trans (h m0 hm0.1)), zero_add]
        exact sum_ite10_eq_one _ ⟨hm0.1, haj, hm0.2, fun r h1 h2 ↦
          Bool.eq_false_iff.mpr fun hr ↦ hmin r h2 ⟨h1, hr⟩⟩ fun m ⟨hjm, _, ham, hg⟩ ↦
            (lt_trichotomy m m0).elim (fun h ↦ absurd ⟨hjm, ham⟩ (hmin m h))
              fun h ↦ h.elim id fun h ↦ by cases hm0.2.symm.trans (hg m0 hm0.1 h)
      · have hnone : ∀ m, j < m → a m = false :=
          fun m h ↦ Bool.eq_false_iff.mpr fun ha ↦ hq ⟨m, h, ha⟩
        rw [ite10_eq_one.mpr ⟨haj, hnone⟩, Finset.sum_eq_zero fun m _ ↦
          ite10_eq_zero.mpr (fun ⟨hjm, _, ham, _⟩ ↦ by cases ham.symm.trans (hnone m hjm)),
          add_zero]
    · simp [chainToFlow, Bool.eq_false_iff.mpr haj]

/-- Every feasible single-resource chain `a` induces a unit flow `chainToFlow a` with identical
load usage and identical total reward under Assumption (A2). -/
theorem isUnitResourceFlow_chainToFlow {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (k : Fin K) {a : Fin N → Bool}
    (ha : IsFeasibleResourcePlan sc k a) :
    IsUnitResourceFlow sc k (chainToFlow a) ∧
      (∀ j : Fin N, flowLoadUsage (chainToFlow a) j = if a j then 1 else 0) ∧
      flowReward sc k (chainToFlow a) = resourcePlanReward sc k a := by
  classical
  obtain ⟨hmass, husage, hout⟩ := chainToFlow_balance a
  refine ⟨⟨⟨by simp only [chainToFlow]; split_ifs <;> norm_num,
    fun _ ↦ by simp only [chainToFlow]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp only [chainToFlow]; split_ifs <;> norm_num,
    fun _ ↦ by simp only [chainToFlow]; split_ifs <;> norm_num,
    fun j hnot ↦ ite10_eq_zero.mpr fun ⟨haj, hprev⟩ ↦ by
      have hfeas := (isFeasibleResourcePlan_iff sc k a).mp ha j haj
      rw [hcr.2.2.2.1, traj_eq_init_of_none_before hcr k a j.castSucc fun i hi ↦
        hprev i (Fin.lt_def.mpr hi)] at hfeas; exact hnot hfeas,
    fun i j hnot ↦ ite10_eq_zero.mpr fun ⟨hij, hai, haj, hgap⟩ ↦ by
      have hfeasi := (isFeasibleResourcePlan_iff sc k a).mp ha i hai; rw [hcr.2.2.2.1] at hfeasi
      have hfeasj := (isFeasibleResourcePlan_iff sc k a).mp ha j haj
      rw [hcr.2.2.2.1, traj_eq_after_last hcr k a (s := j.castSucc) (Fin.lt_def.mp hij)
          fun m h1 h2 ↦ hgap m h1 (Fin.lt_def.mpr h2), resourceTrajectory_succ, hai] at hfeasj
      simp only [↓reduceIte, hcr.2.1, hcr.2.2.1, max_eq_right hfeasi.2] at hfeasj
      exact hnot ⟨hij, hfeasj.1, hfeasj.2⟩,
    fun j ↦ by rw [← flowLoadUsage_def, husage j, hout j]⟩, hmass⟩, husage, ?_⟩
  rw [flowReward_def, resourcePlanReward_def]
  have hserv : (∑ j : Fin N, flowLoadUsage (chainToFlow a) j * sc.reward (sc.initState k)
        (sc.loads j)) = ∑ j : Fin N, if a j then sc.reward
          (resourceTrajectory sc k a j.castSucc) (sc.loads j) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [husage j, hcr.2.2.2.2 (sc.initState k) (resourceTrajectory sc k a j.castSucc) j]
      split_ifs <;> ring
  have hterm : (chainToFlow a).idle * (sc.omega * sc.termVal (sc.initState k).market) +
        (∑ j : Fin N, (chainToFlow a).finish j * (sc.omega * sc.termVal (sc.loads j).dest)) =
        sc.omega * sc.termVal (resourceTrajectory sc k a (Fin.last N)).market := by
    by_cases hall : ∀ t : Fin N, a t = false
    · rw [traj_eq_init_of_none_before hcr k a (Fin.last N) fun i _ ↦ hall i]
      simp [chainToFlow, hall]
    · push Not at hall
      obtain ⟨jl, hjl, hmax⟩ := exists_max_of_exists (P := fun t ↦ a t = true)
        (let ⟨t, ht⟩ := hall; ⟨t, Bool.eq_true_of_not_eq_false ht⟩)
      have hmax' : ∀ j, jl < j → a j = false := fun j hj ↦ Bool.eq_false_iff.mpr (hmax j hj)
      dsimp only [chainToFlow]
      rw [ite10_eq_zero.mpr (fun h ↦ by cases hjl.symm.trans (h jl)), zero_mul, zero_add,
        Finset.sum_eq_single jl (fun j _ hjne ↦ by
          rw [ite10_eq_zero.mpr (fun ⟨hjt, hnext⟩ ↦ (lt_trichotomy j jl).elim
            (fun h ↦ by cases hjl.symm.trans (hnext jl h)) fun h ↦
            h.elim hjne fun h ↦ absurd hjt (hmax j h)), zero_mul])
          (fun hm ↦ absurd (Finset.mem_univ jl) hm), ite10_eq_one.mpr ⟨hjl, hmax'⟩, one_mul,
        traj_eq_after_last hcr k a (s := Fin.last N) jl.isLt fun m hm _ ↦ hmax' m hm,
        resourceTrajectory_succ, hjl]; simp [hcr.2.1]
  linarith

/-- Convex combination of feasible single-resource chains embeds into the single-resource unit
flow polyhedron with identical load usages and reward (Lemma 3(c), `conv(chains_k) ⊆ flows`). -/
theorem chainMix_to_unitFlow {sc : FleetScenario M K N} (hcr : IsClockRenewingScenario sc)
    (k : Fin K) {x : (Fin N → Bool) → ℝ} (hnonneg : ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x a)
    (hsum1 : ∑ a ∈ feasibleResourcePlans sc k, x a = 1) :
    ∃ f : UnitResourceFlow N, IsUnitResourceFlow sc k f ∧
      (∀ j : Fin N, flowLoadUsage f j = ∑ a ∈ feasibleResourcePlans sc k, if a j then x a else 0) ∧
      flowReward sc k f = ∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x a := by
  let S := feasibleResourcePlans sc k
  let f : UnitResourceFlow N :=
    ⟨∑ a ∈ S, x a * (chainToFlow a).idle, fun j ↦ ∑ a ∈ S, x a * (chainToFlow a).start j,
      fun i j ↦ ∑ a ∈ S, x a * (chainToFlow a).step i j,
      fun i ↦ ∑ a ∈ S, x a * (chainToFlow a).finish i⟩
  have hp := fun a (ha : a ∈ S) ↦
    isUnitResourceFlow_chainToFlow hcr k ((mem_feasibleResourcePlans_iff sc k a).mp ha)
  have husage : ∀ j : Fin N, flowLoadUsage f j = ∑ a ∈ S, if a j then x a else 0 := fun j ↦ by
    rw [flowLoadUsage_def, Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [← Finset.mul_sum, ← mul_add, ← flowLoadUsage_def, (hp a ha).2.1 j]; split_ifs <;> ring
  refine ⟨f, ⟨⟨Finset.sum_nonneg fun a ha ↦ mul_nonneg (hnonneg a ha) (hp a ha).1.1.1,
    fun j ↦ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hnonneg a ha) ((hp a ha).1.1.2.1 j),
    fun i j ↦ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hnonneg a ha) ((hp a ha).1.1.2.2.1 i j),
    fun i ↦ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hnonneg a ha) ((hp a ha).1.1.2.2.2.1 i),
    fun j h ↦ Finset.sum_eq_zero fun a ha ↦ by rw [(hp a ha).1.1.2.2.2.2.1 j h, mul_zero],
    fun i j h ↦ Finset.sum_eq_zero fun a ha ↦ by rw [(hp a ha).1.1.2.2.2.2.2.1 i j h, mul_zero],
    fun j ↦ by
      rw [Finset.sum_comm (s := Finset.univ) (t := S), ← Finset.sum_add_distrib,
        Finset.sum_comm (s := Finset.univ) (t := S), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [← Finset.mul_sum, ← mul_add, ← Finset.mul_sum, ← mul_add, (hp a ha).1.1.2.2.2.2.2.2 j]⟩,
    by rw [flowMass_def, Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a ha ↦
        by rw [← Finset.mul_sum, ← mul_add, ← flowMass_def, (hp a ha).1.2, mul_one]]; exact hsum1⟩,
    husage, ?_⟩
  rw [flowReward_def]
  have hswap : ∀ (g : (Fin N → Bool) → Fin N → ℝ) (w : Fin N → ℝ),
      (∑ j : Fin N, (∑ a ∈ S, x a * g a j) * w j) =
        ∑ a ∈ S, x a * ∑ j : Fin N, g a j * w j := fun g w ↦ by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    hswap (fun a j ↦ (chainToFlow a).finish j),
    show (∑ j : Fin N, flowLoadUsage f j * sc.reward (sc.initState k) (sc.loads j)) =
        ∑ a ∈ S, x a * ∑ j : Fin N, flowLoadUsage (chainToFlow a) j *
          sc.reward (sc.initState k) (sc.loads j) by
      rw [← hswap (fun a j ↦ flowLoadUsage (chainToFlow a) j)]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) (by
        rw [husage j]; exact Finset.sum_congr rfl fun a ha ↦ by
          rw [(hp a ha).2.1 j]; split_ifs <;> ring),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [← mul_add, ← mul_add, ← flowReward_def, (hp a ha).2.2, mul_comm]

private def activeArcCount (f : UnitResourceFlow N) : ℕ := by
  classical
  exact (if 0 < f.idle then 1 else 0) + (Finset.univ.filter fun j : Fin N ↦ 0 < f.start j).card +
    (Finset.univ.filter fun p : Fin N × Fin N ↦ 0 < f.step p.1 p.2).card +
    (Finset.univ.filter fun i : Fin N ↦ 0 < f.finish i).card
private lemma filter_pos_sub_subset {α : Type*} [Fintype α] (u v : α → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (Finset.univ.filter fun x ↦ 0 < u x - v x) ⊆ (Finset.univ.filter fun x ↦ 0 < u x) := fun x hx ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith [(Finset.mem_filter.mp hx).2, hv x]⟩
private lemma card_filter_pos_sub_lt {α : Type*} [Fintype α] (u v : α → ℝ) (hv : ∀ x, 0 ≤ v x)
    {x0 : α} (hz : u x0 - v x0 = 0) (hpos : 0 < u x0) :
    (Finset.univ.filter fun x ↦ 0 < u x - v x).card < (Finset.univ.filter fun x ↦ 0 < u x).card :=
  Finset.card_lt_card ⟨filter_pos_sub_subset u v hv, fun h ↦ by
    have hm := h (Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hpos⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, lt_self_iff_false] at hm⟩
private lemma isFeasibleResourcePlan_of_chainToFlow_pos {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) {k : Fin K} {f : UnitResourceFlow N}
    (hf : IsNonnegResourceFlow sc k f) {a : Fin N → Bool}
    (hstart : ∀ j : Fin N, (chainToFlow a).start j = 1 → 0 < f.start j)
    (hstep : ∀ i j : Fin N, (chainToFlow a).step i j = 1 → 0 < f.step i j) :
    IsFeasibleResourcePlan sc k a := by
  classical
  have hind : ∀ n : ℕ, ∀ t : Fin N, t.val < n → a t = true →
      sc.feasible (resourceTrajectory sc k a t.castSucc) (sc.loads t) := by
    intro n; induction n with
    | zero => intro t ht; omega
    | succ n ih =>
        intro t ht hat
        by_cases hp : ∃ i : Fin N, i < t ∧ a i = true
        · obtain ⟨i0, hi0, hmax⟩ := exists_max_of_exists hp
          have hgap : ∀ m, i0 < m → m < t → a m = false := fun m h1 h2 ↦
            Bool.eq_false_iff.mpr fun hm ↦ hmax m h1 ⟨h2, hm⟩
          have hcan : CanStepEdge sc i0 t := by
            by_contra hnot; linarith [hf.2.2.2.2.2.1 i0 t hnot,
              hstep i0 t (ite10_eq_one.mpr ⟨hi0.1, hi0.2, hat, hgap⟩)]
          have hfeasi := ih i0 (by have : i0.val < t.val := hi0.1; omega) hi0.2
          rw [hcr.2.2.2.1] at hfeasi
          rw [hcr.2.2.2.1, traj_eq_after_last hcr k a (s := t.castSucc) (Fin.lt_def.mp hi0.1)
              fun m h1 h2 ↦ hgap m h1 (Fin.lt_def.mpr h2), resourceTrajectory_succ, hi0.2]
          simp only [↓reduceIte, hcr.2.1, hcr.2.2.1, max_eq_right hfeasi.2]
          exact ⟨hcan.2.1, hcan.2.2⟩
        · have hnone : ∀ i < t, a i = false := fun i hit ↦
            Bool.eq_false_iff.mpr fun hai ↦ hp ⟨i, hit, hai⟩
          have hcan : CanStartEdge sc k t := by
            by_contra hnot; linarith [hf.2.2.2.2.1 t hnot, hstart t (ite10_eq_one.mpr ⟨hat, hnone⟩)]
          rw [hcr.2.2.2.1, traj_eq_init_of_none_before hcr k a t.castSucc
            fun i hi ↦ hnone i (Fin.lt_def.mpr hi)]; exact hcan
  exact (isFeasibleResourcePlan_iff sc k a).mpr fun t hat ↦ hind N t t.isLt hat

private lemma exists_pos_suffix_path {sc : FleetScenario M K N} {k : Fin K}
    {f : UnitResourceFlow N} (hf : IsNonnegResourceFlow sc k f) :
    ∀ d : ℕ, ∀ j : Fin N, N - j.val ≤ d → 0 < f.finish j + ∑ m : Fin N, f.step j m →
      ∃ (a : Fin N → Bool) (α : ℝ), 0 < α ∧ a j = true ∧ (∀ i : Fin N, i < j → a i = false) ∧
        (∀ u v : Fin N, (chainToFlow a).step u v = 1 → α ≤ f.step u v) ∧
        (∀ u : Fin N, (chainToFlow a).finish u = 1 → α ≤ f.finish u) ∧
        ((∃ u v : Fin N, (chainToFlow a).step u v = 1 ∧ f.step u v = α) ∨
          (∃ u : Fin N, (chainToFlow a).finish u = 1 ∧ f.finish u = α)) := by
  intro d; induction d with
  | zero => intro j hj; omega
  | succ d ih =>
      intro j hj hpos
      by_cases hfin : 0 < f.finish j
      · refine ⟨fun t ↦ decide (t = j), f.finish j, hfin, by simp,
          fun i hi ↦ by simp [ne_of_lt hi], fun u v huv ↦ by
            rcases ite10_eq_one.mp huv with ⟨hlt, hu, hv, _⟩
            rw [decide_eq_true_eq] at hu hv; subst hu hv; exact absurd hlt (lt_irrefl _),
          fun u hu ↦ by
            rcases ite10_eq_one.mp hu with ⟨huj, _⟩; rw [decide_eq_true_eq] at huj; subst huj; rfl,
          Or.inr ⟨j, ite10_eq_one.mpr ⟨by simp, fun r hr ↦ by simp [ne_of_gt hr]⟩, rfl⟩⟩
      · have hfin0 : f.finish j = 0 := le_antisymm (not_lt.mp hfin) (hf.2.2.2.1 j)
        have ⟨m, hm_pos⟩ : ∃ m : Fin N, 0 < f.step j m := by
          by_contra hno; push Not at hno
          linarith [Finset.sum_nonpos (s := Finset.univ) fun m _ ↦ hno m]
        have hjm : j < m := by by_contra hnot; linarith [hf.2.2.2.2.2.1 j m fun h ↦ hnot h.1]
        have hm_out : 0 < f.finish m + ∑ p : Fin N, f.step m p := by
          rw [← hf.2.2.2.2.2.2 m]; linarith [hf.2.1 m, Finset.single_le_sum
            (f := fun i ↦ f.step i m) (fun i _ ↦ hf.2.2.1 i m) (Finset.mem_univ j)]
        obtain ⟨a', α', hα', ha'm, ha'pre, hstep', hfin', hhit'⟩ :=
          ih m (by have : j.val < m.val := hjm; omega) hm_out
        let a : Fin N → Bool := fun t ↦ if t = j then true else a' t
        let α : ℝ := min (f.step j m) α'
        have hm_le : ∀ u, a' u = true → m ≤ u := fun u hu ↦ by
          by_contra hlt; cases hu.symm.trans (ha'pre u (not_le.mp hlt))
        have ha_ge : ∀ x, m ≤ x → a x = a' x := fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (lt_of_lt_of_le hjm hx))
        have hstep_iff : ∀ u v, (chainToFlow a).step u v = 1 ↔
            (u = j ∧ v = m) ∨ (chainToFlow a').step u v = 1 := fun u v ↦ ⟨fun huv ↦ by
          rcases ite10_eq_one.mp huv with ⟨hlt, hau, hav, hgap⟩
          by_cases huj : u = j
          · left; refine ⟨huj, ?_⟩
            have ha'v : a' v = true := by simpa [a, ne_of_gt (huj ▸ hlt)] using hav
            by_contra hne
            have := hgap m (huj ▸ hjm) (lt_of_le_of_ne (hm_le v ha'v) (Ne.symm hne))
            rw [ha_ge m le_rfl, ha'm] at this; cases this
          · right; have ha'u : a' u = true := by simpa [a, huj] using hau
            have hmu := hm_le u ha'u
            exact ite10_eq_one.mpr ⟨hlt, ha'u, by rwa [ha_ge v (le_trans hmu hlt.le)] at hav,
              fun r h1 h2 ↦ by simpa [ha_ge r (le_trans hmu h1.le)] using hgap r h1 h2⟩,
          fun h ↦ h.elim (fun ⟨huj, hvm⟩ ↦ by
              rw [huj, hvm]; exact ite10_eq_one.mpr ⟨hjm, by simp [a], by rw [ha_ge m le_rfl, ha'm],
                fun r h1 h2 ↦ by simp [a, ne_of_gt h1, ha'pre r h2]⟩)
            fun huv ↦ by
              rcases ite10_eq_one.mp huv with ⟨hlt, ha'u, ha'v, hgap'⟩
              have hmu := hm_le u ha'u
              exact ite10_eq_one.mpr ⟨hlt, by rw [ha_ge u hmu, ha'u],
                by rw [ha_ge v (le_trans hmu hlt.le), ha'v],
                fun r h1 h2 ↦ by rw [ha_ge r (le_trans hmu h1.le), hgap' r h1 h2]⟩⟩
        have hfin_iff : ∀ u, (chainToFlow a).finish u = 1 ↔
            (chainToFlow a').finish u = 1 := fun u ↦ ⟨fun hu ↦ by
          rcases ite10_eq_one.mp hu with ⟨hau, hnext⟩
          have huj : u ≠ j := fun h ↦ by
            have := hnext m (h ▸ hjm); rw [ha_ge m le_rfl, ha'm] at this; cases this
          have ha'u : a' u = true := by simpa [a, huj] using hau
          exact ite10_eq_one.mpr ⟨ha'u, fun r hr ↦ by
            simpa [ha_ge r (le_trans (hm_le u ha'u) hr.le)] using hnext r hr⟩,
          fun hu ↦ by
            rcases ite10_eq_one.mp hu with ⟨ha'u, hnext'⟩; have hmu := hm_le u ha'u
            exact ite10_eq_one.mpr ⟨by rw [ha_ge u hmu, ha'u], fun r hr ↦ by
              rw [ha_ge r (le_trans hmu hr.le), hnext' r hr]⟩⟩
        refine ⟨a, α, lt_min hm_pos hα', by simp [a],
          fun i hi ↦ by simp [a, ne_of_lt hi, ha'pre i (lt_trans hi hjm)], fun u v huv ↦
            ((hstep_iff u v).mp huv).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ min_le_left _ _)
              fun h' ↦ le_trans (min_le_right _ _) (hstep' u v h'),
          fun u hu ↦ le_trans (min_le_right _ _) (hfin' u ((hfin_iff u).mp hu)), ?_⟩
        rcases le_total (f.step j m) α' with hle | hle
        · exact Or.inl ⟨j, m, (hstep_iff j m).mpr (Or.inl ⟨rfl, rfl⟩), (min_eq_left hle).symm⟩
        · rw [show α = α' from min_eq_right hle]
          exact hhit'.elim (fun ⟨u, v, huv, heq⟩ ↦ Or.inl ⟨u, v, (hstep_iff u v).mpr (Or.inr huv),
            heq⟩) fun ⟨u, hu, heq⟩ ↦ Or.inr ⟨u, (hfin_iff u).mpr hu, heq⟩

private def HasChainDecomp (sc : FleetScenario M K N) (k : Fin K) (f : UnitResourceFlow N) : Prop :=
  ∃ x : (Fin N → Bool) → ℝ, (∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x a) ∧
    (∑ a ∈ feasibleResourcePlans sc k, x a = flowMass f) ∧
    (∀ j : Fin N, (∑ a ∈ feasibleResourcePlans sc k, if a j then x a else 0) = flowLoadUsage f j) ∧
    (∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x a = flowReward sc k f)
private lemma chainDecomp_of_zero_source {sc : FleetScenario M K N} {k : Fin K}
    {f : UnitResourceFlow N} (hf : IsNonnegResourceFlow sc k f)
    (hidle0 : f.idle = 0) (hstart0 : ∀ j : Fin N, f.start j = 0) : HasChainDecomp sc k f := by
  have hstep_fin0 : ∀ m : ℕ, ∀ j : Fin N, j.val < m →
      f.finish j = 0 ∧ ∀ p : Fin N, f.step j p = 0 := by
    intro m; induction m with
    | zero => intro j hj; omega
    | succ m ihm =>
        intro j hj
        have hin0 : (∑ i : Fin N, f.step i j) = 0 := Finset.sum_eq_zero fun i _ ↦
          if hij : i < j then (ihm i (by have : i.val < j.val := hij; omega)).2 j
          else hf.2.2.2.2.2.1 i j fun h ↦ hij h.1
        have hout0 : f.finish j + ∑ p : Fin N, f.step j p = 0 := by
          rw [← hf.2.2.2.2.2.2 j, hstart0 j, hin0, add_zero]
        have hsum0 : (∑ p : Fin N, f.step j p) = 0 := by
          linarith [hf.2.2.2.1 j, Finset.sum_nonneg (s := Finset.univ) fun p _ ↦ hf.2.2.1 j p]
        exact ⟨by linarith, fun p ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hf.2.2.1 j q).mp hsum0 p (Finset.mem_univ p)⟩
  refine ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp [flowMass_def, hidle0, hstart0],
    fun j ↦ by simp [flowLoadUsage_def, hstart0, fun i ↦ (hstep_fin0 N i i.isLt).2 j],
    by simp [flowReward_def, flowLoadUsage_def, hidle0, hstart0,
      fun i ↦ (hstep_fin0 N i i.isLt).1, fun i j ↦ (hstep_fin0 N i i.isLt).2 j]⟩
private lemma exists_chainDecomposition_of_nonnegFlow {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (k : Fin K) :
    ∀ n : ℕ, ∀ f : UnitResourceFlow N,
      IsNonnegResourceFlow sc k f → activeArcCount f ≤ n → HasChainDecomp sc k f := by
  classical
  intro n; induction n with
  | zero =>
      intro f hf hcnt
      refine chainDecomp_of_zero_source hf (by
        by_contra hne; have hpos : 0 < f.idle := lt_of_le_of_ne hf.1 (Ne.symm hne)
        dsimp only [activeArcCount] at hcnt; simp only [hpos, ↓reduceIte] at hcnt; omega)
        fun j ↦ by
          by_contra hne
          have hge : 1 ≤ (Finset.univ.filter fun i : Fin N ↦ 0 < f.start i).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, lt_of_le_of_ne (hf.2.1 j) (Ne.symm hne)⟩⟩
          dsimp only [activeArcCount] at hcnt; omega
  | succ n ih =>
      intro f hf hcnt
      have hpeel : ∀ (a0 : Fin N → Bool) (α : ℝ), 0 < α → IsFeasibleResourcePlan sc k a0 →
          α * (chainToFlow a0).idle ≤ f.idle → (∀ j, α * (chainToFlow a0).start j ≤ f.start j) →
          (∀ i j, α * (chainToFlow a0).step i j ≤ f.step i j) →
          (∀ i, α * (chainToFlow a0).finish i ≤ f.finish i) →
          (f.idle - α * (chainToFlow a0).idle = 0 ∧ 0 < f.idle ∨
            (∃ j, f.start j - α * (chainToFlow a0).start j = 0 ∧ 0 < f.start j) ∨
            (∃ i j, f.step i j - α * (chainToFlow a0).step i j = 0 ∧ 0 < f.step i j) ∨
            (∃ i, f.finish i - α * (chainToFlow a0).finish i = 0 ∧ 0 < f.finish i)) →
          HasChainDecomp sc k f := by
        intro a0 α hα ha0 hbi hbs hbt hbf hdrop
        obtain ⟨hc0_unit, hc0_usage, hc0_rew⟩ := isUnitResourceFlow_chainToFlow hcr k ha0
        let f' : UnitResourceFlow N :=
          ⟨f.idle - α * (chainToFlow a0).idle, fun j ↦ f.start j - α * (chainToFlow a0).start j,
            fun i j ↦ f.step i j - α * (chainToFlow a0).step i j,
            fun i ↦ f.finish i - α * (chainToFlow a0).finish i⟩
        have hf' : IsNonnegResourceFlow sc k f' :=
          ⟨sub_nonneg.mpr hbi, fun j ↦ sub_nonneg.mpr (hbs j),
            fun i j ↦ sub_nonneg.mpr (hbt i j), fun i ↦ sub_nonneg.mpr (hbf i),
            fun j hnot ↦ by
              dsimp only [f']; linarith [hf.2.2.2.2.1 j hnot, hbs j,
                mul_nonneg hα.le (hc0_unit.1.2.1 j)],
            fun i j hnot ↦ by
              dsimp only [f']; linarith [hf.2.2.2.2.2.1 i j hnot, hbt i j,
                mul_nonneg hα.le (hc0_unit.1.2.2.1 i j)],
            fun j ↦ by
              dsimp only [f']; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
              linear_combination hf.2.2.2.2.2.2 j - α * hc0_unit.1.2.2.2.2.2.2 j⟩
        have hcnt_lt : activeArcCount f' < activeArcCount f := by
          have h0 : (if 0 < f'.idle then 1 else 0) ≤ (if 0 < f.idle then 1 else 0) := by
            split_ifs with h1 h2 <;> try omega
            exfalso; dsimp only [f'] at h1; linarith [mul_nonneg hα.le hc0_unit.1.1]
          have hs_nn := fun j ↦ mul_nonneg hα.le (hc0_unit.1.2.1 j)
          have ht_nn := fun p : Fin N × Fin N ↦ mul_nonneg hα.le (hc0_unit.1.2.2.1 p.1 p.2)
          have hf_nn := fun i ↦ mul_nonneg hα.le (hc0_unit.1.2.2.2.1 i)
          have h1 := Finset.card_le_card (filter_pos_sub_subset f.start _ hs_nn)
          have h2 := Finset.card_le_card
            (filter_pos_sub_subset (fun p : Fin N × Fin N ↦ f.step p.1 p.2) _ ht_nn)
          have h3 := Finset.card_le_card (filter_pos_sub_subset f.finish _ hf_nn)
          dsimp only [activeArcCount, f'] at h0 ⊢
          rcases hdrop with ⟨hz, hp⟩ | ⟨j, hz, hp⟩ | ⟨i, j, hz, hp⟩ | ⟨i, hz, hp⟩
          · have : (if 0 < f.idle - α * (chainToFlow a0).idle then 1 else 0) <
                (if 0 < f.idle then 1 else 0) := by simp [hz, hp]
            omega
          · have := card_filter_pos_sub_lt f.start _ hs_nn hz hp; omega
          · have := card_filter_pos_sub_lt (fun p : Fin N × Fin N ↦ f.step p.1 p.2)
              _ ht_nn (x0 := (i, j)) hz hp; omega
          · have := card_filter_pos_sub_lt f.finish _ hf_nn hz hp; omega
        obtain ⟨x', hx'_nn, hx'_mass, hx'_use, hx'_rew⟩ := ih f' hf' (by omega)
        let x : (Fin N → Bool) → ℝ := fun a ↦ x' a + if a = a0 then α else 0
        have hsum_pt : ∀ (w : (Fin N → Bool) → ℝ),
            (∑ a ∈ feasibleResourcePlans sc k, w a * x a) =
              (∑ a ∈ feasibleResourcePlans sc k, w a * x' a) + w a0 * α := fun w ↦ by
          simp_rw [show ∀ a, w a * x a = w a * x' a + if a = a0 then w a0 * α else 0 from
            fun a ↦ by dsimp only [x]; by_cases h : a = a0 <;> simp [h, mul_add]]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (feasibleResourcePlans sc k) a0]
          simp [(mem_feasibleResourcePlans_iff sc k a0).mpr ha0]
        have hu_eq : ∀ j : Fin N, flowLoadUsage f' j =
            flowLoadUsage f j - α * flowLoadUsage (chainToFlow a0) j := fun j ↦ by
          rw [flowLoadUsage_def, flowLoadUsage_def, flowLoadUsage_def]; dsimp only [f']
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        refine ⟨x, fun a ha ↦ by dsimp only [x]; split_ifs <;> linarith [hx'_nn a ha], ?_,
          fun j ↦ ?_, ?_⟩
        · have hm0 := hc0_unit.2; rw [flowMass_def] at hm0
          have hmass_add : flowMass f' + α = flowMass f := by
            rw [flowMass_def, flowMass_def]; dsimp only [f']
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linear_combination -α * hm0
          have hsum_x := hsum_pt (fun _ ↦ 1); simp only [one_mul] at hsum_x; linarith
        · have huse_add : flowLoadUsage f' j + (if a0 j then α else 0) = flowLoadUsage f j := by
            rw [hu_eq j, hc0_usage j]; split_ifs <;> ring
          have hsum_j := hsum_pt (fun a ↦ if a j then (1 : ℝ) else 0)
          simp only [ite_mul, one_mul, zero_mul] at hsum_j; linarith [hx'_use j]
        · have hrew_add : flowReward sc k f' + resourcePlanReward sc k a0 * α =
              flowReward sc k f := by
            rw [← hc0_rew, flowReward_def, flowReward_def, flowReward_def]; simp_rw [hu_eq]
            dsimp only [f']; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            ring
          linarith [hsum_pt (resourcePlanReward sc k)]
      by_cases hidle : 0 < f.idle
      · exact hpeel (fun _ ↦ false) f.idle hidle (isFeasibleResourcePlan_false sc k)
          (by simp [chainToFlow]) (fun j ↦ by simp [chainToFlow, hf.2.1 j])
          (fun i j ↦ by simp [chainToFlow, hf.2.2.1 i j])
          (fun i ↦ by simp [chainToFlow, hf.2.2.2.1 i]) (Or.inl ⟨by simp [chainToFlow], hidle⟩)
      · have hidle0 : f.idle = 0 := le_antisymm (not_lt.mp hidle) hf.1
        by_cases hstart : ∃ j : Fin N, 0 < f.start j
        · obtain ⟨j0, hj0_pos⟩ := hstart
          have hj0_out : 0 < f.finish j0 + ∑ m : Fin N, f.step j0 m := by
            rw [← hf.2.2.2.2.2.2 j0]
            linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hf.2.2.1 i j0]
          obtain ⟨a0, α', hα', ha0j, ha0pre, hstep', hfin', hhit'⟩ :=
            exists_pos_suffix_path hf N j0 (Nat.sub_le N j0.val) hj0_out
          let α : ℝ := min (f.start j0) α'
          have hstart_iff : ∀ j : Fin N, (chainToFlow a0).start j = 1 ↔ j = j0 := fun j ↦
            ⟨fun hj ↦
              let ⟨haj, hprev⟩ := ite10_eq_one.mp hj
              (lt_trichotomy j j0).elim (fun hlt ↦ (by cases haj.symm.trans (ha0pre j hlt)))
                fun h ↦ h.elim id fun hgt ↦ (by cases ha0j.symm.trans (hprev j0 hgt)),
             fun h ↦ h ▸ ite10_eq_one.mpr ⟨ha0j, ha0pre⟩⟩
          have hidle_a0 : (chainToFlow a0).idle = 0 :=
            ite10_eq_zero.mpr fun h ↦ by cases ha0j.symm.trans (h j0)
          have hmul_le : ∀ {P : Prop} [Decidable P] {v : ℝ}, 0 ≤ v → (P → α ≤ v) →
              α * (if P then (1 : ℝ) else 0) ≤ v := fun {P} _ {v} hv hP ↦
            if h : P then by simp [h, hP h] else by simp [h, hv]
          refine hpeel a0 α (lt_min hj0_pos hα') (isFeasibleResourcePlan_of_chainToFlow_pos hcr hf
              (fun j hj ↦ by rw [(hstart_iff j).mp hj]; exact hj0_pos)
              (fun i j hij ↦ lt_of_lt_of_le hα' (hstep' i j hij))) (by simp [hidle_a0, hf.1])
            (fun j ↦ hmul_le (hf.2.1 j) fun h ↦ by
              rw [(hstart_iff j).mp (ite10_eq_one.mpr h)]; exact min_le_left _ _)
            (fun i j ↦ hmul_le (hf.2.2.1 i j) fun h ↦
              le_trans (min_le_right _ _) (hstep' i j (ite10_eq_one.mpr h)))
            (fun i ↦ hmul_le (hf.2.2.2.1 i) fun h ↦
              le_trans (min_le_right _ _) (hfin' i (ite10_eq_one.mpr h))) ?_
          rcases le_total (f.start j0) α' with hle | hle
          · exact Or.inr (Or.inl ⟨j0, by rw [(hstart_iff j0).mpr rfl, mul_one,
              show α = f.start j0 from min_eq_left hle, sub_self], hj0_pos⟩)
          · rw [show α = α' from min_eq_right hle]
            exact hhit'.elim (fun ⟨u, v, huv, heq⟩ ↦ Or.inr (Or.inr (Or.inl ⟨u, v,
              by rw [huv, mul_one, heq, sub_self], by linarith⟩)))
              fun ⟨u, hu, heq⟩ ↦ Or.inr (Or.inr (Or.inr ⟨u,
                by rw [hu, mul_one, heq, sub_self], by linarith⟩))
        · push Not at hstart
          exact chainDecomp_of_zero_source hf hidle0 fun j ↦ le_antisymm (hstart j) (hf.2.1 j)

/-- Finite DAG path peeling (Lemma 3(c), `unit flows ⊆ conv(chains_k)`): under Assumption (A2),
every single-resource unit flow `f` decomposes into a convex combination `x` of feasible
single-resource chains with identical load usage and total reward. -/
theorem exists_chainDecomposition_of_unitFlow {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (k : Fin K) {f : UnitResourceFlow N}
    (hf : IsUnitResourceFlow sc k f) :
    ∃ x : (Fin N → Bool) → ℝ, (∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x a) ∧
      (∑ a ∈ feasibleResourcePlans sc k, x a = 1) ∧
      (∀ j : Fin N, (∑ a ∈ feasibleResourcePlans sc k, if a j then x a else 0) =
        flowLoadUsage f j) ∧
      (∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x a = flowReward sc k f) := by
  obtain ⟨x, hnn, hmass, huse, hrew⟩ :=
    exists_chainDecomposition_of_nonnegFlow hcr k (activeArcCount f) f hf.1 le_rfl
  exact ⟨x, hnn, by rw [hmass, hf.2], huse, hrew⟩

/-- Multi-resource arc-flow LP feasibility. -/
def IsMultiResourceFlow (sc : FleetScenario M K N) (F : Fin K → UnitResourceFlow N) : Prop :=
  (∀ k : Fin K, IsUnitResourceFlow sc k (F k)) ∧
    ∀ t : Fin N, (∑ k : Fin K, flowLoadUsage (F k) t) ≤ 1
theorem isMultiResourceFlow_iff (sc : FleetScenario M K N) (F : Fin K → UnitResourceFlow N) :
    IsMultiResourceFlow sc F ↔ (∀ k : Fin K, IsUnitResourceFlow sc k (F k)) ∧
      ∀ t : Fin N, (∑ k : Fin K, flowLoadUsage (F k) t) ≤ 1 := by exact Iff.rfl
/-- Multi-resource arc-flow LP objective `∑_k flowReward sc k (F k)`. -/
def multiFlowObj (sc : FleetScenario M K N) (F : Fin K → UnitResourceFlow N) : ℝ :=
  ∑ k : Fin K, flowReward sc k (F k)
theorem multiFlowObj_def (sc : FleetScenario M K N) (F : Fin K → UnitResourceFlow N) :
    multiFlowObj sc F = ∑ k : Fin K, flowReward sc k (F k) := by rfl
/-- Dual-netted single-resource arc-flow objective `flowReward sc k f - ∑_t λ_t usage(f, t)`. -/
def arcFlowSubproblemObj (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ)
    (f : UnitResourceFlow N) : ℝ :=
  flowReward sc k f - ∑ t : Fin N, lam t * flowLoadUsage f t
theorem arcFlowSubproblemObj_def (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ)
    (f : UnitResourceFlow N) :
    arcFlowSubproblemObj sc k lam f =
      flowReward sc k f - ∑ t : Fin N, lam t * flowLoadUsage f t := by rfl
/-- Multi-resource arc-flow Lagrangian dual bound. -/
def arcFlowDualBound (sc : FleetScenario M K N) (lam : Fin N → ℝ) : ℝ :=
  (∑ t : Fin N, lam t) + ∑ k : Fin K, sSup {v : ℝ | ∃ f : UnitResourceFlow N,
    IsUnitResourceFlow sc k f ∧ arcFlowSubproblemObj sc k lam f = v}
theorem arcFlowDualBound_def (sc : FleetScenario M K N) (lam : Fin N → ℝ) :
    arcFlowDualBound sc lam = (∑ t : Fin N, lam t) + ∑ k : Fin K, sSup {v : ℝ |
      ∃ f : UnitResourceFlow N,
        IsUnitResourceFlow sc k f ∧ arcFlowSubproblemObj sc k lam f = v} := by rfl

/-- Lemma 3(c): under Assumption (A2), the multi-resource arc-flow LP
and the Dantzig–Wolfe chain-packing LP have identical achievable objective value sets and equal
optimal values, both equal to the infimum of the Lagrangian bound. -/
theorem arcFlow_sup_eq_chainPacking_sup {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) :
    {v : ℝ | ∃ F, IsMultiResourceFlow sc F ∧ multiFlowObj sc F = v} =
      {v : ℝ | ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v} ∧
    sSup {v : ℝ | ∃ F, IsMultiResourceFlow sc F ∧ multiFlowObj sc F = v} =
      sSup {v : ℝ | ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v} ∧
    sSup {v : ℝ | ∃ F, IsMultiResourceFlow sc F ∧ multiFlowObj sc F = v} =
      sInf {v : ℝ | ∃ lam : Fin N → ℝ, (∀ t, 0 ≤ lam t) ∧ lagrangianBound sc lam = v} := by
  have hset : {v : ℝ | ∃ F, IsMultiResourceFlow sc F ∧ multiFlowObj sc F = v} =
      {v : ℝ | ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v} := by
    ext v; constructor
    · rintro ⟨F, hF, rfl⟩
      choose x hx_nn hx_sum hx_use hx_rew using
        fun k : Fin K ↦ exists_chainDecomposition_of_unitFlow hcr k (hF.1 k)
      exact ⟨x, (isFeasibleChainPacking_iff sc x).mpr
        ⟨hx_nn, fun k ↦ by rw [chainResourceWeight_def, hx_sum k], fun t ↦ by
          rw [chainLoadWeight_def, Finset.sum_congr rfl fun k _ ↦ hx_use k t]; exact hF.2 t⟩,
        by rw [chainPackingObj_def, multiFlowObj]; exact Finset.sum_congr rfl fun k _ ↦ hx_rew k⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx_nn, hx_wt, hx_ld⟩ := (isFeasibleChainPacking_iff sc x).mp hx
      choose F hF_unit hF_use hF_rew using fun k : Fin K ↦
        chainMix_to_unitFlow hcr k (hx_nn k) (by rw [← chainResourceWeight_def]; exact hx_wt k)
      exact ⟨F, ⟨hF_unit, fun t ↦ by
          rw [Finset.sum_congr rfl fun k _ ↦ hF_use k t, ← chainLoadWeight_def]; exact hx_ld t⟩,
        by rw [multiFlowObj, chainPackingObj_def]; exact Finset.sum_congr rfl fun k _ ↦ hF_rew k⟩
  obtain ⟨v, ⟨xStar, hxStar, hvx⟩, hPmax, ⟨lamStar, hlamStar, hvlam⟩, hDmin⟩ :=
    chainPacking_sup_eq_lagrangian_inf sc
  refine ⟨hset, by rw [hset], ?_⟩; rw [hset]; trans v
  · exact le_antisymm (csSup_le ⟨v, xStar, hxStar, hvx⟩ fun w ⟨x, hx, hw⟩ ↦ hw ▸ hPmax x hx)
      (le_csSup ⟨v, fun w ⟨x, hx, hw⟩ ↦ hw ▸ hPmax x hx⟩ ⟨xStar, hxStar, hvx⟩)
  · symm; exact le_antisymm
      (csInf_le ⟨v, fun w ⟨lam, hlam, hw⟩ ↦ hw ▸ hDmin lam hlam⟩ ⟨lamStar, hlamStar, hvlam⟩)
      (le_csInf ⟨v, lamStar, hlamStar, hvlam⟩ fun w ⟨lam, hlam, hw⟩ ↦ hw ▸ hDmin lam hlam)

/-- Under Assumption (A2), the multi-resource arc-flow dual bound coincides identically with the
Lagrangian bound `lagrangianBound sc lam` for every dual vector `lam`. -/
theorem arcFlowDualBound_eq_lagrangianBound {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (lam : Fin N → ℝ) :
    arcFlowDualBound sc lam = lagrangianBound sc lam := by
  rw [arcFlowDualBound, lagrangianBound_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleResourcePlans_nonempty sc k) (dualResourcePlanValue sc k lam)
  obtain ⟨hfStar, huseStar, hrewStar⟩ :=
    isUnitResourceFlow_chainToFlow hcr k ((mem_feasibleResourcePlans_iff sc k aStar).mp haStar_mem)
  have hvalStar : arcFlowSubproblemObj sc k lam (chainToFlow aStar) =
      subproblemOptimalValue sc k lam := by
    rw [arcFlowSubproblemObj, hrewStar, subproblemOptimalValue_def, haStar_eq,
      dualResourcePlanValue_eq_sub_sum]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [huseStar t]; split_ifs <;> ring
  have hub : ∀ v ∈ {v : ℝ | ∃ f : UnitResourceFlow N,
      IsUnitResourceFlow sc k f ∧ arcFlowSubproblemObj sc k lam f = v},
      v ≤ subproblemOptimalValue sc k lam := by
    rintro v ⟨f, hf, rfl⟩
    obtain ⟨x, hx_nn, hx_sum, hx_use, hx_rew⟩ := exists_chainDecomposition_of_unitFlow hcr k hf
    rw [arcFlowSubproblemObj, ← hx_rew,
      show (∑ t : Fin N, lam t * flowLoadUsage f t) =
          ∑ a ∈ feasibleResourcePlans sc k, x a * ∑ t : Fin N, if a t then lam t else 0 by
        simp_rw [← hx_use, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring,
      ← Finset.sum_sub_distrib]
    calc ∑ a ∈ feasibleResourcePlans sc k,
          (resourcePlanReward sc k a * x a - x a * ∑ t : Fin N, if a t then lam t else 0)
        = ∑ a ∈ feasibleResourcePlans sc k, x a * dualResourcePlanValue sc k lam a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [dualResourcePlanValue_eq_sub_sum]; ring
      _ ≤ ∑ a ∈ feasibleResourcePlans sc k, x a * subproblemOptimalValue sc k lam :=
            Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
              (dualResourcePlanValue_le_subproblemOptimalValue
                ((mem_feasibleResourcePlans_iff sc k a).mp ha) lam) (hx_nn a ha)
      _ = subproblemOptimalValue sc k lam := by rw [← Finset.sum_mul, hx_sum, one_mul]
  exact le_antisymm
    (csSup_le ⟨subproblemOptimalValue sc k lam, chainToFlow aStar, hfStar, hvalStar⟩ hub)
    (le_csSup ⟨subproblemOptimalValue sc k lam, hub⟩ ⟨chainToFlow aStar, hfStar, hvalStar⟩)

/-- Shared optimal duals (Lemma 3(c)): under Assumption (A2), a
nonnegative load-dual vector `lamStar` minimizes `arcFlowDualBound sc` iff it minimizes
`lagrangianBound sc`. -/
theorem isOptimalDual_arcFlow_iff_lagrangian {sc : FleetScenario M K N}
    (hcr : IsClockRenewingScenario sc) (lamStar : Fin N → ℝ) :
    ((∀ t : Fin N, 0 ≤ lamStar t) ∧ ∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) →
        arcFlowDualBound sc lamStar ≤ arcFlowDualBound sc lam) ↔
    ((∀ t : Fin N, 0 ≤ lamStar t) ∧ ∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) →
        lagrangianBound sc lamStar ≤ lagrangianBound sc lam) := by
  simp only [arcFlowDualBound_eq_lagrangianBound hcr]

end ClockRenewingArcFlow
/-! ### Part 4: Remarks on Heterogeneous Rewards, Portability, and Granularity -/
section Remarks
/-- For a constant load reward `r ω = rBar`, the expected excess rent equals `max 0 (rBar - θ)`. -/
theorem meanRent_eq_posPart_of_constant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (rBar theta : ℝ) :
    ∫ _ω, max (0 : ℝ) (rBar - theta) ∂μ = max (0 : ℝ) (rBar - theta) := by
  simp [MeasureTheory.integral_const]

/-- On a heterogeneous contested cell with `μ {ω | θ < r ω} > 0`, expected excess rent is strictly
positive, so subtracting mean rent strictly lowers the score relative to `r0 - θ`. -/
theorem meanRent_strictly_pos_of_contested {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} {theta : ℝ} (hint : Integrable (fun ω ↦ max (0 : ℝ) (r ω - theta)) μ)
    (hpos : 0 < μ {ω | theta < r ω}) :
    0 < ∫ ω, max (0 : ℝ) (r ω - theta) ∂μ ∧
      ∀ r0 : ℝ, r0 - (∫ ω, max (0 : ℝ) (r ω - theta) ∂μ) - theta < r0 - theta := by
  have hlt : 0 < ∫ ω, max (0 : ℝ) (r ω - theta) ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun ω ↦ le_max_left (0 : ℝ) (r ω - theta)) hint).2 (by
        rwa [show Function.support (fun ω ↦ max (0 : ℝ) (r ω - theta)) = {ω | theta < r ω} by
          ext ω; simp only [Function.mem_support, Set.mem_ofPred_eq, ne_eq, max_eq_left_iff,
            sub_nonpos, not_le]])
  exact ⟨hlt, fun r0 ↦ by linarith⟩

/-- Portability of potentials across independent sample paths (Remark on portability): any two
sample paths in `InBasisStabilityBall net zMin eta` have identical optimal potentials, identical
thresholds, and identical soft-margin acceptance decisions under their respective fitted rents. -/
theorem portability_of_two_paths_inBall {M L : Type*} [Fintype M] [Fintype L] [DecidableEq M]
    {T : ℕ} {net : FluidNetworkData M L T} {u : L → Fin T → ℝ} {d : FluidDualVars M L T}
    {zMin eta delta eps : ℝ} {lamHat₁ rHat₁ lamHat₂ rHat₂ : L → Fin T → ℝ}
    {d₁ d₂ : FluidDualVars M L T}
    (hvalid : IsValidFluidNetwork net) (harr : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hdf : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin) (hsep : ThresholdSeparation net u d eta)
    (hball₁ : InBasisStabilityBall net zMin eta lamHat₁ rHat₁)
    (hball₂ : InBasisStabilityBall net zMin eta lamHat₂ rHat₂)
    (hdf₁ : IsFluidDualFeasible (perturbedNetwork net lamHat₁ rHat₁) d₁)
    (hopt₁ : fluidDualObj (perturbedNetwork net lamHat₁ rHat₁) d₁ =
      fluidObj (perturbedNetwork net lamHat₁ rHat₁) (sameBasisPrimal u lamHat₁))
    (hdf₂ : IsFluidDualFeasible (perturbedNetwork net lamHat₂ rHat₂) d₂)
    (hopt₂ : fluidDualObj (perturbedNetwork net lamHat₂ rHat₂) d₂ =
      fluidObj (perturbedNetwork net lamHat₂ rHat₂) (sameBasisPrimal u lamHat₂))
    (hdelta : 0 ≤ delta) (hr1 : ∀ l h, |rHat₁ l h - net.meanReward l h| ≤ delta)
    (hr2 : ∀ l h, |rHat₂ l h - net.meanReward l h| ≤ delta)
    (hmarg_low : 3 * delta ≤ eps) (hmarg_high : 2 * delta + eps < eta) :
    (∀ m : M, ∀ t : ℕ, t ≤ T → d₁.pot m t = d₂.pot m t) ∧
    (∀ l : L, ∀ h : Fin T,
      fluidThreshold (perturbedNetwork net lamHat₁ rHat₁) d₁ l h =
        fluidThreshold (perturbedNetwork net lamHat₂ rHat₂) d₂ l h) ∧
    (∀ l : L, ∀ h : Fin T, ∀ r : ℝ, |r - net.meanReward l h| ≤ delta →
      (acceptWithMargin (dualPriceScore r (d₁.loadDual l h)
        (fluidPotExt (perturbedNetwork net lamHat₁ rHat₁) d₁)
        (net.origin l) (net.dest l) h.val (net.occTime l)) eps ↔
      acceptWithMargin (dualPriceScore r (d₂.loadDual l h)
        (fluidPotExt (perturbedNetwork net lamHat₂ rHat₂) d₂)
        (net.origin l) (net.dest l) h.val (net.occTime l)) eps)) := by
  obtain ⟨hpot₁, hth₁, hload₁⟩ :=
    optimal_dual_eq_pinned_of_inBall hvalid harr hdf hcs hsub hsep hball₁ hdf₁ hopt₁
  obtain ⟨hpot₂, hth₂, hload₂⟩ :=
    optimal_dual_eq_pinned_of_inBall hvalid harr hdf hcs hsub hsep hball₂ hdf₂ hopt₂
  have hsep' := (thresholdSeparation_def net u d eta).mp hsep
  have hacc : ∀ (lamHat rHat : L → Fin T → ℝ) (d' : FluidDualVars M L T) (l : L) (h : Fin T)
      (r : ℝ), IsFluidDualFeasible (perturbedNetwork net lamHat rHat) d' →
      (∀ m t, t ≤ T → d'.pot m t = net.omega * net.termVal m) →
      |d'.loadDual l h - d.loadDual l h| ≤ |rHat l h - net.meanReward l h| →
      |rHat l h - net.meanReward l h| ≤ delta → |r - net.meanReward l h| ≤ delta →
      (acceptWithMargin (dualPriceScore r (d'.loadDual l h)
        (fluidPotExt (perturbedNetwork net lamHat rHat) d')
        (net.origin l) (net.dest l) h.val (net.occTime l)) eps ↔
        u l h = net.arrivalRate l h) := fun lamHat rHat d' l h r hdf' hpot' hld' hrHat hr ↦ by
    have hpe : ∀ m s, fluidPotExt (perturbedNetwork net lamHat rHat) d' m s =
        net.omega * net.termVal m := fun m s ↦ by
      rw [fluidPotExt_def]; split_ifs with hs <;> [exact hpot' m s hs.le; simp]
    have hg : |spatialGradient (fluidPotExt (perturbedNetwork net lamHat rHat) d')
        (net.origin l) (net.dest l) h.val (net.occTime l) + fluidThreshold net d l h| ≤ delta := by
      rw [spatialGradient_def, hpe, hpe, fluidThreshold_eq_pinnedThreshold_of_subcritical hsub hcs,
        pinnedThreshold_def]
      have hz : net.omega * net.termVal (net.dest l) - net.omega * net.termVal (net.origin l) +
          net.omega * (net.termVal (net.origin l) - net.termVal (net.dest l)) = 0 := by ring
      rw [hz, abs_zero]; exact hdelta
    rw [acceptWithMargin_iff, dualPriceScore_def]
    rcases hsep'.2 l h with ⟨hu_eq, hsurp⟩ | ⟨hu_zero, hneg⟩
    · have hdl : d.loadDual l h = net.meanReward l h - fluidThreshold net d l h := by
        rw [loadDual_eq_max_zero_sub_threshold hdf hcs hsep (harr l h),
          max_eq_right (by linarith [hsep'.1])]
      exact ⟨fun _ ↦ hu_eq, fun _ ↦
        soft_margin_accepts_served_of_err_le hr (hdl ▸ le_trans hld' hrHat) hg hmarg_low⟩
    · have hrej := soft_margin_rejects_rejected_of_err_le hneg
        (((isFluidDualFeasible_def _ d').mp hdf').1 l h) hr hg hmarg_high
      exact ⟨fun hle ↦ absurd hle (not_le_of_gt hrej), fun heq ↦ by linarith [harr l h]⟩
  exact ⟨fun m t ht ↦ by rw [(hpot₁ m t ht).2, (hpot₂ m t ht).2],
    fun l h ↦ by rw [(hth₁ l h).2, (hth₂ l h).2], fun l h r hr ↦
      (hacc lamHat₁ rHat₁ d₁ l h r hdf₁ (fun m t ht ↦ (hpot₁ m t ht).2)
        (hload₁ l h).2 (hr1 l h) hr).trans
        (hacc lamHat₂ rHat₂ d₂ l h r hdf₂ (fun m t ht ↦ (hpot₂ m t ht).2)
          (hload₂ l h).2 (hr2 l h) hr).symm⟩
/-- Demand-weighted origin-hour pooled load rent (Remark on granularity). -/
def pooledOriginRent {M L : Type*} [Fintype L] [DecidableEq M] {T : ℕ}
    (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M) (h : Fin T) : ℝ :=
  (∑ l : L, if net.origin l = m then net.arrivalRate l h * d.loadDual l h else 0) /
    (∑ l : L, if net.origin l = m then net.arrivalRate l h else 0)
theorem pooledOriginRent_def {M L : Type*} [Fintype L] [DecidableEq M] {T : ℕ}
    (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M) (h : Fin T) :
    pooledOriginRent net d m h =
      (∑ l : L, if net.origin l = m then net.arrivalRate l h * d.loadDual l h else 0) /
        (∑ l : L, if net.origin l = m then net.arrivalRate l h else 0) := by rfl
/-- Market-hour vs. lane-hour pooling bias (Remark on granularity): homogeneous origin rents pool
exact; heterogeneous lanes with `d.loadDual l h < pooledOriginRent` are over-shaded by the gap. -/
theorem marketHourPool_bias_eq {M L : Type*} [Fintype L] [DecidableEq M] {T : ℕ}
    (net : FluidNetworkData M L T) (d : FluidDualVars M L T) (m : M) (h : Fin T) :
    ((0 < ∑ l : L, if net.origin l = m then net.arrivalRate l h else 0) →
      ∀ c : ℝ, (∀ l : L, net.origin l = m → d.loadDual l h = c) →
        pooledOriginRent net d m h = c) ∧
    (∀ l : L, d.loadDual l h < pooledOriginRent net d m h →
      ∀ (r : ℝ) (What : M → ℕ → ℝ) (o dst : M) (t tt : ℕ),
        dualPriceScore r (d.loadDual l h) What o dst t tt -
          dualPriceScore r (pooledOriginRent net d m h) What o dst t tt =
            pooledOriginRent net d m h - d.loadDual l h ∧
        0 < pooledOriginRent net d m h - d.loadDual l h) := by
  refine ⟨fun hden c hconst ↦ ?_, fun l hlt r What o dst t tt ↦ by
    rw [dualPriceScore_def, dualPriceScore_def]; exact ⟨by ring, sub_pos.mpr hlt⟩⟩
  rw [pooledOriginRent_def,
    show (∑ l : L, if net.origin l = m then net.arrivalRate l h * d.loadDual l h else 0) =
        (∑ l : L, if net.origin l = m then net.arrivalRate l h else 0) * c by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by
        split_ifs with horg <;> simp [hconst, horg], mul_div_cancel_left₀ c hden.ne']
end Remarks
end Papers.arxiv_2607_16891
end
