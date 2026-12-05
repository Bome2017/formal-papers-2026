module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# General Age of Information Update Model, Optimization Objective, and Regularity Assumptions

This module formalizes the general information-update system, informative packet extraction,
sample-path Age of Information (AoI) process, trapezoid area decomposition, decision-epoch cost
decomposition, long-run and stationary optimization objectives, and structural regularity
assumptions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13142.arrivalTime`, `Papers.arxiv_2610_13142.receptionTime`:
  packet generation times $\alpha_n$ and monitor reception times $\beta_n = \alpha_n + D_n$.
* `Papers.arxiv_2610_13142.informativePackets`,
  `Papers.arxiv_2610_13142.mem_informativePackets_iff_lt_sInf`,
  `Papers.arxiv_2610_13142.infinite_informativePackets`,
  `Papers.arxiv_2610_13142.informativePackets_eq_univ_of_strictMono`:
  the informative packet set $\mathcal{I}$, its infimum characterization, its infinitude when
  $\beta_n \to \infty$, and its non-overtaking specialization $\mathcal{I} = \mathbb{N}$.
* `Papers.arxiv_2610_13142.informativeIndex`, `Papers.arxiv_2610_13142.informativeArrival`,
  `Papers.arxiv_2610_13142.informativeReception`,
  `Papers.arxiv_2610_13142.informativeInterGen`, `Papers.arxiv_2610_13142.informativeDelay`:
  enumerated informative packet indices $n(\ell)$ and induced sequences $\alpha_\ell^\dagger$,
  $\beta_\ell^\dagger$, $G_\ell^\dagger$, and $D_\ell^\dagger$.
* `Papers.arxiv_2610_13142.latestInformativePacket`, `Papers.arxiv_2610_13142.aoiProcess`,
  `Papers.arxiv_2610_13142.aoiProcess_eq_sub_csSup`,
  `Papers.arxiv_2610_13142.integral_aoiProcess_pkt_interval`,
  `Papers.arxiv_2610_13142.integral_aoiProcess_zero_to_pkt`,
  `Papers.arxiv_2610_13142.stationaryMeanAoIFormula`,
  `Papers.arxiv_2610_13142.tendsto_timeAvg_aoiProcess`:
  latest received informative index $M_t$, AoI process $A_t = t - \alpha_{M_t}^\dagger$, exact
  pathwise trapezoid decomposition, and sample-path ergodic limit formula.
* `Papers.arxiv_2610_13142.decisionTime`, `Papers.arxiv_2610_13142.cumulativeAoI`,
  `Papers.arxiv_2610_13142.epochAoI`,
  `Papers.arxiv_2610_13142.cumulativeAoI_decisionTime_eq_sum`,
  `Papers.arxiv_2610_13142.latestDecisionEpoch`,
  `Papers.arxiv_2610_13142.sourceRealizedAvgCost`,
  `Papers.arxiv_2610_13142.sourceLongRunObjective`,
  `Papers.arxiv_2610_13142.realizedAvgCost`, `Papers.arxiv_2610_13142.longRunObjective`,
  `Papers.arxiv_2610_13142.tendsto_realizedAvgCost_sub_timeAvg_zero`,
  `Papers.arxiv_2610_13142.sourceRealizedAvgCost_diverges_counterexample`,
  `Papers.arxiv_2610_13142.stationaryObjective`,
  `Papers.arxiv_2610_13142.hasDerivWithinAt_stationaryObjective`:
  decision-epoch timestamps $t^{\langle k \rangle}$, cumulative and per-epoch AoI integrals,
  latest decision-epoch index $K_\tau$, verbatim source realized cost vs. repaired
  decision-epoch cost $\widehat{Q}_\tau$, long-run $\limsup$ objective $Q$ in `EReal`,
  divergence counterexample for the $M_\tau$-indexed source formula, sharp time-average bridge,
  and stationary objective gradient $g(\lambda; \theta_\lambda) + \kappa'(\lambda)$.
* `Papers.arxiv_2610_13142.allowableInterval`,
  `Papers.arxiv_2610_13142.RegularityAssumptions`,
  `Papers.arxiv_2610_13142.RegularityAssumptions.continuousOn_aoigrad`,
  `Papers.arxiv_2610_13142.RegularityAssumptions.strictMinOn_stationaryObjective_of_convexOn`,
  `Papers.arxiv_2610_13142.RegularityAssumptions.isMinOn_stationaryObjective_of_convexOn`,
  `Papers.arxiv_2610_13142.exists_regularityAssumptions_witness`:
  allowable control interval $\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$, regularity and
  conditional MSE assumptions, continuity of the structural AoI gradient, unique global
  optimality under convexity, and joint non-vacuity witness.

## Source correspondence

* `arXiv:2610.13142v1`, Section II:
  packet generation/reception recursions, informative packet set $\mathcal{I}$, informative
  subsequences $(\alpha_\ell^\dagger, \beta_\ell^\dagger, G_\ell^\dagger, D_\ell^\dagger)$,
  `\eqref{eq:M_t-def}` ($M_t$), AoI process $A_t$, and `\eqref{eq:EA-by-GD}` (trapezoid
  decomposition and stationary mean AoI formula).
* `arXiv:2610.13142v1`, Section II-B and Section V:
  decision epochs $t^{\langle k \rangle}$, cumulative/epoch AoI decomposition, verbatim
  `\eqref{eq:objective}` expression (`sourceRealizedAvgCost`, `sourceLongRunObjective`) vs.
  repaired decision-epoch index $K_\tau$ (`latestDecisionEpoch`, `realizedAvgCost`,
  `longRunObjective`) with divergence counterexample and sharp bridge, and stationary gradient
  `\eqref{eq:g(lambda,theta)-def}`.
* `arXiv:2610.13142v1`, Section III, Assumption 1,
  `\eqref{eq:Lips}`, `\eqref{eq:theta_mixing}`, `\eqref{eq:lambda-opt-def}`, and
  `\eqref{eq:zero_gradient}`: `RegularityAssumptions` and derived properties.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology MeasureTheory

namespace Papers.arxiv_2610_13142

/-! ### Section II-A: Packet Generation, Reception, and Informative Subsequences -/

/-- Recursive packet-generation timestamps $\alpha_n$ starting from $\alpha_0$ with
inter-generation intervals $G_n$ for $n \ge 1$. -/
def arrivalTime (α₀ : ℝ) (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => α₀
  | n + 1 => arrivalTime α₀ G n + G (n + 1)

@[simp]
theorem arrivalTime_zero (α₀ : ℝ) (G : ℕ → ℝ) : arrivalTime α₀ G 0 = α₀ := by
  rfl

@[simp]
theorem arrivalTime_succ (α₀ : ℝ) (G : ℕ → ℝ) (n : ℕ) :
    arrivalTime α₀ G (n + 1) = arrivalTime α₀ G n + G (n + 1) := by
  rfl

private lemma finset_Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Closed-form expression $\alpha_n = \alpha_0 + \sum_{i=1}^n G_i$ for packet generation times. -/
theorem arrivalTime_eq_add_sum (α₀ : ℝ) (G : ℕ → ℝ) (n : ℕ) :
    arrivalTime α₀ G n = α₀ + ∑ i ∈ Finset.Icc 1 n, G i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [arrivalTime_succ, ih, finset_Icc_one_succ, Finset.sum_insert hnotmem]
    ring

/-- Unapplied closed-form characterization of `arrivalTime`. -/
theorem arrivalTime_def (α₀ : ℝ) (G : ℕ → ℝ) :
    arrivalTime α₀ G = fun n ↦ α₀ + ∑ i ∈ Finset.Icc 1 n, G i :=
  funext (arrivalTime_eq_add_sum α₀ G)

/-- Packet generation times are non-decreasing when inter-generation times are nonnegative. -/
theorem monotone_arrivalTime (α₀ : ℝ) {G : ℕ → ℝ} (hG : ∀ n ≥ 1, 0 ≤ G n) :
    Monotone (arrivalTime α₀ G) :=
  monotone_nat_of_le_succ fun n ↦ by
    simpa only [arrivalTime_succ, le_add_iff_nonneg_right] using hG (n + 1) (Nat.le_add_left 1 n)

/-- Packet generation times are strictly increasing when inter-generation times are positive. -/
theorem strictMono_arrivalTime (α₀ : ℝ) {G : ℕ → ℝ} (hG : ∀ n ≥ 1, 0 < G n) :
    StrictMono (arrivalTime α₀ G) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simpa only [arrivalTime_succ, lt_add_iff_pos_right] using hG (n + 1) (Nat.le_add_left 1 n)

/-- Reception timestamp $\beta_n = \alpha_n + D_n$ of packet $n$ at the monitor. -/
def receptionTime (α₀ : ℝ) (G D : ℕ → ℝ) (n : ℕ) : ℝ :=
  arrivalTime α₀ G n + D n

/-- Unapplied characterization of `receptionTime`. -/
theorem receptionTime_def (α₀ : ℝ) (G D : ℕ → ℝ) :
    receptionTime α₀ G D = fun n ↦ arrivalTime α₀ G n + D n := by
  rfl

@[simp]
theorem receptionTime_apply (α₀ : ℝ) (G D : ℕ → ℝ) (n : ℕ) :
    receptionTime α₀ G D n = arrivalTime α₀ G n + D n := by
  rfl

/-- Set $\mathcal{I} = \{n \in \mathbb{N} \mid \forall m > n, \beta_n < \beta_m\}$ of informative
packets that are not overtaken by any subsequently generated packet. -/
def informativePackets (β : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | ∀ m > n, β n < β m}

/-- Unapplied characterization of `informativePackets`. -/
theorem informativePackets_def (β : ℕ → ℝ) :
    informativePackets β = {n : ℕ | ∀ m > n, β n < β m} := by
  rfl

@[simp]
theorem mem_informativePackets_iff (β : ℕ → ℝ) (n : ℕ) :
    n ∈ informativePackets β ↔ ∀ m > n, β n < β m := by
  rfl

private lemma exists_min_after {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (n : ℕ) :
    ∃ k > n, ∀ m > n, β k ≤ β m := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hβ.eventually_ge_atTop (β (n + 1)))
  let S : Finset ℕ := Finset.Icc (n + 1) (max (n + 1) N)
  have hS : S.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image β hS
  have hkn : k > n := by
    have := (Finset.mem_Icc.mp hkS).1
    omega
  refine ⟨k, hkn, fun m hm ↦ ?_⟩
  by_cases hmN : m ≤ max (n + 1) N
  · exact hkmin m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)
  · have h1S : n + 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
    have hm_ge_N : N ≤ m := (le_max_right (n + 1) N).trans (le_of_not_ge hmN)
    exact (hkmin (n + 1) h1S).trans (hN m hm_ge_N)

/-- When reception times diverge to $+\infty$, packet $n$ is informative if and only if its
reception time strictly precedes the infimum of all subsequent reception times. -/
theorem mem_informativePackets_iff_lt_sInf {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (n : ℕ) :
    n ∈ informativePackets β ↔ β n < sInf (β '' Set.Ioi n) := by
  obtain ⟨k, hkn, hkmin⟩ := exists_min_after hβ n
  have hLeast : IsLeast (β '' Set.Ioi n) (β k) := by
    refine ⟨⟨k, hkn, rfl⟩, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hkmin m hm
  rw [hLeast.csInf_eq, mem_informativePackets_iff]
  exact ⟨fun h ↦ h k hkn, fun h m hm ↦ h.trans_le (hkmin m hm)⟩

/-- Whenever reception times diverge to $+\infty$, infinitely many packets are informative. -/
theorem infinite_informativePackets {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) :
    (informativePackets β).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨k, hkn, hkmin⟩ := exists_min_after hβ n
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hβ.eventually_gt_atTop (β k))
  let T : Finset ℕ := (Finset.Icc (n + 1) (max k N)).filter (fun j ↦ β j = β k)
  have hkT : k ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_max_left k N⟩, rfl⟩
  let kStar : ℕ := T.max' ⟨k, hkT⟩
  have hkStarT : kStar ∈ T := Finset.max'_mem T ⟨k, hkT⟩
  have hkStar_gt : kStar > n := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkStarT).1).1
    omega
  have hkStar_eq : β kStar = β k := (Finset.mem_filter.mp hkStarT).2
  refine ⟨kStar, ?_, hkStar_gt⟩
  rw [mem_informativePackets_iff]
  intro m hm
  have hle : β k ≤ β m := hkmin m (hkStar_gt.trans hm)
  refine lt_of_le_of_ne (hkStar_eq.trans_le hle) fun heq ↦ ?_
  have hm_lt_N : m < N := by
    by_contra hmN
    exact (hN m (le_of_not_gt hmN)).ne (hkStar_eq.symm.trans heq)
  have hmT : m ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, (le_of_lt hm_lt_N).trans (le_max_right k N)⟩,
      heq.symm.trans hkStar_eq⟩
  exact hm.not_ge (Finset.le_max' T m hmT)

/-- In a non-overtaking system with strictly increasing reception times, all packets are
informative. -/
theorem informativePackets_eq_univ_of_strictMono {β : ℕ → ℝ} (hβ : StrictMono β) :
    informativePackets β = Set.univ := by
  ext n
  simp only [mem_informativePackets_iff, Set.mem_univ, iff_true]
  exact fun m hm ↦ hβ hm

/-- Index $n(\ell)$ of the $\ell$-th informative packet (zero-indexed). -/
noncomputable def informativeIndex (β : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  Nat.nth (· ∈ informativePackets β) ℓ

/-- Unapplied characterization of `informativeIndex`. -/
theorem informativeIndex_def (β : ℕ → ℝ) :
    informativeIndex β = fun ℓ ↦ Nat.nth (· ∈ informativePackets β) ℓ := by
  rfl

/-- Pointwise characterization of `informativeIndex`. -/
theorem informativeIndex_apply (β : ℕ → ℝ) (ℓ : ℕ) :
    informativeIndex β ℓ = Nat.nth (· ∈ informativePackets β) ℓ := by
  rfl

/-- The informative packet index sequence $n(\ell)$ is strictly increasing when $\mathcal{I}$ is
infinite. -/
theorem strictMono_informativeIndex {β : ℕ → ℝ} (hInf : (informativePackets β).Infinite) :
    StrictMono (informativeIndex β) :=
  Nat.nth_strictMono hInf

/-- Every enumerated index $n(\ell)$ belongs to the informative packet set when $\mathcal{I}$ is
infinite. -/
theorem informativeIndex_mem {β : ℕ → ℝ} (hInf : (informativePackets β).Infinite) (ℓ : ℕ) :
    informativeIndex β ℓ ∈ informativePackets β :=
  Nat.nth_mem_of_infinite hInf ℓ

/-- Under strictly increasing reception times, the $\ell$-th informative packet has index $\ell$. -/
theorem informativeIndex_apply_of_strictMono {β : ℕ → ℝ} (hβ : StrictMono β) (ℓ : ℕ) :
    informativeIndex β ℓ = ℓ := by
  rw [informativeIndex_apply]
  exact Nat.nth_of_forall fun m _ ↦ by simp [informativePackets_eq_univ_of_strictMono hβ]

/-- Under strictly increasing reception times, `informativeIndex` is the identity map on
$\mathbb{N}$. -/
theorem informativeIndex_eq_id_of_strictMono {β : ℕ → ℝ} (hβ : StrictMono β) :
    informativeIndex β = id :=
  funext (informativeIndex_apply_of_strictMono hβ)

/-- Generation timestamp $\alpha_\ell^\dagger = \alpha_{n(\ell)}$ of the $\ell$-th informative
packet. -/
noncomputable def informativeArrival (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  arrivalTime α₀ G (informativeIndex (receptionTime α₀ G D) ℓ)

/-- Unapplied characterization of `informativeArrival`. -/
theorem informativeArrival_def (α₀ : ℝ) (G D : ℕ → ℝ) :
    informativeArrival α₀ G D =
      fun ℓ ↦ arrivalTime α₀ G (informativeIndex (receptionTime α₀ G D) ℓ) := by
  rfl

/-- Pointwise characterization of `informativeArrival`. -/
theorem informativeArrival_apply (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeArrival α₀ G D ℓ =
      arrivalTime α₀ G (informativeIndex (receptionTime α₀ G D) ℓ) := by
  rfl

/-- Reception timestamp $\beta_\ell^\dagger = \beta_{n(\ell)}$ of the $\ell$-th informative
packet. -/
noncomputable def informativeReception (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  receptionTime α₀ G D (informativeIndex (receptionTime α₀ G D) ℓ)

/-- Unapplied characterization of `informativeReception`. -/
theorem informativeReception_def (α₀ : ℝ) (G D : ℕ → ℝ) :
    informativeReception α₀ G D =
      fun ℓ ↦ receptionTime α₀ G D (informativeIndex (receptionTime α₀ G D) ℓ) := by
  rfl

/-- Pointwise characterization of `informativeReception`. -/
theorem informativeReception_apply (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeReception α₀ G D ℓ =
      receptionTime α₀ G D (informativeIndex (receptionTime α₀ G D) ℓ) := by
  rfl

/-- Inter-generation time $G_\ell^\dagger = \alpha_\ell^\dagger - \alpha_{\ell-1}^\dagger$ between
consecutive informative packets for $\ell \ge 1$ (with $G_0^\dagger = 0$). -/
noncomputable def informativeInterGen (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else informativeArrival α₀ G D ℓ - informativeArrival α₀ G D (ℓ - 1)

/-- Unapplied characterization of `informativeInterGen`. -/
theorem informativeInterGen_def (α₀ : ℝ) (G D : ℕ → ℝ) :
    informativeInterGen α₀ G D = fun ℓ ↦
      if ℓ = 0 then 0 else informativeArrival α₀ G D ℓ - informativeArrival α₀ G D (ℓ - 1) := by
  rfl

/-- Pointwise characterization of `informativeInterGen`. -/
theorem informativeInterGen_apply (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeInterGen α₀ G D ℓ =
      if ℓ = 0 then 0 else informativeArrival α₀ G D ℓ - informativeArrival α₀ G D (ℓ - 1) := by
  rfl

@[simp]
theorem informativeInterGen_zero (α₀ : ℝ) (G D : ℕ → ℝ) :
    informativeInterGen α₀ G D 0 = 0 := by
  rfl

@[simp]
theorem informativeInterGen_succ (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeInterGen α₀ G D (ℓ + 1) =
      informativeArrival α₀ G D (ℓ + 1) - informativeArrival α₀ G D ℓ := by
  rfl

/-- End-to-end system delay $D_\ell^\dagger = \beta_\ell^\dagger - \alpha_\ell^\dagger$ of the
$\ell$-th informative packet. -/
noncomputable def informativeDelay (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  informativeReception α₀ G D ℓ - informativeArrival α₀ G D ℓ

/-- Unapplied characterization of `informativeDelay`. -/
theorem informativeDelay_def (α₀ : ℝ) (G D : ℕ → ℝ) :
    informativeDelay α₀ G D =
      fun ℓ ↦ informativeReception α₀ G D ℓ - informativeArrival α₀ G D ℓ := by
  rfl

/-- Pointwise characterization of `informativeDelay`. -/
theorem informativeDelay_apply (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeDelay α₀ G D ℓ =
      informativeReception α₀ G D ℓ - informativeArrival α₀ G D ℓ := by
  rfl

/-- The informative delay $D_\ell^\dagger$ equals the raw packet delay $D_{n(\ell)}$ at the
$\ell$-th informative index. -/
theorem informativeDelay_eq (α₀ : ℝ) (G D : ℕ → ℝ) (ℓ : ℕ) :
    informativeDelay α₀ G D ℓ = D (informativeIndex (receptionTime α₀ G D) ℓ) := by
  rw [informativeDelay_apply, informativeReception_apply, informativeArrival_apply,
    receptionTime_apply, add_sub_cancel_left]

/-- Informative reception timestamps $\beta_\ell^\dagger$ are strictly increasing whenever the
informative packet set is infinite. -/
theorem strictMono_informativeReception {α₀ : ℝ} {G D : ℕ → ℝ}
    (hInf : (informativePackets (receptionTime α₀ G D)).Infinite) :
    StrictMono (informativeReception α₀ G D) := by
  intro ℓ₁ ℓ₂ hlt
  rw [informativeReception_apply, informativeReception_apply]
  exact informativeIndex_mem hInf ℓ₁ _ (strictMono_informativeIndex hInf hlt)

/-- Informative reception timestamps diverge to $+\infty$ whenever raw reception timestamps do. -/
theorem tendsto_informativeReception_atTop {α₀ : ℝ} {G D : ℕ → ℝ}
    (hβ : Tendsto (receptionTime α₀ G D) atTop atTop) :
    Tendsto (informativeReception α₀ G D) atTop atTop :=
  hβ.comp (strictMono_informativeIndex (infinite_informativePackets hβ)).tendsto_atTop

/-- In a non-overtaking system with strictly increasing reception times,
$G_{n+1}^\dagger = G_{n+1}$. -/
theorem informativeInterGen_succ_of_strictMono {α₀ : ℝ} {G D : ℕ → ℝ}
    (hβ : StrictMono (receptionTime α₀ G D)) (n : ℕ) :
    informativeInterGen α₀ G D (n + 1) = G (n + 1) := by
  rw [informativeInterGen_succ, informativeArrival_apply, informativeArrival_apply,
    informativeIndex_apply_of_strictMono hβ, informativeIndex_apply_of_strictMono hβ,
    arrivalTime_succ, add_sub_cancel_left]

/-- In a non-overtaking system with strictly increasing reception times, $D_n^\dagger = D_n$. -/
theorem informativeDelay_of_strictMono {α₀ : ℝ} {G D : ℕ → ℝ}
    (hβ : StrictMono (receptionTime α₀ G D)) (n : ℕ) :
    informativeDelay α₀ G D n = D n := by
  rw [informativeDelay_eq, informativeIndex_apply_of_strictMono hβ]

/-! ### Latest Informative Packet, AoI Process, and Trapezoid Decomposition -/

/-- Index $M_t = \sup\{\ell \in \mathbb{N} \mid \beta_\ell^\dagger \le t\}$ of the latest
informative packet received by time $t$. -/
noncomputable def latestInformativePacket (βDag : ℕ → ℝ) (t : ℝ) : ℕ :=
  sSup {ℓ : ℕ | βDag ℓ ≤ t}

/-- Unapplied characterization of `latestInformativePacket`. -/
theorem latestInformativePacket_def (βDag : ℕ → ℝ) :
    latestInformativePacket βDag = fun t ↦ sSup {ℓ : ℕ | βDag ℓ ≤ t} := by
  rfl

/-- Pointwise characterization of `latestInformativePacket`. -/
theorem latestInformativePacket_apply (βDag : ℕ → ℝ) (t : ℝ) :
    latestInformativePacket βDag t = sSup {ℓ : ℕ | βDag ℓ ≤ t} := by
  rfl

/-- For $\beta_0^\dagger \le 0 \le t$, the set of informative packets received by time $t$ is
nonempty. -/
theorem nonempty_informative_le {βDag : ℕ → ℝ} {t : ℝ} (h0 : βDag 0 ≤ 0) (ht : 0 ≤ t) :
    {ℓ : ℕ | βDag ℓ ≤ t}.Nonempty :=
  ⟨0, h0.trans ht⟩

/-- When $\beta_\ell^\dagger \to \infty$, the set of informative packets received by time $t$ is
bounded above for every $t \in \mathbb{R}$. -/
theorem bddAbove_informative_le {βDag : ℕ → ℝ} (hTop : Tendsto βDag atTop atTop) (t : ℝ) :
    BddAbove {ℓ : ℕ | βDag ℓ ≤ t} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hTop.eventually_gt_atTop t)
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  by_contra hgt
  exact (hN ℓ (le_of_not_ge hgt)).not_ge hℓ

/-- The latest informative packet index $M_t$ is non-decreasing in $t$ when
$\beta_\ell^\dagger \to \infty$. -/
theorem monotone_latestInformativePacket {βDag : ℕ → ℝ} (hTop : Tendsto βDag atTop atTop) :
    Monotone (latestInformativePacket βDag) := by
  intro t₁ t₂ ht
  rw [latestInformativePacket_apply, latestInformativePacket_apply]
  rcases {ℓ : ℕ | βDag ℓ ≤ t₁}.eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp, csSup_empty]
    exact Nat.zero_le _
  · exact csSup_le_csSup (bddAbove_informative_le hTop t₂) hNe fun ℓ hℓ ↦ le_trans hℓ ht

/-- The latest informative packet by time $t \ge 0$ satisfies $\beta_{M_t}^\dagger \le t$. -/
theorem latestInformativePacket_le_time {βDag : ℕ → ℝ} {t : ℝ} (h0 : βDag 0 ≤ 0)
    (hTop : Tendsto βDag atTop atTop) (ht : 0 ≤ t) :
    βDag (latestInformativePacket βDag t) ≤ t := by
  rw [latestInformativePacket_apply]
  exact Nat.sSup_mem (nonempty_informative_le h0 ht) (bddAbove_informative_le hTop t)

/-- The packet immediately following $M_t$ arrives strictly after time $t$. -/
theorem lt_succ_latestInformativePacket {βDag : ℕ → ℝ} (hTop : Tendsto βDag atTop atTop)
    (t : ℝ) :
    t < βDag (latestInformativePacket βDag t + 1) := by
  by_contra hle
  push Not at hle
  have hmem : latestInformativePacket βDag t + 1 ∈ {ℓ : ℕ | βDag ℓ ≤ t} := hle
  have hsup : latestInformativePacket βDag t + 1 ≤ latestInformativePacket βDag t := by
    rw [latestInformativePacket_apply]
    exact le_csSup (bddAbove_informative_le hTop t) hmem
  omega

/-- Exact characterization $M_t = m \iff \beta_m^\dagger \le t < \beta_{m+1}^\dagger$ for $t \ge 0$
under strictly increasing divergent reception times with $\beta_0^\dagger \le 0$. -/
theorem latestInformativePacket_eq_iff {βDag : ℕ → ℝ} {t : ℝ} {m : ℕ}
    (h0 : βDag 0 ≤ 0) (hMono : StrictMono βDag) (hTop : Tendsto βDag atTop atTop) (ht : 0 ≤ t) :
    latestInformativePacket βDag t = m ↔ βDag m ≤ t ∧ t < βDag (m + 1) := by
  constructor
  · rintro rfl
    exact ⟨latestInformativePacket_le_time h0 hTop ht, lt_succ_latestInformativePacket hTop t⟩
  · rintro ⟨hm_le, ht_lt⟩
    rw [latestInformativePacket_apply]
    refine le_antisymm ?_ (le_csSup (bddAbove_informative_le hTop t) hm_le)
    refine csSup_le (nonempty_informative_le h0 ht) fun ℓ hℓ ↦ ?_
    have hlt : ℓ < m + 1 := hMono.lt_iff_lt.mp (lt_of_le_of_lt hℓ ht_lt)
    omega

/-- On any half-open inter-reception interval $[\beta_\ell^\dagger, \beta_{\ell+1}^\dagger)$, the
latest received informative packet index equals $\ell$. -/
theorem latestInformativePacket_eq_of_mem_Ico {βDag : ℕ → ℝ} (hMono : StrictMono βDag)
    (hTop : Tendsto βDag atTop atTop) {ℓ : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (βDag ℓ) (βDag (ℓ + 1))) :
    latestInformativePacket βDag t = ℓ := by
  rw [latestInformativePacket_apply]
  refine le_antisymm ?_ (le_csSup (bddAbove_informative_le hTop t) ht.1)
  refine csSup_le ⟨ℓ, ht.1⟩ fun k hk ↦ ?_
  have hlt : k < ℓ + 1 := hMono.lt_iff_lt.mp (lt_of_le_of_lt hk ht.2)
  omega

/-- Sample-path Age of Information (AoI) process $A_t = t - \alpha_{M_t}^\dagger$. -/
noncomputable def aoiProcess (αDag βDag : ℕ → ℝ) (t : ℝ) : ℝ :=
  t - αDag (latestInformativePacket βDag t)

/-- Unapplied characterization of `aoiProcess`. -/
theorem aoiProcess_def (αDag βDag : ℕ → ℝ) :
    aoiProcess αDag βDag = fun t ↦ t - αDag (latestInformativePacket βDag t) := by
  rfl

@[simp]
theorem aoiProcess_apply (αDag βDag : ℕ → ℝ) (t : ℝ) :
    aoiProcess αDag βDag t = t - αDag (latestInformativePacket βDag t) := by
  rfl

/-- When informative generation timestamps are non-decreasing, the AoI equals
$t - \sup\{\alpha_\ell^\dagger \mid \beta_\ell^\dagger \le t\}$. -/
theorem aoiProcess_eq_sub_csSup {αDag βDag : ℕ → ℝ} {t : ℝ} (hα : Monotone αDag)
    (h0 : βDag 0 ≤ 0) (hTop : Tendsto βDag atTop atTop) (ht : 0 ≤ t) :
    aoiProcess αDag βDag t = t - sSup ((fun ℓ ↦ αDag ℓ) '' {ℓ : ℕ | βDag ℓ ≤ t}) := by
  have hmem : latestInformativePacket βDag t ∈ {ℓ : ℕ | βDag ℓ ≤ t} :=
    latestInformativePacket_le_time h0 hTop ht
  have hGreatest : IsGreatest ((fun ℓ ↦ αDag ℓ) '' {ℓ : ℕ | βDag ℓ ≤ t})
      (αDag (latestInformativePacket βDag t)) := by
    refine ⟨⟨latestInformativePacket βDag t, hmem, rfl⟩, ?_⟩
    rintro _ ⟨ℓ, hℓ, rfl⟩
    rw [latestInformativePacket_apply]
    exact hα (le_csSup (bddAbove_informative_le hTop t) hℓ)
  rw [aoiProcess_apply, hGreatest.csSup_eq]

/-- The AoI process is nonnegative for $t \ge 0$ whenever packet generation precedes reception
($\alpha_\ell^\dagger \le \beta_\ell^\dagger$). -/
theorem aoiProcess_nonneg {αDag βDag : ℕ → ℝ} {t : ℝ} (hαβ : ∀ ℓ, αDag ℓ ≤ βDag ℓ)
    (h0 : βDag 0 ≤ 0) (hTop : Tendsto βDag atTop atTop) (ht : 0 ≤ t) :
    0 ≤ aoiProcess αDag βDag t := by
  rw [aoiProcess_apply, sub_nonneg]
  exact (hαβ _).trans (latestInformativePacket_le_time h0 hTop ht)

/-- On each inter-reception interval $[\beta_\ell^\dagger, \beta_{\ell+1}^\dagger)$, the AoI
increases linearly as $A_t = t - \alpha_\ell^\dagger$. -/
theorem aoiProcess_eq_on_Ico (αDag : ℕ → ℝ) {βDag : ℕ → ℝ} (hMono : StrictMono βDag)
    (hTop : Tendsto βDag atTop atTop) (ℓ : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (βDag ℓ) (βDag (ℓ + 1))) :
    aoiProcess αDag βDag t = t - αDag ℓ := by
  rw [aoiProcess_apply, latestInformativePacket_eq_of_mem_Ico hMono hTop ht]

private lemma integrableOn_step_Ioc (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (hTop : Tendsto βDag atTop atTop) (a b : ℝ) :
    IntegrableOn (fun t ↦ αDag (latestInformativePacket βDag t)) (Set.Ioc a b) volume := by
  have hmeas : Measurable (fun t ↦ αDag (latestInformativePacket βDag t)) :=
    (measurable_of_countable αDag).comp (monotone_latestInformativePacket hTop).measurable
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable
    (M := ∑ i ∈ Finset.range (latestInformativePacket βDag b + 1), ‖αDag i‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hk_le : latestInformativePacket βDag t ≤ latestInformativePacket βDag b :=
    monotone_latestInformativePacket hTop ht.2
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (αDag i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))

/-- The AoI process is Lebesgue interval-integrable on every bounded interval $[u, v]$ whenever
$\beta_\ell^\dagger \to \infty$. -/
theorem intervalIntegrable_aoiProcess (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (hTop : Tendsto βDag atTop atTop) (u v : ℝ) :
    IntervalIntegrable (aoiProcess αDag βDag) volume u v := by
  have hInt_step : IntervalIntegrable (fun t ↦ αDag (latestInformativePacket βDag t))
      volume u v :=
    ⟨integrableOn_step_Ioc αDag hTop u v, integrableOn_step_Ioc αDag hTop v u⟩
  exact (continuous_id.intervalIntegrable u v).sub hInt_step

private lemma integral_sub_const (u v c : ℝ) :
    ∫ t in u..v, (t - c) = ((v - c) ^ 2 - (u - c) ^ 2) / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2 / 2) (t - c) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x - c) 1 t := (hasDerivAt_id t).sub_const c
    have h2 := (h1.mul h1).div_const 2
    exact (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; ring)).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable u v)
  exact hFTC.trans (by ring)

/-- Trapezoid identity for the AoI integral over a single inter-reception interval
$[\beta_\ell^\dagger, \beta_{\ell+1}^\dagger)$. -/
theorem integral_aoiProcess_pkt_interval (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (hMono : StrictMono βDag) (hTop : Tendsto βDag atTop atTop) (ℓ : ℕ) :
    ∫ t in βDag ℓ..βDag (ℓ + 1), aoiProcess αDag βDag t =
      ((βDag (ℓ + 1) - αDag (ℓ + 1)) ^ 2 - (βDag ℓ - αDag ℓ) ^ 2) / 2 +
        (αDag (ℓ + 1) - αDag ℓ) * (βDag (ℓ + 1) - αDag (ℓ + 1)) +
        (αDag (ℓ + 1) - αDag ℓ) ^ 2 / 2 := by
  have hle : βDag ℓ ≤ βDag (ℓ + 1) := (hMono (Nat.lt_succ_self ℓ)).le
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (βDag ℓ) (βDag (ℓ + 1)) →
      aoiProcess αDag βDag t = t - αDag ℓ := by
    have hne : ∀ᵐ t ∂volume, t ≠ βDag (ℓ + 1) := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
        measure_singleton (βDag (ℓ + 1))
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le hle] at ht_mem
    exact aoiProcess_eq_on_Ico αDag hMono hTop ℓ
      ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  rw [intervalIntegral.integral_congr_ae hae, integral_sub_const]
  ring

/-- Exact pathwise trapezoid sum for $\int_{\beta_0^\dagger}^{\beta_M^\dagger} A_t\,dt$ with
telescoped boundary delay terms. -/
theorem integral_aoiProcess_zero_to_pkt (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (hMono : StrictMono βDag) (hTop : Tendsto βDag atTop atTop) (M : ℕ) :
    ∫ t in βDag 0..βDag M, aoiProcess αDag βDag t =
      (∑ ℓ ∈ Finset.Icc 1 M,
        ((αDag ℓ - αDag (ℓ - 1)) * (βDag ℓ - αDag ℓ) + (αDag ℓ - αDag (ℓ - 1)) ^ 2 / 2)) +
      ((βDag M - αDag M) ^ 2 - (βDag 0 - αDag 0) ^ 2) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_aoiProcess αDag hTop (βDag 0) (βDag M))
        (intervalIntegrable_aoiProcess αDag hTop (βDag M) (βDag (M + 1))),
      ih, integral_aoiProcess_pkt_interval αDag hMono hTop M,
      finset_Icc_one_succ, Finset.sum_insert hnotmem, Nat.add_sub_cancel]
    ring

/-- Exact pathwise decomposition of $\int_0^\tau A_t\,dt$ for $\tau \ge 0$ into the sum over the
first $M_\tau$ informative packets plus initial and terminal boundary terms. -/
theorem integral_aoiProcess_zero_to_time (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (h0 : βDag 0 ≤ 0) (hMono : StrictMono βDag) (hTop : Tendsto βDag atTop atTop)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t =
      (∑ ℓ ∈ Finset.Icc 1 (latestInformativePacket βDag τ),
        ((αDag ℓ - αDag (ℓ - 1)) * (βDag ℓ - αDag ℓ) + (αDag ℓ - αDag (ℓ - 1)) ^ 2 / 2)) +
      (τ - αDag (latestInformativePacket βDag τ)) ^ 2 / 2 +
      ((∫ t in (0 : ℝ)..βDag 0, aoiProcess αDag βDag t) - (βDag 0 - αDag 0) ^ 2 / 2) := by
  set M := latestInformativePacket βDag τ
  have hM_le : βDag M ≤ τ := latestInformativePacket_le_time h0 hTop hτ
  have hM_lt : τ < βDag (M + 1) := lt_succ_latestInformativePacket hTop τ
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_aoiProcess αDag hTop 0 (βDag 0))
    (intervalIntegrable_aoiProcess αDag hTop (βDag 0) τ)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_aoiProcess αDag hTop (βDag 0) (βDag M))
    (intervalIntegrable_aoiProcess αDag hTop (βDag M) τ)
  have htail : ∫ t in βDag M..τ, aoiProcess αDag βDag t =
      ((τ - αDag M) ^ 2 - (βDag M - αDag M) ^ 2) / 2 := by
    have hcongr : ∀ t, t ∈ Set.uIoc (βDag M) τ → aoiProcess αDag βDag t = t - αDag M := by
      intro t ht
      rw [Set.uIoc_of_le hM_le] at ht
      exact aoiProcess_eq_on_Ico αDag hMono hTop M ⟨ht.1.le, lt_of_le_of_lt ht.2 hM_lt⟩
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr), integral_sub_const]
  rw [← hsplit1, ← hsplit2, integral_aoiProcess_zero_to_pkt αDag hMono hTop M, htail]
  ring

/-- Stationary mean AoI formula $\mathbb{E}[G^\dagger D^\dagger] / \mathbb{E}[G^\dagger] +
\mathbb{E}[(G^\dagger)^2] / (2\,\mathbb{E}[G^\dagger])$. -/
noncomputable def stationaryMeanAoIFormula (meanGD meanG meanGSq : ℝ) : ℝ :=
  meanGD / meanG + meanGSq / (2 * meanG)

/-- Unapplied characterization of `stationaryMeanAoIFormula`. -/
theorem stationaryMeanAoIFormula_def :
    stationaryMeanAoIFormula =
      fun meanGD meanG meanGSq ↦ meanGD / meanG + meanGSq / (2 * meanG) := by
  rfl

@[simp]
theorem stationaryMeanAoIFormula_apply (meanGD meanG meanGSq : ℝ) :
    stationaryMeanAoIFormula meanGD meanG meanGSq =
      meanGD / meanG + meanGSq / (2 * meanG) := by
  rfl

/-- Sample-path ergodic limit theorem for the time-average AoI: along any path where
$M_\tau / \tau \to 1 / \bar{G}$, empirical informative cross-moments and second moments converge
to $\overline{GD}$ and $\overline{G^2}$, and terminal squared delay/age residuals are $o(\tau)$,
the time-average AoI $\frac{1}{\tau}\int_0^\tau A_t\,dt$ converges to
`stationaryMeanAoIFormula meanGD meanG meanGSq`. -/
theorem tendsto_timeAvg_aoiProcess {αDag βDag : ℕ → ℝ} {meanGD meanG meanGSq : ℝ}
    (h0 : βDag 0 ≤ 0) (hMono : StrictMono βDag) (hTop : Tendsto βDag atTop atTop)
    (hmeanG : 0 < meanG)
    (hRate : Tendsto (fun τ : ℝ ↦ (latestInformativePacket βDag τ : ℝ) / τ)
      atTop (𝓝 (1 / meanG)))
    (hGD : Tendsto (fun τ : ℝ ↦
        (1 / (latestInformativePacket βDag τ : ℝ)) *
          ∑ ℓ ∈ Finset.Icc 1 (latestInformativePacket βDag τ),
            (αDag ℓ - αDag (ℓ - 1)) * (βDag ℓ - αDag ℓ))
      atTop (𝓝 meanGD))
    (hGSq : Tendsto (fun τ : ℝ ↦
        (1 / (latestInformativePacket βDag τ : ℝ)) *
          ∑ ℓ ∈ Finset.Icc 1 (latestInformativePacket βDag τ),
            (αDag ℓ - αDag (ℓ - 1)) ^ 2)
      atTop (𝓝 meanGSq))
    (hDelayRem : Tendsto (fun τ : ℝ ↦
        (βDag (latestInformativePacket βDag τ) - αDag (latestInformativePacket βDag τ)) ^ 2 / τ)
      atTop (𝓝 0))
    (hAgeRem : Tendsto (fun τ : ℝ ↦
        (τ - βDag (latestInformativePacket βDag τ)) ^ 2 / τ)
      atTop (𝓝 0)) :
    Tendsto (fun τ : ℝ ↦ (1 / τ) * ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t)
      atTop (𝓝 (stationaryMeanAoIFormula meanGD meanG meanGSq)) := by
  let c₀ : ℝ := (∫ t in (0 : ℝ)..βDag 0, aoiProcess αDag βDag t) - (βDag 0 - αDag 0) ^ 2 / 2
  have hMain : Tendsto (fun τ : ℝ ↦
      ((latestInformativePacket βDag τ : ℝ) / τ) *
        (((1 / (latestInformativePacket βDag τ : ℝ)) *
            ∑ ℓ ∈ Finset.Icc 1 (latestInformativePacket βDag τ),
              (αDag ℓ - αDag (ℓ - 1)) * (βDag ℓ - αDag ℓ)) +
          ((1 / (latestInformativePacket βDag τ : ℝ)) *
            ∑ ℓ ∈ Finset.Icc 1 (latestInformativePacket βDag τ),
              (αDag ℓ - αDag (ℓ - 1)) ^ 2) / 2))
      atTop (𝓝 (stationaryMeanAoIFormula meanGD meanG meanGSq)) := by
    have hEq : (1 / meanG) * (meanGD + meanGSq / 2) =
        stationaryMeanAoIFormula meanGD meanG meanGSq := by
      rw [stationaryMeanAoIFormula_apply]
      ring
    rw [← hEq]
    exact hRate.mul (hGD.add (hGSq.div_const 2))
  have hTail : Tendsto (fun τ : ℝ ↦
      (τ - αDag (latestInformativePacket βDag τ)) ^ 2 / (2 * τ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hAgeRem.add hDelayRem) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      set x := τ - βDag (latestInformativePacket βDag τ)
      set y := βDag (latestInformativePacket βDag τ) - αDag (latestInformativePacket βDag τ)
      have hxy : τ - αDag (latestInformativePacket βDag τ) = x + y := by ring
      have hsq : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        nlinarith [sq_nonneg (x - y)]
      rw [hxy, div_le_iff₀ (by positivity)]
      calc (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := hsq
        _ = (x ^ 2 / τ + y ^ 2 / τ) * (2 * τ) := by
            field_simp [hτ.ne']
  have hInit : Tendsto (fun τ : ℝ ↦ c₀ / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hSum := (hMain.add hTail).add hInit
  simp only [add_zero] at hSum
  refine hSum.congr' ?_
  have hRatePos : ∀ᶠ τ : ℝ in atTop, 0 < (latestInformativePacket βDag τ : ℝ) / τ :=
    hRate.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / meanG))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRatePos] with τ hτ hMpos
  have hM_ne : (latestInformativePacket βDag τ : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hMpos
    exact lt_irrefl 0 hMpos
  rw [integral_aoiProcess_zero_to_time αDag h0 hMono hTop hτ.le]
  simp only [c₀, Finset.sum_add_distrib, ← Finset.sum_div]
  field_simp [hτ.ne', hM_ne]

/-! ### Section II-B: Decision Epochs, Cumulative Cost, and Optimization Objectives -/

/-- Timestamp $t^{\langle k \rangle} = \beta_{\ell^{\langle k \rangle}}^\dagger$ of the $k$-th
decision epoch. -/
def decisionTime (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (k : ℕ) : ℝ :=
  βDag (ℓStep k)

/-- Unapplied characterization of `decisionTime`. -/
theorem decisionTime_def (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) :
    decisionTime βDag ℓStep = fun k ↦ βDag (ℓStep k) := by
  rfl

@[simp]
theorem decisionTime_apply (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (k : ℕ) :
    decisionTime βDag ℓStep k = βDag (ℓStep k) := by
  rfl

/-- Decision timestamps $t^{\langle k \rangle}$ are strictly increasing when both
$\beta_\ell^\dagger$ and $\ell^{\langle k \rangle}$ are strictly increasing. -/
theorem strictMono_decisionTime {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (hβ : StrictMono βDag) (hℓ : StrictMono ℓStep) :
    StrictMono (decisionTime βDag ℓStep) := by
  intro i j hij
  rw [decisionTime_apply, decisionTime_apply]
  exact hβ (hℓ hij)

/-- Cumulative AoI $\overline{A}_\tau = \int_0^\tau A_t\,dt$ over $[0, \tau)$. -/
noncomputable def cumulativeAoI (αDag βDag : ℕ → ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t

/-- Unapplied characterization of `cumulativeAoI`. -/
theorem cumulativeAoI_def (αDag βDag : ℕ → ℝ) :
    cumulativeAoI αDag βDag = fun τ ↦ ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t := by
  rfl

@[simp]
theorem cumulativeAoI_apply (αDag βDag : ℕ → ℝ) (τ : ℝ) :
    cumulativeAoI αDag βDag τ = ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t := by
  rfl

/-- Per-decision-epoch AoI integral $\overline{A}^{\langle k \rangle}$, equal to
$\int_0^{t^{\langle 1 \rangle}} A_t\,dt$ for $k = 0$ and
$\int_{t^{\langle k \rangle}}^{t^{\langle k+1 \rangle}} A_t\,dt$ for $k \ge 1$. -/
noncomputable def epochAoI (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (k : ℕ) : ℝ :=
  if k = 0 then ∫ t in (0 : ℝ)..decisionTime βDag ℓStep 1, aoiProcess αDag βDag t
  else ∫ t in decisionTime βDag ℓStep k..decisionTime βDag ℓStep (k + 1), aoiProcess αDag βDag t

/-- Unapplied characterization of `epochAoI`. -/
theorem epochAoI_def (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) :
    epochAoI αDag βDag ℓStep = fun k ↦
      if k = 0 then ∫ t in (0 : ℝ)..decisionTime βDag ℓStep 1, aoiProcess αDag βDag t
      else ∫ t in decisionTime βDag ℓStep k..decisionTime βDag ℓStep (k + 1),
        aoiProcess αDag βDag t := by
  rfl

/-- Pointwise characterization of `epochAoI`. -/
theorem epochAoI_apply (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (k : ℕ) :
    epochAoI αDag βDag ℓStep k =
      if k = 0 then ∫ t in (0 : ℝ)..decisionTime βDag ℓStep 1, aoiProcess αDag βDag t
      else ∫ t in decisionTime βDag ℓStep k..decisionTime βDag ℓStep (k + 1),
        aoiProcess αDag βDag t := by
  rfl

@[simp]
theorem epochAoI_zero (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) :
    epochAoI αDag βDag ℓStep 0 =
      ∫ t in (0 : ℝ)..decisionTime βDag ℓStep 1, aoiProcess αDag βDag t := by
  rfl

@[simp]
theorem epochAoI_succ (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (k : ℕ) :
    epochAoI αDag βDag ℓStep (k + 1) =
      ∫ t in decisionTime βDag ℓStep (k + 1)..decisionTime βDag ℓStep (k + 2),
        aoiProcess αDag βDag t := by
  rfl

/-- Decomposition $\overline{A}_{t^{\langle m \rangle}} = \sum_{k=0}^{m-1}
\overline{A}^{\langle k \rangle}$ for $m \ge 1$ under interval integrability of `aoiProcess`. -/
theorem cumulativeAoI_decisionTime_eq_sum_of_integrable {αDag βDag : ℕ → ℝ}
    (hInt : ∀ u v, IntervalIntegrable (aoiProcess αDag βDag) volume u v)
    (ℓStep : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cumulativeAoI αDag βDag (decisionTime βDag ℓStep m) =
      ∑ k ∈ Finset.range m, epochAoI αDag βDag ℓStep k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.le_add_left 1 n), epochAoI_succ,
      cumulativeAoI_apply, cumulativeAoI_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals (hInt _ _) (hInt _ _)).symm

/-- Decomposition $\overline{A}_{t^{\langle m \rangle}} = \sum_{k=0}^{m-1}
\overline{A}^{\langle k \rangle}$ for $m \ge 1$ whenever $\beta_\ell^\dagger \to \infty$. -/
theorem cumulativeAoI_decisionTime_eq_sum (αDag : ℕ → ℝ) {βDag : ℕ → ℝ}
    (hTop : Tendsto βDag atTop atTop) (ℓStep : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cumulativeAoI αDag βDag (decisionTime βDag ℓStep m) =
      ∑ k ∈ Finset.range m, epochAoI αDag βDag ℓStep k :=
  cumulativeAoI_decisionTime_eq_sum_of_integrable (intervalIntegrable_aoiProcess αDag hTop)
    ℓStep hm

/-- Latest decision-epoch index $K_\tau = \sup\{k \in \mathbb{N} \mid t^{\langle k \rangle} \le
\tau\}$. -/
noncomputable def latestDecisionEpoch (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (τ : ℝ) : ℕ :=
  sSup {k : ℕ | decisionTime βDag ℓStep k ≤ τ}

/-- Unapplied characterization of `latestDecisionEpoch`. -/
theorem latestDecisionEpoch_def (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) :
    latestDecisionEpoch βDag ℓStep = fun τ ↦ sSup {k : ℕ | decisionTime βDag ℓStep k ≤ τ} := by
  rfl

/-- Pointwise characterization of `latestDecisionEpoch`. -/
theorem latestDecisionEpoch_apply (βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (τ : ℝ) :
    latestDecisionEpoch βDag ℓStep τ = sSup {k : ℕ | decisionTime βDag ℓStep k ≤ τ} := by rfl

/-- Nonemptiness of $\{k \mid t^{\langle k \rangle} \le \tau\}$ for $t^{\langle 0 \rangle} \le 0
\le \tau$. -/
theorem nonempty_decisionEpoch_le {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ} {τ : ℝ}
    (h0 : decisionTime βDag ℓStep 0 ≤ 0) (hτ : 0 ≤ τ) :
    {k : ℕ | decisionTime βDag ℓStep k ≤ τ}.Nonempty := nonempty_informative_le h0 hτ

/-- Boundedness above of $\{k \mid t^{\langle k \rangle} \le \tau\}$ when $t^{\langle k \rangle}
\to \infty$. -/
theorem bddAbove_decisionEpoch_le {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) (τ : ℝ) :
    BddAbove {k : ℕ | decisionTime βDag ℓStep k ≤ τ} := bddAbove_informative_le hTop τ

/-- Monotonicity of $K_\tau$ in $\tau$ when $t^{\langle k \rangle} \to \infty$. -/
theorem monotone_latestDecisionEpoch {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) :
    Monotone (latestDecisionEpoch βDag ℓStep) := monotone_latestInformativePacket hTop

/-- Bound $t^{\langle K_\tau \rangle} \le \tau$ for $\tau \ge 0$. -/
theorem latestDecisionEpoch_le_time {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ} {τ : ℝ}
    (h0 : decisionTime βDag ℓStep 0 ≤ 0)
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) (hτ : 0 ≤ τ) :
    decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ) ≤ τ :=
  latestInformativePacket_le_time h0 hTop hτ

/-- Strict bound $\tau < t^{\langle K_\tau + 1 \rangle}$. -/
theorem lt_succ_latestDecisionEpoch {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) (τ : ℝ) :
    τ < decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ + 1) :=
  lt_succ_latestInformativePacket hTop τ

/-- Equivalence $K_\tau = m \iff t^{\langle m \rangle} \le \tau < t^{\langle m+1 \rangle}$ for
$\tau \ge 0$. -/
theorem latestDecisionEpoch_eq_iff {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ} {τ : ℝ} {m : ℕ}
    (h0 : decisionTime βDag ℓStep 0 ≤ 0) (hMono : StrictMono (decisionTime βDag ℓStep))
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) (hτ : 0 ≤ τ) :
    latestDecisionEpoch βDag ℓStep τ = m ↔
      decisionTime βDag ℓStep m ≤ τ ∧ τ < decisionTime βDag ℓStep (m + 1) :=
  latestInformativePacket_eq_iff h0 hMono hTop hτ

/-- On $[t^{\langle k \rangle}, t^{\langle k+1 \rangle})$, $K_\tau = k$. -/
theorem latestDecisionEpoch_eq_of_mem_Ico {βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (hMono : StrictMono (decisionTime βDag ℓStep))
    (hTop : Tendsto (decisionTime βDag ℓStep) atTop atTop) {k : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (decisionTime βDag ℓStep k) (decisionTime βDag ℓStep (k + 1))) :
    latestDecisionEpoch βDag ℓStep τ = k := latestInformativePacket_eq_of_mem_Ico hMono hTop hτ

/-- Verbatim source finite-horizon objective summing over $0 \le k < M_\tau$. -/
noncomputable def sourceRealizedAvgCost (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) (τ : ℝ) : ℝ :=
  (1 / τ) * ∑ k ∈ Finset.range (latestInformativePacket βDag τ),
    (epochAoI αDag βDag ℓStep k +
      (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k))

/-- Unapplied characterization of `sourceRealizedAvgCost`. -/
theorem sourceRealizedAvgCost_def (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) :
    sourceRealizedAvgCost αDag βDag ℓStep κ lamStep = fun τ ↦
      (1 / τ) * ∑ k ∈ Finset.range (latestInformativePacket βDag τ),
        (epochAoI αDag βDag ℓStep k +
          (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k)) := by rfl

@[simp]
theorem sourceRealizedAvgCost_apply (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) (τ : ℝ) :
    sourceRealizedAvgCost αDag βDag ℓStep κ lamStep τ =
      (1 / τ) * ∑ k ∈ Finset.range (latestInformativePacket βDag τ),
        (epochAoI αDag βDag ℓStep k +
          (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k)) := by rfl

/-- Verbatim source long-run average cost $\limsup_{\tau \to \infty}$ of `sourceRealizedAvgCost`
in `EReal`. -/
noncomputable def sourceLongRunObjective (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) : EReal :=
  Filter.limsup (fun τ : ℝ ↦ (sourceRealizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop

/-- Unapplied characterization of `sourceLongRunObjective`. -/
theorem sourceLongRunObjective_def :
    sourceLongRunObjective = fun αDag βDag ℓStep κ lamStep ↦
      Filter.limsup (fun τ : ℝ ↦
        (sourceRealizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop := by rfl

@[simp]
theorem sourceLongRunObjective_apply (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) :
    sourceLongRunObjective αDag βDag ℓStep κ lamStep =
      Filter.limsup (fun τ : ℝ ↦
        (sourceRealizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop := by rfl

/-- Realized finite-horizon average cost
$\widehat{Q}_\tau = \frac{1}{\tau}\sum_{k=0}^{K_\tau - 1} \{\overline{A}^{\langle k \rangle} +
(t^{\langle k+1 \rangle} - t^{\langle k \rangle})\,\kappa(\lambda^{\langle k \rangle})\}$. -/
noncomputable def realizedAvgCost (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) (τ : ℝ) : ℝ :=
  (1 / τ) * ∑ k ∈ Finset.range (latestDecisionEpoch βDag ℓStep τ),
    (epochAoI αDag βDag ℓStep k +
      (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k))

/-- Unapplied characterization of `realizedAvgCost`. -/
theorem realizedAvgCost_def (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ) (lamStep : ℕ → ℝ) :
    realizedAvgCost αDag βDag ℓStep κ lamStep = fun τ ↦
      (1 / τ) * ∑ k ∈ Finset.range (latestDecisionEpoch βDag ℓStep τ),
        (epochAoI αDag βDag ℓStep k +
          (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k)) := by rfl

@[simp]
theorem realizedAvgCost_apply (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) (τ : ℝ) :
    realizedAvgCost αDag βDag ℓStep κ lamStep τ =
      (1 / τ) * ∑ k ∈ Finset.range (latestDecisionEpoch βDag ℓStep τ),
        (epochAoI αDag βDag ℓStep k +
          (decisionTime βDag ℓStep (k + 1) - decisionTime βDag ℓStep k) * κ (lamStep k)) := by rfl

/-- Long-run average cost $Q = \limsup_{\tau \to \infty} \widehat{Q}_\tau$ valued in the
complete lattice `EReal`. -/
noncomputable def longRunObjective (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) : EReal :=
  Filter.limsup (fun τ : ℝ ↦ (realizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop

/-- Unapplied characterization of `longRunObjective`. -/
theorem longRunObjective_def :
    longRunObjective = fun αDag βDag ℓStep κ lamStep ↦
      Filter.limsup (fun τ : ℝ ↦
        (realizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop := by rfl

@[simp]
theorem longRunObjective_apply (αDag βDag : ℕ → ℝ) (ℓStep : ℕ → ℕ) (κ : ℝ → ℝ)
    (lamStep : ℕ → ℝ) :
    longRunObjective αDag βDag ℓStep κ lamStep =
      Filter.limsup (fun τ : ℝ ↦
        (realizedAvgCost αDag βDag ℓStep κ lamStep τ : EReal)) atTop := by rfl

/-- Whenever the realized average cost $\widehat{Q}_\tau$ converges in $\mathbb{R}$ to $q$, the
long-run objective $Q$ equals $(q : \mathrm{EReal})$. -/
theorem longRunObjective_eq_of_tendsto {αDag βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ} {κ : ℝ → ℝ}
    {lamStep : ℕ → ℝ} {q : ℝ}
    (hq : Tendsto (realizedAvgCost αDag βDag ℓStep κ lamStep) atTop (𝓝 q)) :
    longRunObjective αDag βDag ℓStep κ lamStep = (q : EReal) := by
  rw [longRunObjective_apply]
  exact (EReal.tendsto_coe.mpr hq).limsup_eq

/-- Sharp repair bridge: with $\kappa \equiv 0$, if the normalized residual AoI over
$[t^{\langle K_\tau \rangle}, \tau]$ vanishes as $\tau \to \infty$, then `realizedAvgCost`
and $\frac{1}{\tau}\int_0^\tau A_t\,dt$ have difference tending to $0$. -/
theorem tendsto_realizedAvgCost_sub_timeAvg_zero {αDag βDag : ℕ → ℝ} {ℓStep : ℕ → ℕ}
    (_h0 : βDag 0 ≤ 0) (_hβ : StrictMono βDag) (hTop : Tendsto βDag atTop atTop)
    (_hℓ0 : ℓStep 0 = 0) (hℓ : StrictMono ℓStep) (lamStep : ℕ → ℝ)
    (hTail : Tendsto (fun τ : ℝ ↦
        (∫ t in decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ)..τ,
          aoiProcess αDag βDag t) / τ) atTop (𝓝 0)) :
    Tendsto (fun τ : ℝ ↦
        realizedAvgCost αDag βDag ℓStep (fun _ ↦ 0) lamStep τ -
          (1 / τ) * ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t) atTop (𝓝 0) := by
  refine (by simpa [neg_div] using hTail.neg : Tendsto (fun τ : ℝ ↦
      -(∫ t in decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ)..τ,
        aoiProcess αDag βDag t) / τ) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (decisionTime βDag ℓStep 1))] with τ hτ
  have hK1 : 1 ≤ latestDecisionEpoch βDag ℓStep τ := by
    rw [latestDecisionEpoch_apply]
    exact le_csSup (bddAbove_decisionEpoch_le (hTop.comp hℓ.tendsto_atTop) τ)
      ((le_max_right _ _).trans hτ)
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_aoiProcess αDag hTop 0
      (decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ)))
    (intervalIntegrable_aoiProcess αDag hTop
      (decisionTime βDag ℓStep (latestDecisionEpoch βDag ℓStep τ)) τ)
  rw [realizedAvgCost_apply]; simp only [mul_zero, add_zero]
  rw [← cumulativeAoI_decisionTime_eq_sum αDag hTop ℓStep hK1, cumulativeAoI_apply, ← hSplit]
  field_simp [(by linarith [(le_max_left _ _).trans hτ] : τ ≠ 0)]; ring

/-- Case-1 counterexample: for $\alpha_\ell^\dagger = \beta_\ell^\dagger = \ell$,
$\ell^{\langle k \rangle} = k^2$, $\kappa \equiv 0$, `sourceRealizedAvgCost` diverges to $+\infty$
(`sourceLongRunObjective = ⊤`) while time-average AoI and `realizedAvgCost` converge to $1/2$. -/
theorem sourceRealizedAvgCost_diverges_counterexample :
    Tendsto (fun τ : ℝ ↦ (1 / τ) * ∫ t in (0 : ℝ)..τ,
        aoiProcess (fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ : ℕ ↦ (ℓ : ℝ)) t) atTop (𝓝 (1 / 2)) ∧
    Tendsto (sourceRealizedAvgCost (fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ : ℕ ↦ (ℓ : ℝ))
        (fun k : ℕ ↦ k ^ 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) atTop atTop ∧
    sourceLongRunObjective (fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ : ℕ ↦ (ℓ : ℝ))
        (fun k : ℕ ↦ k ^ 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) = (⊤ : EReal) ∧
    Tendsto (realizedAvgCost (fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ : ℕ ↦ (ℓ : ℝ))
        (fun k : ℕ ↦ k ^ 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))) atTop (𝓝 (1 / 2)) ∧
    longRunObjective (fun ℓ : ℕ ↦ (ℓ : ℝ)) (fun ℓ : ℕ ↦ (ℓ : ℝ))
        (fun k : ℕ ↦ k ^ 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) = ((1 / 2 : ℝ) : EReal) := by
  let idR : ℕ → ℝ := fun ℓ ↦ (ℓ : ℝ)
  let ℓStep : ℕ → ℕ := fun k ↦ k ^ 2
  let κ : ℝ → ℝ := fun _ ↦ 0
  let lamStep : ℕ → ℝ := fun _ ↦ 1
  have h0 : idR 0 ≤ 0 := by norm_num [idR]
  have hMono : StrictMono idR := Nat.strictMono_cast
  have hTop : Tendsto idR atTop atTop := tendsto_natCast_atTop_atTop
  have hℓMono : StrictMono ℓStep := fun _ _ hij ↦ Nat.pow_lt_pow_left hij (by norm_num)
  have hT0 : decisionTime idR ℓStep 0 ≤ 0 := by norm_num [decisionTime, idR, ℓStep]
  have hTTop : Tendsto (decisionTime idR ℓStep) atTop atTop := hTop.comp hℓMono.tendsto_atTop
  have hSumIcc : ∀ M : ℕ, (∑ ℓ ∈ Finset.Icc 1 M, ((idR ℓ - idR (ℓ - 1)) * (idR ℓ - idR ℓ) +
      (idR ℓ - idR (ℓ - 1)) ^ 2 / 2)) = (M : ℝ) / 2 := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [finset_Icc_one_succ, Finset.sum_insert (by simp), ih]
      simp only [idR, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hIntM : ∀ M : ℕ, ∫ t in (0 : ℝ)..(M : ℝ), aoiProcess idR idR t = (M : ℝ) / 2 := by
    intro M; have h := integral_aoiProcess_zero_to_pkt idR hMono hTop M
    rw [show idR 0 = 0 from by simp [idR], show idR M = (M : ℝ) from rfl, hSumIcc M] at h
    linarith
  have hCostEq : ∀ {τ : ℝ} {m : ℕ}, 1 ≤ m → (1 / τ) * ∑ k ∈ Finset.range m,
      (epochAoI idR idR ℓStep k + (decisionTime idR ℓStep (k + 1) -
        decisionTime idR ℓStep k) * κ (lamStep k)) = (m : ℝ) ^ 2 / (2 * τ) := by
    intro τ m hm; simp only [κ, mul_zero, add_zero]
    rw [← cumulativeAoI_decisionTime_eq_sum idR hTop ℓStep hm, cumulativeAoI_apply,
      show decisionTime idR ℓStep m = ((m ^ 2 : ℕ) : ℝ) by simp [decisionTime, idR, ℓStep],
      hIntM]; push_cast; ring
  have hM_eq : ∀ {τ : ℝ}, 0 ≤ τ → latestInformativePacket idR τ = ⌊τ⌋₊ := fun {τ} hτ ↦
    (latestInformativePacket_eq_iff h0 hMono hTop hτ).mpr
      ⟨Nat.floor_le hτ, by simpa [idR] using Nat.lt_floor_add_one τ⟩
  have hIntB : ∀ {τ : ℝ}, 0 ≤ τ → (τ - 1) / 2 ≤ ∫ t in (0 : ℝ)..τ, aoiProcess idR idR t ∧
      ∫ t in (0 : ℝ)..τ, aoiProcess idR idR t ≤ τ / 2 := by
    intro τ hτ; have h := integral_aoiProcess_zero_to_time idR h0 hMono hTop hτ
    rw [hM_eq hτ, hSumIcc ⌊τ⌋₊, show idR 0 = 0 from by simp [idR],
      show idR ⌊τ⌋₊ = (⌊τ⌋₊ : ℝ) from rfl] at h
    simp only [intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_self, add_zero] at h
    have hf0 : 0 ≤ τ - (⌊τ⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hτ)
    have hf1 : τ - (⌊τ⌋₊ : ℝ) ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one τ)).le
    have hsq : (τ - (⌊τ⌋₊ : ℝ)) ^ 2 ≤ τ - (⌊τ⌋₊ : ℝ) := by
      rw [sq]; exact mul_le_of_le_one_right hf0 hf1
    exact ⟨by linarith [sq_nonneg (τ - (⌊τ⌋₊ : ℝ))], by linarith⟩
  have ha : Tendsto (fun τ : ℝ ↦ (1 / τ) * ∫ t in (0 : ℝ)..τ, aoiProcess idR idR t)
      atTop (𝓝 (1 / 2)) := by
    have hLo : Tendsto (fun τ : ℝ ↦ 1 / 2 - 1 / (2 * τ)) atTop (𝓝 (1 / 2)) := by
      simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith : 0 < τ)]
      linarith [(hIntB (by linarith)).1, show (1 / 2 - 1 / (2 * τ)) * τ = (τ - 1) / 2 by field_simp]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : 0 < τ)]; linarith [(hIntB (by linarith)).2]
  have hb : Tendsto (sourceRealizedAvgCost idR idR ℓStep κ lamStep) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with τ hτ
    have hM1 : 1 ≤ latestInformativePacket idR τ := by
      rw [hM_eq (by linarith)]; exact Nat.le_floor (by norm_num; linarith)
    rw [sourceRealizedAvgCost_apply, hCostEq hM1, hM_eq (by linarith), le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.lt_floor_add_one τ] : τ / 2 ≤ (⌊τ⌋₊ : ℝ)) 2,
      show (id τ / 8) * (2 * τ) = (τ / 2) ^ 2 by dsimp; ring]
  have hc : sourceLongRunObjective idR idR ℓStep κ lamStep = (⊤ : EReal) := by
    rw [sourceLongRunObjective_apply]; exact (EReal.tendsto_coe_nhds_top_iff.mpr hb).limsup_eq
  have hd : Tendsto (realizedAvgCost idR idR ℓStep κ lamStep) atTop (𝓝 (1 / 2)) := by
    have hK_ge : ∀ {N : ℕ} {τ : ℝ}, ((N ^ 2 : ℕ) : ℝ) ≤ τ →
      N ≤ latestDecisionEpoch idR ℓStep τ := by
      intro N τ hτ
      rw [latestDecisionEpoch_apply]
      exact le_csSup (bddAbove_decisionEpoch_le hTTop _)
        (by simpa [decisionTime, idR, ℓStep] using hτ)
    have hK_top : Tendsto (fun τ : ℝ ↦ (latestDecisionEpoch idR ℓStep τ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨((N ^ 2 : ℕ) : ℝ), fun _ hτ ↦ hK_ge hτ⟩)
    have hK_le : ∀ {τ : ℝ}, 1 ≤ τ → (latestDecisionEpoch idR ℓStep τ : ℝ) ^ 2 ≤ τ := fun hτ ↦ by
      simpa [decisionTime, idR, ℓStep] using latestDecisionEpoch_le_time hT0 hTTop (by linarith)
    have hLo : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) - 3 / (2 * (latestDecisionEpoch idR ℓStep τ : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop
          (hK_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hτ0 : 0 < τ := by linarith
      set K := latestDecisionEpoch idR ℓStep τ
      have hK1 : 1 ≤ K := hK_ge (N := 1) (by simpa using hτ)
      have hK_lt : τ < ((K : ℝ) + 1) ^ 2 := by
        simpa [decisionTime, idR, ℓStep] using lt_succ_latestDecisionEpoch hTTop τ
      have hSub : τ - (K : ℝ) ^ 2 ≤ 3 * (K : ℝ) := by
        have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith [show ((K : ℝ) + 1) ^ 2 = (K : ℝ) ^ 2 + 2 * (K : ℝ) + 1 by ring]
      have hDiv : (τ - (K : ℝ) ^ 2) / (2 * τ) ≤ (3 * (K : ℝ)) / (2 * (K : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right hSub (by positivity))
          (mul_le_mul_of_nonneg_left
            (show 2 * (K : ℝ) ^ 2 ≤ 2 * τ from by linarith [hK_le hτ]) (by positivity))
      rw [realizedAvgCost_apply, hCostEq hK1]
      linarith [show (1 / 2 : ℝ) - (K : ℝ) ^ 2 / (2 * τ) = (τ - (K : ℝ) ^ 2) / (2 * τ) by
        field_simp, show (3 * (K : ℝ)) / (2 * (K : ℝ) ^ 2) = 3 / (2 * (K : ℝ)) by field_simp]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hτ0 : 0 < τ := by linarith
      rw [realizedAvgCost_apply, hCostEq (hK_ge (N := 1) (by simpa using hτ)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hK_le hτ) (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨ha, hb, hc, hd, longRunObjective_eq_of_tendsto hd⟩

/-- Stationary long-run objective $\mathbb{E}_\lambda[A] + \kappa(\lambda)$ under fixed
generation rate parameter $\lambda$. -/
def stationaryObjective (meanAoI κ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  meanAoI lam + κ lam

/-- Unapplied characterization of `stationaryObjective`. -/
theorem stationaryObjective_def (meanAoI κ : ℝ → ℝ) :
    stationaryObjective meanAoI κ = fun lam ↦ meanAoI lam + κ lam := by
  rfl

@[simp]
theorem stationaryObjective_apply (meanAoI κ : ℝ → ℝ) (lam : ℝ) :
    stationaryObjective meanAoI κ lam = meanAoI lam + κ lam := by
  rfl

/-- Structural representation of the derivative of the stationary objective:
$(\mathbb{E}_\lambda[A] + \kappa(\lambda))' = g(\lambda; \theta_\lambda) + \kappa'(\lambda)$. -/
theorem hasDerivWithinAt_stationaryObjective {ΘType : Type*} {meanAoI κ κ' : ℝ → ℝ}
    {g : ℝ → ΘType → ℝ} {θ : ℝ → ΘType} {L : Set ℝ} {lam : ℝ}
    (hAoI : HasDerivWithinAt meanAoI (g lam (θ lam)) L lam)
    (hκ : HasDerivWithinAt κ (κ' lam) L lam) :
    HasDerivWithinAt (stationaryObjective meanAoI κ) (g lam (θ lam) + κ' lam) L lam := by
  rw [stationaryObjective_def]
  exact hAoI.add hκ

/-! ### Section III: Allowable Control Interval and Regularity Assumptions -/

/-- Closed allowable interval $\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$ for the generation
rate parameter $\lambda$. -/
def allowableInterval (lamMin lamMax : ℝ) : Set ℝ :=
  Set.Icc lamMin lamMax

/-- Unapplied characterization of `allowableInterval`. -/
theorem allowableInterval_def :
    allowableInterval = fun lamMin lamMax ↦ Set.Icc lamMin lamMax := by
  rfl

/-- Equality of `allowableInterval` with `Set.Icc`. -/
theorem allowableInterval_eq_Icc (lamMin lamMax : ℝ) :
    allowableInterval lamMin lamMax = Set.Icc lamMin lamMax := by
  rfl

@[simp]
theorem mem_allowableInterval_iff {lamMin lamMax lam : ℝ} :
    lam ∈ allowableInterval lamMin lamMax ↔ lamMin ≤ lam ∧ lam ≤ lamMax := by
  rw [allowableInterval_eq_Icc, Set.mem_Icc]

/-- The allowable interval is nonempty whenever $\lambda_{\min} \le \lambda_{\max}$. -/
theorem nonempty_allowableInterval {lamMin lamMax : ℝ} (h : lamMin ≤ lamMax) :
    (allowableInterval lamMin lamMax).Nonempty := by
  rw [allowableInterval_eq_Icc]
  exact Set.nonempty_Icc.mpr h

/-- The allowable interval is compact in $\mathbb{R}$. -/
theorem isCompact_allowableInterval (lamMin lamMax : ℝ) :
    IsCompact (allowableInterval lamMin lamMax) := by
  rw [allowableInterval_eq_Icc]
  exact isCompact_Icc

/-- The allowable interval is convex over $\mathbb{R}$. -/
theorem convex_allowableInterval (lamMin lamMax : ℝ) :
    Convex ℝ (allowableInterval lamMin lamMax) := by
  rw [allowableInterval_eq_Icc]
  exact convex_Icc lamMin lamMax

/-- When $\lambda_{\min} < \lambda_{\max}$, derivatives within `allowableInterval` are unique. -/
theorem uniqueDiffOn_allowableInterval {lamMin lamMax : ℝ} (h : lamMin < lamMax) :
    UniqueDiffOn ℝ (allowableInterval lamMin lamMax) := by
  rw [allowableInterval_eq_Icc]
  exact uniqueDiffOn_Icc h

/-- Standing model conditions and regularity assumptions for structure-aware online AoI
optimization over $\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$ with $d$-dimensional unknown
parameter vector $\theta_\lambda \in \Theta \subseteq \mathbb{R}^d$. -/
structure RegularityAssumptions (d : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (lamMin lamMax : ℝ) (meanAoI κ κ' : ℝ → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (lamStar : ℝ)
    (ℱ : Filtration ℕ mΩ) (lamStep : ℕ → Ω → ℝ)
    (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (nStep : ℕ → ℕ) : Prop where
  /-- Strict positivity $0 < \lambda_{\min}$ of the lower generation-rate bound. -/
  hlam_pos : 0 < lamMin
  /-- Non-degeneracy $\lambda_{\min} < \lambda_{\max}$ of the allowable interval $\mathcal{L}$. -/
  hlam_lt : lamMin < lamMax
  /-- Monotonicity (non-decreasing property) of the generation cost $\kappa$ on $\mathcal{L}$. -/
  hκ_mono : MonotoneOn κ (allowableInterval lamMin lamMax)
  /-- Convexity of the generation cost $\kappa$ on $\mathcal{L}$. -/
  hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ
  /-- Differentiability of $\kappa$ with derivative $\kappa'$ on $\mathcal{L}$. -/
  hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
    HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam
  /-- Continuous differentiability ($C^1$) of the stationary mean AoI on $\mathcal{L}$. -/
  hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax)
  /-- Membership of the true system parameter vector $\theta_\lambda$ in $\Theta$ for
  $\lambda \in \mathcal{L}$. -/
  hθ_mem : ∀ lam ∈ allowableInterval lamMin lamMax, θ lam ∈ Θ
  /-- Structural representation $g(\lambda; \theta_\lambda)$ of the stationary mean AoI
  derivative on $\mathcal{L}$. -/
  hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
    HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam
  /-- Feasibility $\lambda_* \in \mathcal{L}$ of the stationary point $\lambda_*$. -/
  hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax
  /-- Zero-gradient condition $g(\lambda_*; \theta_{\lambda_*}) + \kappa'(\lambda_*) = 0$. -/
  hlamStar_zero : g lamStar (θ lamStar) + κ' lamStar = 0
  /-- Uniqueness in $\mathcal{L}$ of the zero-gradient solution
  $g(\lambda; \theta_\lambda) + \kappa'(\lambda) = 0$. -/
  hlamStar_unique : ∀ lam ∈ allowableInterval lamMin lamMax,
    g lam (θ lam) + κ' lam = 0 → lam = lamStar
  /-- Borel measurability of the structural gradient map $(\lambda, \theta) \mapsto
  g(\lambda; \theta)$ on $\mathcal{L} \times \Theta$ so that
  $\omega \mapsto g(\lambda^{\langle k \rangle}(\omega);
  \hat{\theta}^{\langle k \rangle}(\omega))$ is $\mathcal{F}_{k+1}$-strongly measurable. -/
  hg_meas : Measurable ((allowableInterval lamMin lamMax ×ˢ Θ).domRestrict (Function.uncurry g))
  /-- Uniform Lipschitz continuity of $\theta \mapsto g(\lambda; \theta)$ on $\Theta$ across
  $\lambda \in \mathcal{L}$. -/
  hLips : ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
    |g lam θ₁ - g lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖
  /-- Predictability / $\mathcal{F}_k$-strong measurability of the $k$-th iterate
  $\lambda^{\langle k \rangle}$. -/
  hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k)
  /-- Feasibility $\lambda^{\langle k \rangle}(\omega) \in \mathcal{L}$ of all iterates. -/
  hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax
  /-- $\mathcal{F}_{k+1}$-strong measurability of the $k$-th estimator
  $\hat{\theta}^{\langle k \rangle}$. -/
  hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k)
  /-- Membership $\hat{\theta}^{\langle k \rangle}(\omega) \in \Theta$ of all estimates. -/
  hθHat_mem : ∀ k ω, θHat k ω ∈ Θ
  /-- Positivity $n^{\langle k \rangle} > 0$ of the sample size in each decision epoch. -/
  hnStep_pos : ∀ k, 0 < nStep k
  /-- Integrability of the squared estimation error $\|\theta_{\lambda^{\langle k \rangle}} -
  \hat{\theta}^{\langle k \rangle}\|^2$, guarding Mathlib's totalized conditional expectation. -/
  hMSE_int : ∀ k, Integrable (fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) P
  /-- Uniform $O(1 / n^{\langle k \rangle})$ conditional mean-squared error bound given
  $\mathcal{F}_k$. -/
  hMSE : ∃ C₂ > 0, ∀ k,
    P[fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C₂ / (nStep k : ℝ)

/-- Under `RegularityAssumptions`, the structural AoI gradient
$\lambda \mapsto g(\lambda; \theta_\lambda)$ is continuous on
$\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$. -/
theorem RegularityAssumptions.continuousOn_aoigrad {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {lamMin lamMax : ℝ} {meanAoI κ κ' : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {lamStar : ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ}
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {nStep : ℕ → ℕ}
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep) :
    ContinuousOn (fun lam ↦ g lam (θ lam)) (allowableInterval lamMin lamMax) := by
  have hU : UniqueDiffOn ℝ (allowableInterval lamMin lamMax) :=
    uniqueDiffOn_allowableInterval h.hlam_lt
  have hCont : ContinuousOn (derivWithin meanAoI (allowableInterval lamMin lamMax))
      (allowableInterval lamMin lamMax) :=
    h.hAoI_contDiff.continuousOn_derivWithin hU le_rfl
  exact hCont.congr fun lam hlam ↦ ((h.hAoI_grad lam hlam).derivWithin (hU lam hlam)).symm

/-- Under `RegularityAssumptions`, the stationary objective
$\mathbb{E}_\lambda[A] + \kappa(\lambda)$ has derivative
$g(\lambda; \theta_\lambda) + \kappa'(\lambda)$ within $\mathcal{L}$ at every
$\lambda \in \mathcal{L}$. -/
theorem RegularityAssumptions.hasDerivWithinAt_stationaryObjective {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {lamMin lamMax : ℝ} {meanAoI κ κ' : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {lamStar : ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ}
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {nStep : ℕ → ℕ}
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    {lam : ℝ} (hlam : lam ∈ allowableInterval lamMin lamMax) :
    HasDerivWithinAt (stationaryObjective meanAoI κ) (g lam (θ lam) + κ' lam)
      (allowableInterval lamMin lamMax) lam :=
  Papers.arxiv_2610_13142.hasDerivWithinAt_stationaryObjective
    (h.hAoI_grad lam hlam) (h.hκ_deriv lam hlam)

/-- When the stationary mean AoI is convex on $\mathcal{L}$, the unique stationary point
$\lambda_*$ is the strict global minimizer of $\mathbb{E}_\lambda[A] + \kappa(\lambda)$ on
$\mathcal{L}$. -/
theorem RegularityAssumptions.strictMinOn_stationaryObjective_of_convexOn {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {lamMin lamMax : ℝ} {meanAoI κ κ' : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {lamStar : ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ}
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {nStep : ℕ → ℕ}
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (hConv : ConvexOn ℝ (allowableInterval lamMin lamMax) meanAoI) {lam : ℝ}
    (hlam : lam ∈ allowableInterval lamMin lamMax) (hne : lam ≠ lamStar) :
    stationaryObjective meanAoI κ lamStar < stationaryObjective meanAoI κ lam := by
  let L := allowableInterval lamMin lamMax
  let F := stationaryObjective meanAoI κ
  have hConvF : ConvexOn ℝ L F := by
    dsimp only [F]
    rw [stationaryObjective_def]
    exact hConv.add h.hκ_conv
  let m : ℝ := (lamStar + lam) / 2
  have hm_mem : m ∈ L := by
    rw [mem_allowableInterval_iff] at hlam ⊢
    have hStar := mem_allowableInterval_iff.mp h.hlamStar_mem
    dsimp only [m]
    exact ⟨by linarith, by linarith⟩
  have hm_ne : m ≠ lamStar := by
    intro heq
    apply hne
    linarith [show (lamStar + lam) / 2 = lamStar from heq]
  have hFm_ne : g m (θ m) + κ' m ≠ 0 := fun hz ↦ hm_ne (h.hlamStar_unique m hm_mem hz)
  have hDerivStar : HasDerivWithinAt F 0 L lamStar := by
    simpa only [h.hlamStar_zero] using h.hasDerivWithinAt_stationaryObjective h.hlamStar_mem
  have hDerivM : HasDerivWithinAt F (g m (θ m) + κ' m) L m :=
    h.hasDerivWithinAt_stationaryObjective hm_mem
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm_lt1 : lam < m := by dsimp [m]; linarith
    have hm_lt2 : m < lamStar := by dsimp [m]; linarith
    have h1 := hConvF.le_slope_of_hasDerivWithinAt hm_mem h.hlamStar_mem hm_lt2 hDerivM
    have h2 := hConvF.slope_le_of_hasDerivWithinAt hm_mem h.hlamStar_mem hm_lt2 hDerivStar
    have hFm_neg : g m (θ m) + κ' m < 0 := lt_of_le_of_ne (h1.trans h2) hFm_ne
    have h3 := hConvF.slope_le_of_hasDerivWithinAt hlam hm_mem hm_lt1 hDerivM
    rw [slope_def_field] at h2 h3
    have hle1 : F lamStar ≤ F m := by
      have := (div_nonpos_iff.mp h2).resolve_left (not_and_of_not_right _ (by linarith))
      linarith
    have hlt2 : F m < F lam := by
      have hneg : (F m - F lam) / (m - lam) < 0 := lt_of_le_of_lt h3 hFm_neg
      have hnum : F m - F lam < 0 := by
        nlinarith [div_lt_iff₀ (show 0 < m - lam by linarith) |>.mp hneg]
      linarith
    exact lt_of_le_of_lt hle1 hlt2
  · have hm_gt1 : lamStar < m := by dsimp [m]; linarith
    have hm_gt2 : m < lam := by dsimp [m]; linarith
    have h1 := hConvF.le_slope_of_hasDerivWithinAt h.hlamStar_mem hm_mem hm_gt1 hDerivStar
    have h2 := hConvF.slope_le_of_hasDerivWithinAt h.hlamStar_mem hm_mem hm_gt1 hDerivM
    have hFm_pos : 0 < g m (θ m) + κ' m := lt_of_le_of_ne (h1.trans h2) hFm_ne.symm
    have h3 := hConvF.le_slope_of_hasDerivWithinAt hm_mem hlam hm_gt2 hDerivM
    rw [slope_def_field] at h1 h3
    have hle1 : F lamStar ≤ F m := by
      have hnonneg : 0 ≤ F m - F lamStar :=
        (le_div_iff₀ (show 0 < m - lamStar by linarith)).mp h1 |>.trans_eq' (by ring)
      linarith
    have hlt2 : F m < F lam := by
      have hpos : 0 < (F lam - F m) / (lam - m) := lt_of_lt_of_le hFm_pos h3
      have hnum : 0 < F lam - F m :=
        (div_pos_iff.mp hpos).resolve_right (not_and_of_not_right _ (by linarith)) |>.1
      linarith
    exact lt_of_le_of_lt hle1 hlt2

/-- When the stationary mean AoI is convex on $\mathcal{L}$, $\lambda_*$ minimizes the
stationary objective $\mathbb{E}_\lambda[A] + \kappa(\lambda)$ over $\mathcal{L}$. -/
theorem RegularityAssumptions.isMinOn_stationaryObjective_of_convexOn {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {lamMin lamMax : ℝ} {meanAoI κ κ' : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {lamStar : ℝ}
    {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ}
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {nStep : ℕ → ℕ}
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (hConv : ConvexOn ℝ (allowableInterval lamMin lamMax) meanAoI) :
    IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar := by
  intro lam hlam
  by_cases hne : lam = lamStar
  · subst hne; exact le_rfl
  · exact (h.strictMinOn_stationaryObjective_of_convexOn hConv hlam hne).le

/-- Non-vacuity witness: `RegularityAssumptions` holds jointly on the non-degenerate interval
$\mathcal{L} = [1/2, 2]$ for the strictly convex AoI curve
$\mathbb{E}_\lambda[A] = (\lambda - 3/2)^2 + 1$ with linear rate cost $\kappa(\lambda) = \lambda$,
parameter map $\theta_\lambda = (2\lambda - 3)$ in
$\Theta = \{v \in \mathbb{R}^1 \mid \|v\| \le 2\}$, structural gradient
$g(\lambda; \theta) = \theta_0$, and unique interior optimizer $\lambda_* = 1$. -/
theorem exists_regularityAssumptions_witness :
    ∃ (meanAoI κ κ' : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (θ : ℝ → EuclideanSpace ℝ (Fin 1))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (lamStep : ℕ → Unit → ℝ)
      (θHat : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (nStep : ℕ → ℕ),
      RegularityAssumptions 1 (Measure.dirac ()) (1 / 2) 2 meanAoI κ κ' g Θ θ 1
        ℱ lamStep θHat nStep := by
  let meanAoI : ℝ → ℝ := fun lam ↦ (lam - 3 / 2) * (lam - 3 / 2) + 1
  let θ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun lam ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * lam - 3)
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {v | ‖v‖ ≤ 2}
  let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ v 0
  refine ⟨meanAoI, id, fun _ ↦ 1, g, Θ, θ, ⊤,
    fun _ _ ↦ 1, fun _ _ ↦ θ 1, fun k ↦ k + 1, ?_⟩
  have hNorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
    intro v
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  refine
    { hlam_pos := by norm_num
      hlam_lt := by norm_num
      hκ_mono := monotone_id.monotoneOn _
      hκ_conv := convexOn_id (convex_allowableInterval _ _)
      hκ_deriv := fun lam _ ↦ hasDerivWithinAt_id lam _
      hAoI_contDiff := by
        have hsub : ContDiff ℝ 1 (fun lam : ℝ ↦ lam - 3 / 2) :=
          contDiff_id.sub contDiff_const
        exact ((hsub.mul hsub).add contDiff_const).contDiffOn
      hθ_mem := by
        intro lam hlam
        obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
        change ‖θ lam‖ ≤ 2
        rw [hNorm1]
        simp only [θ, abs_le]
        exact ⟨by linarith, by linarith⟩
      hAoI_grad := by
        intro lam _
        have hsub : HasDerivAt (fun x : ℝ ↦ x - 3 / 2) 1 lam :=
          (hasDerivAt_id lam).sub_const (3 / 2)
        have hd := ((hsub.mul hsub).add_const 1).hasDerivWithinAt
          (s := allowableInterval (1 / 2) 2)
        refine hd.congr_deriv ?_
        simp only [g, θ]
        ring
      hlamStar_mem := by simp [mem_allowableInterval_iff]; norm_num
      hlamStar_zero := by simp [g, θ]; norm_num
      hlamStar_unique := by
        intro lam _ hz
        simp only [g, θ] at hz
        linarith
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          continuous_snd).continuousOn)).measurable
      hLips := ⟨1, zero_lt_one, by
        intro _ _ θ₁ _ θ₂ _
        rw [one_mul, hNorm1 (θ₁ - θ₂)]
        simp [g]⟩
      hlamStep_meas := fun _ ↦ stronglyMeasurable_const
      hlamStep_mem := fun _ _ ↦ by simp [mem_allowableInterval_iff]; norm_num
      hθHat_meas := fun _ ↦ stronglyMeasurable_const
      hθHat_mem := fun _ _ ↦ by
        change ‖θ 1‖ ≤ 2
        rw [hNorm1]
        simp only [θ]
        norm_num
      hnStep_pos := fun k ↦ Nat.succ_pos k
      hMSE_int := fun _ ↦ integrable_const _
      hMSE := ⟨1, zero_lt_one, fun k ↦ by
        have hzero : (fun ω : Unit ↦ ‖θ 1 - θ 1‖ ^ 2) = 0 := by ext; simp
        simp only [hzero, condExp_zero]
        exact Eventually.of_forall fun _ ↦ by positivity⟩ }

end Papers.arxiv_2610_13142
