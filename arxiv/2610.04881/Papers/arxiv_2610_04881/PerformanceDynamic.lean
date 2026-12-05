module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
   "Energy-performance tradeoffs in server farms with batch services and setup times",
   arXiv:2610.04881, https://arxiv.org/abs/2610.04881, DOI:
   https://doi.org/10.1016/j.peva.2025.102468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
"Energy-performance tradeoffs in server farms with batch services and setup times",
arXiv:2610.04881 (v1), https://arxiv.org/abs/2610.04881 (DOI: 10.1016/j.peva.2025.102468).
Original paper copyright (c) 2026 Thu Le-Anh, Tuan Phung-Duc, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_04881/README.md.
-/

public import Papers.arxiv_2610_04881.PerformanceSetBatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Performance Measures for `M/M/c/SET--BATCH/Dynamic`

This module formalizes the steady-state performance measures and energy-performance tradeoff
metrics from Section 5.3 of Le-Anh and Phung-Duc (`arXiv:2610.04881v1`) for the dynamic
batch-service queueing model `M/M/c/SET--BATCH/Dynamic`, together with a non-degenerate
intended-domain multi-server witness, under standard Lean axioms:

1. **Section 5.3 (`M/M/c/SET--BATCH/Dynamic`)**: mean busy servers `E[B]`, mean setup servers
   `E[S]`, mean OFF-to-ON switching rate `E[Sr]`, mean queue length `E[L]`, mean response time
   `E[W] = E[L] / lam + 1 / mu`, state-dependent batch service initiation rate `w(i, j)`, mean
   batch size `E[b]` at service initiation epochs, time-stationary conditional average batch size,
   dynamic batch energy cost `C_b = C_s = 0.04419 * E[b] + 0.15503`, dynamic mean power `Cost`,
   and dynamic `ERP`, together with the identity `E[Sr] = alpha * E[S]`, the server-capacity bound
   `E[B] + E[S] ≤ c`, the batch-size bounds `b₁ ≤ E[b] ≤ b₂`, and the single-batch-size
   specializations `b₁ = b₂ = b ⟹ E[b] = b`.
2. **Intended-domain witness**: an explicit normalized probability distribution on a 2-server
   dynamic batch system (`c = 2`, `b₁ = 2`, `b₂ = 3`, `lam = 2`, `mu = 1`, `alpha = 1`) jointly
   verifying stability, normalization, positive initiation rate, and strict interiority
   `2 < E[b] = 5 / 2 < 3`.

## Main declarations

* `Papers.arxiv_2610_04881.dynamicMeanBusy`, `Papers.arxiv_2610_04881.dynamicMeanSetup`,
  `Papers.arxiv_2610_04881.dynamicMeanSwitchRate`,
  `Papers.arxiv_2610_04881.dynamicMeanQueueLength`,
  `Papers.arxiv_2610_04881.dynamicMeanResponseTime`,
  `Papers.arxiv_2610_04881.dynamicInitiationRate`,
  `Papers.arxiv_2610_04881.dynamicMeanBatchSizeNum`,
  `Papers.arxiv_2610_04881.dynamicMeanBatchSizeDenom`,
  `Papers.arxiv_2610_04881.dynamicMeanBatchSize`,
  `Papers.arxiv_2610_04881.dynamicTimeAvgBatchSize`,
  `Papers.arxiv_2610_04881.dynamicUnitCost`, `Papers.arxiv_2610_04881.dynamicMeanPower`,
  `Papers.arxiv_2610_04881.dynamicERP`: Section 5.3 performance and energy metrics.
* `Papers.arxiv_2610_04881.dynamicMeanSwitchRate_eq_alpha_mul_meanSetup`,
  `Papers.arxiv_2610_04881.dynamicMeanBusy_add_meanSetup_le`: switching-rate identity and
  server-capacity bound `E[B] + E[S] ≤ c`.
* `Papers.arxiv_2610_04881.dynamicMeanBatchSize_bounds`,
  `Papers.arxiv_2610_04881.dynamicMeanBatchSize_same`,
  `Papers.arxiv_2610_04881.dynamicUnitCost_same`,
  `Papers.arxiv_2610_04881.dynamicTimeAvgBatchSize_same`: interval bounds `b₁ ≤ E[b] ≤ b₂` and
  single-batch-size specializations `b₁ = b₂ = b ⟹ E[b] = b`.
* `Papers.arxiv_2610_04881.benchmarkDynamicDist`,
  `Papers.arxiv_2610_04881.benchmarkDynamicDist_joint_witness`: non-degenerate intended-domain
  multi-server witness.

## Source correspondence

* Section 5.3 (lines 618–691): `dynamicMeanBusy`, `dynamicMeanSetup`, `dynamicMeanSwitchRate`,
  `dynamicMeanQueueLength`, `dynamicMeanResponseTime`, `dynamicInitiationRate`,
  `dynamicMeanBatchSizeNum`, `dynamicMeanBatchSizeDenom`, `dynamicMeanBatchSize`,
  `dynamicTimeAvgBatchSize`, `dynamicUnitCost`, `dynamicMeanPower`, `dynamicERP`.

## Formalization Notes

None. (As noted by the authors in Section 5.3, lines 674–684 of `main.tex`, v1 of the arXiv
preprint already records and corrects a denominator typo from the journal printing of the
time-stationary conditional batch-size formula and replaces it with the initiation-epoch mean
batch size `dynamicMeanBatchSize`; both the initiation-epoch formula and the corrected
time-stationary formula `dynamicTimeAvgBatchSize` from the compiled preprint are formalized here.)
-/

public section

namespace Papers.arxiv_2610_04881

/-! ### 1. Section 5.3: `M/M/c/SET--BATCH/Dynamic` Performance Measures -/

/-- Steady-state average number of busy servers `E[B] = ∑_{i=1}^c i * pi_i` in the
`M/M/c/SET--BATCH/Dynamic` queue, where `pi_i = ∑_{j=0}^∞ pi(i, j)`. -/
noncomputable def dynamicMeanBusy (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), (i.1 : ℝ) * delayoffServerMarginal c pi i

/-- Steady-state average number of setup servers
`E[S] = ∑_{i=0}^c ∑_{j=b₁}^∞ min(j/b₂ + min((j % b₂)/b₁, 1), c - i) * pi(i, j)` in the
`M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanSetup (c b₁ b₂ : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' k : ℕ,
    (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k)

/-- Steady-state mean number of completed switches from OFF to ON per unit time
`E[Sr] = ∑_{i=0}^{c-1} ∑_{j=b₁}^∞ min(j/b₂ + min((j % b₂)/b₁, 1), c - i) * alpha * pi(i, j)`
in the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanSwitchRate (c b₁ b₂ : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin c, ∑' k : ℕ,
    (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * alpha *
      pi (Fin.castSucc i) (b₁ + k)

/-- Steady-state mean number of jobs waiting in the queue
`E[L] = ∑_{i=0}^c ∑_{j=0}^∞ j * pi(i, j)` in the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanQueueLength (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' j : ℕ, (j : ℝ) * pi i j

/-- Steady-state mean response time `E[W] = E[L] / lam + 1 / mu` (mean queueing delay by Little's
law plus mean batch service time `1 / mu`) in the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanResponseTime (c : ℕ) (lam mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  dynamicMeanQueueLength c pi / lam + 1 / mu

/-- Rate `w(i, j) = alpha * dynamicSetupServers c b₁ b₂ i j + i * mu` at which a new batch begins
service in state `(i, j)` (for `j ≥ b₁`) in the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicInitiationRate (c b₁ b₂ : ℕ) (alpha mu : ℝ) (i j : ℕ) : ℝ :=
  alpha * (dynamicSetupServers c b₁ b₂ i j : ℝ) + (i : ℝ) * mu

/-- Numerator
`∑_{i=0}^c ∑_{j=b₁}^{b₂-1} j * pi(i, j) * w(i, j) + ∑_{i=0}^c ∑_{j=b₂}^∞ b₂ * pi(i, j) * w(i, j)`
of the average batch size `E[b]` at service initiation epochs in `M/M/c/SET--BATCH/Dynamic`. -/
noncomputable def dynamicMeanBatchSizeNum (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  (∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂,
      (j : ℝ) * pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) +
    (∑ i : Fin (c + 1), ∑' k : ℕ,
      (b₂ : ℝ) * pi i (b₂ + k) * dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k))

/-- Denominator
`∑_{i=0}^c ∑_{j=b₁}^{b₂-1} pi(i, j) * w(i, j) + ∑_{i=0}^c ∑_{j=b₂}^∞ pi(i, j) * w(i, j)`
(total batch service initiation rate across all states `j ≥ b₁`) of the average batch size `E[b]`
in `M/M/c/SET--BATCH/Dynamic`. -/
noncomputable def dynamicMeanBatchSizeDenom (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  (∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂,
      pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) +
    (∑ i : Fin (c + 1), ∑' k : ℕ,
      pi i (b₂ + k) * dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k))

/-- Average batch size `E[b]` at batch service initiation epochs in the
`M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanBatchSize (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  dynamicMeanBatchSizeNum c b₁ b₂ alpha mu pi / dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi

/-- Time-stationary conditional average batch size
`(∑_{i=0}^c ∑_{j=b₁}^{b₂-1} j * pi(i, j) + ∑_{i=0}^c ∑_{j=b₂}^∞ b₂ * pi(i, j)) /
(1 - ∑_{i=0}^c ∑_{j=0}^{b₁-1} pi(i, j))`, conditioned on `j ≥ b₁`, in the
`M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicTimeAvgBatchSize (c b₁ b₂ : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ((∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂, (j : ℝ) * pi i j) +
    (∑ i : Fin (c + 1), ∑' k : ℕ, (b₂ : ℝ) * pi i (b₂ + k))) /
    (1 - ∑ i : Fin (c + 1), ∑ j ∈ Finset.range b₁, pi i j)

/-- Dynamic batch energy cost coefficient `C_b = C_s = 0.04419 * E[b] + 0.15503` evaluated at the
initiation-epoch mean batch size `E[b]` in the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicUnitCost (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  teslaV100BatchCost (dynamicMeanBatchSize c b₁ b₂ alpha mu pi)

/-- Steady-state mean power consumption
`Cost = mu * (C_b * E[B] + C_s * E[S])` (with `C_b = C_s = dynamicUnitCost`) in the
`M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicMeanPower (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  mu * (dynamicUnitCost c b₁ b₂ alpha mu pi * dynamicMeanBusy c pi +
    dynamicUnitCost c b₁ b₂ alpha mu pi * dynamicMeanSetup c b₁ b₂ pi)

/-- Energy-response time product `ERP = E[W] * Cost` for the `M/M/c/SET--BATCH/Dynamic` queue. -/
noncomputable def dynamicERP (c b₁ b₂ : ℕ) (lam alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  dynamicMeanResponseTime c lam mu pi * dynamicMeanPower c b₁ b₂ alpha mu pi

@[grind =]
theorem dynamicMeanBusy_def (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanBusy c pi = ∑ i : Fin (c + 1), (i.1 : ℝ) * delayoffServerMarginal c pi i :=
  by rfl

@[grind =]
theorem dynamicMeanSetup_def (c b₁ b₂ : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanSetup c b₁ b₂ pi =
      ∑ i : Fin (c + 1), ∑' k : ℕ,
        (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k) :=
  by rfl

@[grind =]
theorem dynamicMeanSwitchRate_def (c b₁ b₂ : ℕ) (alpha : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanSwitchRate c b₁ b₂ alpha pi =
      ∑ i : Fin c, ∑' k : ℕ,
        (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * alpha *
          pi (Fin.castSucc i) (b₁ + k) :=
  by rfl

@[grind =]
theorem dynamicMeanQueueLength_def (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanQueueLength c pi = ∑ i : Fin (c + 1), ∑' j : ℕ, (j : ℝ) * pi i j :=
  by rfl

@[grind =]
theorem dynamicMeanResponseTime_def (c : ℕ) (lam mu : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanResponseTime c lam mu pi = dynamicMeanQueueLength c pi / lam + 1 / mu :=
  by rfl

@[grind =]
theorem dynamicInitiationRate_def (c b₁ b₂ : ℕ) (alpha mu : ℝ) (i j : ℕ) :
    dynamicInitiationRate c b₁ b₂ alpha mu i j =
      alpha * (dynamicSetupServers c b₁ b₂ i j : ℝ) + (i : ℝ) * mu :=
  by rfl

@[grind =]
theorem dynamicMeanBatchSizeNum_def (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanBatchSizeNum c b₁ b₂ alpha mu pi =
      (∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂,
          (j : ℝ) * pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) +
        (∑ i : Fin (c + 1), ∑' k : ℕ,
          (b₂ : ℝ) * pi i (b₂ + k) * dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k)) :=
  by rfl

@[grind =]
theorem dynamicMeanBatchSizeDenom_def (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi =
      (∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂,
          pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) +
        (∑ i : Fin (c + 1), ∑' k : ℕ,
          pi i (b₂ + k) * dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k)) :=
  by rfl

@[grind =]
theorem dynamicMeanBatchSize_def (c b₁ b₂ : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanBatchSize c b₁ b₂ alpha mu pi =
      dynamicMeanBatchSizeNum c b₁ b₂ alpha mu pi /
        dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi :=
  by rfl

@[grind =]
theorem dynamicTimeAvgBatchSize_def (c b₁ b₂ : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicTimeAvgBatchSize c b₁ b₂ pi =
      ((∑ i : Fin (c + 1), ∑ j ∈ Finset.Ico b₁ b₂, (j : ℝ) * pi i j) +
        (∑ i : Fin (c + 1), ∑' k : ℕ, (b₂ : ℝ) * pi i (b₂ + k))) /
        (1 - ∑ i : Fin (c + 1), ∑ j ∈ Finset.range b₁, pi i j) :=
  by rfl

@[grind =]
theorem dynamicUnitCost_def (c b₁ b₂ : ℕ) (alpha mu : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicUnitCost c b₁ b₂ alpha mu pi =
      teslaV100BatchCost (dynamicMeanBatchSize c b₁ b₂ alpha mu pi) :=
  by rfl

@[grind =]
theorem dynamicMeanPower_def (c b₁ b₂ : ℕ) (alpha mu : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanPower c b₁ b₂ alpha mu pi =
      mu * (dynamicUnitCost c b₁ b₂ alpha mu pi * dynamicMeanBusy c pi +
        dynamicUnitCost c b₁ b₂ alpha mu pi * dynamicMeanSetup c b₁ b₂ pi) :=
  by rfl

@[grind =]
theorem dynamicERP_def (c b₁ b₂ : ℕ) (lam alpha mu : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicERP c b₁ b₂ lam alpha mu pi =
      dynamicMeanResponseTime c lam mu pi * dynamicMeanPower c b₁ b₂ alpha mu pi :=
  by rfl

/-! ### 2. Structural Identities, Capacity Bound, and Batch-Size Bounds -/

/-- In `M/M/c/SET--BATCH/Dynamic`, the mean OFF-to-ON switching rate satisfies
`E[Sr] = alpha * E[S]`. -/
theorem dynamicMeanSwitchRate_eq_alpha_mul_meanSetup (c b₁ b₂ : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanSwitchRate c b₁ b₂ alpha pi = alpha * dynamicMeanSetup c b₁ b₂ pi := by
  rw [dynamicMeanSwitchRate_def, dynamicMeanSetup_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, dynamicSetupServers_self, Nat.cast_zero, zero_mul,
    tsum_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

/-- Under any normalized stationary distribution `pi` on the `M/M/c/SET--BATCH/Dynamic` state
space, the combined average number of busy and setup servers `E[B] + E[S]` is bounded above by
the total number of servers `c`. -/
theorem dynamicMeanBusy_add_meanSetup_le {c b₁ b₂ : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) (hsum : ∀ i, Summable (pi i))
    (hnorm : ∑ i : Fin (c + 1), delayoffServerMarginal c pi i = 1) :
    dynamicMeanBusy c pi + dynamicMeanSetup c b₁ b₂ pi ≤ (c : ℝ) := by
  rw [dynamicMeanBusy_def, dynamicMeanSetup_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin (c + 1),
      (i.1 : ℝ) * delayoffServerMarginal c pi i +
        (∑' k : ℕ, (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k)) ≤
        (c : ℝ) * delayoffServerMarginal c pi i := by
    intro i
    have hi_le : i.1 ≤ c := Nat.lt_succ_iff.mp i.2
    have hshift_sum : Summable (fun k : ℕ ↦ pi i (b₁ + k)) :=
      (hsum i).comp_injective (add_right_injective b₁)
    have htail_le : (∑' k : ℕ, pi i (b₁ + k)) ≤ delayoffServerMarginal c pi i := by
      rw [delayoffServerMarginal_def, ← (hsum i).sum_add_tsum_nat_add b₁]
      have hrew : (∑' k : ℕ, pi i (k + b₁)) = ∑' k : ℕ, pi i (b₁ + k) :=
        tsum_congr fun k ↦ by rw [add_comm]
      rw [hrew]
      have hfin : 0 ≤ ∑ j ∈ Finset.range b₁, pi i j := Finset.sum_nonneg fun j _ ↦ hpi i j
      linarith
    have hsetup_le :
        (∑' k : ℕ, (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k)) ≤
          ((c - i.1 : ℕ) : ℝ) * delayoffServerMarginal c pi i := by
      have hle : ∀ k : ℕ,
          (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k) ≤
            ((c - i.1 : ℕ) : ℝ) * pi i (b₁ + k) := fun k ↦
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (dynamicSetupServers_le_sub c b₁ b₂ i.1 (b₁ + k))) (hpi i (b₁ + k))
      have hbound :
          (∑' k : ℕ, (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k)) ≤
            ∑' k : ℕ, ((c - i.1 : ℕ) : ℝ) * pi i (b₁ + k) :=
        Summable.tsum_le_tsum hle
          (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hpi i _)) hle
            (hshift_sum.mul_left _))
          (hshift_sum.mul_left _)
      rw [tsum_mul_left] at hbound
      exact le_trans hbound (mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg (c - i.1)))
    have hcast : (i.1 : ℝ) + ((c - i.1 : ℕ) : ℝ) = (c : ℝ) := by
      rw [Nat.cast_sub hi_le]
      ring
    calc
      (i.1 : ℝ) * delayoffServerMarginal c pi i +
          (∑' k : ℕ, (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k))
        ≤ (i.1 : ℝ) * delayoffServerMarginal c pi i +
            ((c - i.1 : ℕ) : ℝ) * delayoffServerMarginal c pi i := by linarith
      _ = ((i.1 : ℝ) + ((c - i.1 : ℕ) : ℝ)) * delayoffServerMarginal c pi i := by ring
      _ = (c : ℝ) * delayoffServerMarginal c pi i := by rw [hcast]
  calc
    ∑ i : Fin (c + 1),
        ((i.1 : ℝ) * delayoffServerMarginal c pi i +
          ∑' k : ℕ, (dynamicSetupServers c b₁ b₂ i.1 (b₁ + k) : ℝ) * pi i (b₁ + k))
      ≤ ∑ i : Fin (c + 1), (c : ℝ) * delayoffServerMarginal c pi i :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (c : ℝ) * ∑ i : Fin (c + 1), delayoffServerMarginal c pi i :=
        (Finset.mul_sum _ _ _).symm
    _ = (c : ℝ) := by rw [hnorm, mul_one]

/-- For non-negative setup rate `alpha` and service rate `mu`, the batch service initiation rate
`w(i, j)` is non-negative in every state `(i, j)`. -/
theorem dynamicInitiationRate_nonneg {c b₁ b₂ : ℕ} {alpha mu : ℝ}
    (halpha : 0 ≤ alpha) (hmu : 0 ≤ mu) (i j : ℕ) :
    0 ≤ dynamicInitiationRate c b₁ b₂ alpha mu i j := by
  rw [dynamicInitiationRate_def]
  positivity

/-- Lower bound `(b₁ : ℝ) * Denom ≤ Num` for the initiation-epoch average batch size in
`M/M/c/SET--BATCH/Dynamic`. -/
theorem mul_dynamicMeanBatchSizeDenom_le_num {c b₁ b₂ : ℕ} {alpha mu : ℝ}
    {pi : Fin (c + 1) → ℕ → ℝ} (hb : b₁ ≤ b₂) (halpha : 0 ≤ alpha) (hmu : 0 ≤ mu)
    (hpi : ∀ i j, 0 ≤ pi i j) :
    (b₁ : ℝ) * dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi ≤
      dynamicMeanBatchSizeNum c b₁ b₂ alpha mu pi := by
  rw [dynamicMeanBatchSizeDenom_def, dynamicMeanBatchSizeNum_def, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ge : (b₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
    have hw_nonneg : 0 ≤ pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j :=
      mul_nonneg (hpi i j) (dynamicInitiationRate_nonneg halpha hmu i.1 j)
    calc
      (b₁ : ℝ) * (pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j)
        ≤ (j : ℝ) * (pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) :=
          mul_le_mul_of_nonneg_right hj_ge hw_nonneg
      _ = (j : ℝ) * pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j :=
          (mul_assoc _ _ _).symm
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfactor :
        (∑' k : ℕ, (b₂ : ℝ) * pi i (b₂ + k) *
          dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k)) =
        (b₂ : ℝ) * ∑' k : ℕ, pi i (b₂ + k) *
          dynamicInitiationRate c b₁ b₂ alpha mu i.1 (b₂ + k) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) ?_
    exact tsum_nonneg fun k ↦
      mul_nonneg (hpi i (b₂ + k)) (dynamicInitiationRate_nonneg halpha hmu i.1 (b₂ + k))

/-- Upper bound `Num ≤ (b₂ : ℝ) * Denom` for the initiation-epoch average batch size in
`M/M/c/SET--BATCH/Dynamic`. -/
theorem dynamicMeanBatchSizeNum_le_mul_denom {c b₁ b₂ : ℕ} {alpha mu : ℝ}
    {pi : Fin (c + 1) → ℕ → ℝ} (halpha : 0 ≤ alpha) (hmu : 0 ≤ mu)
    (hpi : ∀ i j, 0 ≤ pi i j) :
    dynamicMeanBatchSizeNum c b₁ b₂ alpha mu pi ≤
      (b₂ : ℝ) * dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi := by
  rw [dynamicMeanBatchSizeDenom_def, dynamicMeanBatchSizeNum_def, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (b₂ : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_Ico.mp hj).2)
    have hw_nonneg : 0 ≤ pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j :=
      mul_nonneg (hpi i j) (dynamicInitiationRate_nonneg halpha hmu i.1 j)
    calc
      (j : ℝ) * pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j
        = (j : ℝ) * (pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) :=
          mul_assoc _ _ _
      _ ≤ (b₂ : ℝ) * (pi i j * dynamicInitiationRate c b₁ b₂ alpha mu i.1 j) :=
          mul_le_mul_of_nonneg_right hj_le hw_nonneg
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← tsum_mul_left]
    exact le_of_eq (tsum_congr fun k ↦ by ring)

/-- Whenever `b₁ ≤ b₂`, `alpha ≥ 0`, `mu ≥ 0`, `pi ≥ 0`, and the total batch initiation rate
`dynamicMeanBatchSizeDenom` is strictly positive, the average batch size `E[b]` at service
initiation epochs lies in the interval `[b₁, b₂]`. -/
theorem dynamicMeanBatchSize_bounds {c b₁ b₂ : ℕ} {alpha mu : ℝ}
    {pi : Fin (c + 1) → ℕ → ℝ} (hb : b₁ ≤ b₂) (halpha : 0 ≤ alpha) (hmu : 0 ≤ mu)
    (hpi : ∀ i j, 0 ≤ pi i j)
    (hdenom : 0 < dynamicMeanBatchSizeDenom c b₁ b₂ alpha mu pi) :
    (b₁ : ℝ) ≤ dynamicMeanBatchSize c b₁ b₂ alpha mu pi ∧
      dynamicMeanBatchSize c b₁ b₂ alpha mu pi ≤ (b₂ : ℝ) := by
  rw [dynamicMeanBatchSize_def]
  exact ⟨(le_div_iff₀ hdenom).mpr (mul_dynamicMeanBatchSizeDenom_le_num hb halpha hmu hpi),
    (div_le_iff₀ hdenom).mpr (dynamicMeanBatchSizeNum_le_mul_denom halpha hmu hpi)⟩

/-- When the minimum and maximum batch thresholds coincide (`b₁ = b₂ = b`), the numerator of the
initiation-epoch average batch size equals `b` times its denominator. -/
theorem dynamicMeanBatchSizeNum_same (c b : ℕ) (alpha mu : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    dynamicMeanBatchSizeNum c b b alpha mu pi =
      (b : ℝ) * dynamicMeanBatchSizeDenom c b b alpha mu pi := by
  rw [dynamicMeanBatchSizeNum_def, dynamicMeanBatchSizeDenom_def]
  simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

/-- When `b₁ = b₂ = b` and the total batch initiation rate is non-zero, the initiation-epoch
average batch size `E[b]` reduces to `(b : ℝ)`. -/
theorem dynamicMeanBatchSize_same {c b : ℕ} {alpha mu : ℝ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hdenom : dynamicMeanBatchSizeDenom c b b alpha mu pi ≠ 0) :
    dynamicMeanBatchSize c b b alpha mu pi = (b : ℝ) := by
  rw [dynamicMeanBatchSize_def, dynamicMeanBatchSizeNum_same, mul_div_cancel_right₀ _ hdenom]

/-- When `b₁ = b₂ = b` and the total batch initiation rate is non-zero, the dynamic batch energy
cost coefficient `dynamicUnitCost` coincides with the fixed-batch Tesla V100 cost
`teslaV100BatchCost (b : ℝ)`. -/
theorem dynamicUnitCost_same {c b : ℕ} {alpha mu : ℝ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hdenom : dynamicMeanBatchSizeDenom c b b alpha mu pi ≠ 0) :
    dynamicUnitCost c b b alpha mu pi = teslaV100BatchCost (b : ℝ) := by
  rw [dynamicUnitCost_def, dynamicMeanBatchSize_same hdenom]

/-- When `b₁ = b₂ = b` and the tail probability mass satisfies
`∑_{i=0}^c ∑_{k=0}^∞ pi(i, b + k) = 1 - ∑_{i=0}^c ∑_{j=0}^{b-1} pi(i, j) ≠ 0`, the
time-stationary conditional average batch size `dynamicTimeAvgBatchSize c b b pi` also reduces to
`(b : ℝ)`. -/
theorem dynamicTimeAvgBatchSize_same {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hnorm : (∑ i : Fin (c + 1), ∑' k : ℕ, pi i (b + k)) =
      1 - ∑ i : Fin (c + 1), ∑ j ∈ Finset.range b, pi i j)
    (hdenom : 1 - (∑ i : Fin (c + 1), ∑ j ∈ Finset.range b, pi i j) ≠ 0) :
    dynamicTimeAvgBatchSize c b b pi = (b : ℝ) := by
  rw [dynamicTimeAvgBatchSize_def]
  simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero, zero_add]
  have hfactor :
      (∑ i : Fin (c + 1), ∑' k : ℕ, (b : ℝ) * pi i (b + k)) =
        (b : ℝ) * ∑ i : Fin (c + 1), ∑' k : ℕ, pi i (b + k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ tsum_mul_left
  rw [hfactor, hnorm, mul_div_cancel_right₀ _ hdenom]

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

/-- Explicit normalized probability distribution on a 2-server batch-service system (`c = 2`,
`b₁ = 2`, `b₂ = 3`) assigning probability `1/2` to state `(1, 2)` (in the partial-batch band
`j ∈ [b₁, b₂)`), `1/4` to state `(1, 3)` (in the full-batch regime `j ≥ b₂`), and `1/4` to state
`(2, 4)` (in the full-batch regime `j ≥ b₂` with both servers active). -/
noncomputable def benchmarkDynamicDist (i : Fin 3) (j : ℕ) : ℝ :=
  if i = 1 ∧ j = 2 then (1 / 2 : ℝ)
  else if i = 1 ∧ j = 3 then (1 / 4 : ℝ)
  else if i = 2 ∧ j = 4 then (1 / 4 : ℝ)
  else 0

@[grind =]
theorem benchmarkDynamicDist_def (i : Fin 3) (j : ℕ) :
    benchmarkDynamicDist i j =
      if i = 1 ∧ j = 2 then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 3 then (1 / 4 : ℝ)
      else if i = 2 ∧ j = 4 then (1 / 4 : ℝ)
      else 0 :=
  by rfl

/-- Joint verification on the intended multi-server domain (`c = 2`, `b = 2`, `b₁ = 2`, `b₂ = 3`,
`lam = 2`, `mu = 1`, `alpha = 1`): both fixed-batch (`b = 2`) and maximum-batch (`b₂ = 3`)
stability conditions hold, `benchmarkDynamicDist` is non-negative and normalized to total mass `1`,
the total batch service initiation rate is strictly positive (`dynamicMeanBatchSizeDenom = 2 > 0`),
and the initiation-epoch average batch size satisfies `2 < E[b] = 5/2 < 3`. -/
theorem benchmarkDynamicDist_joint_witness :
    IsSetBatchStable 2 2 2 1 ∧
      IsSetBatchStable 2 3 2 1 ∧
      (∀ i j, 0 ≤ benchmarkDynamicDist i j) ∧
      (∑ i : Fin 3, delayoffServerMarginal 2 benchmarkDynamicDist i) = 1 ∧
      dynamicMeanBatchSizeDenom 2 2 3 1 1 benchmarkDynamicDist = 2 ∧
      0 < dynamicMeanBatchSizeDenom 2 2 3 1 1 benchmarkDynamicDist ∧
      dynamicMeanBatchSize 2 2 3 1 1 benchmarkDynamicDist = 5 / 2 ∧
      (2 : ℝ) < dynamicMeanBatchSize 2 2 3 1 1 benchmarkDynamicDist ∧
      dynamicMeanBatchSize 2 2 3 1 1 benchmarkDynamicDist < (3 : ℝ) := by
  have hstable2 : IsSetBatchStable 2 2 2 1 := by
    rw [isSetBatchStable_iff]
    norm_num
  have hstable3 : IsSetBatchStable 2 3 2 1 := by
    rw [isSetBatchStable_iff]
    norm_num
  have hnonneg : ∀ i j, 0 ≤ benchmarkDynamicDist i j := by
    intro i j
    rw [benchmarkDynamicDist_def]
    split_ifs <;> norm_num
  have hzero_ge5 : ∀ (i : Fin 3) {j : ℕ}, 5 ≤ j → benchmarkDynamicDist i j = 0 := by
    intro i j hj
    rw [benchmarkDynamicDist_def]
    split_ifs <;> first | omega | rfl
  have hnorm : (∑ i : Fin 3, delayoffServerMarginal 2 benchmarkDynamicDist i) = 1 := by
    have htsum_marg : ∀ i : Fin 3,
        delayoffServerMarginal 2 benchmarkDynamicDist i =
          ∑ j ∈ Finset.range 5, benchmarkDynamicDist i j := fun i ↦ by
      rw [delayoffServerMarginal_def]
      exact tsum_eq_sum fun j hj ↦ hzero_ge5 i (not_lt.mp (by simpa [Finset.mem_range] using hj))
    simp only [htsum_marg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [Fin.sum_univ_three]
    norm_num [benchmarkDynamicDist_def, Fin.ext_iff]
  have hico : Finset.Ico 2 3 = {2} := by decide
  have htsum_denom : ∀ i : Fin 3,
      (∑' k : ℕ, benchmarkDynamicDist i (3 + k) *
        dynamicInitiationRate 2 2 3 1 1 i.1 (3 + k)) =
      ∑ k ∈ Finset.range 2, benchmarkDynamicDist i (3 + k) *
        dynamicInitiationRate 2 2 3 1 1 i.1 (3 + k) := fun i ↦
    tsum_eq_sum fun k hk ↦ by
      have hk_ge : 2 ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [hzero_ge5 i (by omega), zero_mul]
  have htsum_num : ∀ i : Fin 3,
      (∑' k : ℕ, ((3 : ℕ) : ℝ) * benchmarkDynamicDist i (3 + k) *
        dynamicInitiationRate 2 2 3 1 1 i.1 (3 + k)) =
      ∑ k ∈ Finset.range 2, ((3 : ℕ) : ℝ) * benchmarkDynamicDist i (3 + k) *
        dynamicInitiationRate 2 2 3 1 1 i.1 (3 + k) := fun i ↦
    tsum_eq_sum fun k hk ↦ by
      have hk_ge : 2 ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [hzero_ge5 i (by omega), mul_zero, zero_mul]
  have hdenom_eq : dynamicMeanBatchSizeDenom 2 2 3 1 1 benchmarkDynamicDist = 2 := by
    rw [dynamicMeanBatchSizeDenom_def, hico]
    simp only [htsum_denom, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [benchmarkDynamicDist_def, dynamicInitiationRate_def, dynamicSetupServers_def,
      dynamicSetupDemand_def, Fin.ext_iff]
  have hnum_eq : dynamicMeanBatchSizeNum 2 2 3 1 1 benchmarkDynamicDist = 5 := by
    rw [dynamicMeanBatchSizeNum_def, hico]
    simp only [htsum_num, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [benchmarkDynamicDist_def, dynamicInitiationRate_def, dynamicSetupServers_def,
      dynamicSetupDemand_def, Fin.ext_iff]
  have hmean_eq : dynamicMeanBatchSize 2 2 3 1 1 benchmarkDynamicDist = 5 / 2 := by
    rw [dynamicMeanBatchSize_def, hnum_eq, hdenom_eq]
  refine ⟨hstable2, hstable3, hnonneg, hnorm, hdenom_eq, by linarith, hmean_eq,
    by linarith, by linarith⟩

end Papers.arxiv_2610_04881
