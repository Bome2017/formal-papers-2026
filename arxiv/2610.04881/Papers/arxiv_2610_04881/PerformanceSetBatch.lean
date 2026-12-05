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

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2610_04881.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Performance Measures for `M/M/c/SET--BATCH` and `M/M/c/SET--BATCH/Delayoff`

This module formalizes the steady-state performance measures and energy-performance tradeoff
metrics from Sections 5.1 and 5.2 of Le-Anh and Phung-Duc (`arXiv:2610.04881v1`) under standard
Lean axioms:

1. **Section 5.1 (`M/M/c/SET--BATCH`)**: active-server marginal probabilities `pi_i`, mean busy
   servers `E[B]`, mean setup servers `E[S]`, mean OFF-to-ON switching rate `E[Sr]`, mean jobs
   `E[N]`, mean response time `E[W] = E[N] / lam` via Little's law, empirical Tesla V100 linear
   batch energy cost `C_b = C_s = 0.04419 * b + 0.15503`, mean power consumption
   `Cost = mu * (C_b * E[B] + C_s * E[S])`, energy-response time product `ERP = E[W] * Cost`,
   switching identity `E[Sr] = alpha * E[S]`, and capacity bound `E[B] + E[S] ≤ c`.
2. **Section 5.2 (`M/M/c/SET--BATCH/Delayoff`)**: active-server marginals `pi_i`, mean idle
   servers `E[I]`, mean busy servers `E[B]`, mean setup servers `E[S]`, mean switch rate `E[Sr]`,
   mean jobs `E[N]`, mean response time `E[W]`, idle cost coefficient `C_i = 0.6 * C_b`, mean
   power consumption `Cost = mu * (C_b * E[B] + C_s * E[S] + C_i * E[I])`, energy-response time
   product `ERP`, non-negativity and server-capacity bound `E[B] + E[I] + E[S] ≤ c`, and the
   immediate-turnoff reduction showing every delayoff metric coincides with its
   `M/M/c/SET--BATCH` counterpart when gray idle states `j < i * b` carry zero probability mass.

## Main declarations

* `Papers.arxiv_2610_04881.setBatchServerMarginal`,
  `Papers.arxiv_2610_04881.setBatchMeanBusy`, `Papers.arxiv_2610_04881.setBatchMeanSetup`,
  `Papers.arxiv_2610_04881.setBatchMeanSwitchRate`, `Papers.arxiv_2610_04881.setBatchMeanJobs`,
  `Papers.arxiv_2610_04881.setBatchMeanResponseTime`,
  `Papers.arxiv_2610_04881.teslaV100BatchCost`, `Papers.arxiv_2610_04881.setBatchMeanPower`,
  `Papers.arxiv_2610_04881.setBatchERP`: Section 5.1 performance and energy metrics.
* `Papers.arxiv_2610_04881.setBatchMeanSwitchRate_eq_alpha_mul_meanSetup`,
  `Papers.arxiv_2610_04881.setBatchMeanBusy_add_meanSetup_le`: switching-rate identity and
  server-capacity bound `E[B] + E[S] ≤ c`.
* `Papers.arxiv_2610_04881.delayoffServerMarginal`,
  `Papers.arxiv_2610_04881.delayoffMeanIdle`, `Papers.arxiv_2610_04881.delayoffMeanBusy`,
  `Papers.arxiv_2610_04881.delayoffMeanSetup`,
  `Papers.arxiv_2610_04881.delayoffMeanSwitchRate`, `Papers.arxiv_2610_04881.delayoffMeanJobs`,
  `Papers.arxiv_2610_04881.delayoffMeanResponseTime`,
  `Papers.arxiv_2610_04881.delayoffIdleCost`, `Papers.arxiv_2610_04881.delayoffMeanPower`,
  `Papers.arxiv_2610_04881.delayoffERP`: Section 5.2 performance and energy metrics.
* `Papers.arxiv_2610_04881.delayoffMeanIdle_nonneg`,
  `Papers.arxiv_2610_04881.delayoffMeanBusy_nonneg`,
  `Papers.arxiv_2610_04881.delayoffMeanBusy_add_meanIdle_add_meanSetup_le`: non-negativity of
  `E[I]` and `E[B]` and server-capacity bound `E[B] + E[I] + E[S] ≤ c`.
* `Papers.arxiv_2610_04881.delayoffMeanBusy_eq_setBatchMeanBusy_of_supported`,
  `Papers.arxiv_2610_04881.delayoffMeanJobs_eq_setBatchMeanJobs_of_supported`,
  `Papers.arxiv_2610_04881.delayoffMeanPower_eq_setBatchMeanPower_of_supported`,
  `Papers.arxiv_2610_04881.delayoffERP_eq_setBatchERP_of_supported`: immediate-turnoff reduction.

## Source correspondence

* Section 5.1 (`\label{sec:5.1}`, lines 545–580): `setBatchServerMarginal`, `setBatchMeanBusy`,
  `setBatchMeanSetup`, `setBatchMeanSwitchRate`, `setBatchMeanJobs`, `setBatchMeanResponseTime`,
  `teslaV100BatchCost`, `setBatchMeanPower`, `setBatchERP`.
* Section 5.2 (lines 581–617): `delayoffServerMarginal`, `delayoffMeanIdle`, `delayoffMeanBusy`,
  `delayoffMeanSetup`, `delayoffMeanSwitchRate`, `delayoffMeanJobs`, `delayoffMeanResponseTime`,
  `delayoffIdleCost`, `delayoffMeanPower`, `delayoffERP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04881

/-! ### 1. Section 5.1: `M/M/c/SET--BATCH` Performance Measures -/

/-- Stationary probability `pi_i = ∑_{j = i*b}^∞ pi(i, j)` that there are `i` active (busy)
servers in the `M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchServerMarginal (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ)
    (i : Fin (c + 1)) : ℝ :=
  ∑' k : ℕ, pi i (i.1 * b + k)

/-- Steady-state average number of busy servers `E[B] = ∑_{i=1}^c i * pi_i` in the
`M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanBusy (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), (i.1 : ℝ) * setBatchServerMarginal c b pi i

/-- Steady-state average number of setup servers
`E[S] = ∑_{i=0}^c ∑_{j = i*b + b}^∞ min((j - i*b)/b, c - i) * pi(i, j)` in the
`M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanSetup (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' k : ℕ,
    (setBatchSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * pi i (i.1 * b + b + k)

/-- Steady-state mean number of completed switches from OFF to ON per unit time
`E[Sr] = ∑_{i=0}^{c-1} ∑_{j = i*b + b}^∞ min((j - i*b)/b, c - i) * alpha * pi(i, j)` in the
`M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanSwitchRate (c b : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin c, ∑' k : ℕ,
    (setBatchSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * alpha *
      pi (Fin.castSucc i) (i.1 * b + b + k)

/-- Steady-state mean number of jobs (customers) in the system
`E[N] = ∑_{i=0}^c ∑_{j = i*b}^∞ j * pi(i, j)` in the `M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanJobs (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' k : ℕ, ((i.1 * b + k : ℕ) : ℝ) * pi i (i.1 * b + k)

/-- Steady-state mean response time `E[W] = E[N] / lam` obtained from Little's law in the
`M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanResponseTime (c b : ℕ) (lam : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  setBatchMeanJobs c b pi / lam

/-- Linear batch energy cost coefficient `C_b = C_s = 0.04419 * b + 0.15503` (in joules per batch)
for Tesla V100 GPU inference servers. -/
noncomputable def teslaV100BatchCost (b : ℝ) : ℝ :=
  (4419 / 100000 : ℝ) * b + (15503 / 100000 : ℝ)

/-- Steady-state mean power consumption `Cost = mu * (Cb * E[B] + Cs * E[S])` in the
`M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchMeanPower (c b : ℕ) (mu Cb Cs : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  mu * (Cb * setBatchMeanBusy c b pi + Cs * setBatchMeanSetup c b pi)

/-- Energy-response time product `ERP = E[W] * Cost` for the `M/M/c/SET--BATCH` queue. -/
noncomputable def setBatchERP (c b : ℕ) (lam mu Cb Cs : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  setBatchMeanResponseTime c b lam pi * setBatchMeanPower c b mu Cb Cs pi

@[grind =]
theorem setBatchServerMarginal_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) (i : Fin (c + 1)) :
    setBatchServerMarginal c b pi i = ∑' k : ℕ, pi i (i.1 * b + k) := by rfl

@[grind =]
theorem setBatchMeanBusy_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanBusy c b pi =
      ∑ i : Fin (c + 1), (i.1 : ℝ) * setBatchServerMarginal c b pi i := by rfl

@[grind =]
theorem setBatchMeanSetup_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanSetup c b pi =
      ∑ i : Fin (c + 1), ∑' k : ℕ,
        (setBatchSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * pi i (i.1 * b + b + k) := by rfl

@[grind =]
theorem setBatchMeanSwitchRate_def (c b : ℕ) (alpha : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanSwitchRate c b alpha pi =
      ∑ i : Fin c, ∑' k : ℕ,
        (setBatchSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * alpha *
          pi (Fin.castSucc i) (i.1 * b + b + k) := by rfl

@[grind =]
theorem setBatchMeanJobs_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanJobs c b pi =
      ∑ i : Fin (c + 1), ∑' k : ℕ, ((i.1 * b + k : ℕ) : ℝ) * pi i (i.1 * b + k) := by rfl

@[grind =]
theorem setBatchMeanResponseTime_def (c b : ℕ) (lam : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanResponseTime c b lam pi = setBatchMeanJobs c b pi / lam := by rfl

@[grind =]
theorem teslaV100BatchCost_def (b : ℝ) :
    teslaV100BatchCost b = (4419 / 100000 : ℝ) * b + (15503 / 100000 : ℝ) := by rfl

@[grind =]
theorem setBatchMeanPower_def (c b : ℕ) (mu Cb Cs : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanPower c b mu Cb Cs pi =
      mu * (Cb * setBatchMeanBusy c b pi + Cs * setBatchMeanSetup c b pi) := by rfl

@[grind =]
theorem setBatchERP_def (c b : ℕ) (lam mu Cb Cs : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchERP c b lam mu Cb Cs pi =
      setBatchMeanResponseTime c b lam pi * setBatchMeanPower c b mu Cb Cs pi := by rfl

/-- Because no servers can be in setup mode when `i = c` active servers are already busy
(`setBatchSetupServers c b c _ = 0`), the mean OFF-to-ON switching rate `E[Sr]` (summed over
`0 ≤ i ≤ c - 1`) equals `alpha * E[S]` (where `E[S]` is summed over `0 ≤ i ≤ c`). -/
theorem setBatchMeanSwitchRate_eq_alpha_mul_meanSetup (c b : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanSwitchRate c b alpha pi = alpha * setBatchMeanSetup c b pi := by
  rw [setBatchMeanSwitchRate_def, setBatchMeanSetup_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, setBatchSetupServers_self, Nat.cast_zero, zero_mul,
    tsum_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

/-- When setup and busy servers share the same per-batch energy coefficient `C_s = C_b`, mean
power consumption factors as `mu * C_b * (E[B] + E[S])`. -/
theorem setBatchMeanPower_same_cost (c b : ℕ) (mu Cb : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    setBatchMeanPower c b mu Cb Cb pi =
      mu * Cb * (setBatchMeanBusy c b pi + setBatchMeanSetup c b pi) := by
  rw [setBatchMeanPower_def]; ring

/-- For non-negative batch size `b`, the Tesla V100 batch energy cost coefficient is strictly
positive. -/
theorem teslaV100BatchCost_pos {b : ℝ} (hb : 0 ≤ b) : 0 < teslaV100BatchCost b := by
  rw [teslaV100BatchCost_def]; positivity

/-- For any non-negative distribution `pi`, each active-server marginal probability
`setBatchServerMarginal c b pi i` is non-negative. -/
theorem setBatchServerMarginal_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) (i : Fin (c + 1)) : 0 ≤ setBatchServerMarginal c b pi i := by
  rw [setBatchServerMarginal_def]
  exact tsum_nonneg fun k ↦ hpi i (i.1 * b + k)

/-- For any non-negative distribution `pi`, the mean number of busy servers `E[B]` in
`M/M/c/SET--BATCH` is non-negative. -/
theorem setBatchMeanBusy_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) : 0 ≤ setBatchMeanBusy c b pi := by
  rw [setBatchMeanBusy_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg i.1) (setBatchServerMarginal_nonneg hpi i)

/-- For any non-negative distribution `pi`, the mean number of setup servers `E[S]` in
`M/M/c/SET--BATCH` is non-negative. -/
theorem setBatchMeanSetup_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) : 0 ≤ setBatchMeanSetup c b pi := by
  rw [setBatchMeanSetup_def]
  exact Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hpi i _)

/-- For any non-negative distribution `pi`, the mean number of jobs `E[N]` in
`M/M/c/SET--BATCH` is non-negative. -/
theorem setBatchMeanJobs_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) : 0 ≤ setBatchMeanJobs c b pi := by
  rw [setBatchMeanJobs_def]
  exact Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hpi i _)

/-- Helper bound: a weighted tail series with weights bounded by `M` is at most `M` times the
tail mass when terms are non-negative and summable. -/
private theorem tsum_mul_le_of_bound {f : ℕ → ℝ} {w : ℕ → ℕ} {M : ℕ}
    (hf : ∀ k, 0 ≤ f k) (hsum : Summable f) (hw : ∀ k, w k ≤ M) :
    (∑' k : ℕ, (w k : ℝ) * f k) ≤ (M : ℝ) * ∑' k : ℕ, f k := by
  rw [← tsum_mul_left]
  have hle : ∀ k, (w k : ℝ) * f k ≤ (M : ℝ) * f k := fun k ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw k)) (hf k)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hf k)) hle (hsum.mul_left _))
    (hsum.mul_left _)

/-- Helper bound: dropping the first `m` non-negative terms of a summable series does not
increase its sum. -/
private theorem tsum_nat_shift_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hsum : Summable f) (m : ℕ) :
    (∑' k : ℕ, f (m + k)) ≤ ∑' j : ℕ, f j := by
  rw [← hsum.sum_add_tsum_nat_add m]
  have hrew : (∑' k : ℕ, f (k + m)) = ∑' k : ℕ, f (m + k) :=
    tsum_congr fun k ↦ by rw [add_comm]
  rw [hrew]
  have hfin : 0 ≤ ∑ j ∈ Finset.range m, f j := Finset.sum_nonneg fun j _ ↦ hf j
  linarith

/-- Helper capacity bound: if each marginal `m i` bounds a non-negative summable tail `f i` and
each setup-count weight `w i k` is at most `c - i.1`, then `∑ i, (i * m i + ∑' k, w i k * f i k)`
is at most `c` whenever `∑ i, m i = 1`. -/
private theorem sum_active_add_setup_le_capacity {c : ℕ} {m : Fin (c + 1) → ℝ}
    {f : Fin (c + 1) → ℕ → ℝ} {w : Fin (c + 1) → ℕ → ℕ}
    (hf : ∀ i k, 0 ≤ f i k) (hsum : ∀ i, Summable (f i)) (hw : ∀ i k, w i k ≤ c - i.1)
    (htail : ∀ i, (∑' k : ℕ, f i k) ≤ m i) (hnorm : ∑ i : Fin (c + 1), m i = 1) :
    (∑ i : Fin (c + 1), (i.1 : ℝ) * m i) +
      (∑ i : Fin (c + 1), ∑' k : ℕ, (w i k : ℝ) * f i k) ≤ (c : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin (c + 1),
      (i.1 : ℝ) * m i + (∑' k : ℕ, (w i k : ℝ) * f i k) ≤ (c : ℝ) * m i := fun i ↦ by
    have hsetup_le : (∑' k : ℕ, (w i k : ℝ) * f i k) ≤ ((c - i.1 : ℕ) : ℝ) * m i :=
      le_trans (tsum_mul_le_of_bound (hf i) (hsum i) (hw i))
        (mul_le_mul_of_nonneg_left (htail i) (Nat.cast_nonneg (c - i.1)))
    have hcast : (i.1 : ℝ) + ((c - i.1 : ℕ) : ℝ) = (c : ℝ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.2)]
      ring
    calc
      (i.1 : ℝ) * m i + (∑' k : ℕ, (w i k : ℝ) * f i k)
        ≤ (i.1 : ℝ) * m i + ((c - i.1 : ℕ) : ℝ) * m i := by linarith
      _ = ((i.1 : ℝ) + ((c - i.1 : ℕ) : ℝ)) * m i := by ring
      _ = (c : ℝ) * m i := by rw [hcast]
  calc
    ∑ i : Fin (c + 1), ((i.1 : ℝ) * m i + ∑' k : ℕ, (w i k : ℝ) * f i k)
      ≤ ∑ i : Fin (c + 1), (c : ℝ) * m i := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (c : ℝ) * ∑ i : Fin (c + 1), m i := (Finset.mul_sum _ _ _).symm
    _ = (c : ℝ) := by rw [hnorm, mul_one]

/-- Under any normalized stationary distribution `pi` on the `M/M/c/SET--BATCH` state space, the
combined average number of busy and setup servers `E[B] + E[S]` is bounded above by the total
number of servers `c`. -/
theorem setBatchMeanBusy_add_meanSetup_le {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) (hsum : ∀ i, Summable (pi i))
    (hnorm : ∑ i : Fin (c + 1), setBatchServerMarginal c b pi i = 1) :
    setBatchMeanBusy c b pi + setBatchMeanSetup c b pi ≤ (c : ℝ) := by
  rw [setBatchMeanBusy_def, setBatchMeanSetup_def]
  refine sum_active_add_setup_le_capacity (fun i k ↦ hpi i _)
    (fun i ↦ (hsum i).comp_injective (add_right_injective (i.1 * b + b)))
    (fun i k ↦ setBatchSetupServers_le_sub c b i.1 _) (fun i ↦ ?_) hnorm
  have hsub := (hsum i).comp_injective (add_right_injective (i.1 * b))
  have h := tsum_nat_shift_le (fun k ↦ hpi i (i.1 * b + k)) hsub b
  rw [setBatchServerMarginal_def]
  exact le_trans (le_of_eq (tsum_congr fun k ↦ by congr 1; omega)) h

/-! ### 2. Section 5.2: `M/M/c/SET--BATCH/Delayoff` Performance Measures -/

/-- Stationary probability `pi_i = ∑_{j=0}^∞ pi(i, j)` that there are `i` busy or idle servers in
the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffServerMarginal (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ)
    (i : Fin (c + 1)) : ℝ :=
  ∑' j : ℕ, pi i j

/-- Steady-state average number of idle servers
`E[I] = ∑_{i=1}^c ∑_{j=0}^{i*b - 1} (i - j / b) * pi(i, j)` in the `M/M/c/SET--BATCH/Delayoff`
queue. -/
noncomputable def delayoffMeanIdle (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑ j ∈ Finset.range (i.1 * b), ((i.1 - j / b : ℕ) : ℝ) * pi i j

/-- Steady-state average number of busy servers
`E[B] = ∑_{i=1}^c i * pi_i - E[I]` in the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanBusy (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  (∑ i : Fin (c + 1), (i.1 : ℝ) * delayoffServerMarginal c pi i) - delayoffMeanIdle c b pi

/-- Steady-state average number of setup servers
`E[S] = ∑_{i=0}^c ∑_{j = i*b + b}^∞ min((j - i*b)/b, c - i) * pi(i, j)` in the
`M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanSetup (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' k : ℕ,
    (delayoffSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * pi i (i.1 * b + b + k)

/-- Steady-state mean number of completed switches from OFF to ON per unit time
`E[Sr] = ∑_{i=0}^{c-1} ∑_{j = i*b + b}^∞ min((j - i*b)/b, c - i) * alpha * pi(i, j)` in the
`M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanSwitchRate (c b : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin c, ∑' k : ℕ,
    (delayoffSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * alpha *
      pi (Fin.castSucc i) (i.1 * b + b + k)

/-- Steady-state mean number of jobs (customers) in the system
`E[N] = ∑_{i=0}^c ∑_{j=0}^∞ j * pi(i, j)` in the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanJobs (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  ∑ i : Fin (c + 1), ∑' j : ℕ, (j : ℝ) * pi i j

/-- Steady-state mean response time `E[W] = E[N] / lam` by Little's law in the
`M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanResponseTime (c : ℕ) (lam : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  delayoffMeanJobs c pi / lam

/-- Idle-server energy cost coefficient `C_i = 0.6 * C_b` (60% of mean busy-server energy cost)
in the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffIdleCost (Cb : ℝ) : ℝ :=
  (3 / 5 : ℝ) * Cb

/-- Steady-state mean power consumption
`Cost = mu * (Cb * E[B] + Cs * E[S] + Ci * E[I])` in the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffMeanPower (c b : ℕ) (mu Cb Cs Ci : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  mu * (Cb * delayoffMeanBusy c b pi + Cs * delayoffMeanSetup c b pi +
    Ci * delayoffMeanIdle c b pi)

/-- Energy-response time product `ERP = E[W] * Cost` for the `M/M/c/SET--BATCH/Delayoff` queue. -/
noncomputable def delayoffERP (c b : ℕ) (lam mu Cb Cs Ci : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) : ℝ :=
  delayoffMeanResponseTime c lam pi * delayoffMeanPower c b mu Cb Cs Ci pi

@[grind =]
theorem delayoffServerMarginal_def (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) (i : Fin (c + 1)) :
    delayoffServerMarginal c pi i = ∑' j : ℕ, pi i j := by rfl

@[grind =]
theorem delayoffMeanIdle_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanIdle c b pi =
      ∑ i : Fin (c + 1), ∑ j ∈ Finset.range (i.1 * b), ((i.1 - j / b : ℕ) : ℝ) * pi i j := by
  rfl

@[grind =]
theorem delayoffMeanBusy_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanBusy c b pi =
      (∑ i : Fin (c + 1), (i.1 : ℝ) * delayoffServerMarginal c pi i) -
        delayoffMeanIdle c b pi := by rfl

@[grind =]
theorem delayoffMeanSetup_def (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanSetup c b pi =
      ∑ i : Fin (c + 1), ∑' k : ℕ,
        (delayoffSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * pi i (i.1 * b + b + k) := by rfl

@[grind =]
theorem delayoffMeanSwitchRate_def (c b : ℕ) (alpha : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanSwitchRate c b alpha pi =
      ∑ i : Fin c, ∑' k : ℕ,
        (delayoffSetupServers c b i.1 (i.1 * b + b + k) : ℝ) * alpha *
          pi (Fin.castSucc i) (i.1 * b + b + k) := by rfl

@[grind =]
theorem delayoffMeanJobs_def (c : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanJobs c pi = ∑ i : Fin (c + 1), ∑' j : ℕ, (j : ℝ) * pi i j := by rfl

@[grind =]
theorem delayoffMeanResponseTime_def (c : ℕ) (lam : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanResponseTime c lam pi = delayoffMeanJobs c pi / lam := by rfl

@[grind =]
theorem delayoffIdleCost_def (Cb : ℝ) :
    delayoffIdleCost Cb = (3 / 5 : ℝ) * Cb := by rfl

@[grind =]
theorem delayoffMeanPower_def (c b : ℕ) (mu Cb Cs Ci : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanPower c b mu Cb Cs Ci pi =
      mu * (Cb * delayoffMeanBusy c b pi + Cs * delayoffMeanSetup c b pi +
        Ci * delayoffMeanIdle c b pi) := by rfl

@[grind =]
theorem delayoffERP_def (c b : ℕ) (lam mu Cb Cs Ci : ℝ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffERP c b lam mu Cb Cs Ci pi =
      delayoffMeanResponseTime c lam pi * delayoffMeanPower c b mu Cb Cs Ci pi := by rfl

/-- Each summand of `delayoffMeanIdle` is weighted by `delayoffIdleServers b i.1 j`. -/
theorem delayoffMeanIdle_eq_sum_delayoffIdleServers (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanIdle c b pi =
      ∑ i : Fin (c + 1), ∑ j ∈ Finset.range (i.1 * b),
        (delayoffIdleServers b i.1 j : ℝ) * pi i j := by
  rw [delayoffMeanIdle_def]
  simp only [delayoffIdleServers_def]

/-- In `M/M/c/SET--BATCH/Delayoff`, the mean number of busy servers plus the mean number of idle
servers equals the mean number of active (busy or idle) servers `∑_{i=0}^c i * pi_i`. -/
theorem delayoffMeanBusy_add_meanIdle (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanBusy c b pi + delayoffMeanIdle c b pi =
      ∑ i : Fin (c + 1), (i.1 : ℝ) * delayoffServerMarginal c pi i := by
  rw [delayoffMeanBusy_def, sub_add_cancel]

/-- The setup server formula above threshold `j ≥ i * b + b` in `M/M/c/SET--BATCH/Delayoff`
coincides with that of `M/M/c/SET--BATCH`. -/
theorem delayoffMeanSetup_eq_setBatchMeanSetup (c b : ℕ) (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanSetup c b pi = setBatchMeanSetup c b pi := by
  rw [delayoffMeanSetup_def, setBatchMeanSetup_def]
  simp only [delayoffSetupServers_def, setBatchSetupServers_def]

/-- The mean OFF-to-ON switching rate formula in `M/M/c/SET--BATCH/Delayoff` coincides with that
of `M/M/c/SET--BATCH`. -/
theorem delayoffMeanSwitchRate_eq_setBatchMeanSwitchRate (c b : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanSwitchRate c b alpha pi = setBatchMeanSwitchRate c b alpha pi := by
  rw [delayoffMeanSwitchRate_def, setBatchMeanSwitchRate_def]
  simp only [delayoffSetupServers_def, setBatchSetupServers_def]

/-- In `M/M/c/SET--BATCH/Delayoff`, the mean OFF-to-ON switching rate satisfies
`E[Sr] = alpha * E[S]`. -/
theorem delayoffMeanSwitchRate_eq_alpha_mul_meanSetup (c b : ℕ) (alpha : ℝ)
    (pi : Fin (c + 1) → ℕ → ℝ) :
    delayoffMeanSwitchRate c b alpha pi = alpha * delayoffMeanSetup c b pi := by
  rw [delayoffMeanSwitchRate_eq_setBatchMeanSwitchRate, delayoffMeanSetup_eq_setBatchMeanSetup,
    setBatchMeanSwitchRate_eq_alpha_mul_meanSetup]

/-- For any non-negative distribution `pi`, the mean number of idle servers `E[I]` in
`M/M/c/SET--BATCH/Delayoff` is non-negative. -/
theorem delayoffMeanIdle_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) :
    0 ≤ delayoffMeanIdle c b pi := by
  rw [delayoffMeanIdle_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hpi i j)

/-- For any non-negative summable distribution `pi`, the mean number of busy servers `E[B]` in
`M/M/c/SET--BATCH/Delayoff` is non-negative. -/
theorem delayoffMeanBusy_nonneg {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hpi : ∀ i j, 0 ≤ pi i j) (hsum : ∀ i, Summable (pi i)) :
    0 ≤ delayoffMeanBusy c b pi := by
  rw [delayoffMeanBusy_def, sub_nonneg, delayoffMeanIdle_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ∑ j ∈ Finset.range (i.1 * b), ((i.1 - j / b : ℕ) : ℝ) * pi i j
      ≤ ∑ j ∈ Finset.range (i.1 * b), (i.1 : ℝ) * pi i j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i.1 (j / b))) (hpi i j)
    _ = (i.1 : ℝ) * ∑ j ∈ Finset.range (i.1 * b), pi i j := (Finset.mul_sum _ _ _).symm
    _ ≤ (i.1 : ℝ) * delayoffServerMarginal c pi i := by
        rw [delayoffServerMarginal_def]
        exact mul_le_mul_of_nonneg_left
          ((hsum i).sum_le_tsum (Finset.range (i.1 * b)) (fun j _ ↦ hpi i j))
          (Nat.cast_nonneg i.1)

/-- Under any normalized stationary distribution `pi` on the `M/M/c/SET--BATCH/Delayoff` state
space, the combined average number of busy, idle, and setup servers `E[B] + E[I] + E[S]` is
bounded above by the total number of servers `c`. -/
theorem delayoffMeanBusy_add_meanIdle_add_meanSetup_le {c b : ℕ}
    {pi : Fin (c + 1) → ℕ → ℝ} (hpi : ∀ i j, 0 ≤ pi i j) (hsum : ∀ i, Summable (pi i))
    (hnorm : ∑ i : Fin (c + 1), delayoffServerMarginal c pi i = 1) :
    delayoffMeanBusy c b pi + delayoffMeanIdle c b pi + delayoffMeanSetup c b pi ≤ (c : ℝ) := by
  rw [delayoffMeanBusy_add_meanIdle, delayoffMeanSetup_def]
  refine sum_active_add_setup_le_capacity (fun i k ↦ hpi i _)
    (fun i ↦ (hsum i).comp_injective (add_right_injective (i.1 * b + b)))
    (fun i k ↦ by rw [delayoffSetupServers_def]; exact Nat.min_le_right _ _)
    (fun i ↦ by rw [delayoffServerMarginal_def]; exact tsum_nat_shift_le (hpi i) (hsum i) _)
    hnorm

/-- Helper lemma: shifting an infinite series by `m` leaves the `tsum` unchanged whenever the
first `m` terms vanish, without requiring a `Summable` hypothesis. -/
private theorem tsum_shift_of_lt_eq_zero {f : ℕ → ℝ} {m : ℕ}
    (hzero : ∀ j < m, f j = 0) :
    (∑' j : ℕ, f j) = ∑' k : ℕ, f (m + k) := by
  have hsum_zero : ∑ j ∈ Finset.range m, f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hzero j (Finset.mem_range.mp hj)
  have hiff : ∀ a : ℝ, HasSum (fun k : ℕ ↦ f (m + k)) a ↔ HasSum f a := by
    intro a
    have hcomm : (fun k : ℕ ↦ f (m + k)) = (fun k : ℕ ↦ f (k + m)) := by
      ext k
      rw [add_comm]
    rw [hcomm, hasSum_nat_add_iff m, hsum_zero, add_zero]
  by_cases h : Summable f
  · exact ((hiff (∑' j : ℕ, f j)).mpr h.hasSum).tsum_eq.symm
  · have h' : ¬ Summable (fun k : ℕ ↦ f (m + k)) := fun ⟨a, ha⟩ ↦ h ⟨a, (hiff a).mp ha⟩
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

/-- Immediate-turnoff reduction for `E[I]`: when the gray idle states `j < i * b` carry zero
probability mass, the mean number of idle servers vanishes. -/
theorem delayoffMeanIdle_eq_zero_of_supported {c b : ℕ} {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffMeanIdle c b pi = 0 := by
  rw [delayoffMeanIdle_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hzero i j (Finset.mem_range.mp hj), mul_zero]

/-- Immediate-turnoff reduction for server marginals: when `pi i j = 0` for all `j < i * b`,
`delayoffServerMarginal` coincides with `setBatchServerMarginal`. -/
theorem delayoffServerMarginal_eq_setBatchServerMarginal_of_supported {c b : ℕ}
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffServerMarginal c pi = setBatchServerMarginal c b pi := by
  ext i
  rw [delayoffServerMarginal_def, setBatchServerMarginal_def]
  exact tsum_shift_of_lt_eq_zero (hzero i)

/-- Immediate-turnoff reduction for `E[B]`: when `pi i j = 0` for all `j < i * b`,
`delayoffMeanBusy` reduces to `setBatchMeanBusy`. -/
theorem delayoffMeanBusy_eq_setBatchMeanBusy_of_supported {c b : ℕ}
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffMeanBusy c b pi = setBatchMeanBusy c b pi := by
  rw [delayoffMeanBusy_def, setBatchMeanBusy_def,
    delayoffServerMarginal_eq_setBatchServerMarginal_of_supported hzero,
    delayoffMeanIdle_eq_zero_of_supported hzero, sub_zero]

/-- Immediate-turnoff reduction for `E[N]`: when `pi i j = 0` for all `j < i * b`,
`delayoffMeanJobs` reduces to `setBatchMeanJobs`. -/
theorem delayoffMeanJobs_eq_setBatchMeanJobs_of_supported {c b : ℕ}
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffMeanJobs c pi = setBatchMeanJobs c b pi := by
  rw [delayoffMeanJobs_def, setBatchMeanJobs_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact tsum_shift_of_lt_eq_zero (f := fun j : ℕ ↦ (j : ℝ) * pi i j) fun j hj ↦ by
    rw [hzero i j hj, mul_zero]

/-- Immediate-turnoff reduction for `E[W]`: when `pi i j = 0` for all `j < i * b`,
`delayoffMeanResponseTime` reduces to `setBatchMeanResponseTime`. -/
theorem delayoffMeanResponseTime_eq_setBatchMeanResponseTime_of_supported {c b : ℕ} (lam : ℝ)
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffMeanResponseTime c lam pi = setBatchMeanResponseTime c b lam pi := by
  rw [delayoffMeanResponseTime_def, setBatchMeanResponseTime_def,
    delayoffMeanJobs_eq_setBatchMeanJobs_of_supported hzero]

/-- Immediate-turnoff reduction for mean power consumption `Cost`: when `pi i j = 0` for all
`j < i * b`, `delayoffMeanPower` reduces to `setBatchMeanPower`. -/
theorem delayoffMeanPower_eq_setBatchMeanPower_of_supported {c b : ℕ} (mu Cb Cs Ci : ℝ)
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffMeanPower c b mu Cb Cs Ci pi = setBatchMeanPower c b mu Cb Cs pi := by
  rw [delayoffMeanPower_def, setBatchMeanPower_def,
    delayoffMeanBusy_eq_setBatchMeanBusy_of_supported hzero,
    delayoffMeanSetup_eq_setBatchMeanSetup,
    delayoffMeanIdle_eq_zero_of_supported hzero, mul_zero, add_zero]

/-- Immediate-turnoff reduction for `ERP`: when `pi i j = 0` for all `j < i * b`, `delayoffERP`
reduces to `setBatchERP`. -/
theorem delayoffERP_eq_setBatchERP_of_supported {c b : ℕ} (lam mu Cb Cs Ci : ℝ)
    {pi : Fin (c + 1) → ℕ → ℝ}
    (hzero : ∀ i : Fin (c + 1), ∀ j < i.1 * b, pi i j = 0) :
    delayoffERP c b lam mu Cb Cs Ci pi = setBatchERP c b lam mu Cb Cs pi := by
  rw [delayoffERP_def, setBatchERP_def,
    delayoffMeanResponseTime_eq_setBatchMeanResponseTime_of_supported lam hzero,
    delayoffMeanPower_eq_setBatchMeanPower_of_supported mu Cb Cs Ci hzero]

end Papers.arxiv_2610_04881
