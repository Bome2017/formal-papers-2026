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

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Server Batch-Service Queueing Models with Setup Times

This module formalizes the state spaces, server state partitions (busy/active, idle, setup, and
off server counts), batch-size selection rules, and traffic intensity / stability conditions for
the three multi-server batch-service queueing models with exponential setup times from Section 3
of Le-Anh and Phung-Duc (`arXiv:2610.04881v1`):

1. `M/M/c/SET--BATCH` and finite-buffer `M/M/c/K/SET--BATCH`, where idle servers shut down
   immediately when fewer than `b` waiting jobs remain, and the number of servers in setup mode
   in state `(i, j)` is `min ((j - i * b) / b) (c - i)`.
2. `M/M/c/SET--BATCH/Delayoff`, where servers without an available batch remain idle for an
   exponentially distributed delayoff time before turning off, yielding the three regimes
   `j ≥ (i + 1) * b`, `j < i * b` (gray states), and `i * b ≤ j < (i + 1) * b`.
3. `M/M/c/SET--BATCH/Dynamic`, where a server initiates setup once at least `b₁` jobs wait in the
   queue and serves a batch of size `min j b₂ ∈ [b₁, b₂]`, with setup server count
   `min (j / b₂ + min ((j % b₂) / b₁) 1) (c - i)` stabilizing to `c - i` for all queue lengths
   `j ≥ b₁ + (c - 1) * b₂`.

## Main declarations

* `Papers.arxiv_2610_04881.IsSetBatchStable`: stability condition `lam < c * b * mu`.
* `Papers.arxiv_2610_04881.setBatchTrafficIntensity`,
  `Papers.arxiv_2610_04881.noBatchTrafficIntensity`: batch-service and unbatched traffic
  intensities `rho = lam / (c * b * mu)` and `rho_w = lam / (c * mu)`.
* `Papers.arxiv_2610_04881.IsSetBatchState`, `Papers.arxiv_2610_04881.IsFinSetBatchState`,
  `Papers.arxiv_2610_04881.setBatchStateSpace`, `Papers.arxiv_2610_04881.finSetBatchStateSpace`:
  infinite- and finite-buffer state spaces for `M/M/c/SET--BATCH`.
* `Papers.arxiv_2610_04881.setBatchSetupServers`, `Papers.arxiv_2610_04881.setBatchOffServers`:
  setup and powered-off server counts in `M/M/c/SET--BATCH`.
* `Papers.arxiv_2610_04881.delayoffStateSpace`,
  `Papers.arxiv_2610_04881.delayoffSetupServers`,
  `Papers.arxiv_2610_04881.delayoffIdleServers`,
  `Papers.arxiv_2610_04881.delayoffBusyServers`,
  `Papers.arxiv_2610_04881.delayoffOffServers`,
  `Papers.arxiv_2610_04881.delayoff_regime_ge_succ_mul`,
  `Papers.arxiv_2610_04881.delayoff_regime_lt_mul`,
  `Papers.arxiv_2610_04881.delayoff_regime_band`: state space and three-regime server partition
  for `M/M/c/SET--BATCH/Delayoff`.
* `Papers.arxiv_2610_04881.dynamicSetupDemand`,
  `Papers.arxiv_2610_04881.dynamicSetupServers`,
  `Papers.arxiv_2610_04881.dynamicOffServers`,
  `Papers.arxiv_2610_04881.dynamicBatchSize`,
  `Papers.arxiv_2610_04881.dynamicSetupServers_eq_sub_of_ge_threshold`: setup server count,
  batch-size rule, and homogeneous threshold stabilization for `M/M/c/SET--BATCH/Dynamic`.

## Source correspondence

* Section 3 (`\label{sec3}`, lines 109–155) and Figures 1–3: state spaces, server partitions,
  three delayoff regimes, dynamic batch-size
  rule, and concrete state-transition benchmarks.
* Section 4 (`\label{sec4}`, lines 160–163, 226, 248–251, 356–359, 438–441, 502) and Section 6
  (`\label{sec6.1}`, lines 811, 839, 913): stability condition and traffic intensity ratios.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04881

/-! ### 1. System Stability and Traffic Intensity -/

/-- Stability condition `lam < c * b * mu` for a multi-server batch-service queue with `c`
servers, maximum batch size `b`, Poisson arrival rate `lam`, and batch service rate `mu`
(Section 4.1, line 160; Section 4.2, line 356; Section 4.3, line 438). -/
def IsSetBatchStable (c b : ℕ) (lam mu : ℝ) : Prop :=
  lam < (c : ℝ) * (b : ℝ) * mu

/-- Traffic intensity `rho = lam / (c * b * mu)` for a multi-server batch-service queue
(Section 6.1, line 811; Section 6.2, line 913). -/
noncomputable def setBatchTrafficIntensity (c b : ℕ) (lam mu : ℝ) : ℝ :=
  lam / ((c : ℝ) * (b : ℝ) * mu)

/-- Traffic intensity `rho_w = lam / (c * mu)` for the corresponding multi-server setup queue
operating without batching (`b = 1`) (Section 6.1, line 839). -/
noncomputable def noBatchTrafficIntensity (c : ℕ) (lam mu : ℝ) : ℝ :=
  lam / ((c : ℝ) * mu)

@[simp, grind =]
theorem isSetBatchStable_iff (c b : ℕ) (lam mu : ℝ) :
    IsSetBatchStable c b lam mu ↔ lam < (c : ℝ) * (b : ℝ) * mu :=
  Iff.rfl

@[grind =]
theorem setBatchTrafficIntensity_def (c b : ℕ) (lam mu : ℝ) :
    setBatchTrafficIntensity c b lam mu = lam / ((c : ℝ) * (b : ℝ) * mu) :=
  by rfl

@[grind =]
theorem noBatchTrafficIntensity_def (c : ℕ) (lam mu : ℝ) :
    noBatchTrafficIntensity c lam mu = lam / ((c : ℝ) * mu) :=
  by rfl

/-- With batch size `b = 1`, the batch-service traffic intensity coincides with the unbatched
traffic intensity `rho_w = lam / (c * mu)`. -/
@[simp]
theorem setBatchTrafficIntensity_one_batch (c : ℕ) (lam mu : ℝ) :
    setBatchTrafficIntensity c 1 lam mu = noBatchTrafficIntensity c lam mu := by
  simp [setBatchTrafficIntensity, noBatchTrafficIntensity]

/-- The batch-service traffic intensity `rho = lam / (c * b * mu)` equals the unbatched traffic
intensity `rho_w = lam / (c * mu)` divided by the batch size `b`. -/
theorem setBatchTrafficIntensity_eq_div_batch (c b : ℕ) (hb : b ≠ 0) (lam mu : ℝ) :
    setBatchTrafficIntensity c b lam mu = noBatchTrafficIntensity c lam mu / (b : ℝ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [eq_div_iff hb', setBatchTrafficIntensity, noBatchTrafficIntensity,
    mul_right_comm (c : ℝ) (b : ℝ) mu, ← div_div, div_mul_cancel₀ _ hb']

/-- For positive server count `c`, batch size `b`, and service rate `mu`, the traffic intensity
`rho = lam / (c * b * mu)` is strictly less than `1` if and only if `lam < c * b * mu`. -/
theorem setBatchTrafficIntensity_lt_one_iff {c b : ℕ} {lam mu : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hmu : 0 < mu) :
    setBatchTrafficIntensity c b lam mu < 1 ↔ IsSetBatchStable c b lam mu := by
  rw [setBatchTrafficIntensity_def, isSetBatchStable_iff, div_lt_one (by positivity)]

/-- For positive `c`, `b`, `lam`, `mu`, `rho = lam / (c * b * mu)` is strictly positive. -/
theorem setBatchTrafficIntensity_pos {c b : ℕ} {lam mu : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hlam : 0 < lam) (hmu : 0 < mu) :
    0 < setBatchTrafficIntensity c b lam mu := by
  rw [setBatchTrafficIntensity_def]
  positivity

/-- For positive `c`, `lam`, `mu`, `rho_w = lam / (c * mu)` is strictly positive. -/
theorem noBatchTrafficIntensity_pos {c : ℕ} {lam mu : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hmu : 0 < mu) :
    0 < noBatchTrafficIntensity c lam mu := by
  rw [noBatchTrafficIntensity_def]
  positivity

/-! ### 2. `M/M/c/SET--BATCH` and Finite-Buffer `M/M/c/K/SET--BATCH` -/

/-- State space predicate `i ≤ c ∧ i * b ≤ j` for the `M/M/c/SET--BATCH` Markov chain
(Section 4.1, line 162). -/
def IsSetBatchState (c b i j : ℕ) : Prop :=
  i ≤ c ∧ i * b ≤ j

/-- State space `S = {(i, j) | 0 ≤ i ≤ c, j ≥ i * b}` for `M/M/c/SET--BATCH`
(Section 4.1, line 162). -/
def setBatchStateSpace (c b : ℕ) : Set (ℕ × ℕ) :=
  {p | IsSetBatchState c b p.1 p.2}

/-- State space predicate `i ≤ c ∧ i * b ≤ j ∧ j ≤ K` for the finite-buffer
`M/M/c/K/SET--BATCH` Markov chain with buffer capacity `K` (Section 4.1, line 250). -/
def IsFinSetBatchState (c b K i j : ℕ) : Prop :=
  i ≤ c ∧ i * b ≤ j ∧ j ≤ K

/-- State space `S = {(i, j) | 0 ≤ i ≤ c, i * b ≤ j ≤ K}` for `M/M/c/K/SET--BATCH`
(Section 4.1, line 250). -/
def finSetBatchStateSpace (c b K : ℕ) : Set (ℕ × ℕ) :=
  {p | IsFinSetBatchState c b K p.1 p.2}

/-- Number of servers in setup mode `min ((j - i * b) / b) (c - i)` in state `(i, j)` of the
`M/M/c/SET--BATCH` queue with `c` servers and batch size `b` (Section 3.1, line 115). -/
@[expose] def setBatchSetupServers (c b i j : ℕ) : ℕ :=
  min ((j - i * b) / b) (c - i)

/-- Integer-valued setup server count `min ((j - i * b) / b) (c - i)` for `M/M/c/SET--BATCH`. -/
def setBatchSetupServersInt (c b i j : ℤ) : ℤ :=
  min ((j - i * b) / b) (c - i)

/-- Number of powered-off servers `c - i - setBatchSetupServers c b i j` in state `(i, j)` of
`M/M/c/SET--BATCH`. -/
def setBatchOffServers (c b i j : ℕ) : ℕ :=
  c - i - setBatchSetupServers c b i j

@[simp, grind =]
theorem isSetBatchState_iff (c b i j : ℕ) :
    IsSetBatchState c b i j ↔ i ≤ c ∧ i * b ≤ j :=
  Iff.rfl

@[simp, grind =]
theorem mem_setBatchStateSpace_iff (c b : ℕ) (p : ℕ × ℕ) :
    p ∈ setBatchStateSpace c b ↔ IsSetBatchState c b p.1 p.2 :=
  Iff.rfl

@[simp, grind =]
theorem isFinSetBatchState_iff (c b K i j : ℕ) :
    IsFinSetBatchState c b K i j ↔ i ≤ c ∧ i * b ≤ j ∧ j ≤ K :=
  Iff.rfl

@[simp, grind =]
theorem mem_finSetBatchStateSpace_iff (c b K : ℕ) (p : ℕ × ℕ) :
    p ∈ finSetBatchStateSpace c b K ↔ IsFinSetBatchState c b K p.1 p.2 :=
  Iff.rfl

/-- A pair `(i, j)` belongs to the finite-buffer state space iff it belongs to the infinite-buffer
state space and satisfies `j ≤ K`. -/
theorem isFinSetBatchState_iff_isSetBatchState_and_le (c b K i j : ℕ) :
    IsFinSetBatchState c b K i j ↔ IsSetBatchState c b i j ∧ j ≤ K := by
  simp [IsFinSetBatchState, IsSetBatchState, and_assoc]

@[grind =]
theorem setBatchSetupServers_def (c b i j : ℕ) :
    setBatchSetupServers c b i j = min ((j - i * b) / b) (c - i) :=
  by rfl

@[grind =]
theorem setBatchSetupServersInt_def (c b i j : ℤ) :
    setBatchSetupServersInt c b i j = min ((j - i * b) / b) (c - i) :=
  by rfl

@[grind =]
theorem setBatchOffServers_def (c b i j : ℕ) :
    setBatchOffServers c b i j = c - i - setBatchSetupServers c b i j :=
  by rfl

/-- On any admissible `M/M/c/SET--BATCH` state (`i ≤ c` and `i * b ≤ j`), the natural-number
setup server count casts to the integer formula `min ((j - i * b) / b) (c - i)`. -/
theorem natCast_setBatchSetupServers_eq_int {c b i j : ℕ} (hi : i ≤ c) (hij : i * b ≤ j) :
    (setBatchSetupServers c b i j : ℤ) = setBatchSetupServersInt c b i j := by
  rw [setBatchSetupServers_def, setBatchSetupServersInt_def, Nat.cast_min,
    Int.natCast_ediv, Nat.cast_sub hij, Nat.cast_mul, Nat.cast_sub hi]

/-- On any state with `i * b ≤ j` and `0 < b`, `min ((j - i * b) / b) (c - i)` simplifies to
`min (j / b - i) (c - i)`. -/
theorem setBatchSetupServers_eq_min_div_sub {c b i j : ℕ} (hb : 0 < b) (hij : i * b ≤ j) :
    setBatchSetupServers c b i j = min (j / b - i) (c - i) := by
  rw [setBatchSetupServers_def]
  congr 1
  have hdiv : (j - i * b) / b + i = j / b := by
    calc
      (j - i * b) / b + i = (j - i * b + i * b) / b := (Nat.add_mul_div_right _ _ hb).symm
      _ = j / b := by rw [Nat.sub_add_cancel hij]
  exact Nat.eq_sub_of_add_eq hdiv

/-- The number of setup servers in `M/M/c/SET--BATCH` never exceeds `c - i`. -/
theorem setBatchSetupServers_le_sub (c b i j : ℕ) :
    setBatchSetupServers c b i j ≤ c - i :=
  Nat.min_le_right _ _

/-- In any state with `i ≤ c`, the `c` servers partition into active, setup, and powered-off
servers. -/
theorem active_add_setBatchSetup_add_off {c b i j : ℕ} (hi : i ≤ c) :
    i + setBatchSetupServers c b i j + setBatchOffServers c b i j = c := by
  have hle : setBatchSetupServers c b i j ≤ c - i := setBatchSetupServers_le_sub c b i j
  rw [setBatchOffServers_def]
  omega

/-- When `j < (i + 1) * b`, no servers are in setup mode in `M/M/c/SET--BATCH`. -/
theorem setBatchSetupServers_eq_zero_of_lt {c b i j : ℕ}
    (hb : 0 < b) (hj : j < (i + 1) * b) :
    setBatchSetupServers c b i j = 0 := by
  have hsub : j - i * b < b := by
    rw [Nat.add_one_mul] at hj
    omega
  have hdiv : (j - i * b) / b = 0 := Nat.div_eq_of_lt hsub
  simp [setBatchSetupServers, hdiv]

/-- When all `c` servers are already active (`i = c`), no servers are in setup mode. -/
@[simp]
theorem setBatchSetupServers_self (c b j : ℕ) :
    setBatchSetupServers c b c j = 0 := by
  simp [setBatchSetupServers]

/-- In the homogeneous regime `j ≥ c * b` (with `0 < b` and `i ≤ c`), all `c - i` non-active
servers are in setup mode in `M/M/c/SET--BATCH`. -/
theorem setBatchSetupServers_eq_sub_of_ge {c b i j : ℕ}
    (hb : 0 < b) (hi : i ≤ c) (hj : c * b ≤ j) :
    setBatchSetupServers c b i j = c - i := by
  rw [setBatchSetupServers_def, Nat.min_eq_right]
  have hmul : (c - i) * b ≤ j - i * b := by
    apply Nat.le_sub_of_add_le
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
    exact hj
  calc
    c - i = (c - i) * b / b := (Nat.mul_div_cancel (c - i) hb).symm
    _ ≤ (j - i * b) / b := Nat.div_le_div_right hmul

/-- For `0 < b`, `(i, j)` belongs to the `M/M/c/SET--BATCH` state space iff `i ≤ min (j / b) c`. -/
theorem isSetBatchState_iff_le_min {c b i j : ℕ} (hb : 0 < b) :
    IsSetBatchState c b i j ↔ i ≤ min (j / b) c := by
  rw [isSetBatchState_iff, Nat.le_min, ← Nat.le_div_iff_mul_le hb, and_comm]

/-! ### 3. `M/M/c/SET--BATCH/Delayoff` -/

/-- State space `S = {(i, j) | 0 ≤ i ≤ c, j ∈ ℕ}` for `M/M/c/SET--BATCH/Delayoff` and
`M/M/c/SET--BATCH/Dynamic` (Section 4.2, line 358; Section 4.3, line 440). -/
def delayoffStateSpace (c : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ≤ c}

/-- Integer-valued setup server count `max (min ((j - i * b) / b) (c - i)) 0` in state `(i, j)`
of `M/M/c/SET--BATCH/Delayoff` (Section 3.2, line 131). -/
def delayoffSetupServersInt (c b i j : ℤ) : ℤ :=
  max (min ((j - i * b) / b) (c - i)) 0

/-- Natural-number setup server count `min ((j - i * b) / b) (c - i)` in state `(i, j)` of
`M/M/c/SET--BATCH/Delayoff`. -/
@[expose] def delayoffSetupServers (c b i j : ℕ) : ℕ :=
  min ((j - i * b) / b) (c - i)

/-- Integer-valued idle server count `max (i - j / b) 0` in state `(i, j)` of
`M/M/c/SET--BATCH/Delayoff` (Section 3.2, line 133). -/
def delayoffIdleServersInt (b i j : ℤ) : ℤ :=
  max (i - j / b) 0

/-- Natural-number idle server count `i - j / b` in state `(i, j)` of
`M/M/c/SET--BATCH/Delayoff`. -/
@[expose] def delayoffIdleServers (b i j : ℕ) : ℕ :=
  i - j / b

/-- Number of busy servers `min i (j / b)` among the `i` active (busy or idle) servers in state
`(i, j)` of `M/M/c/SET--BATCH/Delayoff`. -/
def delayoffBusyServers (b i j : ℕ) : ℕ :=
  min i (j / b)

/-- Number of powered-off servers `c - i - delayoffSetupServers c b i j` in state `(i, j)` of
`M/M/c/SET--BATCH/Delayoff`. -/
def delayoffOffServers (c b i j : ℕ) : ℕ :=
  c - i - delayoffSetupServers c b i j

@[simp, grind =]
theorem mem_delayoffStateSpace_iff (c : ℕ) (p : ℕ × ℕ) :
    p ∈ delayoffStateSpace c ↔ p.1 ≤ c :=
  Iff.rfl

@[grind =]
theorem delayoffSetupServersInt_def (c b i j : ℤ) :
    delayoffSetupServersInt c b i j = max (min ((j - i * b) / b) (c - i)) 0 :=
  by rfl

@[grind =]
theorem delayoffSetupServers_def (c b i j : ℕ) :
    delayoffSetupServers c b i j = min ((j - i * b) / b) (c - i) :=
  by rfl

@[grind =]
theorem delayoffIdleServersInt_def (b i j : ℤ) :
    delayoffIdleServersInt b i j = max (i - j / b) 0 :=
  by rfl

@[grind =]
theorem delayoffIdleServers_def (b i j : ℕ) :
    delayoffIdleServers b i j = i - j / b :=
  by rfl

@[grind =]
theorem delayoffBusyServers_def (b i j : ℕ) :
    delayoffBusyServers b i j = min i (j / b) :=
  by rfl

@[grind =]
theorem delayoffOffServers_def (c b i j : ℕ) :
    delayoffOffServers c b i j = c - i - delayoffSetupServers c b i j :=
  by rfl

/-- For `0 < b` and `i ≤ c`, the natural-number setup server count `delayoffSetupServers` casts
to `max (min ((j - i * b) / b) (c - i)) 0` across all states `(i, j)`. -/
theorem natCast_delayoffSetupServers_eq_int {c b i j : ℕ} (hb : 0 < b) (hi : i ≤ c) :
    (delayoffSetupServers c b i j : ℤ) = delayoffSetupServersInt c b i j := by
  have hb_ne : (b : ℤ) ≠ 0 := by positivity
  have hdiv_int : ((j : ℤ) - (i : ℤ) * (b : ℤ)) / (b : ℤ) = ((j / b : ℕ) : ℤ) - (i : ℤ) := by
    have hrewrite : (j : ℤ) - (i : ℤ) * (b : ℤ) = (j : ℤ) + (-(i : ℤ)) * (b : ℤ) := by ring
    rw [hrewrite, Int.add_mul_ediv_right _ _ hb_ne, ← Int.natCast_ediv]
    ring
  by_cases hij : i * b ≤ j
  · have hsetup : delayoffSetupServers c b i j = min (j / b - i) (c - i) :=
      setBatchSetupServers_eq_min_div_sub hb hij
    have hij_div : i ≤ j / b := (Nat.le_div_iff_mul_le hb).mpr hij
    rw [hsetup, delayoffSetupServersInt_def, hdiv_int, Nat.cast_min,
      Nat.cast_sub hij_div, Nat.cast_sub hi]
    omega
  · have hlt : j < i * b := Nat.lt_of_not_ge hij
    have hlt_div : j / b < i := (Nat.div_lt_iff_lt_mul hb).mpr hlt
    have hsub0 : j - i * b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [delayoffSetupServers_def, hsub0, Nat.zero_div, Nat.zero_min, Nat.cast_zero,
      delayoffSetupServersInt_def, hdiv_int]
    omega

/-- For all `b, i, j : ℕ`, `delayoffIdleServers b i j` casts to `max (i - j / b) 0`. -/
theorem natCast_delayoffIdleServers_eq_int (b i j : ℕ) :
    (delayoffIdleServers b i j : ℤ) = delayoffIdleServersInt b i j := by
  rw [delayoffIdleServers_def, delayoffIdleServersInt_def, ← Int.natCast_ediv]
  omega

/-- The `i` active servers partition into busy servers and idle servers. -/
theorem delayoffBusyServers_add_idle (b i j : ℕ) :
    delayoffBusyServers b i j + delayoffIdleServers b i j = i := by
  rw [delayoffBusyServers_def, delayoffIdleServers_def]
  omega

/-- In any state `(i, j)` with `i ≤ c`, all `c` servers partition into busy, idle, setup, and
powered-off servers. -/
theorem delayoffBusy_add_idle_add_setup_add_off {c b i j : ℕ} (hi : i ≤ c) :
    delayoffBusyServers b i j + delayoffIdleServers b i j +
      delayoffSetupServers c b i j + delayoffOffServers c b i j = c := by
  have hbi : delayoffBusyServers b i j + delayoffIdleServers b i j = i :=
    delayoffBusyServers_add_idle b i j
  have hle : delayoffSetupServers c b i j ≤ c - i := Nat.min_le_right _ _
  rw [hbi, delayoffOffServers_def]
  omega

/-- First delayoff regime (`j ≥ (i + 1) * b`, Section 3.2, lines 134–136): setup server count is
`min ((j - i * b) / b) (c - i)` and there are no idle servers. -/
theorem delayoff_regime_ge_succ_mul {c b i j : ℕ} (hb : 0 < b) (hj : (i + 1) * b ≤ j) :
    delayoffSetupServers c b i j = min ((j - i * b) / b) (c - i) ∧
      delayoffIdleServers b i j = 0 := by
  refine ⟨rfl, ?_⟩
  rw [delayoffIdleServers_def, Nat.sub_eq_zero_iff_le, Nat.le_div_iff_mul_le hb]
  have hle : i * b ≤ (i + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ i)
  exact le_trans hle hj

/-- Second delayoff regime (`j < i * b`, gray states, Section 3.2, lines 137–138): there are
`i - j / b > 0` idle servers and no setup servers. -/
theorem delayoff_regime_lt_mul {c b i j : ℕ} (hb : 0 < b) (hj : j < i * b) :
    delayoffIdleServers b i j = i - j / b ∧
      0 < delayoffIdleServers b i j ∧
      delayoffSetupServers c b i j = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [delayoffIdleServers_def, Nat.sub_pos_iff_lt, Nat.div_lt_iff_lt_mul hb]
    exact hj
  · have hsub : j - i * b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hj)
    simp [delayoffSetupServers, hsub]

/-- Third delayoff regime (`i * b ≤ j < (i + 1) * b`, Section 3.2, line 139): neither setup
servers nor idle servers are present. -/
theorem delayoff_regime_band {c b i j : ℕ}
    (hb : 0 < b) (hlo : i * b ≤ j) (hhi : j < (i + 1) * b) :
    delayoffSetupServers c b i j = 0 ∧ delayoffIdleServers b i j = 0 := by
  refine ⟨setBatchSetupServers_eq_zero_of_lt hb hhi, ?_⟩
  rw [delayoffIdleServers_def, Nat.sub_eq_zero_iff_le, Nat.le_div_iff_mul_le hb]
  exact hlo

/-- Setup servers and idle servers never coexist in `M/M/c/SET--BATCH/Delayoff`. -/
theorem delayoffSetupServers_eq_zero_or_idle_eq_zero (c b i j : ℕ) :
    delayoffSetupServers c b i j = 0 ∨ delayoffIdleServers b i j = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · left
    simp [delayoffSetupServers]
  · by_cases hij : i * b ≤ j
    · right
      rw [delayoffIdleServers_def, Nat.sub_eq_zero_iff_le, Nat.le_div_iff_mul_le hb]
      exact hij
    · left
      have hsub : j - i * b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hij)
      simp [delayoffSetupServers, hsub]

/-! ### 4. `M/M/c/SET--BATCH/Dynamic` -/

/-- Uncapped number of servers demanded for setup `j / b₂ + min ((j % b₂) / b₁) 1` when `j` jobs
wait in the queue under dynamic batch sizing `[b₁, b₂]` (Section 3.3, line 149). -/
@[expose] def dynamicSetupDemand (b₁ b₂ j : ℕ) : ℕ :=
  j / b₂ + min ((j % b₂) / b₁) 1

/-- Number of servers in setup mode `min (j / b₂ + min ((j % b₂) / b₁) 1) (c - i)` in state
`(i, j)` of `M/M/c/SET--BATCH/Dynamic` (Section 3.3, line 149). -/
@[expose] def dynamicSetupServers (c b₁ b₂ i j : ℕ) : ℕ :=
  min (dynamicSetupDemand b₁ b₂ j) (c - i)

/-- Number of powered-off servers `c - i - dynamicSetupServers c b₁ b₂ i j` in state `(i, j)` of
`M/M/c/SET--BATCH/Dynamic`. -/
def dynamicOffServers (c b₁ b₂ i j : ℕ) : ℕ :=
  c - i - dynamicSetupServers c b₁ b₂ i j

/-- Batch size `min j b₂` taken into service when `j` jobs wait in the queue in
`M/M/c/SET--BATCH/Dynamic` (Section 3.3, line 147). -/
@[expose] def dynamicBatchSize (b₂ j : ℕ) : ℕ :=
  min j b₂

@[grind =]
theorem dynamicSetupDemand_def (b₁ b₂ j : ℕ) :
    dynamicSetupDemand b₁ b₂ j = j / b₂ + min ((j % b₂) / b₁) 1 :=
  by rfl

@[grind =]
theorem dynamicSetupServers_def (c b₁ b₂ i j : ℕ) :
    dynamicSetupServers c b₁ b₂ i j = min (dynamicSetupDemand b₁ b₂ j) (c - i) :=
  by rfl

@[grind =]
theorem dynamicOffServers_def (c b₁ b₂ i j : ℕ) :
    dynamicOffServers c b₁ b₂ i j = c - i - dynamicSetupServers c b₁ b₂ i j :=
  by rfl

@[grind =]
theorem dynamicBatchSize_def (b₂ j : ℕ) :
    dynamicBatchSize b₂ j = min j b₂ :=
  by rfl

/-- The number of setup servers in `M/M/c/SET--BATCH/Dynamic` never exceeds `c - i`. -/
theorem dynamicSetupServers_le_sub (c b₁ b₂ i j : ℕ) :
    dynamicSetupServers c b₁ b₂ i j ≤ c - i :=
  Nat.min_le_right _ _

/-- When all `c` servers are already busy (`i = c`), no servers are in setup mode in
`M/M/c/SET--BATCH/Dynamic`. -/
@[simp]
theorem dynamicSetupServers_self (c b₁ b₂ j : ℕ) :
    dynamicSetupServers c b₁ b₂ c j = 0 := by
  simp [dynamicSetupServers_def]

/-- In any state `(i, j)` with `i ≤ c`, the `c` servers partition into active, setup, and
powered-off servers. -/
theorem active_add_dynamicSetup_add_off {c b₁ b₂ i j : ℕ} (hi : i ≤ c) :
    i + dynamicSetupServers c b₁ b₂ i j + dynamicOffServers c b₁ b₂ i j = c := by
  have hle : dynamicSetupServers c b₁ b₂ i j ≤ c - i := dynamicSetupServers_le_sub c b₁ b₂ i j
  rw [dynamicOffServers_def]
  omega

/-- When `j < b₁ ≤ b₂`, the dynamic setup demand is `0`. -/
theorem dynamicSetupDemand_eq_zero_of_lt {b₁ b₂ j : ℕ} (hb : b₁ ≤ b₂) (hj : j < b₁) :
    dynamicSetupDemand b₁ b₂ j = 0 := by
  have hj₂ : j < b₂ := lt_of_lt_of_le hj hb
  rw [dynamicSetupDemand_def, Nat.div_eq_of_lt hj₂, Nat.mod_eq_of_lt hj₂,
    Nat.div_eq_of_lt hj, Nat.zero_min]

/-- When `j < b₁ ≤ b₂`, no servers are in setup mode in `M/M/c/SET--BATCH/Dynamic`. -/
theorem dynamicSetupServers_eq_zero_of_lt {c b₁ b₂ i j : ℕ} (hb : b₁ ≤ b₂) (hj : j < b₁) :
    dynamicSetupServers c b₁ b₂ i j = 0 := by
  rw [dynamicSetupServers_def, dynamicSetupDemand_eq_zero_of_lt hb hj, Nat.zero_min]

/-- When `0 < b₁ ≤ j < b₂`, `dynamicSetupDemand b₁ b₂ j = 1`. -/
theorem dynamicSetupDemand_eq_one_of_band {b₁ b₂ j : ℕ}
    (hb₁ : 0 < b₁) (hlo : b₁ ≤ j) (hhi : j < b₂) :
    dynamicSetupDemand b₁ b₂ j = 1 := by
  rw [dynamicSetupDemand_def, Nat.div_eq_of_lt hhi, Nat.mod_eq_of_lt hhi, zero_add,
    Nat.min_eq_right]
  exact (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hlo)

/-- When `0 < b₁ ≤ j < b₂`, `dynamicSetupServers c b₁ b₂ i j = min 1 (c - i)`. -/
theorem dynamicSetupServers_eq_min_one_of_band {c b₁ b₂ i j : ℕ}
    (hb₁ : 0 < b₁) (hlo : b₁ ≤ j) (hhi : j < b₂) :
    dynamicSetupServers c b₁ b₂ i j = min 1 (c - i) := by
  rw [dynamicSetupServers_def, dynamicSetupDemand_eq_one_of_band hb₁ hlo hhi]

/-- Homogeneous threshold for `M/M/c/SET--BATCH/Dynamic` (Section 4.3, line 502): for `0 < c`,
`0 < b₁ ≤ b₂`, and `j ≥ b₁ + (c - 1) * b₂`, `c ≤ dynamicSetupDemand b₁ b₂ j`. -/
theorem le_dynamicSetupDemand_of_ge_threshold {c b₁ b₂ j : ℕ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hj : b₁ + (c - 1) * b₂ ≤ j) :
    c ≤ dynamicSetupDemand b₁ b₂ j := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  rw [dynamicSetupDemand_def]
  have hdiv_ge : c - 1 ≤ j / b₂ := by
    rw [Nat.le_div_iff_mul_le hb₂]
    omega
  by_cases hdiv_c : c ≤ j / b₂
  · exact le_trans hdiv_c (Nat.le_add_right _ _)
  · have hdiv_eq : j / b₂ = c - 1 := by omega
    have hmod_ge : b₁ ≤ j % b₂ := by
      have hdm : b₂ * (j / b₂) + j % b₂ = j := Nat.div_add_mod j b₂
      rw [hdiv_eq, Nat.mul_comm] at hdm
      omega
    have hrem : 1 ≤ (j % b₂) / b₁ :=
      (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hmod_ge)
    have hmin : min ((j % b₂) / b₁) 1 = 1 := Nat.min_eq_right hrem
    rw [hdiv_eq, hmin, Nat.sub_add_cancel hc]

/-- Above the homogeneous threshold `j ≥ b₁ + (c - 1) * b₂`, all `c - i` non-active servers are
in setup mode in `M/M/c/SET--BATCH/Dynamic` (Section 4.3, line 502). -/
theorem dynamicSetupServers_eq_sub_of_ge_threshold {c b₁ b₂ i j : ℕ}
    (hc : 0 < c) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hi : i ≤ c) (hj : b₁ + (c - 1) * b₂ ≤ j) :
    dynamicSetupServers c b₁ b₂ i j = c - i := by
  have hdemand : c ≤ dynamicSetupDemand b₁ b₂ j :=
    le_dynamicSetupDemand_of_ge_threshold hc hb₁ hb hj
  have hsub : c - i ≤ dynamicSetupDemand b₁ b₂ j := by
    have hci : c - i + i = c := Nat.sub_add_cancel hi
    omega
  rw [dynamicSetupServers_def]
  exact Nat.min_eq_right hsub

/-- When `b₁ = b₂ = b > 0`, `dynamicSetupDemand b b j = j / b`. -/
theorem dynamicSetupDemand_same {b j : ℕ} (hb : 0 < b) :
    dynamicSetupDemand b b j = j / b := by
  rw [dynamicSetupDemand_def, Nat.div_eq_of_lt (Nat.mod_lt j hb), Nat.zero_min, add_zero]

/-- When `b₁ = b₂ = b > 0`, `dynamicSetupServers c b b i j = min (j / b) (c - i)`. -/
theorem dynamicSetupServers_same {c b i j : ℕ} (hb : 0 < b) :
    dynamicSetupServers c b b i j = min (j / b) (c - i) := by
  rw [dynamicSetupServers_def, dynamicSetupDemand_same hb]

/-- Whenever `b₁ ≤ j` and `b₁ ≤ b₂`, `dynamicBatchSize b₂ j ∈ [b₁, b₂]`. -/
theorem dynamicBatchSize_mem_Icc {b₁ b₂ j : ℕ} (hb : b₁ ≤ b₂) (hj : b₁ ≤ j) :
    b₁ ≤ dynamicBatchSize b₂ j ∧ dynamicBatchSize b₂ j ≤ b₂ := by
  rw [dynamicBatchSize_def]
  exact ⟨le_min hj hb, Nat.min_le_right j b₂⟩

/-! ### 5. Concrete State-Transition Diagram Benchmarks (Figures 1–3) -/

/-- Concrete setup server counts for the `M/M/c/SET--BATCH` transition diagram with `b = 2` and
`c = 3` (Figure 1). -/
theorem setBatchSetupServers_fig1_examples :
    (List.range 7).map (setBatchSetupServers 3 2 0) = [0, 0, 1, 1, 2, 2, 3] ∧
      ([2, 3, 4, 5, 6].map (setBatchSetupServers 3 2 1)) = [0, 0, 1, 1, 2] := by
  decide

/-- Concrete setup and idle server counts for `M/M/c/SET--BATCH/Delayoff` with `b = 2` and
`c = 3` (Figure 2). -/
theorem delayoffServers_fig2_examples :
    (List.range 7).map (delayoffIdleServers 2 1) = [1, 1, 0, 0, 0, 0, 0] ∧
      (List.range 7).map (delayoffSetupServers 3 2 1) = [0, 0, 0, 0, 1, 1, 2] ∧
      (List.range 7).map (delayoffIdleServers 2 3) = [3, 3, 2, 2, 1, 1, 0] := by
  decide

/-- Concrete setup server counts and post-setup queue lengths for `M/M/c/SET--BATCH/Dynamic` with
`b₁ = 2`, `b₂ = 3`, and `c = 3` (Figure 3). -/
theorem dynamicServers_fig3_examples :
    (List.range 9).map (dynamicSetupServers 3 2 3 0) = [0, 0, 1, 1, 1, 2, 2, 2, 3] ∧
      ([2, 3, 4, 5, 6].map (fun j ↦ j - dynamicBatchSize 3 j)) = [0, 0, 1, 2, 3] := by
  decide

end Papers.arxiv_2610_04881
