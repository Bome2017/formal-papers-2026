module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang,
   "Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
   Beamforming", arXiv:2607.11781 (v1), https://arxiv.org/abs/2607.11781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Downlink Received Signal, SINR, Achievable Rate, and Power Budget

This module formalizes **Section II-C** ("Received Signal", Equations (7)–(8)) of Changhao He and
Xiaojuan Zhang, *"Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
Beamforming"* (`arXiv:2607.11781v1`).

## Main declarations

- `receivedSignal`: downlink received signal `y_k = h_k^H w_k x_k + ∑_{j ≠ k} h_k^H w_j x_j + n_k`
  (Equation (7)).
- `desiredSignalPower`, `multiUserInterferencePower`, `sinr`, `achievableRate`: downlink SINR
  `γ_k` and achievable rate `R_k = log_2(1 + γ_k)` (Equation (8)).
- `totalTransmitPower`, `SatisfiesPowerBudget`: total downlink transmit power
  `∑_k ‖w_k‖^2 ≤ P_{tot}`.
- `interferenceFreeSNR`, `interferenceFreeRate`: single-user interference-free SNR and rate upper
  bounds (`sinr_le_interferenceFreeSNR`, `achievableRate_le_interferenceFreeRate`).
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate
open Finset

/-! ## Section II-C: Downlink Received Signal, SINR, and Achievable Rate -/

/-- **Equation (7)** (`\label{eq:rx}`): Downlink received signal at AGV `k`,
`y_k = h_k^H w_k x_k + ∑_{j ≠ k} h_k^H w_j x_j + n_k`,
where `⟪h_k, w_j⟫_ℂ = ∑_{s,m} conj([h_k]_{s,m}) [w_j]_{s,m} = h_k^H w_j`. -/
noncomputable def receivedSignal {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (x n : Fin K → ℂ) (k : Fin K) : ℂ :=
  ⟪h k, w k⟫_ℂ * x k + (∑ j ∈ univ.erase k, ⟪h k, w j⟫_ℂ * x j) + n k

theorem receivedSignal_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal h w x n k =
      ⟪h k, w k⟫_ℂ * x k + (∑ j ∈ univ.erase k, ⟪h k, w j⟫_ℂ * x j) + n k :=
  by rfl

/-- The desired-plus-interference decomposition of Equation (7) equals the total linear
superposition `∑_j (h_k^H w_j) x_j + n_k`. -/
theorem receivedSignal_eq_sum_all {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal h w x n k = (∑ j : Fin K, ⟪h k, w j⟫_ℂ * x j) + n k := by
  rw [receivedSignal_def,
    Finset.add_sum_erase univ (fun j => ⟪h k, w j⟫_ℂ * x j) (mem_univ k)]

/-- Desired signal power `|h_k^H w_k|^2 = ‖⟪h_k, w_k⟫_ℂ‖^2` at AGV `k` (numerator of
Equation (8)). -/
noncomputable def desiredSignalPower {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) : ℝ :=
  ‖⟪h k, w k⟫_ℂ‖ ^ 2

theorem desiredSignalPower_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    desiredSignalPower h w k = ‖⟪h k, w k⟫_ℂ‖ ^ 2 :=
  by rfl

/-- Multi-user interference power `∑_{j ≠ k} |h_k^H w_j|^2` at AGV `k` (first term in the
denominator of Equation (8)). -/
noncomputable def multiUserInterferencePower {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) : ℝ :=
  ∑ j ∈ univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2

theorem multiUserInterferencePower_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    multiUserInterferencePower h w k = ∑ j ∈ univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2 :=
  by rfl

theorem desiredSignalPower_nonneg {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    0 ≤ desiredSignalPower h w k :=
  sq_nonneg _

theorem multiUserInterferencePower_nonneg {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    0 ≤ multiUserInterferencePower h w k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The multi-user interference power vanishes if and only if every cross-channel inner product
`h_k^H w_j = ⟪h k, w j⟫_ℂ` vanishes for `j ≠ k`. -/
theorem multiUserInterferencePower_eq_zero_iff {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    multiUserInterferencePower h w k = 0 ↔ ∀ j ≠ k, ⟪h k, w j⟫_ℂ = 0 := by
  rw [multiUserInterferencePower_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [mem_erase]

/-- **Equation (8a)** (`\label{eq:sinr}`): Signal-to-interference-plus-noise ratio (SINR)
at AGV `k`: `γ_k = |h_k^H w_k|^2 / (∑_{j ≠ k} |h_k^H w_j|^2 + σ^2)`. -/
noncomputable def sinr {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  desiredSignalPower h w k / (multiUserInterferencePower h w k + σ_sq)

theorem sinr_eq_div {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    sinr h w σ_sq k =
      desiredSignalPower h w k / (multiUserInterferencePower h w k + σ_sq) :=
  by rfl

theorem sinr_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    sinr h w σ_sq k =
      ‖⟪h k, w k⟫_ℂ‖ ^ 2 / ((∑ j ∈ univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σ_sq) :=
  by rfl

/-- **Equation (8b)** (`\label{eq:sinr}`): Achievable downlink rate at AGV `k` in bps/Hz:
`R_k = log_2(1 + γ_k)`. -/
noncomputable def achievableRate {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinr h w σ_sq k)

theorem achievableRate_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    achievableRate h w σ_sq k = Real.logb 2 (1 + sinr h w σ_sq k) :=
  by rfl

/-- Total downlink transmit power `∑_{k=1}^K ‖w_k‖^2` across all `K` AGVs
(Section II-C, line 229). -/
noncomputable def totalTransmitPower {K S M_s : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) : ℝ :=
  ∑ k : Fin K, ‖w k‖ ^ 2

theorem totalTransmitPower_def {K S M_s : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    totalTransmitPower w = ∑ k : Fin K, ‖w k‖ ^ 2 :=
  by rfl

/-- Transmit-power budget constraint `∑_{k=1}^K ‖w_k‖^2 ≤ P_{tot}` (Section II-C, line 229 and
Equation (9)). -/
def SatisfiesPowerBudget {K S M_s : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (P_tot : ℝ) : Prop :=
  totalTransmitPower w ≤ P_tot

@[simp]
theorem satisfiesPowerBudget_iff {K S M_s : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (P_tot : ℝ) :
    SatisfiesPowerBudget w P_tot ↔ totalTransmitPower w ≤ P_tot :=
  Iff.rfl

theorem totalTransmitPower_nonneg {K S M_s : ℕ}
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    0 ≤ totalTransmitPower w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sinr_nonneg {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 ≤ sinr h w σ_sq k := by
  rw [sinr_eq_div]
  have hnum := desiredSignalPower_nonneg h w k
  have hden : 0 < multiUserInterferencePower h w k + σ_sq := by
    linarith [multiUserInterferencePower_nonneg h w k]
  exact div_nonneg hnum hden.le

theorem achievableRate_nonneg {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 ≤ achievableRate h w σ_sq k := by
  rw [achievableRate_def]
  apply Real.logb_nonneg (by norm_num)
  linarith [sinr_nonneg h w hσ k]

/-- Single-user interference-free SNR `γ_k^{IF} = |h_k^H w_k|^2 / σ^2`, obtained when multi-user
interference vanishes (Section III-C, proof of Proposition 1). -/
noncomputable def interferenceFreeSNR {S M_s : ℕ}
    (h_k w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) (σ_sq : ℝ) : ℝ :=
  ‖⟪h_k, w_k⟫_ℂ‖ ^ 2 / σ_sq

theorem interferenceFreeSNR_def {S M_s : ℕ}
    (h_k w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) (σ_sq : ℝ) :
    interferenceFreeSNR h_k w_k σ_sq = ‖⟪h_k, w_k⟫_ℂ‖ ^ 2 / σ_sq :=
  by rfl

/-- Single-user interference-free achievable rate `R_k^{IF} = log_2(1 + |h_k^H w_k|^2 / σ^2)`,
which depends on the beamformer profile `W` solely through `w_k`. -/
noncomputable def interferenceFreeRate {S M_s : ℕ}
    (h_k w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) (σ_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + interferenceFreeSNR h_k w_k σ_sq)

theorem interferenceFreeRate_def {S M_s : ℕ}
    (h_k w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) (σ_sq : ℝ) :
    interferenceFreeRate h_k w_k σ_sq =
      Real.logb 2 (1 + interferenceFreeSNR h_k w_k σ_sq) :=
  by rfl

theorem interferenceFreeSNR_nonneg {S M_s : ℕ}
    (h_k w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    0 ≤ interferenceFreeSNR h_k w_k σ_sq :=
  div_nonneg (sq_nonneg _) hσ.le

/-- Because multi-user interference power is nonnegative, the SINR `γ_k` is always bounded above
by the single-user interference-free SNR `|h_k^H w_k|^2 / σ^2`. -/
theorem sinr_le_interferenceFreeSNR {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    sinr h w σ_sq k ≤ interferenceFreeSNR (h k) (w k) σ_sq := by
  rw [sinr_eq_div, interferenceFreeSNR_def, desiredSignalPower_def]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hσ
    (by linarith [multiUserInterferencePower_nonneg h w k])

/-- Because `x ↦ log_2(1 + x)` is monotone on `[0, ∞)`, each AGV's achievable rate `R_k` is
bounded above by its interference-free rate `R_k^{IF}`. -/
theorem achievableRate_le_interferenceFreeRate {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    achievableRate h w σ_sq k ≤ interferenceFreeRate (h k) (w k) σ_sq := by
  rw [achievableRate_def, interferenceFreeRate_def]
  apply Real.logb_le_logb_of_le (by norm_num)
  · linarith [sinr_nonneg h w hσ k]
  · linarith [sinr_le_interferenceFreeSNR h w hσ k]

/-- When multi-user interference at AGV `k` vanishes (`∀ j ≠ k, h_k^H w_j = 0`), the SINR `γ_k`
reduces identically to the single-user interference-free SNR `|h_k^H w_k|^2 / σ^2`. -/
theorem sinr_eq_interferenceFreeSNR_of_no_interference {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K)
    (hzero : ∀ j ≠ k, ⟪h k, w j⟫_ℂ = 0) :
    sinr h w σ_sq k = interferenceFreeSNR (h k) (w k) σ_sq := by
  rw [sinr_eq_div, interferenceFreeSNR_def, desiredSignalPower_def]
  have hI : multiUserInterferencePower h w k = 0 :=
    (multiUserInterferencePower_eq_zero_iff h w k).mpr hzero
  rw [hI, zero_add]

/-- When multi-user interference at AGV `k` vanishes (`∀ j ≠ k, h_k^H w_j = 0`), the achievable
rate `R_k` equals the single-user interference-free rate `R_k^{IF}`. -/
theorem achievableRate_eq_interferenceFreeRate_of_no_interference {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K)
    (hzero : ∀ j ≠ k, ⟪h k, w j⟫_ℂ = 0) :
    achievableRate h w σ_sq k = interferenceFreeRate (h k) (w k) σ_sq := by
  rw [achievableRate_def, interferenceFreeRate_def,
    sinr_eq_interferenceFreeSNR_of_no_interference h w σ_sq k hzero]

end Papers.arxiv_2607_11781
