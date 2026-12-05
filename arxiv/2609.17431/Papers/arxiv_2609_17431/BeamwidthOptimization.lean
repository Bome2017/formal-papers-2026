module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Ziheng Wang, Stijn Mast,
   Harald Haas, Iman Tavakkolnia, "Analytical Channel Modeling and Stability Aware Optimization
   of Optical Inter Satellite Links", arXiv:2609.17431 (v1), https://arxiv.org/abs/2609.17431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2609_17431.ChannelModel
public import Papers.arxiv_2609_17431.GainDistribution
public import Papers.arxiv_2609_17431.LossDistributions
public import Papers.arxiv_2609_17431.OutageAndAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constrained Beamwidth Optimization, KKT Analysis, and Log-Convexity

Formalizes Section V-C (`subsec:opt_problem`, Eqs. (34)--(35)) of Safi, Wang, Mast, Haas, and
Tavakkolnia (`arXiv:2609.17431v1`), formulating Problem `(P1)`, proving strict anti-monotonicity
in both stability parameters (active `P_tx = P_tx_max` and `θ_fov = θ_fov_max`), deriving the
exact KKT condition w.r.t. `θ_div`, and establishing the errata and repairs for Eq. (35) and
high-margin log-convexity.

## Main declarations

- `txPeakGainOfDivergence`, `marginOfDesign`, `designOutageProb`, `OptFeasible`,
  `aperture_bound_iff_divergence_lower`: Problem `(P1)` formulation and feasibility.
- `outageMarginProb_strictAnti_rx`, `outageMarginProb_strictAnti_tx`,
  `designOutageProb_strictAnti_Ptx`, `opt_Ptx_eq_max_of_isMin`,
  `designOutageProb_strictAnti_fov`, `opt_fov_eq_max_of_isMin`: stability monotonicity.
- `asympTxMargin`, `hasDerivAt_outageMargin_phiTx`, `hasDerivAt_designOutageProb_thetaDiv`,
  `kkt_thetaDiv_iff`, `one_lt_kkt_logMargin`, `kkt_logMargin_lt`,
  `tendsto_kkt_logMargin_of_rx_atTop`, `kkt_eq35_impossible`, `exists_kkt_eq35_counterexample`:
  exact KKT stationarity, imbalance limit, and Eq. (35) refutation.
- `asymLogOutageOfPhi`, `strictConvexOn_asymLogOutageOfPhi`,
  `secondDeriv_leadingLogOutage_thetaDiv`, `strictConcaveOn_leadingLogOutage_thetaDiv`,
  `exists_logOutage_thetaDiv_nonconvex`: log-convexity repair (`φ_tx`) and refutation (`θ_div`).

## Source correspondence

Corresponds to Section V-C (`subsec:opt_problem`, Eqs. (34)--(35), `eq:P1`, `eq:kkt_thetadiv`) of
`OISL_Model_revised.tex`.

## Formalization Notes

1. Eq. (35) (`eq:kkt_thetadiv`, line 722) claims `θ_div^2 = 4 * σ_tx^2 * ln M`; the exact KKT
   condition is `ln M = (1 + 1 / (φ_rx - φ_tx)) * (1 - M ^ (-(φ_rx - φ_tx)))`, approaching `1`
   as `φ_rx → ∞` and excluding `φ_tx = ln M` whenever `1 + 1 / (φ_rx - φ_tx) ≤ φ_tx`.
2. Line 726 claims coordinatewise log-convexity in the high-margin regime; the leading term is
   strictly log-concave in `θ_div` for `M > exp 3` and `designOutageProb` fails log-convexity
   (`exists_logOutage_thetaDiv_nonconvex`). Log-convexity holds in `φ_tx`
   (`strictConvexOn_asymLogOutageOfPhi`).
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Constrained Design Problem (P1) (Eq. (34)) -/

/-- Peak channel gain parameterized by beam divergence `θ_div` via `G_tx0 = (2*f_trunc/θ_div)^2`
(Eq. (34)). -/
def txPeakGainOfDivergence
    (η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 θ_div : ℝ) : ℝ :=
  peakChannelGain η_tx η_rx η_opt η_T η_R ((2 * f_trunc / θ_div) ^ 2) L_s G_rx0

theorem txPeakGainOfDivergence_def
    (η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 θ_div : ℝ) :
    txPeakGainOfDivergence η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 θ_div =
      peakChannelGain η_tx η_rx η_opt η_T η_R ((2 * f_trunc / θ_div) ^ 2) L_s G_rx0 := by rfl

theorem txPeakGainOfDivergence_eq_peakChannelGain
    {η_tx η_rx η_opt η_T η_R lam θ_div f_trunc L_s G_rx0 : ℝ}
    (hlam : lam ≠ 0) (hθ : θ_div ≠ 0) :
    txPeakGainOfDivergence η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 θ_div =
      peakChannelGain η_tx η_rx η_opt η_T η_R
        (uniformPeakGain (apertureOfDivergence lam θ_div f_trunc) lam) L_s G_rx0 := by
  rw [txPeakGainOfDivergence_def, uniformPeakGain_ofDivergence_eq hlam hθ]

/-- Design-parameterized link margin `M(θ_div, P_tx) = C_margin * P_tx / θ_div ^ 2`. -/
def marginOfDesign (C_margin θ_div P_tx : ℝ) : ℝ := C_margin * P_tx / θ_div ^ 2

theorem marginOfDesign_def (C_margin θ_div P_tx : ℝ) :
    marginOfDesign C_margin θ_div P_tx = C_margin * P_tx / θ_div ^ 2 := by rfl

theorem txPeakGainOfDivergence_margin_eq
    (η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 P_rth θ_div P_tx : ℝ)
    (hθ : θ_div ≠ 0) (hP : P_rth ≠ 0) :
    txPeakGainOfDivergence η_tx η_rx η_opt η_T η_R f_trunc L_s G_rx0 θ_div * P_tx / P_rth =
      marginOfDesign
        (η_tx * η_rx * η_opt * η_T * η_R * (2 * f_trunc) ^ 2 * L_s * G_rx0 / P_rth)
        θ_div P_tx := by
  rw [txPeakGainOfDivergence_def, peakChannelGain_def, marginOfDesign_def, div_pow]
  field_simp [hθ, hP]

/-- Outage probability in the design variables `(θ_div, θ_fov, P_tx)` (Eq. (34)). -/
def designOutageProb (C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ) : ℝ :=
  outageMarginProb (marginOfDesign C_margin θ_div P_tx)
    (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx)

theorem designOutageProb_def (C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ) :
    designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P_tx =
      outageMarginProb (marginOfDesign C_margin θ_div P_tx)
        (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx) := by rfl

/-- Feasibility predicate for the constrained beamwidth optimization problem `(P1)` (Eq. (34)). -/
def OptFeasible (θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc
    θ_div θ_fov P_tx : ℝ) : Prop :=
  θ_div_min ≤ θ_div ∧ 0 < θ_fov ∧ θ_fov ≤ θ_fov_max ∧
    0 < P_tx ∧ P_tx ≤ P_tx_max ∧ apertureOfDivergence lam θ_div f_trunc ≤ D_tx_max

theorem OptFeasible_def (θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc
    θ_div θ_fov P_tx : ℝ) :
    OptFeasible θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc θ_div θ_fov P_tx ↔
      (θ_div_min ≤ θ_div ∧ 0 < θ_fov ∧ θ_fov ≤ θ_fov_max ∧
        0 < P_tx ∧ P_tx ≤ P_tx_max ∧ apertureOfDivergence lam θ_div f_trunc ≤ D_tx_max) :=
  Iff.rfl

theorem aperture_bound_iff_divergence_lower {lam θ_div f_trunc D_tx_max : ℝ}
    (hθ : 0 < θ_div) (hD : 0 < D_tx_max) :
    apertureOfDivergence lam θ_div f_trunc ≤ D_tx_max ↔
      beamDivergence lam D_tx_max f_trunc ≤ θ_div := by
  rw [apertureOfDivergence_def, beamDivergence_def,
    show 2 * f_trunc / Real.pi * (lam / θ_div) = (2 * f_trunc * lam) / (Real.pi * θ_div) by ring,
    show 2 * lam / (Real.pi * D_tx_max) * f_trunc =
      (2 * f_trunc * lam) / (Real.pi * D_tx_max) by ring,
    div_le_iff₀ (mul_pos Real.pi_pos hθ), div_le_iff₀ (mul_pos Real.pi_pos hD)]
  have hcomm : D_tx_max * (Real.pi * θ_div) = θ_div * (Real.pi * D_tx_max) := by ring
  constructor <;> intro h <;> linarith

/-! ### Terminal Stability Monotonicity and Active Constraints -/

/-- Unified integral representation of `outageMarginProb M φ_tx r` for `1 < M`, covering both
symmetric (`r = φ_tx`) and asymmetric (`r ≠ φ_tx`) regimes. -/
theorem outageMarginProb_eq_add_integral {M φ_tx r : ℝ} (hM : 1 < M) :
    outageMarginProb M φ_tx r =
      M ^ (-φ_tx) + ∫ x in (M⁻¹)..1, φ_tx * x ^ (φ_tx - 1) * (M⁻¹ / x) ^ r := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  have hinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hinv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  have hcongr : EqOn (fun x : ℝ ↦ φ_tx * x ^ (φ_tx - 1) * (M⁻¹ / x) ^ r)
      (fun x : ℝ ↦ (φ_tx * M ^ (-r)) * x ^ (φ_tx - r - 1)) (uIcc M⁻¹ 1) := fun x hx ↦ by
    rw [uIcc_of_le hinv_lt.le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hinv_pos hx.1; dsimp only
    rw [Real.div_rpow hinv_pos.le hx_pos.le, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
      show φ_tx * x ^ (φ_tx - 1) * (M ^ (-r) / x ^ r) =
        (φ_tx * M ^ (-r)) * (x ^ (φ_tx - 1) / x ^ r) by ring,
      ← Real.rpow_sub hx_pos, show φ_tx - 1 - r = φ_tx - r - 1 by ring]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  by_cases hr : φ_tx = r
  · subst hr
    have hinv_fn : EqOn (fun x : ℝ ↦ x ^ (φ_tx - φ_tx - 1)) (fun x : ℝ ↦ x⁻¹) (uIcc M⁻¹ 1) :=
      fun x _ ↦ by dsimp only; rw [sub_self, zero_sub, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr hinv_fn, integral_inv_of_pos hinv_pos one_pos,
      div_inv_eq_mul, one_mul, outageMarginProb_eq_sym hM.le]; ring
  · have hne : φ_tx - r - 1 ≠ -1 := fun h ↦ hr (by linarith)
    have h0 : (0 : ℝ) ∉ uIcc M⁻¹ 1 := by
      rw [uIcc_of_le hinv_lt.le]; exact fun h ↦ absurd h.1 (not_le.mpr hinv_pos)
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), show φ_tx - r - 1 + 1 = φ_tx - r by ring,
      Real.one_rpow, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
      outageMarginProb_eq_asym hM.le hr,
      show M ^ (-φ_tx) + φ_tx * M ^ (-r) * ((1 - M ^ (-(φ_tx - r))) / (φ_tx - r)) =
        M ^ (-φ_tx) + φ_tx * (M ^ (-r) * (1 - M ^ (-(φ_tx - r)))) / (φ_tx - r) by ring,
      show M ^ (-r) * (1 - M ^ (-(φ_tx - r))) = M ^ (-r) - M ^ (-φ_tx) by
        rw [mul_sub, mul_one, ← Real.rpow_add hM_pos]; congr 2; ring]
    field_simp [sub_ne_zero.mpr hr]; ring

/-- For fixed `M > 1` and `φ_tx > 0`, `outageMarginProb M φ_tx` is strictly decreasing in
the receiver stability parameter `φ_rx > 0`. -/
theorem outageMarginProb_strictAnti_rx {M φ_tx : ℝ} (hM : 1 < M) (htx : 0 < φ_tx) :
    StrictAntiOn (fun φ_rx ↦ outageMarginProb M φ_tx φ_rx) (Ioi 0) := by
  intro r₁ _ r₂ _ hr; dsimp only
  rw [outageMarginProb_eq_add_integral hM, outageMarginProb_eq_add_integral hM,
    add_lt_add_iff_left]
  have hinv_pos : 0 < M⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hM)
  have hinv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  have hcont : ∀ r : ℝ, ContinuousOn (fun x : ℝ ↦ φ_tx * x ^ (φ_tx - 1) * (M⁻¹ / x) ^ r)
      (Icc M⁻¹ 1) := fun r x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hinv_pos hx.1
    exact ((continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hx_pos.ne'))).mul
      (ContinuousAt.rpow_const (continuousAt_const.div continuousAt_id hx_pos.ne')
        (Or.inl (div_pos hinv_pos hx_pos).ne'))).continuousWithinAt
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hinv_lt
    (hcont r₂) (hcont r₁) (fun x hx ↦ ?_) ⟨1, ⟨hinv_lt.le, le_rfl⟩, ?_⟩
  · have hx_pos : 0 < x := lt_trans hinv_pos hx.1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hinv_pos hx_pos)
      ((div_le_one hx_pos).mpr hx.1.le) hr.le) (mul_nonneg htx.le (Real.rpow_nonneg hx_pos.le _))
  · simp only [Real.one_rpow, mul_one, div_one]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt hinv_pos hinv_lt hr) htx

/-- For fixed `M > 1` and `φ_rx > 0`, `outageMarginProb M · φ_rx` is strictly decreasing in
the transmitter stability parameter `φ_tx > 0`. -/
theorem outageMarginProb_strictAnti_tx {M φ_rx : ℝ} (hM : 1 < M) (hrx : 0 < φ_rx) :
    StrictAntiOn (fun φ_tx ↦ outageMarginProb M φ_tx φ_rx) (Ioi 0) := fun φ₁ h₁ φ₂ h₂ hlt ↦ by
  dsimp only; rw [← outageMarginProb_comm M φ₁ φ_rx, ← outageMarginProb_comm M φ₂ φ_rx]
  exact outageMarginProb_strictAnti_rx hM hrx h₁ h₂ hlt

/-- For fixed `θ_div` and `θ_fov`, `designOutageProb` is strictly decreasing in `P_tx` wherever
`P_tx > 0` and `M ≥ 1`. -/
theorem designOutageProb_strictAnti_Ptx {C_margin σ_tx σ_rx θ_div θ_fov : ℝ}
    (hC : 0 < C_margin) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx)
    (hθ : θ_div ≠ 0) (hfov : θ_fov ≠ 0) :
    StrictAntiOn (fun P_tx ↦ designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P_tx)
      {P_tx : ℝ | 0 < P_tx ∧ 1 ≤ marginOfDesign C_margin θ_div P_tx} := fun P₁ h₁ P₂ h₂ h12 ↦
  outageMarginProb_strictAntiOn_Ici (txStabilityParam_pos hθ hstx)
    (rxStabilityParam_pos hfov hsrx) h₁.2 h₂.2
    (by rw [marginOfDesign_def, marginOfDesign_def]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 hC) (sq_pos_iff.mpr hθ))

/-- At any feasible minimizer of `(P1)` with `1 ≤ M`, `P_tx = P_tx_max` is active. -/
theorem opt_Ptx_eq_max_of_isMin {C_margin σ_tx σ_rx θ_div_min θ_fov_max P_tx_max D_tx_max
    lam f_trunc θ_div θ_fov P_tx : ℝ}
    (hC : 0 < C_margin) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx) (hθ : θ_div ≠ 0)
    (hfeas : OptFeasible θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc θ_div θ_fov P_tx)
    (hM : 1 ≤ marginOfDesign C_margin θ_div P_tx)
    (hmin : ∀ P', OptFeasible θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc θ_div θ_fov P' →
      designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P_tx ≤
        designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P') :
    P_tx = P_tx_max := by
  rcases hfeas with ⟨hdiv_min, hfov_pos, hfov_le, hP_pos, hP_le, hD_le⟩
  refine le_antisymm hP_le ?_; by_contra hlt; rw [not_le] at hlt
  have hPmax_pos : 0 < P_tx_max := lt_trans hP_pos hlt
  have hM_max : 1 ≤ marginOfDesign C_margin θ_div P_tx_max :=
    le_trans hM (by rw [marginOfDesign_def, marginOfDesign_def]; gcongr)
  linarith [designOutageProb_strictAnti_Ptx hC hstx hsrx hθ hfov_pos.ne'
      ⟨hP_pos, hM⟩ ⟨hPmax_pos, hM_max⟩ hlt,
    hmin P_tx_max ⟨hdiv_min, hfov_pos, hfov_le, hPmax_pos, le_rfl, hD_le⟩]

/-- Whenever `1 < M`, `designOutageProb` is strictly decreasing in `θ_fov > 0`. -/
theorem designOutageProb_strictAnti_fov {C_margin σ_tx σ_rx θ_div P_tx : ℝ}
    (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx) (hθ : θ_div ≠ 0)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx) :
    StrictAntiOn (fun θ_fov ↦ designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P_tx) (Ioi 0) :=
  fun θ₁ (h₁ : 0 < θ₁) θ₂ (h₂ : 0 < θ₂) h12 ↦
    outageMarginProb_strictAnti_rx hM (txStabilityParam_pos hθ hstx)
      (rxStabilityParam_pos h₁.ne' hsrx) (rxStabilityParam_pos h₂.ne' hsrx)
      (by rw [rxStabilityParam_def, rxStabilityParam_def]
          exact div_lt_div_of_pos_right (by nlinarith) (by positivity))

/-- At any feasible minimizer of `(P1)` with `1 < M`, `θ_fov = θ_fov_max` is active. -/
theorem opt_fov_eq_max_of_isMin {C_margin σ_tx σ_rx θ_div_min θ_fov_max P_tx_max D_tx_max
    lam f_trunc θ_div θ_fov P_tx : ℝ}
    (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx) (hθ : θ_div ≠ 0)
    (hfeas : OptFeasible θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc θ_div θ_fov P_tx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx)
    (hmin : ∀ θ', OptFeasible θ_div_min θ_fov_max P_tx_max D_tx_max lam f_trunc θ_div θ' P_tx →
      designOutageProb C_margin σ_tx σ_rx θ_div θ_fov P_tx ≤
        designOutageProb C_margin σ_tx σ_rx θ_div θ' P_tx) :
    θ_fov = θ_fov_max := by
  rcases hfeas with ⟨hdiv_min, hfov_pos, hfov_le, hP_pos, hP_le, hD_le⟩
  refine le_antisymm hfov_le ?_; by_contra hlt; rw [not_le] at hlt
  have hfov_max_pos : 0 < θ_fov_max := lt_trans hfov_pos hlt
  linarith [designOutageProb_strictAnti_fov hstx hsrx hθ hM hfov_pos hfov_max_pos hlt,
    hmin θ_fov_max ⟨hdiv_min, hfov_max_pos, le_rfl, hP_pos, hP_le, hD_le⟩]

/-! ### Exact First-Order KKT Condition and Eq. (35) Erratum + Repair -/

/-- Link margin parameterized by `φ_tx` for `K = C_margin * P_tx / (4 * σ_tx ^ 2)`:
`M = K / φ_tx`. -/
def asympTxMargin (K φ_tx : ℝ) : ℝ := K / φ_tx

theorem asympTxMargin_def (K φ_tx : ℝ) : asympTxMargin K φ_tx = K / φ_tx := by rfl

theorem marginOfDesign_eq_asympTxMargin {C_margin σ_tx : ℝ} (hstx : σ_tx ≠ 0)
    (θ_div P_tx : ℝ) :
    marginOfDesign C_margin θ_div P_tx =
      asympTxMargin (C_margin * P_tx / (4 * σ_tx ^ 2)) (txStabilityParam θ_div σ_tx) := by
  rw [marginOfDesign_def, asympTxMargin_def, txStabilityParam_def]
  by_cases hθ : θ_div = 0
  · subst hθ; simp
  · field_simp [hstx, hθ]

/-- Exact derivative of `φ ↦ outageMarginProb (K / φ) φ φ_rx` in `0 < φ_tx < φ_rx`,
`1 < K / φ_tx`. -/
theorem hasDerivAt_outageMargin_phiTx {K φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hlt : φ_tx < φ_rx) (hK : φ_tx < K) :
    HasDerivAt (fun φ ↦ outageMarginProb (K / φ) φ φ_rx)
      ((φ_rx * (K / φ_tx) ^ (-φ_tx) / (φ_rx - φ_tx)) *
        ((1 + 1 / (φ_rx - φ_tx)) * (1 - (K / φ_tx) ^ (-(φ_rx - φ_tx))) -
          Real.log (K / φ_tx))) φ_tx := by
  have hK_pos : 0 < K := lt_trans htx hK
  have hM_pos : 0 < K / φ_tx := div_pos hK_pos htx
  let g₁ : ℝ → ℝ := fun φ ↦ φ * (K / φ) ^ (-φ_rx)
  let g₂ : ℝ → ℝ := fun φ ↦ φ_rx * (K / φ) ^ (-φ)
  have heq : (fun φ ↦ outageMarginProb (K / φ) φ φ_rx) =ᶠ[𝓝 φ_tx]
      fun φ ↦ (g₁ φ - g₂ φ) / (φ - φ_rx) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨htx, lt_min hlt hK⟩) fun φ hφ ↦
      outageMarginProb_eq_asym
        ((one_lt_div hφ.1).mpr (lt_of_lt_of_le hφ.2 (min_le_right _ _))).le
        (lt_of_lt_of_le hφ.2 (min_le_left _ _)).ne
  have hg1 : HasDerivAt g₁ ((φ_rx + 1) * (K / φ_tx) ^ (-φ_rx)) φ_tx := by
    have hcongr : g₁ =ᶠ[𝓝 φ_tx] fun φ ↦ K ^ (-φ_rx) * φ ^ (φ_rx + 1) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds htx) fun φ (hφ : 0 < φ) ↦ by
        dsimp only [g₁]; rw [Real.div_rpow hK_pos.le hφ.le, Real.rpow_neg hK_pos.le,
          Real.rpow_neg hφ.le, Real.rpow_add hφ, Real.rpow_one]; field_simp
    refine (((Real.hasDerivAt_rpow_const (x := φ_tx) (p := φ_rx + 1)
      (Or.inl htx.ne')).const_mul (K ^ (-φ_rx))).congr_of_eventuallyEq hcongr).congr_deriv ?_
    have hpow : K ^ (-φ_rx) * φ_tx ^ φ_rx = (K / φ_tx) ^ (-φ_rx) := by
      rw [Real.div_rpow hK_pos.le htx.le, Real.rpow_neg hK_pos.le, Real.rpow_neg htx.le]
      field_simp
    rw [add_sub_cancel_right, show K ^ (-φ_rx) * ((φ_rx + 1) * φ_tx ^ φ_rx) =
      (φ_rx + 1) * (K ^ (-φ_rx) * φ_tx ^ φ_rx) by ring, hpow]
  have hg2 : HasDerivAt g₂ (φ_rx * (K / φ_tx) ^ (-φ_tx) * (1 - Real.log (K / φ_tx))) φ_tx := by
    have hid : HasDerivAt (fun φ : ℝ ↦ φ) 1 φ_tx := hasDerivAt_id φ_tx
    have hcongr : (fun φ ↦ (K / φ) ^ (-φ)) =ᶠ[𝓝 φ_tx]
        fun φ ↦ Real.exp (φ * Real.log φ - φ * Real.log K) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds htx) fun φ (hφ : 0 < φ) ↦ by
        dsimp only; rw [Real.rpow_def_of_pos (div_pos hK_pos hφ), Real.log_div hK_pos.ne' hφ.ne']
        ring_nf
    refine ((((hid.fun_mul (Real.hasDerivAt_log htx.ne')).fun_sub
      (hid.mul_const (Real.log K))).exp.congr_of_eventuallyEq hcongr).const_mul φ_rx).congr_deriv
      ?_
    rw [show Real.exp (φ_tx * Real.log φ_tx - φ_tx * Real.log K) = (K / φ_tx) ^ (-φ_tx) by
        rw [Real.rpow_def_of_pos hM_pos, Real.log_div hK_pos.ne' htx.ne']; ring_nf,
      show 1 * Real.log φ_tx + φ_tx * φ_tx⁻¹ - 1 * Real.log K = 1 - Real.log (K / φ_tx) by
        rw [one_mul, one_mul, mul_inv_cancel₀ htx.ne', Real.log_div hK_pos.ne' htx.ne']; ring]
    ring
  have hden : HasDerivAt (fun φ : ℝ ↦ φ - φ_rx) 1 φ_tx :=
    ((hasDerivAt_id φ_tx).sub_const φ_rx).congr_deriv (by ring)
  refine (((hg1.fun_sub hg2).fun_div hden (sub_ne_zero.mpr hlt.ne)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  dsimp only [g₁, g₂]
  rw [show (K / φ_tx) ^ (-φ_rx) = (K / φ_tx) ^ (-φ_tx) * (K / φ_tx) ^ (-(φ_rx - φ_tx)) by
    rw [← Real.rpow_add hM_pos]; congr 1; ring]
  field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring

/-- Chain-rule derivative of `θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx` w.r.t.
`θ_div` in `φ_tx < φ_rx`, `1 < M`. -/
theorem hasDerivAt_designOutageProb_thetaDiv
    {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ}
    (hθ : 0 < θ_div) (hstx : 0 < σ_tx)
    (hlt : txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx) :
    HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx)
      ((θ_div / (2 * σ_tx ^ 2)) *
        ((rxStabilityParam θ_fov σ_rx *
            (marginOfDesign C_margin θ_div P_tx) ^ (-txStabilityParam θ_div σ_tx) /
            (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) *
          ((1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) *
              (1 - (marginOfDesign C_margin θ_div P_tx) ^
                (-(rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx))) -
            Real.log (marginOfDesign C_margin θ_div P_tx)))) θ_div := by
  let K : ℝ := C_margin * P_tx / (4 * σ_tx ^ 2)
  have htx_pos : 0 < txStabilityParam θ_div σ_tx := txStabilityParam_pos hθ.ne' hstx
  have hK_eq : K / txStabilityParam θ_div σ_tx = marginOfDesign C_margin θ_div P_tx := by
    rw [← asympTxMargin_def, ← marginOfDesign_eq_asympTxMargin hstx.ne']
  have hK_gt : txStabilityParam θ_div σ_tx < K := (one_lt_div htx_pos).mp (hK_eq ▸ hM)
  have hφ : HasDerivAt (fun θ ↦ txStabilityParam θ σ_tx) (θ_div / (2 * σ_tx ^ 2)) θ_div := by
    rw [show (fun θ ↦ txStabilityParam θ σ_tx) = fun θ ↦ θ ^ 2 / (4 * σ_tx ^ 2) from
      funext fun θ ↦ txStabilityParam_def θ σ_tx]
    exact ((hasDerivAt_pow 2 θ_div).div_const (4 * σ_tx ^ 2)).congr_deriv
      (by field_simp [hstx.ne']; ring)
  have hcomp := HasDerivAt.comp θ_div (hasDerivAt_outageMargin_phiTx htx_pos hlt hK_gt) hφ
  have hfun_eq : ((fun φ ↦ outageMarginProb (K / φ) φ (rxStabilityParam θ_fov σ_rx)) ∘
      fun θ ↦ txStabilityParam θ σ_tx) =
      fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx := funext fun θ ↦ by
    dsimp only [Function.comp_def]
    rw [designOutageProb_def, marginOfDesign_eq_asympTxMargin hstx.ne', asympTxMargin_def]
  rw [hfun_eq, hK_eq] at hcomp; exact hcomp.congr_deriv (by ring)

/-- Exact first-order KKT stationarity equivalence for Problem `(P1)` w.r.t. `θ_div` in
`φ_tx < φ_rx`, `1 < M`: `HasDerivAt ... 0 θ_div` iff
`ln M = (1 + 1 / (φ_rx - φ_tx)) * (1 - M ^ (-(φ_rx - φ_tx)))`. -/
theorem kkt_thetaDiv_iff {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ}
    (hθ : 0 < θ_div) (hstx : 0 < σ_tx)
    (hlt : txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx) :
    HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx) 0 θ_div ↔
      Real.log (marginOfDesign C_margin θ_div P_tx) =
        (1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) *
          (1 - (marginOfDesign C_margin θ_div P_tx) ^
            (-(rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx))) := by
  have hd := hasDerivAt_designOutageProb_thetaDiv hθ hstx hlt hM
  have h1_ne : θ_div / (2 * σ_tx ^ 2) ≠ 0 := by positivity
  have hrx_pos : 0 < rxStabilityParam θ_fov σ_rx :=
    lt_trans (txStabilityParam_pos hθ.ne' hstx) hlt
  have h2_ne : rxStabilityParam θ_fov σ_rx *
      (marginOfDesign C_margin θ_div P_tx) ^ (-txStabilityParam θ_div σ_tx) /
      (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx) ≠ 0 :=
    (div_pos (mul_pos hrx_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hM) _))
      (sub_pos.mpr hlt)).ne'
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · rcases mul_eq_zero.mp (hd.unique h0) with hzero | heq2
    · exact absurd hzero h1_ne
    · rcases mul_eq_zero.mp heq2 with hzero | hdiff
      · exact absurd hzero h2_ne
      · linarith
  · rwa [show (θ_div / (2 * σ_tx ^ 2)) *
        ((rxStabilityParam θ_fov σ_rx *
            (marginOfDesign C_margin θ_div P_tx) ^ (-txStabilityParam θ_div σ_tx) /
            (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) *
          ((1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) *
              (1 - (marginOfDesign C_margin θ_div P_tx) ^
                (-(rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx))) -
            Real.log (marginOfDesign C_margin θ_div P_tx))) = 0 by
      rw [← heq, sub_self, mul_zero, mul_zero]] at hd

private lemma one_lt_log_of_kkt_eq {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 1 < M)
    (heq : Real.log M = (1 + 1 / Δ) * (1 - M ^ (-Δ))) : 1 < Real.log M := by
  let x : ℝ := Real.log M
  have hu : 0 < Δ * x := mul_pos hΔ (Real.log_pos hM)
  have hpow : M ^ (-Δ) = Real.exp (-(Δ * x)) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hM)]; congr 1; simp only [x]; ring
  have hu_eq : Δ * x = (Δ + 1) * (1 - Real.exp (-(Δ * x))) := by
    have hmul := congrArg (fun t ↦ Δ * t) heq; rw [hpow] at hmul
    have hright : Δ * ((1 + 1 / Δ) * (1 - Real.exp (-(Δ * x)))) =
        (Δ + 1) * (1 - Real.exp (-(Δ * x))) := by field_simp [hΔ.ne']
    linarith
  have h_exp : (1 + Δ * x) * Real.exp (-(Δ * x)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp hu.ne']
  have hsub_pos : 0 < 1 - Real.exp (-(Δ * x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  have hcancel : Δ + 1 < 1 + Δ * x := by nlinarith
  exact (lt_mul_iff_one_lt_right hΔ).mp (by linarith)

/-- At every interior stationary point in `φ_tx < φ_rx` with `1 < M`, `1 < Real.log M`. -/
theorem one_lt_kkt_logMargin {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ}
    (hθ : 0 < θ_div) (hstx : 0 < σ_tx)
    (hlt : txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx)
    (hstat : HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx) 0 θ_div) :
    1 < Real.log (marginOfDesign C_margin θ_div P_tx) :=
  one_lt_log_of_kkt_eq (sub_pos.mpr hlt) hM ((kkt_thetaDiv_iff hθ hstx hlt hM).mp hstat)

/-- Universal upper bound at every interior stationary point in `φ_tx < φ_rx` with `1 < M`:
`Real.log M < 1 + 1 / (φ_rx - φ_tx)`. -/
theorem kkt_logMargin_lt {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ}
    (hθ : 0 < θ_div) (hstx : 0 < σ_tx)
    (hlt : txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx)
    (hstat : HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx) 0 θ_div) :
    Real.log (marginOfDesign C_margin θ_div P_tx) <
      1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx) := by
  have heq := (kkt_thetaDiv_iff hθ hstx hlt hM).mp hstat
  have hΔ : 0 < rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx := sub_pos.mpr hlt
  have hpow_pos : 0 < (marginOfDesign C_margin θ_div P_tx) ^
      (-(rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx)) :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one hM) _
  have hcoef : 0 < 1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx) := by
    positivity
  rw [heq]; nlinarith

/-- In the highly imbalanced regime (`φ_tx` bounded above and `φ_rx → ∞`), `Real.log M → 1`
along any family of interior stationary points. -/
theorem tendsto_kkt_logMargin_of_rx_atTop {ι : Type*} {l : Filter ι}
    {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ι → ℝ} {B : ℝ}
    (hpos : ∀ᶠ i in l, 0 < θ_div i ∧ 0 < σ_tx i)
    (hlt : ∀ᶠ i in l, txStabilityParam (θ_div i) (σ_tx i) <
      rxStabilityParam (θ_fov i) (σ_rx i))
    (hM : ∀ᶠ i in l, 1 < marginOfDesign (C_margin i) (θ_div i) (P_tx i))
    (hstat : ∀ᶠ i in l, HasDerivAt
      (fun θ ↦ designOutageProb (C_margin i) (σ_tx i) (σ_rx i) θ (θ_fov i) (P_tx i))
      0 (θ_div i))
    (hbound : ∀ᶠ i in l, txStabilityParam (θ_div i) (σ_tx i) ≤ B)
    (hrx : Tendsto (fun i ↦ rxStabilityParam (θ_fov i) (σ_rx i)) l atTop) :
    Tendsto (fun i ↦ Real.log (marginOfDesign (C_margin i) (θ_div i) (P_tx i))) l (𝓝 1) := by
  have hdiff_atTop : Tendsto
      (fun i ↦ rxStabilityParam (θ_fov i) (σ_rx i) - txStabilityParam (θ_div i) (σ_tx i))
      l atTop := tendsto_atTop_mono' l (hbound.mono fun _ hi ↦ by linarith)
    (hrx.atTop_add (tendsto_const_nhds (x := -B)))
  have hupper : Tendsto
      (fun i ↦ 1 + 1 / (rxStabilityParam (θ_fov i) (σ_rx i) -
        txStabilityParam (θ_div i) (σ_tx i))) l (𝓝 1) := by
    simpa [one_div] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hdiff_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hpos, hlt, hM, hstat] with i ⟨hθ, hstx⟩ hlt_i hM_i hs_i
    exact (one_lt_kkt_logMargin hθ hstx hlt_i hM_i hs_i).le
  · filter_upwards [hpos, hlt, hM, hstat] with i ⟨hθ, hstx⟩ hlt_i hM_i hs_i
    exact (kkt_logMargin_lt hθ hstx hlt_i hM_i hs_i).le

/-- Impossibility of Eq. (35): whenever `1 + 1 / (φ_rx - φ_tx) ≤ φ_tx` (with `φ_tx < φ_rx`,
`1 < M`), Eq. (35) (`θ_div ^ 2 = 4 * σ_tx ^ 2 * Real.log M`) cannot hold at an interior
stationary point. -/
theorem kkt_eq35_impossible {C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ}
    (hθ : 0 < θ_div) (hstx : 0 < σ_tx)
    (hlt : txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx)
    (hM : 1 < marginOfDesign C_margin θ_div P_tx)
    (hstat : HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx) 0 θ_div)
    (hreg : 1 + 1 / (rxStabilityParam θ_fov σ_rx - txStabilityParam θ_div σ_tx) ≤
      txStabilityParam θ_div σ_tx) :
    θ_div ^ 2 ≠ 4 * σ_tx ^ 2 * Real.log (marginOfDesign C_margin θ_div P_tx) := by
  intro heq
  have hphi : txStabilityParam θ_div σ_tx = Real.log (marginOfDesign C_margin θ_div P_tx) := by
    rw [txStabilityParam_def, heq]; have h4 : (4 * σ_tx ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h4]
  linarith [kkt_logMargin_lt hθ hstx hlt hM hstat]

/-- Explicit counterexample showing an interior stationary point of `(P1)` in `φ_tx < φ_rx`
with `1 < M` need not satisfy Eq. (35) (`θ_div ^ 2 = 4 * σ_tx ^ 2 * ln M`). -/
theorem exists_kkt_eq35_counterexample :
    ∃ C_margin σ_tx σ_rx θ_div θ_fov P_tx : ℝ,
      0 < C_margin ∧ 0 < σ_tx ∧ 0 < σ_rx ∧ 0 < θ_div ∧ 0 < θ_fov ∧ 0 < P_tx ∧
      txStabilityParam θ_div σ_tx < rxStabilityParam θ_fov σ_rx ∧
      1 < marginOfDesign C_margin θ_div P_tx ∧
      HasDerivAt (fun θ ↦ designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx) 0 θ_div ∧
      θ_div ^ 2 ≠ 4 * σ_tx ^ 2 * Real.log (marginOfDesign C_margin θ_div P_tx) := by
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  let δ : ℝ := 1 / (Real.exp 1 - 1)
  let M : ℝ := Real.exp (Real.exp 1 - 1)
  let C_margin : ℝ := 16 * M
  let θ_fov : ℝ := 2 * √(4 + δ)
  have hδ_pos : 0 < δ := div_pos one_pos (sub_pos.mpr he_gt1)
  have hM_gt1 : 1 < M := Real.one_lt_exp_iff.mpr (sub_pos.mpr he_gt1)
  have htx : txStabilityParam 4 1 = 4 := by rw [txStabilityParam_def]; norm_num
  have hrx : rxStabilityParam θ_fov 1 = 4 + δ := by
    rw [rxStabilityParam_def]; dsimp only [θ_fov]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hM_eq : marginOfDesign C_margin 4 1 = M := by
    rw [marginOfDesign_def]; dsimp only [C_margin]; ring
  refine ⟨C_margin, 1, 1, 4, θ_fov, 1, by positivity, one_pos, one_pos, by norm_num,
    by positivity, one_pos, by linarith, by rwa [hM_eq], ?_, ?_⟩
  · rw [kkt_thetaDiv_iff (by norm_num) one_pos (by linarith) (by rwa [hM_eq]), hM_eq, hrx, htx,
      show 4 + δ - 4 = δ by ring,
      show 1 + 1 / δ = Real.exp 1 by dsimp only [δ]; rw [one_div_one_div]; ring,
      show M ^ (-δ) = Real.exp (-1) by
        dsimp only [M, δ]; rw [← Real.exp_mul]; congr 1; field_simp [(sub_pos.mpr he_gt1).ne'],
      Real.log_exp, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [hM_eq, Real.log_exp]; linarith [Real.exp_one_lt_d9]

/-! ### Log-Convexity Analysis (Line 726 Erratum + Repair) -/

/-- Logarithm of the asymptotic leading-term outage probability in transmitter stability `φ_tx`:
`ln ((φ_rx / (φ_rx - φ_tx)) * (K / φ_tx) ^ (-φ_tx))`. -/
def asymLogOutageOfPhi (K φ_rx φ_tx : ℝ) : ℝ :=
  Real.log ((φ_rx / (φ_rx - φ_tx)) * (K / φ_tx) ^ (-φ_tx))

theorem asymLogOutageOfPhi_def (K φ_rx φ_tx : ℝ) :
    asymLogOutageOfPhi K φ_rx φ_tx =
      Real.log ((φ_rx / (φ_rx - φ_tx)) * (K / φ_tx) ^ (-φ_tx)) := by rfl

/-- Repair of the line 726 log-convexity claim: as a function of transmitter stability `φ_tx`,
the logarithm of the asymptotic leading outage term is strictly convex on `(0, φ_rx)`. -/
theorem strictConvexOn_asymLogOutageOfPhi {K φ_rx : ℝ} (hK : 0 < K) (hrx : 0 < φ_rx) :
    StrictConvexOn ℝ (Ioo 0 φ_rx) (asymLogOutageOfPhi K φ_rx) := by
  let g : ℝ → ℝ := fun φ ↦
    Real.log φ_rx - Real.log (φ_rx - φ) + φ * Real.log φ - φ * Real.log K
  have heq : EqOn (asymLogOutageOfPhi K φ_rx) g (Ioo 0 φ_rx) := fun φ hφ ↦ by
    have hdiff : 0 < φ_rx - φ := sub_pos.mpr hφ.2
    rw [asymLogOutageOfPhi_def,
      Real.log_mul (div_pos hrx hdiff).ne' (Real.rpow_pos_of_pos (div_pos hK hφ.1) _).ne',
      Real.log_div hrx.ne' hdiff.ne', Real.log_rpow (div_pos hK hφ.1),
      Real.log_div hK.ne' hφ.1.ne']; dsimp only [g]; ring
  have hcont : ContinuousOn (asymLogOutageOfPhi K φ_rx) (Ioo 0 φ_rx) :=
    ContinuousOn.congr (fun φ hφ ↦ (((continuousAt_const.sub
      ((Real.continuousAt_log (sub_pos.mpr hφ.2).ne').comp
        (continuousAt_const.sub continuousAt_id))).add
      (continuousAt_id.mul (Real.continuousAt_log hφ.1.ne'))).sub
      (continuousAt_id.mul continuousAt_const)).continuousWithinAt) heq
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 φ_rx) hcont ?_
  rw [interior_Ioo]; intro φ hφ
  let df : ℝ → ℝ := fun t ↦ (φ_rx - t)⁻¹ + Real.log t + (1 - Real.log K)
  have hderiv1 : ∀ t ∈ Ioo 0 φ_rx, HasDerivAt (asymLogOutageOfPhi K φ_rx) (df t) t := fun t ht ↦ by
    have hdiff : φ_rx - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun u ↦ Real.log φ_rx - Real.log (φ_rx - u)) (φ_rx - t)⁻¹ t :=
      ((hasDerivAt_const t (Real.log φ_rx)).fun_sub (HasDerivAt.comp t
        (Real.hasDerivAt_log hdiff) ((hasDerivAt_const t φ_rx).fun_sub hid))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t :=
      (hid.fun_mul (Real.hasDerivAt_log ht.1.ne')).congr_deriv
        (by rw [one_mul, mul_inv_cancel₀ ht.1.ne'])
    exact (((h1.fun_add h2).fun_sub (hid.mul_const (Real.log K))).congr_deriv
      (by dsimp only [df]; ring) : HasDerivAt g (df t) t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) heq)
  have hdiff_ne : φ_rx - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  have hidφ : HasDerivAt (fun t : ℝ ↦ t) 1 φ := hasDerivAt_id φ
  have hdf1 : HasDerivAt (fun t : ℝ ↦ (φ_rx - t)⁻¹) (1 / (φ_rx - φ) ^ 2) φ :=
    (((hasDerivAt_const φ φ_rx).fun_sub hidφ).inv hdiff_ne).congr_deriv (by ring)
  have hdf : HasDerivAt df (1 / (φ_rx - φ) ^ 2 + 1 / φ) φ :=
    ((hdf1.fun_add (Real.hasDerivAt_log hφ.1.ne')).add_const (1 - Real.log K)).congr_deriv
      (by simp only [one_div])
  change 0 < deriv (deriv (asymLogOutageOfPhi K φ_rx)) φ
  rw [(hdf.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hφ)
    fun t ht ↦ (hderiv1 t ht).deriv)).deriv]
  exact add_pos (div_pos one_pos (sq_pos_of_ne_zero hdiff_ne)) (one_div_pos.mpr hφ.1)

/-- Second derivative of `f(θ) = Real.log ((C / θ ^ 2) ^ (-(θ ^ 2 / (4 * σ_tx ^ 2))))` for
`0 < θ`, `0 < C`: `f''(θ) = (1 / (2 * σ_tx ^ 2)) * (3 - Real.log (C / θ ^ 2))`. -/
theorem secondDeriv_leadingLogOutage_thetaDiv {C : ℝ} (σ_tx : ℝ) {θ : ℝ}
    (hC : 0 < C) (hθ : 0 < θ) :
    deriv^[2] (fun t ↦ Real.log ((C / t ^ 2) ^ (-(t ^ 2 / (4 * σ_tx ^ 2))))) θ =
      (1 / (2 * σ_tx ^ 2)) * (3 - Real.log (C / θ ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log ((C / t ^ 2) ^ (-(t ^ 2 / (4 * σ_tx ^ 2))))
  let g : ℝ → ℝ := fun t ↦ (2 * (t ^ 2 * Real.log t) - t ^ 2 * Real.log C) / (4 * σ_tx ^ 2)
  let df : ℝ → ℝ :=
    fun t ↦ 1 / (2 * σ_tx ^ 2) * (2 * (t * Real.log t) + t - t * Real.log C)
  have heq : ∀ t ∈ Ioi (0 : ℝ), f t = g t := fun t ht ↦ by
    dsimp only [f, g]; rw [Real.log_rpow (div_pos hC (sq_pos_of_pos ht)),
      Real.log_div hC.ne' (sq_pos_of_pos ht).ne', Real.log_pow]; push_cast; ring
  have hderiv1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (df t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have htl := (hsq.fun_mul (Real.hasDerivAt_log ht.ne')).congr_deriv
      (by rw [show t ^ 2 * t⁻¹ = t by field_simp [ht.ne']])
    have hdiv : HasDerivAt g (df t) t :=
      (((htl.const_mul 2).fun_sub (hsq.mul_const (Real.log C))).div_const
        (4 * σ_tx ^ 2)).congr_deriv (by dsimp only [df]; ring)
    exact hdiv.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) heq)
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 θ := hasDerivAt_id θ
  have htl' : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log θ + 1) θ :=
    (hid.fun_mul (Real.hasDerivAt_log hθ.ne')).congr_deriv
      (by rw [one_mul, mul_inv_cancel₀ hθ.ne'])
  have hdf : HasDerivAt df ((1 / (2 * σ_tx ^ 2)) * (3 - Real.log (C / θ ^ 2))) θ := by
    refine ((((htl'.const_mul 2).fun_add hid).fun_sub
      (hid.mul_const (Real.log C))).const_mul (1 / (2 * σ_tx ^ 2))).congr_deriv ?_
    rw [Real.log_div hC.ne' (sq_pos_of_pos hθ).ne', Real.log_pow]; push_cast; ring
  change deriv (deriv f) θ = _
  exact (hdf.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hθ)
    fun t ht ↦ (hderiv1 t ht).deriv)).deriv

/-- Non-log-convexity of the leading outage term in `θ_div`: in `exp 3 < C / θ ^ 2`,
`θ ↦ Real.log ((C / θ ^ 2) ^ (-(θ ^ 2 / (4 * σ_tx ^ 2))))` is strictly concave. -/
theorem strictConcaveOn_leadingLogOutage_thetaDiv (C : ℝ) {σ_tx : ℝ} (hσ : 0 < σ_tx) :
    StrictConcaveOn ℝ {θ : ℝ | 0 < θ ∧ Real.exp 3 < C / θ ^ 2}
      (fun θ ↦ Real.log ((C / θ ^ 2) ^ (-(θ ^ 2 / (4 * σ_tx ^ 2))))) := by
  by_cases hC : 0 < C
  · let B : ℝ := √(C / Real.exp 3)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (div_pos hC (Real.exp_pos 3))
    have hD_eq : {θ : ℝ | 0 < θ ∧ Real.exp 3 < C / θ ^ 2} = Ioo 0 B := by
      ext θ; simp only [mem_ofPred_eq, mem_Ioo, and_congr_right_iff]; intro hθ
      have hsq : θ < B ↔ θ ^ 2 < C / Real.exp 3 := by
        have h1 : θ < √(C / Real.exp 3) ↔ θ ^ 2 < (√(C / Real.exp 3)) ^ 2 :=
          ⟨fun h ↦ by nlinarith [hθ, hB_pos], fun h ↦ by nlinarith [hθ, hB_pos]⟩
        rwa [Real.sq_sqrt (div_pos hC (Real.exp_pos 3)).le] at h1
      rw [lt_div_iff₀ (sq_pos_of_pos hθ), hsq, lt_div_iff₀ (Real.exp_pos 3), mul_comm]
    rw [hD_eq]
    have hcont : ContinuousOn
        (fun θ ↦ Real.log ((C / θ ^ 2) ^ (-(θ ^ 2 / (4 * σ_tx ^ 2))))) (Ioo 0 B) :=
      fun θ hθ ↦ (((continuousAt_const.div (continuousAt_id.pow 2)
        (sq_pos_of_pos hθ.1).ne').rpow (((continuousAt_id.pow 2).div_const _).neg)
        (Or.inl (div_pos hC (sq_pos_of_pos hθ.1)).ne')).log
        (Real.rpow_pos_of_pos (div_pos hC (sq_pos_of_pos hθ.1)) _).ne').continuousWithinAt
    refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 B) hcont ?_
    rw [interior_Ioo]; intro θ hθ; rw [secondDeriv_leadingLogOutage_thetaDiv σ_tx hC hθ.1]
    have hmem : Real.exp 3 < C / θ ^ 2 :=
      (by rwa [hD_eq] : θ ∈ {t : ℝ | 0 < t ∧ Real.exp 3 < C / t ^ 2}).2
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr
      (by rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) hmem))
  · have hD_empty : {θ : ℝ | 0 < θ ∧ Real.exp 3 < C / θ ^ 2} = ∅ := by
      ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun _ ↦ (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) (sq_nonneg θ)).trans
        (Real.exp_pos 3).le
    rw [hD_empty]; exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩

/-- Explicit counterexample refuting high-margin log-convexity of `θ_div ↦ designOutageProb`
(line 726 erratum): at `(C_margin = 16 * exp 4, σ_tx = 1, σ_rx = 1, θ_fov = 20, P_tx = 1)`,
`0.5 * ln P_out(2) + 0.5 * ln P_out(4) < ln P_out(3)`. -/
theorem exists_logOutage_thetaDiv_nonconvex :
    ∃ C_margin σ_tx σ_rx θ_fov P_tx : ℝ,
      0 < C_margin ∧ 0 < σ_tx ∧ 0 < σ_rx ∧ 0 < θ_fov ∧ 0 < P_tx ∧
      (∀ θ ∈ Icc (2 : ℝ) 4,
        Real.exp 3 < marginOfDesign C_margin θ P_tx ∧
        txStabilityParam θ σ_tx < rxStabilityParam θ_fov σ_rx) ∧
      (1 / 2 : ℝ) * Real.log (designOutageProb C_margin σ_tx σ_rx 2 θ_fov P_tx) +
        (1 / 2 : ℝ) * Real.log (designOutageProb C_margin σ_tx σ_rx 4 θ_fov P_tx) <
        Real.log (designOutageProb C_margin σ_tx σ_rx 3 θ_fov P_tx) ∧
      ¬ ConvexOn ℝ (Icc (2 : ℝ) 4)
        (fun θ ↦ Real.log (designOutageProb C_margin σ_tx σ_rx θ θ_fov P_tx)) := by
  let C_margin : ℝ := 16 * Real.exp 4
  refine ⟨C_margin, 1, 1, 20, 1, by positivity, one_pos, one_pos, by norm_num, one_pos, ?_, ?_⟩
  · intro θ hθ
    have hsq_le : θ ^ 2 ≤ 16 := by nlinarith [hθ.1, hθ.2]
    have hM_ge : Real.exp 4 ≤ marginOfDesign C_margin θ 1 := by
      rw [marginOfDesign_def, mul_one,
        le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hθ.1))]
      dsimp only [C_margin]; nlinarith [Real.exp_pos 4, hsq_le]
    exact ⟨lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hM_ge,
      by rw [txStabilityParam_def, rxStabilityParam_def]; nlinarith [hθ.1, hθ.2]⟩
  · let P : ℝ → ℝ := fun θ ↦ designOutageProb C_margin 1 1 θ 20 1
    have hrx : rxStabilityParam 20 1 = 100 := by rw [rxStabilityParam_def]; norm_num
    have hexp4 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hM2 : marginOfDesign C_margin 2 1 = 4 * Real.exp 4 := by
      rw [marginOfDesign_def]; dsimp only [C_margin]; ring
    have hM3 : marginOfDesign C_margin 3 1 = (16 / 9 : ℝ) * Real.exp 4 := by
      rw [marginOfDesign_def]; dsimp only [C_margin]; ring
    have hM4 : marginOfDesign C_margin 4 1 = Real.exp 4 := by
      rw [marginOfDesign_def]; dsimp only [C_margin]; ring
    have hP_pos : ∀ θ : ℝ, θ ≠ 0 → 1 ≤ marginOfDesign C_margin θ 1 → 0 < P θ := fun θ hθ hM ↦
      outageMarginProb_pos_of_one_le hM (txStabilityParam_pos hθ one_pos)
        (rxStabilityParam_pos (by norm_num) one_pos)
    have hP2_pos : 0 < P 2 := hP_pos 2 (by norm_num) (by rw [hM2]; linarith)
    have hP3_pos : 0 < P 3 := hP_pos 3 (by norm_num) (by rw [hM3]; linarith)
    have hP4_pos : 0 < P 4 := hP_pos 4 (by norm_num) (by rw [hM4]; linarith)
    have hP2_lt : P 2 < (25 / 99 : ℝ) * Real.exp (-4) := by
      have htx2 : txStabilityParam 2 1 = 1 := by rw [txStabilityParam_def]; norm_num
      dsimp only [P]
      rw [designOutageProb_def,
        outageMarginProb_eq_asym (by rw [hM2]; linarith) (by rw [htx2, hrx]; norm_num),
        hM2, htx2, hrx, show (1 * (4 * Real.exp 4) ^ (-100 : ℝ) -
          100 * (4 * Real.exp 4) ^ (-1 : ℝ)) / (1 - 100) =
          (100 * ((1 / 4 : ℝ) * Real.exp (-4)) - (4 * Real.exp 4) ^ (-100 : ℝ)) / 99 by
            rw [Real.rpow_neg_one, Real.exp_neg]; ring]
      linarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.exp 4) (-100 : ℝ)]
    have hP4_lt : P 4 < (25 / 24 : ℝ) * Real.exp (-16) := by
      have htx4 : txStabilityParam 4 1 = 4 := by rw [txStabilityParam_def]; norm_num
      dsimp only [P]
      rw [designOutageProb_def,
        outageMarginProb_eq_asym (by rw [hM4]; linarith) (by rw [htx4, hrx]; norm_num),
        hM4, htx4, hrx, show (4 * (Real.exp 4) ^ (-100 : ℝ) - 100 * (Real.exp 4) ^ (-4 : ℝ)) /
          (4 - 100) = (100 * Real.exp (-16) - 4 * (Real.exp 4) ^ (-100 : ℝ)) / 96 by
            rw [← Real.exp_mul, ← Real.exp_mul]; ring_nf]
      linarith [Real.rpow_pos_of_pos (Real.exp_pos 4) (-100 : ℝ)]
    have hP24_lt : P 2 * P 4 < (625 / 9504 : ℝ) * Real.exp (-18) := by
      have hmul := mul_lt_mul'' hP2_lt hP4_lt hP2_pos.le hP4_pos.le
      have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
        rw [Real.exp_neg]; refine inv_lt_of_inv_lt₀ (by norm_num) ?_
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_two]
      calc P 2 * P 4 < (625 / 2376 : ℝ) * (Real.exp (-4) * Real.exp (-16)) := by linarith
        _ = (625 / 2376 : ℝ) * Real.exp (-2) * Real.exp (-18) := by
          rw [← Real.exp_add, mul_assoc, ← Real.exp_add]; norm_num
        _ < (625 / 2376 : ℝ) * (1 / 4) * Real.exp (-18) := by gcongr
        _ = (625 / 9504 : ℝ) * Real.exp (-18) := by ring
    have hP3_gt : (107 / 391 : ℝ) * Real.exp (-9) < P 3 := by
      have htx3 : txStabilityParam 3 1 = 9 / 4 := by rw [txStabilityParam_def]; norm_num
      dsimp only [P]
      rw [designOutageProb_def,
        outageMarginProb_eq_asym (by rw [hM3]; linarith) (by rw [htx3, hrx]; norm_num),
        hM3, htx3, hrx]
      have hpow_main : ((16 / 9 : ℝ) * Real.exp 4) ^ (-(9 / 4 : ℝ)) =
          (9 / 16 : ℝ) ^ (9 / 4 : ℝ) * Real.exp (-9) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos 4).le, ← Real.exp_mul,
          show (4 : ℝ) * -(9 / 4 : ℝ) = -9 by norm_num,
          Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
      have hbase_gt : (27 / 100 : ℝ) < (9 / 16 : ℝ) ^ (9 / 4 : ℝ) := by
        have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 16) (9 / 4 : ℝ)
        have hsq : ((9 / 16 : ℝ) ^ (9 / 4 : ℝ)) ^ 2 = (9 / 16 : ℝ) ^ 4 * (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
            show (9 / 4 : ℝ) * (2 : ℕ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
            show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        nlinarith
      have hpow_sub : ((16 / 9 : ℝ) * Real.exp 4) ^ (-100 : ℝ) ≤
          (1 / 9 : ℝ) * Real.exp (-9) := by
        have hle := Real.rpow_le_rpow_of_nonpos (Real.exp_pos 4)
          (by linarith [Real.exp_pos 4] : Real.exp 4 ≤ (16 / 9 : ℝ) * Real.exp 4)
          (by norm_num : (-100 : ℝ) ≤ 0)
        have h2 : (Real.exp 4) ^ (-100 : ℝ) = Real.exp (-391) * Real.exp (-9) := by
          rw [← Real.exp_mul, show (4 : ℝ) * -100 = -391 + -9 by norm_num, Real.exp_add]
        have h3 : Real.exp (-391) ≤ 1 / 9 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (391 : ℝ)])
        exact hle.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-9)).le)
      rw [hpow_main, show (9 / 4 * ((16 / 9 : ℝ) * Real.exp 4) ^ (-100 : ℝ) -
          100 * ((9 / 16 : ℝ) ^ (9 / 4 : ℝ) * Real.exp (-9))) / (9 / 4 - 100) =
          (400 * ((9 / 16 : ℝ) ^ (9 / 4 : ℝ) * Real.exp (-9)) -
            9 * ((16 / 9 : ℝ) * Real.exp 4) ^ (-100 : ℝ)) / 391 by ring]
      nlinarith [Real.exp_pos (-9)]
    have hP3_sq : (625 / 9504 : ℝ) * Real.exp (-18) < P 3 ^ 2 := by
      have hsq2 : ((107 / 391 : ℝ) * Real.exp (-9)) ^ 2 =
          (107 / 391 : ℝ) ^ 2 * Real.exp (-18) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (-9), hP3_pos, Real.exp_pos (-18),
        show (625 / 9504 : ℝ) < (107 / 391 : ℝ) ^ 2 by norm_num]
    have hlog_lt : (1 / 2 : ℝ) * Real.log (P 2) + (1 / 2 : ℝ) * Real.log (P 4) <
        Real.log (P 3) := by
      have hlog := Real.log_lt_log (mul_pos hP2_pos hP4_pos) (lt_trans hP24_lt hP3_sq)
      rw [Real.log_mul hP2_pos.ne' hP4_pos.ne', Real.log_pow] at hlog; push_cast at hlog; linarith
    refine ⟨hlog_lt, fun hconv ↦ ?_⟩
    have hineq := hconv.2 (by norm_num : (2 : ℝ) ∈ Icc 2 4) (by norm_num : (4 : ℝ) ∈ Icc 2 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 3 by
      simp only [smul_eq_mul]; norm_num, smul_eq_mul, smul_eq_mul] at hineq
    linarith

end

end

end Papers.arxiv_2609_17431
