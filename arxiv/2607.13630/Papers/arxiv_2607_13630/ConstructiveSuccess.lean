module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13630.PhaseAlignment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-!
# Constructive Radial Mass, Polynomial-Shot Certificate, and Phase Obstruction

Formalizes Section 4.4 (`prop:constructive-radial-mass-lower-bound`, `thm:polynomial-shot-success`,
`cor:maximal-transport-phase-obstruction`), Appendix A.2 (`app:proof-constructive-radial-mass`),
and Appendix C (`app:sampling-complexity`) of Onah, Hadfield, and Michielsen, *Separating
Geometry From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`), under
standard Lean axioms:

1. **Constructive radial-mass amplification** (`prop:constructive-radial-mass-lower-bound`,
   `eq:v0-star-exact`): exact evaluation `shellWeightVector_zero_constructiveXYAngle` and global
   optimality at $\beta_\star(n)$ for $n \ge 4$ (`constructive_radial_mass_lower_bound`).
2. **Polynomial-shot success certificate** (`thm:polynomial-shot-success`): single-shot target
   amplitude-squared and Born-probability lower bounds (`polynomial_shot_success_prob`,
   `polynomial_shot_success_bornProb`), multi-shot failure bound (`polynomial_shot_failure_le`),
   and constant-angle logarithmic depth equivalence (`polynomial_shot_depth_iff`).
3. **Transport maximization and single-cone phase obstruction**
   (`cor:maximal-transport-phase-obstruction`, `eq:maximal-transport-depth`): threshold
   `maximalTransportDepth`, equivalence `sqrt_pow_le_constructiveGrowth_iff`, depth attainment
   `maximal_transport_depth_threshold`, constructive amplitudes at $\beta_\star(n)$
   (`completeXYDiagAmp_constructiveXYAngle`, `completeXYOffDiagAmp_constructiveXYAngle`),
   four-direction separation impossibility (`four_direction_separation_absurd`), phase-cone
   obstruction (`maximal_transport_phase_obstruction_of_one_le`,
   `maximal_transport_phase_obstruction`, `maximal_transport_phase_obstruction_forall`), and the
   combined corollary `maximal_transport_and_phase_obstruction`.
4. **Known-target sampling complexity and concrete non-vacuity witnesses**
   (`app:sampling-complexity`, `eq:known-target-exact-success`): Hamming-distance cost
   `knownTargetCost`, final-layer schedule `knownTargetGammas`, surviving coherent fraction
   `survivingCoherentFraction`, uniform-state eigenstate identity
   `completeXYProductMixer_productUniformOneHotState`, signed $n = 4$ mixer matrix elements
   (`product_mixer_four_constructiveXYAngle_matrixElem`, `known_target_row_sign_and_norm`), exact
   coherent success `known_target_exact_success`, $p = 1$ vs. $p = 2$ separation witness
   `witness_sampling_complexity_p_one_and_two`, and submaximal-angle $p = 2$ certificate witness
   `witness_polynomial_shot_success_p_two`.

## Main declarations

- `Papers.«arxiv-2607.13630».shellWeightVector_zero_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».constructive_radial_mass_lower_bound`.
- `Papers.«arxiv-2607.13630».polynomial_shot_success_prob`,
  `Papers.«arxiv-2607.13630».polynomial_shot_success_bornProb`,
  `Papers.«arxiv-2607.13630».polynomial_shot_failure_le`,
  `Papers.«arxiv-2607.13630».polynomial_shot_depth_iff`.
- `Papers.«arxiv-2607.13630».maximalTransportDepth`,
  `Papers.«arxiv-2607.13630».sqrt_pow_le_constructiveGrowth_iff`,
  `Papers.«arxiv-2607.13630».maximal_transport_depth_threshold`,
  `Papers.«arxiv-2607.13630».completeXYDiagAmp_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».completeXYOffDiagAmp_constructiveXYAngle`,
  `Papers.«arxiv-2607.13630».four_direction_separation_absurd`,
  `Papers.«arxiv-2607.13630».maximal_transport_phase_obstruction_of_one_le`,
  `Papers.«arxiv-2607.13630».maximal_transport_phase_obstruction`,
  `Papers.«arxiv-2607.13630».maximal_transport_phase_obstruction_forall`,
  `Papers.«arxiv-2607.13630».maximal_transport_and_phase_obstruction`.
- `Papers.«arxiv-2607.13630».knownTargetCost`,
  `Papers.«arxiv-2607.13630».knownTargetCost_productOneHotBits`,
  `Papers.«arxiv-2607.13630».knownTargetCost_nonconstant`,
  `Papers.«arxiv-2607.13630».knownTargetGammas`,
  `Papers.«arxiv-2607.13630».survivingCoherentFraction`,
  `Papers.«arxiv-2607.13630».completeXYProductMixer_productUniformOneHotState`,
  `Papers.«arxiv-2607.13630».product_mixer_four_constructiveXYAngle_matrixElem`,
  `Papers.«arxiv-2607.13630».known_target_row_sign_and_norm`,
  `Papers.«arxiv-2607.13630».known_target_exact_success`,
  `Papers.«arxiv-2607.13630».witness_sampling_complexity_p_one_and_two`,
  `Papers.«arxiv-2607.13630».witness_polynomial_shot_success_p_two`.

## Source correspondence

Formalizes `prop:constructive-radial-mass-lower-bound`, `eq:one-layer-weight2`,
`eq:v0-star-exact`, `thm:polynomial-shot-success`, `eq:polynomial-shot-conditions`,
`eq:polynomial-shot-probability`, `eq:polynomial-shot-count`, `eq:polynomial-shot-depth`,
`cor:maximal-transport-phase-obstruction`, `eq:maximal-transport-depth`,
`app:proof-constructive-radial-mass`, `eq:obstruction-path-family`, `eq:obstruction-separation`,
`app:sampling-complexity`, and `eq:known-target-exact-success` from
`main.tex` and `app.tex`
(`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Constructive Radial-Mass Amplification -/

/-- Exact closed form of $v_0^{(p)}$ at $\beta_\star(n)$ for $n \ge 2$ (`eq:v0-star-exact`). -/
theorem shellWeightVector_zero_constructiveXYAngle {m n p : ℕ} (hn : 2 ≤ n) {β : ℕ → ℝ}
    (hβ : ∀ j < p, β j = constructiveXYAngle n) :
    shellWeightVector m n β p 0 = (3 - 4 / (n : ℝ)) ^ (m * p) := by
  rw [shellWeightVector_zero_eq_prod, Finset.prod_congr rfl fun j hj ↦ show
    oneLayerTransferWeight n (β j) ^ m = (3 - 4 / (n : ℝ)) ^ m by
      rw [hβ j (Finset.mem_range.mp hj), oneLayerTransferWeight_constructiveXYAngle hn],
    Finset.prod_const, Finset.card_range, ← pow_mul]

/-- Constructive radial-mass lower bound (`prop:constructive-radial-mass-lower-bound`). -/
theorem constructive_radial_mass_lower_bound {m n p : ℕ} (hn : 4 ≤ n) {β : ℕ → ℝ}
    (hβ : ∀ j < p, β j = constructiveXYAngle n) :
    (∀ b : ℝ, oneLayerTransferWeight n b ≤ oneLayerTransferWeight n (constructiveXYAngle n)) ∧
      shellWeightVector m n β p 0 = (3 - 4 / (n : ℝ)) ^ (m * p) :=
  ⟨oneLayerTransferWeight_le_constructiveXYAngle hn,
    shellWeightVector_zero_constructiveXYAngle (by omega) hβ⟩

/-! ### 2. Polynomial-Shot Success Certificate (`thm:polynomial-shot-success`) -/

private lemma sqrt_mul_rpow_pow_m {m n : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 1 ≤ L) :
    (Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ))) ^ m = Real.sqrt (n ^ m : ℕ) / L := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_pow, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) m), ← pow_mul, mul_comm m 2,
    pow_mul, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast (L ^ (-(1 : ℝ) / (m : ℝ))) m,
    ← Real.rpow_mul (by linarith : 0 ≤ L), show (-(1 : ℝ) / (m : ℝ)) * (m : ℝ) = -1 by field_simp,
    Real.rpow_neg_one, ← div_eq_mul_inv]; norm_cast

private lemma sqrt_div_le_shellWeightVector {m n p : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 1 ≤ L)
    {β : Fin p → ℝ} (hTrans : Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ)) ≤
      ∏ ℓ : Fin p, oneLayerTransferWeight n (β ℓ)) : Real.sqrt (n ^ m : ℕ) / L ≤
      shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by
  have hpow := pow_le_pow_left₀ (by positivity) hTrans m
  rw [sqrt_mul_rpow_pow_m hm hL] at hpow; refine hpow.trans_eq ?_
  rw [shellWeightVector_zero_eq_prod, Finset.prod_pow]; congr 1
  rw [← Fin.prod_univ_eq_prod_range _ p]; exact Finset.prod_congr rfl fun ℓ _ ↦ by simp [ℓ.isLt]

/-- Polynomial-shot single-shot target amplitude-squared certificate
(`thm:polynomial-shot-success`, `eq:polynomial-shot-conditions`). -/
theorem polynomial_shot_success_prob {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi) (harc : ∀ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x ≠ 0 →
      Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hTrans : Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ)) ≤
      ∏ ℓ : Fin p, oneLayerTransferWeight n (β ℓ)) (hPhase : K⁻¹ ≤ Real.cos (Θ / 2)) :
    1 / (L ^ 2 * K ^ 2) ≤ ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (n ^ m : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by omega)))
  have hsum_pos : 0 < ∑ x : Fin p → Fin m → Fin n, ‖pathSummand m n E γ β y x‖ := by
    simp_rw [norm_pathSummand_eq_pathWeight]
    rw [sum_pathWeight_eq_shellWeightVector_zero (by omega)]
    exact lt_of_lt_of_le (div_pos hsqrt_pos (by linarith))
      (sqrt_div_le_shellWeightVector hm hL hTrans)
  obtain ⟨x₀, hx₀⟩ : ∃ x, pathSummand m n E γ β y x ≠ 0 := by
    by_contra hzero; push Not at hzero; simp [hzero] at hsum_pos
  have hall : ∀ x, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ := fun x ↦ by
    by_cases hx : pathSummand m n E γ β y x = 0
    · rw [hx]; exact Complex.inAngularArc_zero α Θ (Complex.nonneg_of_inAngularArc (harc x₀ hx₀))
    · exact harc x hx
  have hbound := phase_aligned_path_sum_lower_bound (by omega) E γ β y hΘ hall
  have hfrac : 1 / L ≤ (1 / Real.sqrt (n ^ m : ℕ)) *
      shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by
    rw [one_div, one_div, inv_mul_eq_div, le_div_iff₀ hsqrt_pos, ← div_eq_inv_mul]
    exact sqrt_div_le_shellWeightVector hm hL hTrans
  have hamp : 1 / (L * K) ≤ ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hPhase (by positivity : 0 ≤ 1 / L)
    have h2 := mul_le_mul_of_nonneg_right hfrac (le_trans (by positivity) hPhase)
    rw [show (1 / L) * K⁻¹ = 1 / (L * K) by ring] at h1; linarith [hbound, h1, h2]
  rw [show 1 / (L ^ 2 * K ^ 2) = (1 / (L * K)) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) hamp 2

/-- Born-probability formulation (`thm:polynomial-shot-success`). -/
theorem polynomial_shot_success_bornProb {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi) (harc : ∀ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x ≠ 0 →
      Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hTrans : Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ)) ≤
      ∏ ℓ : Fin p, oneLayerTransferWeight n (β ℓ)) (hPhase : K⁻¹ ≤ Real.cos (Θ / 2)) :
    1 / (L ^ 2 * K ^ 2) ≤ bornProb (ceQaoaState m n E γ β) (productOneHotBits y) := by
  rw [bornProb_productOneHotBits_eq_norm_sq_inner]
  exact polynomial_shot_success_prob hn hm E γ β y hΘ harc hL hK hTrans hPhase

/-- Multi-shot sampling bound (`thm:polynomial-shot-success`, `eq:polynomial-shot-count`). -/
theorem polynomial_shot_failure_le {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi) (harc : ∀ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x ≠ 0 →
      Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hTrans : Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ)) ≤
      ∏ ℓ : Fin p, oneLayerTransferWeight n (β ℓ)) (hPhase : K⁻¹ ≤ Real.cos (Θ / 2))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let N : ℕ := Nat.ceil (L ^ 2 * K ^ 2 * Real.log (1 / ε))
    let q_y : ℝ := bornProb (ceQaoaState m n E γ β) (productOneHotBits y)
    1 ≤ N ∧ (1 - q_y) ^ N ≤ Real.exp (-((N : ℝ) * q_y)) ∧
      Real.exp (-((N : ℝ) * q_y)) ≤ Real.exp (-((N : ℝ) / (L ^ 2 * K ^ 2))) ∧
      Real.exp (-((N : ℝ) / (L ^ 2 * K ^ 2))) ≤ ε ∧ 1 - ε ≤ 1 - (1 - q_y) ^ N := by
  intro N q_y
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.log_pos ((one_lt_div hε0).mpr hε1)))
  have hqy_ge := polynomial_shot_success_bornProb hn hm E γ β y hΘ harc hL hK hTrans hPhase
  have h1 : (1 - q_y) ^ N ≤ Real.exp (-((N : ℝ) * q_y)) := (pow_le_pow_left₀ (sub_nonneg.mpr
    ((isNormalizedState_ceQaoaState (by omega) E γ β).bornProb_le_one (productOneHotBits y)))
    (Real.one_sub_le_exp_neg q_y) N).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have h2 := Real.exp_le_exp.mpr (neg_le_neg (show (N : ℝ) / (L ^ 2 * K ^ 2) ≤ (N : ℝ) * q_y by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hqy_ge (Nat.cast_nonneg N)))
  have h3 : Real.exp (-((N : ℝ) / (L ^ 2 * K ^ 2))) ≤ ε := by
    have hdiv : Real.log (1 / ε) ≤ (N : ℝ) / (L ^ 2 * K ^ 2) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [Nat.le_ceil (L ^ 2 * K ^ 2 * Real.log (1 / ε))])
    rw [one_div, Real.log_inv] at hdiv
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hε0)
  exact ⟨hN_pos, h1, h2, h3, by linarith⟩

/-- Constant-angle logarithmic depth equivalence (`eq:polynomial-shot-depth`). -/
theorem polynomial_shot_depth_iff {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) {L : ℝ} (hL : 1 ≤ L)
    {β₀ : ℝ} (hβ₀ : 1 < oneLayerTransferWeight n β₀) :
    Real.sqrt (n : ℝ) * L ^ (-(1 : ℝ) / (m : ℝ)) ≤ oneLayerTransferWeight n β₀ ^ p ↔
      (1 / 2 : ℝ) * Real.log n - Real.log L / (m : ℝ) ≤
        (p : ℝ) * Real.log (oneLayerTransferWeight n β₀) := by
  have hn_pos : (0 : ℝ) < (n ^ m : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0),
    sqrt_mul_rpow_pow_m hm hL, ← pow_mul, ← Real.log_le_log_iff
      (div_pos (Real.sqrt_pos.mpr hn_pos) (by linarith)) (pow_pos (by linarith) (p * m)),
    Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' (by linarith : (0 : ℝ) < L).ne',
    Real.log_sqrt hn_pos.le, show ((n ^ m : ℕ) : ℝ) = (n : ℝ) ^ m by push_cast; rfl,
    Real.log_pow, Real.log_pow]; push_cast
  rw [show (m : ℝ) * Real.log n / 2 - Real.log L = (m : ℝ) * ((1 / 2 : ℝ) * Real.log n -
      Real.log L / (m : ℝ)) by have : (m : ℝ) ≠ 0 := hm_pos.ne'; field_simp,
    show (p : ℝ) * (m : ℝ) * Real.log (oneLayerTransferWeight n β₀) = (m : ℝ) * ((p : ℝ) *
      Real.log (oneLayerTransferWeight n β₀)) by ring]
  exact mul_le_mul_iff_right₀ hm_pos

/-! ### 3. Transport Maximization and Single-Cone Phase Obstruction -/

/-- Maximal-transport depth threshold (`eq:maximal-transport-depth`). -/
noncomputable def maximalTransportDepth (n : ℕ) : ℝ :=
  Real.log n / (2 * Real.log (3 - 4 / (n : ℝ)))

lemma maximalTransportDepth_def (n : ℕ) :
    maximalTransportDepth n = Real.log n / (2 * Real.log (3 - 4 / (n : ℝ))) := by rfl

/-- Exact threshold equivalence (`cor:maximal-transport-phase-obstruction`). -/
theorem sqrt_pow_le_constructiveGrowth_iff {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m) :
    Real.sqrt (n ^ m : ℕ) ≤ (3 - 4 / (n : ℝ)) ^ (m * p) ↔ maximalTransportDepth n ≤ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h4n : 4 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hn)
  have hbase_pos : 0 < 3 - 4 / (n : ℝ) := by linarith
  have hpow_iff : ((n ^ m : ℕ) : ℝ) ≤ ((3 - 4 / (n : ℝ)) ^ (m * p)) ^ 2 ↔
      (n : ℝ) ≤ (3 - 4 / (n : ℝ)) ^ (2 * p) := by
    rw [show ((n ^ m : ℕ) : ℝ) = (n : ℝ) ^ m by push_cast; rfl, show ((3 - 4 / (n : ℝ)) ^
      (m * p)) ^ 2 = ((3 - 4 / (n : ℝ)) ^ (2 * p)) ^ m by rw [← pow_mul, ← pow_mul]; congr 1; ring]
    exact pow_le_pow_iff_left₀ hn_pos.le (pow_nonneg hbase_pos.le _) (by omega)
  rw [Real.sqrt_le_iff, iff_true_intro (pow_nonneg hbase_pos.le (m * p)), true_and, hpow_iff,
    ← Real.log_le_log_iff hn_pos (pow_pos hbase_pos (2 * p)), Real.log_pow,
    maximalTransportDepth_def, div_le_iff₀ (mul_pos two_pos (Real.log_pos (by linarith)))]
  push_cast; constructor <;> intro h <;> linarith

/-- Maximal-transport depth attainment (`cor:maximal-transport-phase-obstruction`). -/
theorem maximal_transport_depth_threshold {m n p : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m)
    (hp : Nat.ceil (maximalTransportDepth n) ≤ p) :
    Real.sqrt (n ^ m : ℕ) ≤ shellWeightVector m n (fun _ ↦ constructiveXYAngle n) p 0 := by
  rw [shellWeightVector_zero_constructiveXYAngle (by omega) fun _ _ ↦ rfl,
    sqrt_pow_le_constructiveGrowth_iff hn (by omega)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hp)

private lemma exp_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    Complex.exp (-Complex.I * ((constructiveXYAngle n : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) ∧
      Complex.exp (Complex.I * ((constructiveXYAngle n : ℝ) : ℂ) / ((n : ℂ) - 1)) =
        Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [constructiveXYAngle_def]
  have h1 : -Complex.I * ((Real.pi * ((n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ) =
      Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ) - Real.pi * Complex.I := by
    push_cast; field_simp; ring
  have h2 : Complex.I * ((Real.pi * ((n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ) / ((n : ℂ) - 1) =
      Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ) := by push_cast; field_simp
  exact ⟨by rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I]; ring, congrArg Complex.exp h2⟩

/-- Exact diagonal entry $a_0(\beta_\star) = e^{i \pi / n} (1 - 2 / n)$ for $n \ge 2$. -/
theorem completeXYDiagAmp_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    completeXYDiagAmp n (constructiveXYAngle n) =
      Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) * (((1 - 2 / (n : ℝ)) : ℝ) : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases exp_constructiveXYAngle hn with ⟨h1, h2⟩
  rw [completeXYDiagAmp_def, h1, h2]; push_cast; field_simp; ring

/-- Exact off-diagonal entry $a_1(\beta_\star) = e^{i \pi / n} (-2 / n)$ for $n \ge 2$. -/
theorem completeXYOffDiagAmp_constructiveXYAngle {n : ℕ} (hn : 2 ≤ n) :
    completeXYOffDiagAmp n (constructiveXYAngle n) =
      Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) * (((-2 / (n : ℝ)) : ℝ) : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases exp_constructiveXYAngle hn with ⟨h1, h2⟩
  rw [completeXYOffDiagAmp_def, h1, h2]; push_cast; field_simp; ring

private lemma exists_real_linear_dep_three (z₀ z₁ z₂ : ℂ) (hz₀ : z₀ ≠ 0) :
    ∃ a₀ a₁ a₂ : ℝ, (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      (a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁ + (a₂ : ℂ) * z₂ = 0 := by
  let a₀ := z₁.re * z₂.im - z₁.im * z₂.re; let a₁ := z₂.re * z₀.im - z₂.im * z₀.re
  let a₂ := z₀.re * z₁.im - z₀.im * z₁.re
  by_cases hne : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0
  · exact ⟨a₀, a₁, a₂, hne, Complex.ext (by simp [a₀, a₁, a₂]; ring) (by simp [a₀, a₁, a₂]; ring)⟩
  · push Not at hne; have ha2 : z₀.re * z₁.im = z₀.im * z₁.re := sub_eq_zero.mp hne.2.2
    by_cases hre : z₀.re ≠ 0
    · exact ⟨-z₁.re, z₀.re, 0, Or.inr (Or.inl hre), Complex.ext (by simp; ring) (by simp; linarith)⟩
    · have him : z₀.im ≠ 0 := fun him ↦ hz₀ (Complex.ext (not_ne_iff.mp hre) him)
      exact ⟨-z₁.im, z₀.im, 0, Or.inr (Or.inl him), Complex.ext (by simp; linarith) (by simp; ring)⟩

private lemma four_dir_aux {z u : Fin 4 → ℂ} (hpos : ∀ i, 0 < (u i * z i).re)
    (hneg : ∀ i a, i ≠ a → (u i * z a).re < 0) {a₀ a₁ a₂ : ℝ} (hne : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0)
    (hsum : (a₀ : ℂ) * z 0 + (a₁ : ℂ) * z 1 + (a₂ : ℂ) * z 2 = 0)
    (htwo : (0 ≤ a₀ ∧ 0 ≤ a₁) ∨ (0 ≤ a₀ ∧ 0 ≤ a₂) ∨ (0 ≤ a₁ ∧ 0 ≤ a₂)) : False := by
  have hre (i : Fin 4) : a₀ * (u i * z 0).re + a₁ * (u i * z 1).re + a₂ * (u i * z 2).re = 0 := by
    have h0 := congrArg Complex.re (show u i * ((a₀ : ℂ) * z 0 + (a₁ : ℂ) * z 1 +
      (a₂ : ℂ) * z 2) = 0 by rw [hsum, mul_zero])
    have hm (a : ℝ) (w : ℂ) : (u i * ((a : ℂ) * w)).re = a * (u i * w).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    simp only [mul_add, Complex.add_re, Complex.zero_re] at h0; simpa [hm] using h0
  have hnm {i a : Fin 4} (h : i ≠ a) : (u i * z a).re ≤ 0 := (hneg i a h).le
  by_cases ha₀ : 0 ≤ a₀ <;> by_cases ha₁ : 0 ≤ a₁ <;> by_cases ha₂ : 0 ≤ a₂
  · have h3 := hre 3
    have h0 := mul_nonpos_of_nonneg_of_nonpos ha₀ (hnm (by decide : (3 : Fin 4) ≠ 0))
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha₁ (hnm (by decide : (3 : Fin 4) ≠ 1))
    have h2 := mul_nonpos_of_nonneg_of_nonpos ha₂ (hnm (by decide : (3 : Fin 4) ≠ 2))
    rcases hne with h | h | h
    · linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne ha₀ h.symm) (hneg 3 0 (by decide))]
    · linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne ha₁ h.symm) (hneg 3 1 (by decide))]
    · linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne ha₂ h.symm) (hneg 3 2 (by decide))]
  · linarith [hre 2, mul_neg_of_neg_of_pos (lt_of_not_ge ha₂) (hpos 2),
      mul_nonpos_of_nonneg_of_nonpos ha₀ (hnm (by decide : (2 : Fin 4) ≠ 0)),
      mul_nonpos_of_nonneg_of_nonpos ha₁ (hnm (by decide : (2 : Fin 4) ≠ 1))]
  · linarith [hre 1, mul_neg_of_neg_of_pos (lt_of_not_ge ha₁) (hpos 1),
      mul_nonpos_of_nonneg_of_nonpos ha₀ (hnm (by decide : (1 : Fin 4) ≠ 0)),
      mul_nonpos_of_nonneg_of_nonpos ha₂ (hnm (by decide : (1 : Fin 4) ≠ 2))]
  · rcases htwo with h | h | h <;> simp_all
  · linarith [hre 0, mul_neg_of_neg_of_pos (lt_of_not_ge ha₀) (hpos 0),
      mul_nonpos_of_nonneg_of_nonpos ha₁ (hnm (by decide : (0 : Fin 4) ≠ 1)),
      mul_nonpos_of_nonneg_of_nonpos ha₂ (hnm (by decide : (0 : Fin 4) ≠ 2))]
  all_goals rcases htwo with h | h | h <;> simp_all

/-- Four-direction separation impossibility (`cor:maximal-transport-phase-obstruction`). -/
theorem four_direction_separation_absurd (z u : Fin 4 → ℂ) :
    ¬ ((∀ i, 0 < (u i * z i).re) ∧ (∀ i a, i ≠ a → (u i * z a).re < 0)) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨a₀, a₁, a₂, hne, hsum⟩ :=
    exists_real_linear_dep_three (z 0) (z 1) (z 2) fun h ↦ by simpa [h] using hpos 0
  by_cases htwo : (0 ≤ a₀ ∧ 0 ≤ a₁) ∨ (0 ≤ a₀ ∧ 0 ≤ a₂) ∨ (0 ≤ a₁ ∧ 0 ≤ a₂)
  · exact four_dir_aux hpos hneg hne hsum htwo
  · refine four_dir_aux hpos hneg (a₀ := -a₀) (a₁ := -a₁) (a₂ := -a₂) ?_
      (by push_cast; linear_combination -hsum) ?_
    · rcases hne with h | h | h <;> [exact Or.inl (neg_ne_zero.mpr h);
        exact Or.inr (Or.inl (neg_ne_zero.mpr h)); exact Or.inr (Or.inr (neg_ne_zero.mpr h))]
    · by_cases h0 : 0 ≤ a₀ <;> by_cases h1 : 0 ≤ a₁ <;> by_cases h2 : 0 ≤ a₂ <;> simp_all [le_of_lt]

private lemma hammingDist_update_update {m n : ℕ} (y : Fin m → Fin n) (b₀ : Fin m)
    {c₁ c₂ : Fin n} : hammingDist (Function.update y b₀ c₁) (Function.update y b₀ c₂) =
      if c₁ = c₂ then 0 else 1 := by
  classical
  have hfilt : (Finset.univ.filter fun b : Fin m ↦ Function.update y b₀ c₁ b ≠
      Function.update y b₀ c₂ b) = if c₁ = c₂ then ∅ else {b₀} := by
    ext b; by_cases hb : b = b₀ <;> [subst hb; skip] <;> split_ifs with hc <;> simp_all
  change (Finset.univ.filter _).card = _; rw [hfilt]; split_ifs <;> simp

private lemma prod_fin_two_add {M : Type*} [CommMonoid M] {p : ℕ} (hp : 2 ≤ p) (f : Fin p → M) :
    ∏ ℓ : Fin p, f ℓ = f ⟨0, by omega⟩ * (f ⟨1, by omega⟩ *
      ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p ↦ 2 ≤ ℓ.1), f ℓ) := by
  let ℓ₀ : Fin p := ⟨0, by omega⟩; let ℓ₁ : Fin p := ⟨1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ℓ₀),
    ← Finset.mul_prod_erase (Finset.univ.erase ℓ₀) f
      (Finset.mem_erase.mpr ⟨by simp [ℓ₀, ℓ₁, Fin.ext_iff], Finset.mem_univ ℓ₁⟩)]
  congr 2; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext ℓ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
  rw [show (ℓ ≠ ℓ₀ ↔ ℓ.1 ≠ 0) by simp [ℓ₀, Fin.ext_iff],
    show (ℓ ≠ ℓ₁ ↔ ℓ.1 ≠ 1) by simp [ℓ₁, Fin.ext_iff]]; omega

/-- Helper for `cor:maximal-transport-phase-obstruction` covering all $m \ge 1$. -/
theorem maximal_transport_phase_obstruction_of_one_le {m n p : ℕ} (hn : 4 ≤ n) (hm : 1 ≤ m)
    (hp : 2 ≤ p) (E : (Fin (m * n) → Bool) → ℝ) (γ : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi) : ¬ (∀ x : Fin p → Fin m → Fin n,
      pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x ≠ 0 →
        Complex.InAngularArc (pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x) α Θ) := by
  intro harc
  let β : Fin p → ℝ := fun _ ↦ constructiveXYAngle n
  let b₀ : Fin m := ⟨0, hm⟩; let ι : Fin 4 → Fin n := fun k ↦ ⟨k.1, by omega⟩
  let ℓ₀ : Fin p := ⟨0, by omega⟩; let ℓ₁ : Fin p := ⟨1, by omega⟩
  let ζ := Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ))
  let d₀ := 1 - 2 / (n : ℝ); let d₁ := 2 / (n : ℝ)
  have hd₀_pos : 0 < d₀ := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn
    dsimp [d₀]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; positivity
  have ha₀ := completeXYDiagAmp_constructiveXYAngle (by omega : 2 ≤ n)
  have ha₁ : completeXYOffDiagAmp n (constructiveXYAngle n) = -(ζ * (d₁ : ℂ)) := by
    rw [completeXYOffDiagAmp_constructiveXYAngle (by omega)]; dsimp [ζ, d₁]; push_cast; ring
  have ha₀_ne : completeXYDiagAmp n (constructiveXYAngle n) ≠ 0 := by
    rw [ha₀]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hd₀_pos.ne')
  have ha₁_ne : completeXYOffDiagAmp n (constructiveXYAngle n) ≠ 0 := by
    rw [ha₁]; exact neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr hd₁_pos.ne'))
  let xPath (i a : Fin 4) (ℓ : Fin p) := if ℓ.1 = 0 then Function.update y b₀ (ι a) else
    if ℓ.1 = 1 then Function.update y b₀ (ι i) else y
  let layer (ℓ : Fin p) (u v : Fin m → Fin n) : ℂ := Complex.exp (-Complex.I * (γ ℓ : ℂ) *
    (E (productOneHotBits u) : ℂ)) * ⟪productOneHotKet v, completeXYProductMixer m n (β ℓ)
      (productOneHotKet u)⟫_ℂ
  let tail : ℂ := ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p ↦ 2 ≤ ℓ.1), layer ℓ y y
  have htail_ne : tail ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ mul_ne_zero
    (Complex.exp_ne_zero _) (by rw [product_mixer_amplitude (by omega) (β ℓ) y y,
      hammingDist_self, Nat.sub_zero, pow_zero, mul_one]; exact pow_ne_zero m ha₀_ne)
  let mid (i : Fin 4) := layer ℓ₁ (Function.update y b₀ (ι i)) y
  have hmid_ne (i : Fin 4) : mid i ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by
    rw [product_mixer_amplitude (by omega) (β ℓ₁) y _]
    exact mul_ne_zero (pow_ne_zero _ ha₀_ne) (pow_ne_zero _ ha₁_ne))
  let z (a : Fin 4) := Complex.exp (-Complex.I * (γ ℓ₀ : ℂ) *
    (E (productOneHotBits (Function.update y b₀ (ι a))) : ℂ))
  let u (i : Fin 4) := Complex.exp (-Complex.I * (α : ℂ)) * (ζ ^ m * mid i * tail)
  have hfactor (i a : Fin 4) : pathSummand m n E γ β y (xPath i a) = (if i = a then
      ((d₀ ^ m : ℝ) : ℂ) else -(((d₀ ^ (m - 1) * d₁ : ℝ) : ℂ))) * (ζ ^ m * mid i * tail * z a) := by
    rw [pathSummand_def, prod_fin_two_add hp]
    have hs_ge2 {ℓ : Fin p} (hℓ : 1 ≤ ℓ.1) : extendPathWithTarget y (xPath i a) ℓ.succ = y := by
      induction h : ℓ.succ using Fin.lastCases with
      | last => exact extendPathWithTarget_last y _
      | cast j =>
        have hj : 2 ≤ j.1 := by have := congrArg Fin.val h; simp at this; omega
        rw [extendPathWithTarget_castSucc]
        simp [xPath, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
    have htail_eq : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p ↦ 2 ≤ ℓ.1),
        layer ℓ (xPath i a ℓ) (extendPathWithTarget y (xPath i a) ℓ.succ)) = tail :=
      Finset.prod_congr rfl fun ℓ hℓ ↦ by have h2 := (Finset.mem_filter.mp hℓ).2; rw [show
        xPath i a ℓ = y by simp [xPath, show ℓ.1 ≠ 0 by omega, show ℓ.1 ≠ 1 by omega],
        hs_ge2 (by omega)]
    have hx0 : xPath i a ℓ₀ = Function.update y b₀ (ι a) := by simp [xPath, ℓ₀]
    have hx1 : xPath i a ℓ₁ = Function.update y b₀ (ι i) := by simp [xPath, ℓ₁]
    have hx0s : extendPathWithTarget y (xPath i a) ℓ₀.succ = Function.update y b₀ (ι i) := by
      rw [show ℓ₀.succ = ℓ₁.castSucc from Fin.ext rfl, extendPathWithTarget_castSucc]; exact hx1
    dsimp only [layer] at htail_eq; rw [hx0, hx1, hx0s, hs_ge2 (by simp), htail_eq]
    have hm0 : ⟪productOneHotKet (Function.update y b₀ (ι i)), completeXYProductMixer m n (β ℓ₀)
        (productOneHotKet (Function.update y b₀ (ι a)))⟫_ℂ = (if i = a then ((d₀ ^ m : ℝ) : ℂ) else
        -(((d₀ ^ (m - 1) * d₁ : ℝ) : ℂ))) * ζ ^ m := by
      rw [product_mixer_amplitude (by omega) (β ℓ₀), hammingDist_update_update]; dsimp [β]
      rw [ha₀, ha₁]; by_cases hia : i = a
      · subst hia; simp only [↓reduceIte, Nat.sub_zero, pow_zero, mul_one, mul_pow]
        dsimp [d₀, ζ]; push_cast; ring
      · have hne_ai : ι a ≠ ι i := fun h ↦ hia (Fin.ext (Fin.mk.inj h)).symm
        simp only [hia, hne_ai, ↓reduceIte, pow_one]
        rw [show (ζ * (d₀ : ℂ)) ^ (m - 1) * -(ζ * (d₁ : ℂ)) = -(ζ ^ (m - 1) * ζ) *
          ((d₀ : ℂ) ^ (m - 1) * (d₁ : ℂ)) by rw [mul_pow]; ring, ← pow_succ,
          Nat.sub_add_cancel hm]; push_cast; ring
    change z a * _ * (mid i * tail) = _; rw [hm0]; ring
  have hne_all (i a : Fin 4) : pathSummand m n E γ β y (xPath i a) ≠ 0 := by
    rw [hfactor]
    have hc : (if i = a then ((d₀ ^ m : ℝ) : ℂ) else -(((d₀ ^ (m - 1) * d₁ : ℝ) : ℂ))) ≠ 0 := by
      split_ifs
      · exact Complex.ofReal_ne_zero.mpr (pow_pos hd₀_pos m).ne'
      · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
          (mul_pos (pow_pos hd₀_pos (m - 1)) hd₁_pos).ne')
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero m (Complex.exp_ne_zero _)) (hmid_ne i)) htail_ne) (Complex.exp_ne_zero _))
  have hΘ0 := Complex.nonneg_of_inAngularArc (harc (xPath 0 0) (hne_all 0 0))
  have hre_pos (i a : Fin 4) :
      0 < (Complex.exp (-Complex.I * (α : ℂ)) * pathSummand m n E γ β y (xPath i a)).re :=
    lt_of_lt_of_le (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      (norm_pos_iff.mpr (hne_all i a)))
      (Complex.re_exp_neg_I_mul_ge_of_inAngularArc hΘ0 hΘ.le (harc (xPath i a) (hne_all i a)))
  refine four_direction_separation_absurd z u ⟨fun i ↦ ?_, fun i a hia ↦ ?_⟩
  · have h := hre_pos i i; rw [hfactor i i, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
      show Complex.exp (-Complex.I * (α : ℂ)) * (((d₀ ^ m : ℝ) : ℂ) * (ζ ^ m * mid i * tail *
        z i)) = ((d₀ ^ m : ℝ) : ℂ) * (u i * z i) by dsimp [u]; ring, Complex.re_ofReal_mul] at h
    exact (mul_pos_iff_of_pos_left (pow_pos hd₀_pos m)).mp h
  · have h := hre_pos i a; rw [hfactor i a, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hia),
      show Complex.exp (-Complex.I * (α : ℂ)) * (-(((d₀ ^ (m - 1) * d₁ : ℝ) : ℂ)) * (ζ ^ m *
        mid i * tail * z a)) = -(((d₀ ^ (m - 1) * d₁ : ℝ) : ℂ) * (u i * z a)) by
        dsimp [u]; ring, Complex.neg_re, Complex.re_ofReal_mul] at h
    have hpos_m : 0 < d₀ ^ (m - 1) * d₁ := mul_pos (pow_pos hd₀_pos (m - 1)) hd₁_pos; nlinarith

/-- Single-cone phase obstruction (`cor:maximal-transport-phase-obstruction`,
`main.tex:1902-1922`): for $n \ge 4$, $m \ge 2$, and $p \ge 2$ at $\beta_\star(n)$, no choice of
diagonal cost phases places all nonzero depth-$p$ path summands ending at $y$ in an angular arc
of width $\Theta < \pi$. -/
theorem maximal_transport_phase_obstruction {m n p : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (E : (Fin (m * n) → Bool) → ℝ) (γ : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi) : ¬ (∀ x : Fin p → Fin m → Fin n,
      pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x ≠ 0 →
        Complex.InAngularArc (pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x) α Θ) :=
  maximal_transport_phase_obstruction_of_one_le hn (by omega) hp E γ y hΘ

/-- Unconditional form of `maximal_transport_phase_obstruction`. -/
theorem maximal_transport_phase_obstruction_forall {m n p : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m)
    (hp : 2 ≤ p) (E : (Fin (m * n) → Bool) → ℝ) (γ : Fin p → ℝ) (y : Fin m → Fin n)
    {α Θ : ℝ} (hΘ : Θ < Real.pi) : ¬ (∀ x : Fin p → Fin m → Fin n,
      Complex.InAngularArc (pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x) α Θ) :=
  fun h ↦ maximal_transport_phase_obstruction hn hm hp E γ y hΘ fun x _ ↦ h x

/-- Combined statement of `cor:maximal-transport-phase-obstruction` (`main.tex:1902-1922`):
for $n \ge 4$, $m \ge 2$, and constant constructive angle $\beta_\star(n)$, the target-shell mass
equals $(3 - 4 / n)^{mp}$, reaches $v_0^{(p)} \ge n^{m / 2}$ whenever
$p \ge \lceil \log n / (2 \log(3 - 4 / n)) \rceil$, and for $p \ge 2$ admits no diagonal cost
phases placing all nonzero depth-$p$ path summands ending at $y$ in an arc of width
$\Theta < \pi$. -/
theorem maximal_transport_and_phase_obstruction {m n p : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) :
    shellWeightVector m n (fun _ ↦ constructiveXYAngle n) p 0 =
        (3 - 4 / (n : ℝ)) ^ (m * p) ∧
      (Nat.ceil (maximalTransportDepth n) ≤ p →
        Real.sqrt (n ^ m : ℕ) ≤
          shellWeightVector m n (fun _ ↦ constructiveXYAngle n) p 0) ∧
      (2 ≤ p → ∀ (E : (Fin (m * n) → Bool) → ℝ) (γ : Fin p → ℝ) (y : Fin m → Fin n)
        (α Θ : ℝ), Θ < Real.pi → ¬ (∀ x : Fin p → Fin m → Fin n,
          pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x ≠ 0 →
            Complex.InAngularArc
              (pathSummand m n E γ (fun _ ↦ constructiveXYAngle n) y x) α Θ)) :=
  ⟨shellWeightVector_zero_constructiveXYAngle (by omega) fun _ _ ↦ rfl,
    fun hp ↦ maximal_transport_depth_threshold hn hm hp,
    fun hp E γ y α Θ hΘ ↦
      maximal_transport_phase_obstruction hn hm hp E γ y (α := α) (Θ := Θ) hΘ⟩

/-! ### 4. Sampling Complexity and Concrete Non-Vacuity Witnesses (`app:sampling-complexity`) -/

/-- Known-target Hamming-distance cost function $E_y(z) = d(x, y)$ (`app:sampling-complexity`). -/
def knownTargetCost {m n : ℕ} (y : Fin m → Fin n) (z : Fin (m * n) → Bool) : ℝ :=
  ∑ b : Fin m, if (blockBitsEquiv m n).symm z b (y b) then (0 : ℝ) else 1

lemma knownTargetCost_def {m n : ℕ} (y : Fin m → Fin n) (z : Fin (m * n) → Bool) :
    knownTargetCost y z =
      ∑ b : Fin m, if (blockBitsEquiv m n).symm z b (y b) then (0 : ℝ) else 1 := by rfl

/-- On `productOneHotBits x`, `knownTargetCost y` equals `hammingDist x y`. -/
theorem knownTargetCost_productOneHotBits {m n : ℕ} (y x : Fin m → Fin n) :
    knownTargetCost y (productOneHotBits x) = (hammingDist x y : ℝ) := by
  rw [knownTargetCost_def, blockBitsEquiv_symm_productOneHotBits]
  simp_rw [show ∀ b : Fin m, (if oneHotBits n (x b) (y b) then (0 : ℝ) else 1) =
    if x b ≠ y b then (1 : ℝ) else 0 by
    intro b; rw [oneHotBits_apply]; simp only [eq_comm]; split_ifs <;> simp_all,
    Finset.sum_boole]; rfl

/-- For $m \ge 1$ and $n \ge 2$, `knownTargetCost y` is genuinely non-constant. -/
theorem knownTargetCost_nonconstant {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (y : Fin m → Fin n) :
    knownTargetCost y (productOneHotBits y) = 0 ∧
      ∃ x : Fin m → Fin n, knownTargetCost y (productOneHotBits x) = 1 := by
  refine ⟨by simp [knownTargetCost_productOneHotBits], ?_⟩
  let b₀ : Fin m := ⟨0, hm⟩; let c : Fin n := if (y b₀).1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc : c ≠ y b₀ := by
    dsimp [c]; split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp_all
  refine ⟨Function.update y b₀ c, ?_⟩; rw [knownTargetCost_productOneHotBits]
  have hfilt : (Finset.univ.filter fun b : Fin m ↦ Function.update y b₀ c b ≠ y b) = {b₀} := by
    ext b; by_cases hb : b = b₀ <;> [subst hb; skip] <;> simp_all
  change ((Finset.univ.filter _).card : ℝ) = 1; rw [hfilt, Finset.card_singleton]; norm_num

/-- Identity cost phases for layers $0, \dots, p - 2$ and $\gamma_{p - 1} = \pi$. -/
noncomputable def knownTargetGammas (p : ℕ) : Fin p → ℝ :=
  fun ℓ ↦ if ℓ.1 + 1 = p then Real.pi else 0

lemma knownTargetGammas_def (p : ℕ) :
    knownTargetGammas p = fun ℓ ↦ if ℓ.1 + 1 = p then Real.pi else 0 := by rfl

/-- Surviving coherent fraction $\kappa_y := \frac{\sqrt{n^m P_y}}{v_0^{(p)}}$. -/
noncomputable def survivingCoherentFraction (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) : ℝ :=
  Real.sqrt (((n ^ m : ℕ) : ℝ) * bornProb (ceQaoaState m n E γ β) (productOneHotBits y)) /
    shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0

lemma survivingCoherentFraction_def (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) : survivingCoherentFraction m n E γ β y =
      Real.sqrt (((n ^ m : ℕ) : ℝ) * bornProb (ceQaoaState m n E γ β) (productOneHotBits y)) /
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by rfl

private lemma sum_inner_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (c : Fin n) :
    ∑ a : Fin n, ⟪qubitOneHotKet c, completeXYBlockMixer n β (qubitOneHotKet a)⟫_ℂ =
      Complex.exp (-Complex.I * (β : ℂ)) := by
  simp_rw [single_block_xy_amplitudes hn β c, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ c)]
  have hrest : (∑ a ∈ Finset.univ.erase c, if c = a then completeXYDiagAmp n β else
      completeXYOffDiagAmp n β) = (((n : ℝ) - 1 : ℝ) : ℂ) * completeXYOffDiagAmp n β := by
    rw [Finset.sum_congr rfl fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm
        (Finset.mem_erase.mp ha).1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]; push_cast; rfl
  simp only [↓reduceIte]; rw [hrest, completeXYDiagAmp_def, completeXYOffDiagAmp_def]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp; ring

/-- For $n \ge 2$ and every $\beta \in \mathbb{R}$, the uniform product one-hot state
$\ket{s_0}$ is an eigenstate of `completeXYProductMixer m n β` with eigenvalue $e^{-i m \beta}$
(`app:sampling-complexity`). -/
theorem completeXYProductMixer_productUniformOneHotState {m n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    completeXYProductMixer m n β (productUniformOneHotState m n) =
      Complex.exp (-Complex.I * ((m : ℝ) * β : ℂ)) • productUniformOneHotState m n := by
  rw [eq_sum_inner_productOneHotKet_of_mem (completeXYProductMixer_mapsTo_productOneHotSubspace
      m n β (productUniformOneHotState_mem m n)), eq_sum_inner_productOneHotKet_of_mem
      (Submodule.smul_mem _ _ (productUniformOneHotState_mem m n))]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (· • productOneHotKet z) ?_
  rw [inner_smul_right, inner_productOneHotKet_productUniformOneHotState]
  nth_rw 1 [productUniformOneHotState_def]; rw [map_smul, map_sum, inner_smul_right, inner_sum]
  simp_rw [inner_productOneHotKet_completeXYProductMixer_eq_prod]
  rw [← Fintype.prod_sum (fun b a ↦ ⟪qubitOneHotKet (z b), completeXYBlockMixer n β
    (qubitOneHotKet a)⟫_ℂ)]; simp_rw [sum_inner_completeXYBlockMixer hn β]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul, mul_comm]
  congr 2; push_cast; ring

private lemma ceQaoaState_zero_gammas {m n : ℕ} (hn : 2 ≤ n) (E : (Fin (m * n) → Bool) → ℝ)
    (k : ℕ) (β : ℝ) : ceQaoaState m n E (fun _ : Fin k ↦ 0) (fun _ : Fin k ↦ β) =
      Complex.exp (-Complex.I * (((k * m : ℕ) : ℝ) * β : ℂ)) •
        productUniformOneHotState m n := by
  induction k with
  | zero => simp [ceQaoaState_zero]
  | succ k ih =>
    rw [ceQaoaState_succ]
    change ceQaoaLayer m n E 0 β (ceQaoaState m n E (fun _ ↦ 0) (fun _ ↦ β)) = _
    rw [ih, ceQaoaLayer_apply, diagPhaseUnitary_zero_left, LinearMap.id_apply, map_smul,
      completeXYProductMixer_productUniformOneHotState hn, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Exact matrix element of the $n = 4$ constructive product mixer (`app:sampling-complexity`):
$\langle y \mid U_\star^{\otimes m} \mid x \rangle = e^{i m \pi / 4} 2^{-m} (-1)^{d(x, y)}$. -/
theorem product_mixer_four_constructiveXYAngle_matrixElem (m : ℕ) (y x : Fin m → Fin 4) :
    ⟪productOneHotKet y,
        completeXYProductMixer m 4 (constructiveXYAngle 4) (productOneHotKet x)⟫_ℂ =
      Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) ^ m * ((1 / 2 : ℝ) : ℂ) ^ m *
        ((-1 : ℂ) ^ hammingDist x y) := by
  let ζ := Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ))
  have ha₀ : completeXYDiagAmp 4 (constructiveXYAngle 4) = ζ * ((1 / 2 : ℝ) : ℂ) := by
    rw [completeXYDiagAmp_constructiveXYAngle (by decide)]; dsimp [ζ]; push_cast; norm_num
  have ha₁ : completeXYOffDiagAmp 4 (constructiveXYAngle 4) =
      (-1 : ℂ) * (ζ * ((1 / 2 : ℝ) : ℂ)) := by
    rw [completeXYOffDiagAmp_constructiveXYAngle (by decide)]; dsimp [ζ]; push_cast; norm_num
  have hd : hammingDist x y ≤ m := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  rw [product_mixer_amplitude (by decide) (constructiveXYAngle 4) y x, ha₀, ha₁]
  calc (ζ * ((1 / 2 : ℝ) : ℂ)) ^ (m - hammingDist x y) *
        ((-1 : ℂ) * (ζ * ((1 / 2 : ℝ) : ℂ))) ^ hammingDist x y
      = ((ζ * ((1 / 2 : ℝ) : ℂ)) ^ (m - hammingDist x y) *
          (ζ * ((1 / 2 : ℝ) : ℂ)) ^ hammingDist x y) * (-1 : ℂ) ^ hammingDist x y := by
        rw [mul_pow (-1 : ℂ) (ζ * ((1 / 2 : ℝ) : ℂ))]; ring
    _ = (ζ * ((1 / 2 : ℝ) : ℂ)) ^ m * (-1 : ℂ) ^ hammingDist x y := by
        rw [← pow_add, Nat.sub_add_cancel hd]
    _ = ζ ^ m * ((1 / 2 : ℝ) : ℂ) ^ m * ((-1 : ℂ) ^ hammingDist x y) := by rw [mul_pow]

/-- For $n = 4$ and $\beta = \beta_\star(4)$, removing the global phase $e^{i m \pi / 4}$ from the
row $\langle y \mid U_\star^{\otimes m}$ leaves signed entry $2^{-m} (-1)^{d(x, y)}$, with
modulus $2^{-m}$ at every $x$ (`app:sampling-complexity`). -/
theorem known_target_row_sign_and_norm (m : ℕ) (y x : Fin m → Fin 4) :
    Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) *
        ⟪productOneHotKet y,
          completeXYProductMixer m 4 (constructiveXYAngle 4) (productOneHotKet x)⟫_ℂ =
        ((1 / 2 : ℝ) : ℂ) ^ m * ((-1 : ℂ) ^ hammingDist x y) ∧
      ‖⟪productOneHotKet y,
          completeXYProductMixer m 4 (constructiveXYAngle 4) (productOneHotKet x)⟫_ℂ‖ =
        (1 / 2 : ℝ) ^ m := by
  let ζ := Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ))
  have hζ : ‖ζ‖ = 1 := by dsimp [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hphase : Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) * ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show -Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ) +
        (m : ℂ) * (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [product_mixer_four_constructiveXYAngle_matrixElem m y x]
  refine ⟨?_, ?_⟩
  · calc Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) *
          (ζ ^ m * ((1 / 2 : ℝ) : ℂ) ^ m * (-1 : ℂ) ^ hammingDist x y)
        = (Complex.exp (-Complex.I * (((m : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) * ζ ^ m) *
            (((1 / 2 : ℝ) : ℂ) ^ m * (-1 : ℂ) ^ hammingDist x y) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) ^ m * ((-1 : ℂ) ^ hammingDist x y) := by rw [hphase, one_mul]
  · change ‖ζ ^ m * ((1 / 2 : ℝ) : ℂ) ^ m * (-1 : ℂ) ^ hammingDist x y‖ = (1 / 2 : ℝ) ^ m
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hζ, one_pow, one_mul,
      show ‖(-1 : ℂ)‖ = 1 by norm_num, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

private lemma amplitude_lastLayer_four (m : ℕ) (y x : Fin m → Fin 4) :
    ⟪productOneHotKet y, completeXYProductMixer m 4 (constructiveXYAngle 4)
      (diagPhaseUnitary Real.pi (knownTargetCost y) (productOneHotKet x))⟫_ℂ =
      (Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ)) ^ m := by
  have hdiag : diagPhaseUnitary Real.pi (knownTargetCost y) (productOneHotKet x) =
      ((-1 : ℂ) ^ hammingDist x y) • productOneHotKet x := by
    rw [productOneHotKet_def, diagPhaseUnitary_ket, knownTargetCost_productOneHotBits]; congr 1
    rw [show -Complex.I * (Real.pi : ℂ) * ((hammingDist x y : ℝ) : ℂ) = (hammingDist x y : ℕ) *
      (-(Real.pi * Complex.I)) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]; norm_num
  rw [hdiag, map_smul, inner_smul_right,
    product_mixer_four_constructiveXYAngle_matrixElem m y x]
  calc (-1 : ℂ) ^ hammingDist x y *
        (Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) ^ m *
          ((1 / 2 : ℝ) : ℂ) ^ m * (-1 : ℂ) ^ hammingDist x y)
      = ((-1 : ℂ) * (-1 : ℂ)) ^ hammingDist x y *
          (Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) ^ m *
            ((1 / 2 : ℝ) : ℂ) ^ m) := by
        rw [mul_pow (-1 : ℂ) (-1 : ℂ)]; ring
    _ = (Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ)) ^ m := by
        rw [mul_neg_one, neg_neg, one_pow, one_mul, ← mul_pow]

/-- Exact known-target coherent success at maximal transport (`app:sampling-complexity`,
`eq:known-target-exact-success`). -/
theorem known_target_exact_success {m p : ℕ} (hp : 1 ≤ p) (y : Fin m → Fin 4) :
    let β : Fin p → ℝ := fun _ ↦ constructiveXYAngle 4; let γ := knownTargetGammas p
    let E : (Fin (m * 4) → Bool) → ℝ := knownTargetCost y
    bornProb (ceQaoaState m 4 E γ β) (productOneHotBits y) = 1 ∧
      shellWeightVector m 4 (fun _ ↦ constructiveXYAngle 4) p 0 = (2 : ℝ) ^ (m * p) ∧
      survivingCoherentFraction m 4 E γ β y = (2 : ℝ) ^ (-((m * (p - 1) : ℕ) : ℤ)) := by
  intro β γ E
  have hv_full : shellWeightVector m 4 (fun _ ↦ constructiveXYAngle 4) p 0 = (2 : ℝ) ^ (m * p) := by
    rw [shellWeightVector_zero_constructiveXYAngle (by decide) fun _ _ ↦ rfl]; norm_num
  have hsqrt4 : Real.sqrt (4 ^ m : ℕ) = (2 : ℝ) ^ m := by
    rw [← Real.sqrt_sq (pow_nonneg zero_le_two m), ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hborn : bornProb (ceQaoaState m 4 E γ β) (productOneHotBits y) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hγ_pref : γ ∘ Fin.castSucc = fun _ : Fin k ↦ 0 := funext fun i ↦
      ite_eq_right_iff.mpr fun h ↦ by have := i.isLt; change i.1 + 1 = k + 1 at h; omega
    let c := Complex.exp (((-(((k * m : ℕ) : ℝ) * constructiveXYAngle 4) : ℝ) : ℂ) * Complex.I)
    let ζ := Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ))
    have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hc_state : ceQaoaState m 4 E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) =
        c • productUniformOneHotState m 4 := by
      rw [hγ_pref, show β ∘ Fin.castSucc = fun _ : Fin k ↦ constructiveXYAngle 4 from rfl,
        ceQaoaState_zero_gammas (by decide) E k (constructiveXYAngle 4)]
      congr 2; push_cast; ring
    have hinner : ⟪productOneHotKet y, ceQaoaState m 4 E γ β⟫_ℂ = c * ζ ^ m := by
      rw [ceQaoaState_succ, hc_state, ceQaoaLayer_apply,
        show γ (Fin.last k) = Real.pi by dsimp [γ, knownTargetGammas]; simp,
        show β (Fin.last k) = constructiveXYAngle 4 from rfl, map_smul, map_smul, inner_smul_right,
        productUniformOneHotState_def, map_smul, map_sum, map_smul, map_sum, inner_smul_right,
        inner_sum, hsqrt4]
      dsimp only [E]; simp_rw [amplitude_lastLayer_four m y]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_pow]; dsimp [ζ]; push_cast
      rw [show (4 : ℂ) ^ m = (2 : ℂ) ^ m * (2 : ℂ) ^ m by rw [← mul_pow]; norm_num]; field_simp
      rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (by norm_num)), mul_one]
    rw [bornProb_productOneHotBits_eq_norm_sq_inner, hinner, norm_mul, norm_pow, hc_norm, hζ_norm]
    norm_num
  have hkappa : survivingCoherentFraction m 4 E γ β y = (2 : ℝ) ^ (-((m * (p - 1) : ℕ) : ℤ)) := by
    rw [survivingCoherentFraction_def, hborn, mul_one,
      shellWeightVector_zero_constructiveXYAngle (by decide) fun j hj ↦ by simp [hj, β], hsqrt4]
    have hmp : m * p = m + m * (p - 1) := by
      calc m * p = m * (1 + (p - 1)) := by congr 1; omega
        _ = m + m * (p - 1) := by ring
    rw [show (3 - 4 / ((4 : ℕ) : ℝ)) = 2 by norm_num, hmp, pow_add,
      div_mul_cancel_left₀ (pow_ne_zero m two_ne_zero), zpow_neg, zpow_natCast]
  exact ⟨hborn, hv_full, hkappa⟩

/-- Concrete $p = 1$ vs. $p = 2$ sampling-complexity contrast (`app:sampling-complexity`). -/
theorem witness_sampling_complexity_p_one_and_two :
    let y : Fin 2 → Fin 4 := fun _ ↦ 0
    let β₁ : Fin 1 → ℝ := fun _ ↦ constructiveXYAngle 4; let γ₁ := knownTargetGammas 1
    let β₂ : Fin 2 → ℝ := fun _ ↦ constructiveXYAngle 4; let γ₂ := knownTargetGammas 2
    (knownTargetCost y (productOneHotBits y) = 0 ∧
        ∃ x : Fin 2 → Fin 4, knownTargetCost y (productOneHotBits x) = 1) ∧
      ((∀ x : Fin 1 → Fin 2 → Fin 4, pathSummand 2 4 (knownTargetCost y) γ₁ β₁ y x ≠ 0 →
          Complex.InAngularArc (pathSummand 2 4 (knownTargetCost y) γ₁ β₁ y x) (Real.pi / 2) 0) ∧
        Real.sqrt (4 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) ≤
          ∏ ℓ : Fin 1, oneLayerTransferWeight 4 (β₁ ℓ) ∧ (1 : ℝ)⁻¹ ≤ Real.cos ((0 : ℝ) / 2) ∧
        bornProb (ceQaoaState 2 4 (knownTargetCost y) γ₁ β₁) (productOneHotBits y) = 1) ∧
      (¬ (∃ α Θ : ℝ, Θ < Real.pi ∧ ∀ x : Fin 2 → Fin 2 → Fin 4,
            pathSummand 2 4 (knownTargetCost y) γ₂ β₂ y x ≠ 0 →
              Complex.InAngularArc (pathSummand 2 4 (knownTargetCost y) γ₂ β₂ y x) α Θ) ∧
        bornProb (ceQaoaState 2 4 (knownTargetCost y) γ₂ β₂) (productOneHotBits y) = 1) := by
  intro y β₁ γ₁ β₂ γ₂
  have harc1 : ∀ x : Fin 1 → Fin 2 → Fin 4, pathSummand 2 4 (knownTargetCost y) γ₁ β₁ y x ≠ 0 →
      Complex.InAngularArc (pathSummand 2 4 (knownTargetCost y) γ₁ β₁ y x) (Real.pi / 2) 0 := by
    intro x _
    have hs : pathSummand 2 4 (knownTargetCost y) γ₁ β₁ y x =
        ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [pathSummand_def, Fin.prod_univ_one,
        show extendPathWithTarget y x (0 : Fin 1).succ = y from extendPathWithTarget_last y _,
        show γ₁ 0 = Real.pi by simp [γ₁, knownTargetGammas],
        show β₁ 0 = constructiveXYAngle 4 from rfl]
      calc Complex.exp (-Complex.I * (Real.pi : ℂ) * (knownTargetCost y
            (productOneHotBits (x 0)) : ℂ)) * ⟪productOneHotKet y, completeXYProductMixer 2 4
              (constructiveXYAngle 4) (productOneHotKet (x 0))⟫_ℂ
          = ⟪productOneHotKet y, completeXYProductMixer 2 4 (constructiveXYAngle 4)
              (diagPhaseUnitary Real.pi (knownTargetCost y) (productOneHotKet (x 0)))⟫_ℂ := by
            rw [productOneHotKet_def (x 0), diagPhaseUnitary_ket, ← productOneHotKet_def,
              map_smul, inner_smul_right]
        _ = (Complex.exp (Complex.I * ((Real.pi / (4 : ℝ) : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ)) ^ 2 :=
            amplitude_lastLayer_four 2 y (x 0)
        _ = _ := by rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [hs]; exact ⟨1 / 4, by norm_num, Real.pi / 2, by simp, rfl⟩
  have htrans1 : Real.sqrt (4 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ) / (2 : ℝ)) ≤
      ∏ ℓ : Fin 1, oneLayerTransferWeight 4 (β₁ ℓ) := by
    rw [Fin.prod_univ_one, show β₁ 0 = constructiveXYAngle 4 from rfl,
      oneLayerTransferWeight_constructiveXYAngle (by decide), show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; norm_num
  exact ⟨knownTargetCost_nonconstant (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) y,
    ⟨harc1, htrans1, by norm_num, (known_target_exact_success (m := 2) (p := 1) le_rfl y).1⟩,
    ⟨fun ⟨_, _, hΘ, h⟩ ↦ maximal_transport_phase_obstruction (by decide) (by decide)
      (by decide) (knownTargetCost y) γ₂ y hΘ h,
      (known_target_exact_success (m := 2) (p := 2) (by decide) y).1⟩⟩

private lemma amp_four_pi_div_four :
    completeXYDiagAmp 4 (Real.pi / 4) = Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) *
        (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) ∧
      completeXYOffDiagAmp 4 (Real.pi / 4) = Complex.exp (-Complex.I *
        ((Real.pi / 12 : ℝ) : ℂ)) * (-((1 / 4 : ℝ) : ℂ) * Complex.I) := by
  have hexp (c : ℝ) : Complex.exp (((c : ℝ) : ℂ) * Complex.I) =
      ((Real.cos c : ℝ) : ℂ) + ((Real.sin c : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpos := hexp (Real.pi / 6); have hneg := hexp (-(Real.pi / 6))
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at hpos
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Complex.ofReal_neg] at hneg
  rw [completeXYDiagAmp_def, completeXYOffDiagAmp_def,
    show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = -Complex.I * ((Real.pi / 12 : ℝ) : ℂ) +
      (-(Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) / (((4 : ℕ) : ℂ) - 1) = -Complex.I *
      ((Real.pi / 12 : ℝ) : ℂ) + ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, hpos, hneg]; constructor <;> · push_cast; ring

private lemma cos_five_pi_div_twelve_bounds :
    (4 : ℝ)⁻¹ ≤ Real.cos ((5 * Real.pi / 6) / 2) ∧ Real.cos ((5 * Real.pi / 6) / 2) ≤ 1 / 3 := by
  have hs2 := Real.sq_sqrt zero_le_two; have hs3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by rw [← Real.sqrt_mul zero_le_two]; norm_num
  rw [show (5 * Real.pi / 6) / 2 = Real.pi / 4 + Real.pi / 6 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six,
    show Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) =
      (Real.sqrt 6 - Real.sqrt 2) / 4 by rw [← h6]; ring]
  have : 2 * Real.sqrt 2 ≤ 3 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by nlinarith)
  have : 1 + Real.sqrt 2 ≤ Real.sqrt 6 := (sq_le_sq₀ (by positivity) (by positivity)).mp
    (by nlinarith)
  have : 20 ≤ 24 * Real.sqrt 2 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by nlinarith)
  have : 3 * Real.sqrt 6 ≤ 4 + 3 * Real.sqrt 2 := (sq_le_sq₀ (by positivity) (by positivity)).mp
    (by nlinarith)
  exact ⟨by linarith, by linarith⟩

private lemma witness_p2_inArc (y : Fin 1 → Fin 4) (x : Fin 2 → Fin 1 → Fin 4) :
    Complex.InAngularArc (pathSummand 1 4 (knownTargetCost y) ![0, -Real.pi / 2]
      (fun _ ↦ Real.pi / 4) y x) (-Real.pi / 3) (5 * Real.pi / 6) := by
  let z₀ : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I
  let z₁ : ℂ := -((1 / 4 : ℝ) : ℂ) * Complex.I
  let s := Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ))
  let w := cond (decide (x 0 = x 1)) z₀ z₁ * cond (decide (x 1 = y)) z₀ (Complex.I * z₁)
  let rot : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  have hhd {u v : Fin 1 → Fin 4} (h : u ≠ v) : hammingDist u v = 1 := by
    have h1 : hammingDist u v ≤ 1 := by simpa using hammingDist_le_card_fintype (x := u) (y := v)
    have := hammingDist_pos.mpr h; omega
  have hcexp : Complex.exp (-Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) * (((1 : ℕ) : ℝ) : ℂ)) =
      Complex.I := by
    rw [Nat.cast_one, Complex.ofReal_one, mul_one, show -Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hhd_iff (u v : Fin 1 → Fin 4) : hammingDist u v = if u = v then 0 else 1 := by
    split_ifs with h
    · simp [h]
    · exact hhd h
  have hite0 {c : Prop} [Decidable c] (hc : c) : (if c then (0 : ℕ) else 1) = 0 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hc h
  have hite1 {c : Prop} [Decidable c] (hc : ¬c) : (if c then (0 : ℕ) else 1) = 1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hc
  have hbase : pathSummand 1 4 (knownTargetCost y) ![0, -Real.pi / 2] (fun _ ↦ Real.pi / 4) y x =
      (s * s) * w := by
    rw [pathSummand_def, Fin.prod_univ_two,
      show extendPathWithTarget y x (0 : Fin 2).succ = x 1 from
        extendPathWithTarget_castSucc y x 1,
      show extendPathWithTarget y x (1 : Fin 2).succ = y from extendPathWithTarget_last y x,
      show (![0, -Real.pi / 2] : Fin 2 → ℝ) 0 = 0 from rfl,
      show (![0, -Real.pi / 2] : Fin 2 → ℝ) 1 = -Real.pi / 2 from rfl]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [product_mixer_amplitude (by decide), product_mixer_amplitude (by decide),
      knownTargetCost_productOneHotBits, amp_four_pi_div_four.1, amp_four_pi_div_four.2]
    simp_rw [hhd_iff]
    by_cases h01 : x 0 = x 1 <;> by_cases h1y : x 1 = y
    · have hw : w = z₀ * z₀ := by dsimp [w]; rw [decide_eq_true h01, decide_eq_true h1y]; rfl
      rw [hite0 h01, hite0 h1y, hw]; simp [z₀, s]; ring
    · have hw : w = z₀ * (Complex.I * z₁) := by
        dsimp [w]; rw [decide_eq_true h01, decide_eq_false h1y]; rfl
      rw [hite0 h01, hite1 h1y, hcexp, hw]; simp [z₀, z₁, s]; ring
    · have hw : w = z₁ * z₀ := by
        dsimp [w]; rw [decide_eq_false h01, decide_eq_true h1y]; rfl
      rw [hite1 h01, hite0 h1y, hw]; simp [z₀, z₁, s]; ring
    · have hw : w = z₁ * (Complex.I * z₁) := by
        dsimp [w]; rw [decide_eq_false h01, decide_eq_false h1y]; rfl
      rw [hite1 h01, hite1 h1y, hcexp, hw]; simp [z₁, s]; ring
  rw [Complex.inAngularArc_iff_re_ge (by positivity) (by linarith [Real.pi_pos]), hbase]
  have hrot : Complex.exp (-Complex.I * ((-Real.pi / 3 : ℝ) : ℂ)) * (s * s) = rot := by
    dsimp [s, rot]; rw [← Complex.exp_add, ← Complex.exp_add, show -Complex.I * ((-Real.pi / 3 :
      ℝ) : ℂ) + (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ) + -Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hn12 : ‖s‖ = 1 := by dsimp [s]; rw [show -Complex.I * ((Real.pi / 12 : ℝ) : ℂ) =
    ((-(Real.pi / 12) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [show ‖s * s * w‖ = ‖w‖ by rw [norm_mul, norm_mul, hn12, one_mul, one_mul], ← mul_assoc, hrot]
  have hs3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hz₀ : ‖z₀‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg z₀) zero_le_one).mp (by
    rw [← Complex.normSq_eq_norm_sq]; dsimp [z₀]; rw [Complex.normSq_add_mul_I]; nlinarith)
  have hz₁ : ‖z₁‖ = 1 / 4 := by dsimp [z₁]; simp
  have hIz₁ : ‖Complex.I * z₁‖ = 1 / 4 := by rw [norm_mul, Complex.norm_I, one_mul, hz₁]
  have ht := mul_le_mul_of_nonneg_right cos_five_pi_div_twelve_bounds.2 (norm_nonneg w)
  cases h01 : decide (x 0 = x 1) <;> cases h1y : decide (x 1 = y) <;> dsimp [w] at ht ⊢ <;>
    simp only [h01, h1y, Bool.cond_true, Bool.cond_false] at ht ⊢
  · have hn : ‖z₁ * (Complex.I * z₁)‖ = 1 / 16 := by rw [norm_mul, hz₁, hIz₁]; norm_num
    linarith [show (rot * (z₁ * (Complex.I * z₁))).re = 1 / 32 by dsimp [rot, z₁]; simp; norm_num]
  · have hn : ‖z₁ * z₀‖ ≤ 1 / 4 := by rw [norm_mul, hz₁]; linarith [norm_nonneg z₀]
    have : 8 ≤ 9 * Real.sqrt 3 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by nlinarith)
    linarith [show (rot * (z₁ * z₀)).re = 3 * Real.sqrt 3 / 32 by dsimp [rot, z₀, z₁]; simp; ring]
  · have hn : ‖z₀ * (Complex.I * z₁)‖ ≤ 1 / 4 := by rw [norm_mul, hIz₁]; linarith [norm_nonneg z₀]
    linarith [show (rot * (z₀ * (Complex.I * z₁))).re = 5 / 32 by
      dsimp [rot, z₀, z₁]; simp; ring_nf; rw [hs3]; ring]
  · have hn : ‖z₀ * z₀‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg z₀]
    have : 32 ≤ 21 * Real.sqrt 3 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by nlinarith)
    linarith [show (rot * (z₀ * z₀)).re = 7 * Real.sqrt 3 / 32 by
      dsimp [rot, z₀]; simp; ring_nf
      rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hs3]; ring]

/-- Genuine $p = 2$ non-vacuity witness of `thm:polynomial-shot-success` at submaximal angle
$\beta = \pi / 4$ (`n = 4, m = 1, p = 2, γ = ![0, -π / 2], L = 1, K = 4, Θ = 5π / 6, α = -π / 3`).
-/
theorem witness_polynomial_shot_success_p_two :
    let y : Fin 1 → Fin 4 := fun _ ↦ 0
    let β : Fin 2 → ℝ := fun _ ↦ Real.pi / 4; let γ : Fin 2 → ℝ := ![0, -Real.pi / 2]
    4 ≤ (4 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (5 * Real.pi / 6 : ℝ) < Real.pi ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4 ∧
      Real.sqrt (4 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) ≤
        ∏ ℓ : Fin 2, oneLayerTransferWeight 4 (β ℓ) ∧
      (4 : ℝ)⁻¹ ≤ Real.cos ((5 * Real.pi / 6) / 2) ∧ (∀ x : Fin 2 → Fin 1 → Fin 4,
        pathSummand 1 4 (knownTargetCost y) γ β y x ≠ 0 → Complex.InAngularArc
          (pathSummand 1 4 (knownTargetCost y) γ β y x) (-Real.pi / 3) (5 * Real.pi / 6)) ∧
      1 / ((1 : ℝ) ^ 2 * (4 : ℝ) ^ 2) ≤
        bornProb (ceQaoaState 1 4 (knownTargetCost y) γ β) (productOneHotBits y) := by
  intro y β γ
  have hΘpi : (5 * Real.pi / 6 : ℝ) < Real.pi := by linarith [Real.pi_pos]
  have hcos_ge := cos_five_pi_div_twelve_bounds.1
  have htrans : Real.sqrt (4 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) ≤
      ∏ ℓ : Fin 2, oneLayerTransferWeight 4 (β ℓ) := by
    have hs13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
    have : 3 ≤ Real.sqrt 13 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by nlinarith)
    have hq : 3 / 2 ≤ oneLayerTransferWeight 4 (Real.pi / 4) := by
      rw [oneLayerTransferWeight_def, norm_completeXYDiagAmp (by decide),
        norm_completeXYOffDiagAmp (by decide)]; push_cast
      rw [show (4 : ℝ) * (Real.pi / 4) / (2 * (4 - 1)) = Real.pi / 6 by ring,
        Real.sin_pi_div_six, abs_of_pos (by norm_num), show (1 : ℝ) - 4 * (4 - 1) / 4 ^ 2 *
        (1 / 2) ^ 2 = (Real.sqrt 13 / 4) ^ 2 by nlinarith, Real.sqrt_sq (by positivity)]; linarith
    rw [Fin.prod_univ_two, show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two], Real.one_rpow, mul_one]; dsimp [β]; nlinarith
  exact ⟨by decide, by decide, hΘpi, le_rfl, by norm_num, htrans, hcos_ge,
    fun x _ ↦ witness_p2_inArc y x, polynomial_shot_success_bornProb (by decide) (by decide)
      (knownTargetCost y) γ β y hΘpi (fun x _ ↦ witness_p2_inArc y x) le_rfl (by norm_num)
      (by simpa using htrans) hcos_ge⟩

end Papers.arxiv_2607_13630
