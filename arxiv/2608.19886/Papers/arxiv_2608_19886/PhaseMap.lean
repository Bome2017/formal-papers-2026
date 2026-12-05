module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2608_19886.Canonical

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Linear Approximation, Triangle Criterion, Phase Map $\Theta$, and Phase Bounds

Uniform linear approximation `L_s → L`, determinant-one equivalence `LLimitEquiv`, open and closed
triangle criteria, the multiplicatively `φ^4`-periodic phase boundary map `Θ : (0, ∞) → [α, β]`,
and the universal phase bounds for `D` and `U` from Sections 2 and 3 of Yaping Mao and Qinghong
Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Linear approximation (`lem:candidate`(ii))**: `qRatio`, `kappa`, `tendsto_qRatio`,
  `tendsto_kappa`, `Tcal`, `TcalOpen`, `LApprox`, `LLimit`, `LLimitInv`, `LLimitEquiv`,
  `LLimit_det`, `LApprox_cand`, `tendstoUniformlyOn_LApprox`.
* **Triangle criterion (`eq:triangle-criterion`)**: `alphaConst`, `betaConst`, `JInterval`,
  `mem_TcalOpen_iff`, `mem_Tcal_iff`.
* **Phase map (`eq:Theta`)**: `thetaShift`, `thetaXi`, `thetaFn`, `thetaShift_unique`,
  `thetaXi_mem_Ico`, `thetaFn_eq_ite`, `thetaFn_eq_left`, `thetaFn_eq_right`,
  `thetaFn_mul_phi_pow_four`, `thetaFn_mul_phi_inv_sq`, `thetaFn_continuousOn`,
  `thetaFn_image_Ioi`.
* **Phase bounds (`eq:phase-bounds`)**: `eps_lt_betaConst`, `delta_bounds_of_mem_downSet`,
  `delta_bounds_of_mem_upSet`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 2, Lemma `\label{lem:candidate}`(ii) (`lines 208–227`): `qRatio`, `kappa`, `Tcal`,
    `LApprox`, `LLimit`, `LApprox_cand`, `tendstoUniformlyOn_LApprox`, `LLimit_det`.
  * Section 2, `\eqref{eq:triangle-criterion}` and `\eqref{eq:Theta}` (`lines 229–258`):
    `alphaConst`, `betaConst`, `JInterval`, `TcalOpen`, `LLimitInv`, `LLimitEquiv`,
    `mem_TcalOpen_iff`, `mem_Tcal_iff`, `thetaShift`, `thetaXi`, `thetaFn`,
    `thetaFn_continuousOn`, `thetaFn_image_Ioi`, `thetaFn_mul_phi_pow_four`,
    `thetaFn_mul_phi_inv_sq`.
  * Section 3, `\eqref{eq:phase-bounds}` (`lines 315–321`): `eps_lt_betaConst`,
    `delta_bounds_of_mem_downSet`, `delta_bounds_of_mem_upSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter Set
open scoped Topology goldenRatio

/-! ### 1. Uniform linear approximation and triangle criterion -/
section LinearApprox

/-- Ratio `q_s = F_{s - 1} / F_s`. -/
noncomputable def qRatio (s : ℕ) : ℝ := (Nat.fib (s - 1) : ℝ) / Nat.fib s

theorem qRatio_def (s : ℕ) : qRatio s = (Nat.fib (s - 1) : ℝ) / Nat.fib s := by rfl

/-- Scaling factor `κ_s = F_s * φ ^ (-s)`. -/
noncomputable def kappa (s : ℕ) : ℝ := (Nat.fib s : ℝ) * Real.goldenRatio ^ (-(s : ℤ))

theorem kappa_def (s : ℕ) : kappa s = (Nat.fib s : ℝ) * Real.goldenRatio ^ (-(s : ℤ)) := by rfl

/-- Convergence `q_s → φ⁻¹` as `s → ∞`. -/
theorem tendsto_qRatio : Tendsto qRatio atTop (𝓝 Real.goldenRatio⁻¹) := by
  rw [← tendsto_add_atTop_iff_nat 1, Real.inv_goldenRatio]
  simpa [qRatio_def] using tendsto_fib_div_fib_succ_atTop

/-- Convergence `κ_s → 1 / √5` as `s → ∞`. -/
theorem tendsto_kappa : Tendsto kappa atTop (𝓝 (1 / √5)) := by
  have hrew : kappa = fun s ↦ (1 - (ψ / φ) ^ s) / √5 := funext fun s ↦ by
    have hphi_s : φ ^ s ≠ 0 := pow_ne_zero s Real.goldenRatio_ne_zero
    rw [kappa_def, Real.coe_fib_eq, zpow_neg, zpow_natCast]
    calc (φ ^ s - ψ ^ s) / √5 * (φ ^ s)⁻¹
          = (φ ^ s * (φ ^ s)⁻¹ - ψ ^ s * (φ ^ s)⁻¹) / √5 := by ring
      _ = (1 - (ψ / φ) ^ s) / √5 := by
          rw [mul_inv_cancel₀ hphi_s, ← inv_pow, ← mul_pow, ← div_eq_mul_inv]
  have habs : |ψ / φ| < 1 := by
    rw [abs_div, abs_of_pos Real.goldenRatio_pos,
      show ψ = -(φ⁻¹) from by rw [Real.inv_goldenRatio, neg_neg], abs_neg,
      abs_of_pos (inv_pos.mpr Real.goldenRatio_pos), div_lt_one Real.goldenRatio_pos]
    exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio
  rw [hrew, show (1 / √5 : ℝ) = (1 - 0) / √5 by ring]
  exact (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs)).div_const √5

/-- Closed triangle `T = {(A, B) | 0 ≤ A ≤ B ≤ 1}`. -/
def Tcal : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

theorem Tcal_def : Tcal = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by rfl

@[simp] theorem mem_Tcal_iff_coords {p : ℝ × ℝ} :
    p ∈ Tcal ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by rfl

/-- Open triangle `T° = {(A, B) | 0 < A < B < 1}`. -/
def TcalOpen : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

theorem TcalOpen_def : TcalOpen = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} := by rfl

@[simp] theorem mem_TcalOpen_iff_coords {p : ℝ × ℝ} :
    p ∈ TcalOpen ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1 := by rfl

/-- Finite-index linear map `L_s(A, B) = (A + q_s B, κ_s (φ B - A))`. -/
noncomputable def LApprox (s : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + qRatio s * p.2, kappa s * (Real.goldenRatio * p.2 - p.1))

theorem LApprox_def (s : ℕ) (p : ℝ × ℝ) :
    LApprox s p = (p.1 + qRatio s * p.2, kappa s * (Real.goldenRatio * p.2 - p.1)) := by rfl

/-- Limiting linear map `L(A, B) = (A + φ⁻¹ B, (φ B - A) / √5)`. -/
noncomputable def LLimit (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + Real.goldenRatio⁻¹ * p.2, (Real.goldenRatio * p.2 - p.1) / √5)

theorem LLimit_def (p : ℝ × ℝ) :
    LLimit p = (p.1 + Real.goldenRatio⁻¹ * p.2, (Real.goldenRatio * p.2 - p.1) / √5) := by rfl

/-- Inverse linear map `L⁻¹(ξ, e) = (φ ξ / √5 - φ⁻¹ e, ξ / √5 + e)`. -/
noncomputable def LLimitInv (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.goldenRatio * p.1 / √5 - Real.goldenRatio⁻¹ * p.2, p.1 / √5 + p.2)

theorem LLimitInv_def (p : ℝ × ℝ) :
    LLimitInv p = (Real.goldenRatio * p.1 / √5 - Real.goldenRatio⁻¹ * p.2, p.1 / √5 + p.2) := by
  rfl

@[simp] theorem LLimitInv_LLimit (p : ℝ × ℝ) : LLimitInv (LLimit p) = p := by
  have hs : (√5 : ℝ) ≠ 0 := by positivity
  ext <;> dsimp [LLimitInv, LLimit]
  · rw [show φ * (p.1 + φ⁻¹ * p.2) / √5 - φ⁻¹ * ((φ * p.2 - p.1) / √5) = (φ + φ⁻¹) * p.1 / √5
      by ring, goldenRatio_add_inv_eq_sqrt5, mul_div_cancel_left₀ _ hs]
  · rw [show (p.1 + φ⁻¹ * p.2) / √5 + (φ * p.2 - p.1) / √5 = (φ + φ⁻¹) * p.2 / √5 by ring,
      goldenRatio_add_inv_eq_sqrt5, mul_div_cancel_left₀ _ hs]

@[simp] theorem LLimit_LLimitInv (p : ℝ × ℝ) : LLimit (LLimitInv p) = p := by
  have hs : (√5 : ℝ) ≠ 0 := by positivity
  ext <;> dsimp [LLimitInv, LLimit]
  · rw [show φ * p.1 / √5 - φ⁻¹ * p.2 + φ⁻¹ * (p.1 / √5 + p.2) = (φ + φ⁻¹) * p.1 / √5 by ring,
      goldenRatio_add_inv_eq_sqrt5, mul_div_cancel_left₀ _ hs]
  · rw [show (φ * (p.1 / √5 + p.2) - (φ * p.1 / √5 - φ⁻¹ * p.2)) / √5 = (φ + φ⁻¹) * p.2 / √5
      by ring, goldenRatio_add_inv_eq_sqrt5, mul_div_cancel_left₀ _ hs]

/-- Continuous linear equivalence `LLimitEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)` realizing `LLimit`. -/
noncomputable def LLimitEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun := LLimit; invFun := LLimitInv
  map_add' x y := by ext <;> simp [LLimit_def] <;> ring
  map_smul' c x := by ext <;> simp [LLimit_def] <;> ring
  left_inv := LLimitInv_LLimit; right_inv := LLimit_LLimitInv
  continuous_toFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk
    (((continuous_const.mul continuous_snd).sub continuous_fst).div_const _)
  continuous_invFun := (((continuous_const.mul continuous_fst).div_const _).sub
    (continuous_const.mul continuous_snd)).prodMk ((continuous_fst.div_const _).add continuous_snd)

@[simp] theorem LLimitEquiv_apply (p : ℝ × ℝ) : LLimitEquiv p = LLimit p := by rfl
@[simp] theorem LLimitEquiv_symm_apply (p : ℝ × ℝ) : LLimitEquiv.symm p = LLimitInv p := by rfl

/-- Determinant identity `det L = (φ + φ⁻¹) / √5 = 1`. -/
theorem LLimit_det : LinearMap.det (LLimitEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  let b := Module.Basis.finTwoProd ℝ
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (LLimitEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  rw [← LinearMap.det_toMatrix b f, Matrix.det_fin_two]
  simp only [f, b, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change (LLimit (1, 0)).1 * (LLimit (0, 1)).2 - (LLimit (0, 1)).1 * (LLimit (1, 0)).2 = 1
  simp only [LLimit_def]
  have hsqrt : (√5 : ℝ) ≠ 0 := by positivity
  calc (1 + φ⁻¹ * 0) * ((φ * 1 - 0) / √5) - (0 + φ⁻¹ * 1) * ((φ * 0 - 1) / √5)
      = (φ + φ⁻¹) / √5 := by ring
    _ = 1 := by rw [goldenRatio_add_inv_eq_sqrt5, div_self hsqrt]

/-- Evaluation of `L_s` on normalized candidate coefficients `(a_s(n)/F_s, b_s(n)/F_s)`. -/
theorem LApprox_cand {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    LApprox s ((aCand s n : ℝ) / Nat.fib s, (bCand s n : ℝ) / Nat.fib s) =
      ((n : ℝ) / (Nat.fib s : ℝ) ^ 2, eSeq s n) := by
  have hf_ne : (Nat.fib s : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  have hsys : (Nat.fib s : ℝ) * aCand s n + Nat.fib (s - 1) * bCand s n = n := by
    exact_mod_cast fib_aCand_add_fib_bCand hs n
  have hsub := phi_mul_bCand_sub_aCand hs n
  ext <;> dsimp [LApprox, qRatio, kappa]
  · calc (aCand s n : ℝ) / Nat.fib s + (Nat.fib (s - 1) : ℝ) / Nat.fib s *
          ((bCand s n : ℝ) / Nat.fib s)
        = ((Nat.fib s : ℝ) * aCand s n + Nat.fib (s - 1) * bCand s n) /
            (Nat.fib s : ℝ) ^ 2 := by
          rw [← mul_div_mul_left _ _ hf_ne, sq, div_mul_div_comm, ← add_div]
      _ = (n : ℝ) / (Nat.fib s : ℝ) ^ 2 := by rw [hsys]
  · calc (Nat.fib s : ℝ) * φ ^ (-(s : ℤ)) *
          (φ * ((bCand s n : ℝ) / Nat.fib s) - (aCand s n : ℝ) / Nat.fib s)
        = ((Nat.fib s : ℝ) / Nat.fib s) *
            (φ ^ (-(s : ℤ)) * (φ * bCand s n - aCand s n)) := by ring
      _ = eSeq s n := by
          rw [div_self hf_ne, one_mul, hsub, ← mul_assoc, zpow_neg, zpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero s Real.goldenRatio_ne_zero), one_mul]

/-- Uniform convergence `L_s → L` on `Tcal`. -/
theorem tendstoUniformlyOn_LApprox : TendstoUniformlyOn LApprox LLimit atTop Tcal := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hphi1 : (0 : ℝ) < φ + 1 := by positivity [Real.goldenRatio_pos]
  filter_upwards [Metric.tendsto_nhds.mp tendsto_qRatio ε hε,
    Metric.tendsto_nhds.mp tendsto_kappa (ε / (φ + 1)) (div_pos hε hphi1)] with
      s hqs hks p ⟨hp0, hp12, hp2⟩
  rw [Prod.dist_eq]; refine max_lt ?_ ?_
  · rw [LApprox_def, LLimit_def, Real.dist_eq]; rw [Real.dist_eq] at hqs
    rw [show (p.1 + φ⁻¹ * p.2) - (p.1 + qRatio s * p.2) = (φ⁻¹ - qRatio s) * p.2 by ring,
      abs_mul, abs_of_nonneg (hp0.trans hp12), abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp2).trans_lt (by simpa using hqs)
  · rw [LApprox_def, LLimit_def, Real.dist_eq]; rw [Real.dist_eq] at hks
    rw [show (φ * p.2 - p.1) / √5 - kappa s * (φ * p.2 - p.1) =
        (1 / √5 - kappa s) * (φ * p.2 - p.1) by ring, abs_mul, abs_sub_comm]
    have hbd : |φ * p.2 - p.1| ≤ φ + 1 :=
      abs_le.mpr ⟨by nlinarith [Real.goldenRatio_pos], by nlinarith [Real.goldenRatio_pos]⟩
    calc |kappa s - 1 / √5| * |φ * p.2 - p.1| ≤ |kappa s - 1 / √5| * (φ + 1) := by gcongr
      _ < (ε / (φ + 1)) * (φ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hphi1.ne'

/-- Lower endpoint `α = φ⁻¹ / √5 = 1 / (1 + φ ^ 2)`. -/
noncomputable def alphaConst : ℝ := Real.goldenRatio⁻¹ / √5

theorem alphaConst_def : alphaConst = Real.goldenRatio⁻¹ / √5 := by rfl

/-- Upper endpoint `β = φ / √5 = φ ^ 2 / (1 + φ ^ 2)`. -/
noncomputable def betaConst : ℝ := Real.goldenRatio / √5

theorem betaConst_def : betaConst = Real.goldenRatio / √5 := by rfl

private lemma one_add_phi_sq_eq : 1 + φ ^ 2 = φ * √5 := by
  have hne := Real.goldenRatio_ne_zero
  calc 1 + φ ^ 2 = φ * (φ + φ⁻¹) := by rw [mul_add, mul_inv_cancel₀ hne, add_comm, ← sq]
    _ = φ * √5 := by rw [goldenRatio_add_inv_eq_sqrt5]

/-- Alternative formula `α = 1 / (1 + φ ^ 2)`. -/
theorem alphaConst_eq : alphaConst = 1 / (1 + Real.goldenRatio ^ 2) := by
  have hne := Real.goldenRatio_ne_zero
  calc φ⁻¹ / √5 = (φ * φ⁻¹) / (φ * √5) := (mul_div_mul_left _ _ hne).symm
    _ = 1 / (1 + φ ^ 2) := by rw [mul_inv_cancel₀ hne, one_add_phi_sq_eq]

/-- Alternative formula `β = φ ^ 2 / (1 + φ ^ 2)`. -/
theorem betaConst_eq : betaConst = Real.goldenRatio ^ 2 / (1 + Real.goldenRatio ^ 2) := by
  have hne := Real.goldenRatio_ne_zero
  calc φ / √5 = (φ * φ) / (φ * √5) := (mul_div_mul_left _ _ hne).symm
    _ = φ ^ 2 / (1 + φ ^ 2) := by rw [← sq, one_add_phi_sq_eq]

/-- Complement relation `α + β = 1`. -/
theorem alphaConst_add_betaConst : alphaConst + betaConst = 1 := by
  rw [alphaConst_eq, betaConst_eq, ← add_div, div_self (by positivity)]

/-- Positivity `0 < α`. -/
theorem alphaConst_pos : 0 < alphaConst :=
  div_pos (inv_pos.mpr Real.goldenRatio_pos) (by positivity)

/-- Strict ordering `α < β`. -/
theorem alphaConst_lt_betaConst : alphaConst < betaConst := by
  rw [alphaConst_def, betaConst_def]
  have := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio; gcongr

/-- Upper bound `β < 1`. -/
theorem betaConst_lt_one : betaConst < 1 := by
  linarith [alphaConst_pos, alphaConst_add_betaConst]

/-- Value interval `J = [α, β]`. -/
noncomputable def JInterval : Set ℝ := Set.Icc alphaConst betaConst

theorem JInterval_def : JInterval = Set.Icc alphaConst betaConst := by rfl

@[simp] theorem mem_JInterval_iff {x : ℝ} :
    x ∈ JInterval ↔ alphaConst ≤ x ∧ x ≤ betaConst := by rfl

private lemma triangle_diff_one (p : ℝ × ℝ) :
    φ * p.1 / √5 - φ⁻¹ * p.2 = φ⁻¹ * (φ ^ 2 * p.1 / √5 - p.2) := by
  have hne := Real.goldenRatio_ne_zero
  calc φ * p.1 / √5 - φ⁻¹ * p.2 = φ⁻¹ * (φ * (φ * p.1 / √5)) - φ⁻¹ * p.2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = φ⁻¹ * (φ ^ 2 * p.1 / √5 - p.2) := by rw [sq]; ring

private lemma triangle_diff_two (p : ℝ × ℝ) :
    (φ * √5) * ((p.1 / √5 + p.2) - (φ * p.1 / √5 - φ⁻¹ * p.2)) =
      (√5 * φ ^ 2) * (p.2 - p.1 / (√5 * φ ^ 2)) := by
  have hne := Real.goldenRatio_ne_zero; have hsqrt : (√5 : ℝ) ≠ 0 := by positivity
  have hphi_sub : 1 - φ = -(φ⁻¹) := by linarith [goldenRatio_eq_one_add_inv]
  have hphi_add : 1 + φ⁻¹ = φ := goldenRatio_eq_one_add_inv.symm
  calc _ = φ * ((1 - φ) * p.1) * (√5 / √5) + φ * √5 * ((1 + φ⁻¹) * p.2) := by ring
    _ = φ * (-(φ⁻¹) * p.1) * 1 + φ * √5 * (φ * p.2) := by rw [div_self hsqrt, hphi_sub, hphi_add]
    _ = (√5 * φ ^ 2) * (p.2 - p.1 / (√5 * φ ^ 2)) := by
        rw [mul_one, ← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul, mul_sub,
          mul_div_cancel₀ _ (mul_ne_zero hsqrt (pow_ne_zero 2 hne)), sq]; ring

/-- Open triangle criterion: `L⁻¹(ξ, e) ∈ T°` iff
`ξ / (√5 * φ ^ 2) < e < min (φ ^ 2 * ξ / √5) (1 - ξ / √5)`. -/
theorem mem_TcalOpen_iff (p : ℝ × ℝ) :
    LLimitInv p ∈ TcalOpen ↔
      p.1 / (√5 * Real.goldenRatio ^ 2) < p.2 ∧
        p.2 < min (Real.goldenRatio ^ 2 * p.1 / √5) (1 - p.1 / √5) := by
  have hsqrt : (0 : ℝ) < √5 := by positivity
  rw [TcalOpen_def, Set.mem_ofPred_eq, LLimitInv_def,
    show 0 < φ * p.1 / √5 - φ⁻¹ * p.2 ↔ p.2 < φ ^ 2 * p.1 / √5 by
      rw [triangle_diff_one, mul_pos_iff_of_pos_left (inv_pos.mpr Real.goldenRatio_pos), sub_pos],
    show φ * p.1 / √5 - φ⁻¹ * p.2 < p.1 / √5 + p.2 ↔ p.1 / (√5 * φ ^ 2) < p.2 by
      rw [← sub_pos, ← mul_pos_iff_of_pos_left (mul_pos Real.goldenRatio_pos hsqrt),
        triangle_diff_two,
        mul_pos_iff_of_pos_left (mul_pos hsqrt (sq_pos_of_pos Real.goldenRatio_pos)), sub_pos],
    show p.1 / √5 + p.2 < 1 ↔ p.2 < 1 - p.1 / √5 by constructor <;> intro h <;> linarith,
    lt_min_iff]; tauto

/-- Closed triangle criterion: `L⁻¹(ξ, e) ∈ T` iff
`ξ / (√5 * φ ^ 2) ≤ e ≤ min (φ ^ 2 * ξ / √5) (1 - ξ / √5)`. -/
theorem mem_Tcal_iff (p : ℝ × ℝ) :
    LLimitInv p ∈ Tcal ↔
      p.1 / (√5 * Real.goldenRatio ^ 2) ≤ p.2 ∧
        p.2 ≤ min (Real.goldenRatio ^ 2 * p.1 / √5) (1 - p.1 / √5) := by
  have hsqrt : (0 : ℝ) < √5 := by positivity
  rw [Tcal_def, Set.mem_ofPred_eq, LLimitInv_def,
    show 0 ≤ φ * p.1 / √5 - φ⁻¹ * p.2 ↔ p.2 ≤ φ ^ 2 * p.1 / √5 by
      rw [triangle_diff_one,
        mul_nonneg_iff_of_pos_left (inv_pos.mpr Real.goldenRatio_pos), sub_nonneg],
    show φ * p.1 / √5 - φ⁻¹ * p.2 ≤ p.1 / √5 + p.2 ↔ p.1 / (√5 * φ ^ 2) ≤ p.2 by
      rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (mul_pos Real.goldenRatio_pos hsqrt),
        triangle_diff_two, mul_nonneg_iff_of_pos_left (mul_pos hsqrt
          (sq_pos_of_pos Real.goldenRatio_pos)), sub_nonneg],
    show p.1 / √5 + p.2 ≤ 1 ↔ p.2 ≤ 1 - p.1 / √5 by constructor <;> intro h <;> linarith,
    le_min_iff]; tauto

end LinearApprox

/-! ### 2. Phase boundary map $\Theta(u)$ -/
section ThetaFn

/-- Renormalization shift exponent `r(u) = ⌈(-3 - log u / log φ) / 4⌉`. -/
noncomputable def thetaShift (u : ℝ) : ℤ := ⌈(-3 - Real.log u / Real.log Real.goldenRatio) / 4⌉

theorem thetaShift_def (u : ℝ) :
    thetaShift u = ⌈(-3 - Real.log u / Real.log Real.goldenRatio) / 4⌉ := by rfl

/-- Renormalized coordinate `ξ(u) = φ ^ (4 * r(u)) * u`. -/
noncomputable def thetaXi (u : ℝ) : ℝ := Real.goldenRatio ^ (4 * thetaShift u) * u

theorem thetaXi_def (u : ℝ) : thetaXi u = Real.goldenRatio ^ (4 * thetaShift u) * u := by rfl

/-- Phase-boundary function `Θ(u) = min (φ ^ 2 * ξ(u) / √5) (1 - ξ(u) / √5)`. -/
noncomputable def thetaFn (u : ℝ) : ℝ :=
  min (Real.goldenRatio ^ 2 * thetaXi u / √5) (1 - thetaXi u / √5)

theorem thetaFn_def (u : ℝ) :
    thetaFn u = min (Real.goldenRatio ^ 2 * thetaXi u / √5) (1 - thetaXi u / √5) := by rfl

/-- Uniqueness of `thetaShift u`: `φ ^ (-3) ≤ φ ^ (4 r) * u < φ` iff `r = thetaShift u`. -/
theorem thetaShift_unique {u : ℝ} (hu : 0 < u) (r : ℤ) :
    Real.goldenRatio ^ (-3 : ℤ) ≤ Real.goldenRatio ^ (4 * r) * u ∧
        Real.goldenRatio ^ (4 * r) * u < Real.goldenRatio ↔ r = thetaShift u := by
  have hp := Real.goldenRatio_pos; have hl : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  rw [← Real.log_le_log_iff (zpow_pos hp _) (mul_pos (zpow_pos hp _) hu),
    ← Real.log_lt_log_iff (mul_pos (zpow_pos hp _) hu) hp,
    Real.log_mul (zpow_ne_zero _ hp.ne') hu.ne', Real.log_zpow, Real.log_zpow,
    thetaShift_def, eq_comm, Int.ceil_eq_iff]; push_cast; constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : (-3 : ℝ) ≤ 4 * r + Real.log u / Real.log φ := by
      rw [← mul_le_mul_iff_right₀ hl]; linarith [div_mul_cancel₀ (Real.log u) hl.ne']
    have hhi' : 4 * (r : ℝ) + Real.log u / Real.log φ < 1 := by
      rw [← mul_lt_mul_iff_right₀ hl]; linarith [div_mul_cancel₀ (Real.log u) hl.ne']
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have h1 : (-3 : ℝ) ≤ 4 * r + Real.log u / Real.log φ := by linarith
    have h2 : 4 * (r : ℝ) + Real.log u / Real.log φ < 1 := by linarith
    exact ⟨by have := mul_le_mul_of_nonneg_right h1 hl.le
              rw [add_mul, div_mul_cancel₀ _ hl.ne'] at this; linarith,
           by have := mul_lt_mul_of_pos_right h2 hl
              rw [add_mul, div_mul_cancel₀ _ hl.ne'] at this; linarith⟩

/-- Fundamental domain `ξ(u) ∈ [φ ^ (-3), φ)` for `u > 0`. -/
theorem thetaXi_mem_Ico {u : ℝ} (hu : 0 < u) :
    thetaXi u ∈ Set.Ico (Real.goldenRatio ^ (-3 : ℤ)) Real.goldenRatio :=
  (thetaShift_unique hu (thetaShift u)).mpr rfl

private lemma phi_zpow_add (a b : ℤ) : φ ^ a * φ ^ b = φ ^ (a + b) :=
  (zpow_add₀ Real.goldenRatio_ne_zero a b).symm

private lemma phi_zpow_mul_assoc (a b : ℤ) (u : ℝ) : φ ^ a * (φ ^ b * u) = φ ^ (a + b) * u := by
  rw [← mul_assoc, phi_zpow_add]

private lemma phi_zpow_mul_phi (a : ℤ) : φ ^ a * φ = φ ^ (a + 1) := by
  conv_lhs => rhs; rw [← zpow_one φ]
  exact phi_zpow_add a 1

private lemma thetaFn_branch_cmp (x : ℝ) : φ ^ 2 * x / √5 ≤ 1 - x / √5 ↔ x ≤ φ⁻¹ := by
  have hsum : φ ^ 2 + 1 = φ * √5 := by rw [add_comm]; exact one_add_phi_sq_eq
  have hsqrt_pos : (0 : ℝ) < √5 := by positivity
  have h1 : φ ^ 2 * x / √5 ≤ 1 - x / √5 ↔ (φ ^ 2 + 1) * x ≤ √5 := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hsqrt_pos]; ring_nf
  have h2 : (φ * √5) * x ≤ √5 ↔ φ * x ≤ 1 := by
    rw [mul_comm φ √5, mul_assoc]; conv_lhs => rhs; rw [← mul_one √5]
    exact mul_le_mul_iff_right₀ hsqrt_pos
  rw [h1, hsum, h2, mul_comm φ x, ← le_div_iff₀ Real.goldenRatio_pos, one_div]

/-- Piecewise formula for `Θ(u)`. -/
theorem thetaFn_eq_ite (u : ℝ) :
    thetaFn u = if thetaXi u ≤ Real.goldenRatio⁻¹ then
        Real.goldenRatio ^ 2 * thetaXi u / √5 else 1 - thetaXi u / √5 := by
  rw [thetaFn_def]; split_ifs with h
  · exact min_eq_left ((thetaFn_branch_cmp _).mpr h)
  · exact min_eq_right (le_of_not_ge fun hle ↦ h ((thetaFn_branch_cmp _).mp hle))

/-- Left branch of `Θ` on `[φ ^ (-3), φ⁻¹]`: `Θ(u) = φ ^ 2 * u / √5`. -/
theorem thetaFn_eq_left {u : ℝ} (hlo : Real.goldenRatio ^ (-3 : ℤ) ≤ u)
    (hhi : u ≤ Real.goldenRatio⁻¹) :
    thetaFn u = Real.goldenRatio ^ 2 * u / √5 := by
  have hu : 0 < u := lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) hlo
  have hlt : u < φ := hhi.trans_lt
    ((inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio)
  have hshift : (0 : ℤ) = thetaShift u :=
    (thetaShift_unique hu 0).mp (by simpa using ⟨hlo, hlt⟩)
  have hxi : thetaXi u = u := by simp [thetaXi_def, ← hshift]
  rw [thetaFn_eq_ite, hxi]; simp only [hhi, ↓reduceIte]

/-- Right branch of `Θ` on `[φ⁻¹, φ)`: `Θ(u) = 1 - u / √5`. -/
theorem thetaFn_eq_right {u : ℝ} (hlo : Real.goldenRatio⁻¹ ≤ u)
    (hhi : u < Real.goldenRatio) :
    thetaFn u = 1 - u / √5 := by
  have h3le : φ ^ (-3 : ℤ) ≤ u := le_trans (by
    rw [← zpow_neg_one]; exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num))
    hlo
  have hu : 0 < u := lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) h3le
  have hshift : (0 : ℤ) = thetaShift u :=
    (thetaShift_unique hu 0).mp (by simpa using ⟨h3le, hhi⟩)
  have hxi : thetaXi u = u := by simp [thetaXi_def, ← hshift]
  rw [thetaFn_def, hxi]
  refine min_eq_right ?_
  rcases hlo.eq_or_lt with rfl | hgt
  · have h2inv : φ ^ 2 * φ⁻¹ = φ := by
      rw [sq, mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one]
    have hsum := alphaConst_add_betaConst
    rw [alphaConst_def, betaConst_def] at hsum; rw [h2inv]; linarith
  · by_contra hlt'; exact absurd ((thetaFn_branch_cmp _).mp (le_of_not_ge hlt')) (not_le_of_gt hgt)

/-- Multiplicative `φ ^ 4`-periodicity `Θ(φ ^ 4 * u) = Θ(u)` for `u > 0`. -/
theorem thetaFn_mul_phi_pow_four {u : ℝ} (hu : 0 < u) :
    thetaFn (Real.goldenRatio ^ 4 * u) = thetaFn u := by
  have hphi4_pos : (0 : ℝ) < φ ^ 4 := pow_pos Real.goldenRatio_pos 4
  have heq : ∀ r : ℤ, φ ^ (4 * (r - 1)) * (φ ^ 4 * u) = φ ^ (4 * r) * u := fun r ↦ by
    rw [show (φ ^ 4 : ℝ) = φ ^ (4 : ℤ) from (zpow_natCast φ 4).symm,
      phi_zpow_mul_assoc, show 4 * (r - 1) + 4 = 4 * r by ring]
  have hshift : thetaShift u - 1 = thetaShift (φ ^ 4 * u) := by
    rw [← thetaShift_unique (mul_pos hphi4_pos hu), heq]; exact thetaXi_mem_Ico hu
  have hxi : thetaXi (φ ^ 4 * u) = thetaXi u := by rw [thetaXi_def, ← hshift, heq, thetaXi_def]
  rw [thetaFn_def, thetaFn_def, hxi]

/-- Multiplicative `φ ^ (4 k)`-periodicity `Θ(φ ^ (4 * k) * u) = Θ(u)` for `k : ℤ`, `u > 0`. -/
theorem thetaFn_mul_phi_zpow_four (k : ℤ) {u : ℝ} (hu : 0 < u) :
    thetaFn (Real.goldenRatio ^ (4 * k) * u) = thetaFn u := by
  have hpos : (0 : ℝ) < φ ^ (4 * k) * u := mul_pos (zpow_pos Real.goldenRatio_pos _) hu
  have heq : ∀ r : ℤ, φ ^ (4 * (r - k)) * (φ ^ (4 * k) * u) = φ ^ (4 * r) * u := fun r ↦ by
    rw [phi_zpow_mul_assoc, show 4 * (r - k) + 4 * k = 4 * r by ring]
  have hshift : thetaShift u - k = thetaShift (φ ^ (4 * k) * u) := by
    rw [← thetaShift_unique hpos, heq]; exact thetaXi_mem_Ico hu
  have hxi : thetaXi (φ ^ (4 * k) * u) = thetaXi u := by
    rw [thetaXi_def, ← hshift, heq, thetaXi_def]
  rw [thetaFn_def, thetaFn_def, hxi]

private lemma thetaFn_min_right_of_ge_inv {x : ℝ} (hx : φ⁻¹ ≤ x) :
    min (φ ^ 2 * x / √5) (1 - x / √5) = 1 - x / √5 := by
  refine min_eq_right ?_
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have h2inv : φ ^ 2 * φ⁻¹ = φ := by
      rw [sq, mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one]
    have hsum := alphaConst_add_betaConst
    rw [alphaConst_def, betaConst_def] at hsum; rw [h2inv]; linarith
  · by_contra hlt'; exact absurd ((thetaFn_branch_cmp _).mp (le_of_not_ge hlt')) (not_le_of_gt hgt)

/-- Inversion symmetry `Θ(φ ^ (-2) * u) = 1 - Θ(u)` for `u > 0`. -/
theorem thetaFn_mul_phi_inv_sq {u : ℝ} (hu : 0 < u) :
    thetaFn (Real.goldenRatio ^ (-2 : ℤ) * u) = 1 - thetaFn u := by
  have hpos : (0 : ℝ) < φ ^ (-2 : ℤ) * u := mul_pos (zpow_pos Real.goldenRatio_pos _) hu
  have hmem := thetaXi_mem_Ico hu; have hne := Real.goldenRatio_ne_zero
  have hsq_z : φ ^ 2 = φ ^ (2 : ℤ) := (zpow_natCast φ 2).symm
  have h2inv : φ ^ 2 * φ⁻¹ = φ := by rw [sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rcases lt_or_ge (thetaXi u) φ⁻¹ with hlt | hge
  · have hstep : ∀ r : ℤ,
        φ ^ (4 * (r + 1)) * (φ ^ (-2 : ℤ) * u) = φ ^ 2 * (φ ^ (4 * r) * u) := fun r ↦ by
      rw [phi_zpow_mul_assoc, hsq_z, phi_zpow_mul_assoc, show 4 * (r + 1) + -2 = 2 + 4 * r by ring]
    have hshift : thetaShift u + 1 = thetaShift (φ ^ (-2 : ℤ) * u) := by
      rw [← thetaShift_unique hpos, hstep, ← thetaXi_def]
      refine ⟨?_, by calc φ ^ 2 * thetaXi u < φ ^ 2 * φ⁻¹ := by gcongr
        _ = φ := h2inv⟩
      calc φ ^ (-3 : ℤ) = φ ^ 2 * φ ^ (-5 : ℤ) := by rw [hsq_z, phi_zpow_add]; norm_num
        _ ≤ φ ^ 2 * φ ^ (-3 : ℤ) := mul_le_mul_of_nonneg_left
          ((zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)) (sq_nonneg _)
        _ ≤ φ ^ 2 * thetaXi u := by gcongr; exact hmem.1
    have hxi : thetaXi (φ ^ (-2 : ℤ) * u) = φ ^ 2 * thetaXi u := by
      rw [thetaXi_def, ← hshift, hstep, thetaXi_def]
    have hge_inv : φ⁻¹ ≤ φ ^ 2 * thetaXi u := by
      calc φ⁻¹ = φ ^ 2 * φ ^ (-3 : ℤ) := by rw [hsq_z, phi_zpow_add]; norm_num
        _ ≤ φ ^ 2 * thetaXi u := by gcongr; exact hmem.1
    rw [thetaFn_def, thetaFn_def, hxi, thetaFn_min_right_of_ge_inv hge_inv,
      min_eq_left ((thetaFn_branch_cmp _).mpr hlt.le)]
  · have hshift : thetaShift u = thetaShift (φ ^ (-2 : ℤ) * u) := by
      rw [← thetaShift_unique hpos, show φ ^ (4 * thetaShift u) * (φ ^ (-2 : ℤ) * u) =
        φ ^ (-2 : ℤ) * thetaXi u by rw [thetaXi_def]; ring]
      refine ⟨?_, ?_⟩
      · calc φ ^ (-3 : ℤ) = φ ^ (-2 : ℤ) * φ⁻¹ := by rw [← zpow_neg_one, phi_zpow_add]; norm_num
          _ ≤ φ ^ (-2 : ℤ) * thetaXi u := by gcongr
      · calc φ ^ (-2 : ℤ) * thetaXi u < φ ^ (-2 : ℤ) * φ := by gcongr; exact hmem.2
          _ = φ⁻¹ := by rw [phi_zpow_mul_phi, show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
          _ < φ := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio
    have hxi : thetaXi (φ ^ (-2 : ℤ) * u) = φ ^ (-2 : ℤ) * thetaXi u := by
      rw [thetaXi_def, ← hshift, thetaXi_def]; ring
    have hle_inv : φ ^ (-2 : ℤ) * thetaXi u ≤ φ⁻¹ := by
      calc φ ^ (-2 : ℤ) * thetaXi u ≤ φ ^ (-2 : ℤ) * φ := by gcongr; exact hmem.2.le
        _ = φ⁻¹ := by rw [phi_zpow_mul_phi, show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
    have hsq2 : φ ^ 2 * (φ ^ (-2 : ℤ) * thetaXi u) = thetaXi u := by
      rw [hsq_z, phi_zpow_mul_assoc, add_neg_cancel, zpow_zero, one_mul]
    rw [thetaFn_def, thetaFn_def, hxi, min_eq_left ((thetaFn_branch_cmp _).mpr hle_inv), hsq2,
      thetaFn_min_right_of_ge_inv hge]; ring

private lemma thetaFn_eq_on_Ioo (k : ℤ) {a b : ℝ} (ha : 0 < a)
    (hlo : φ ^ (-3 : ℤ) ≤ φ ^ (4 * k) * a) (hhi : φ ^ (4 * k) * b ≤ φ)
    {u : ℝ} (hu : u ∈ Set.Ioo a b) :
    thetaFn u = min (φ ^ 2 * (φ ^ (4 * k) * u) / √5) (1 - (φ ^ (4 * k) * u) / √5) := by
  have hp := Real.goldenRatio_pos
  have hr : k = thetaShift u := (thetaShift_unique (lt_trans ha hu.1) k).mp
    ⟨hlo.trans (mul_le_mul_of_nonneg_left hu.1.le (zpow_pos hp _).le),
      (mul_lt_mul_of_pos_left hu.2 (zpow_pos hp _)).trans_le hhi⟩
  rw [thetaFn_def, thetaXi_def, ← hr]

/-- Continuity of `Θ` on `(0, ∞)`. -/
theorem thetaFn_continuousOn : ContinuousOn thetaFn (Set.Ioi 0) := by
  intro u₀ hu₀; refine ContinuousAt.continuousWithinAt ?_
  have hu0 : (0 : ℝ) < u₀ := hu₀; let r := thetaShift u₀
  have hmem := thetaXi_mem_Ico hu0; have hphi_pos := Real.goldenRatio_pos
  let g : ℤ → ℝ → ℝ := fun k u ↦
    min (φ ^ 2 * (φ ^ (4 * k) * u) / √5) (1 - (φ ^ (4 * k) * u) / √5)
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦ by dsimp [g]; fun_prop
  rcases hmem.1.eq_or_lt with h_eq | h_lt
  · have hu0_eq : u₀ = φ ^ (-3 - 4 * r) := by
      calc u₀ = φ ^ (-(4 * r)) * (φ ^ (4 * r) * u₀) := by
            rw [phi_zpow_mul_assoc, neg_add_cancel, zpow_zero, one_mul]
        _ = φ ^ (-(4 * r)) * φ ^ (-3 : ℤ) := by rw [← thetaXi_def, ← h_eq]
        _ = φ ^ (-3 - 4 * r) := by rw [phi_zpow_add, show -(4 * r) + -3 = -3 - 4 * r by ring]
    have halpha : thetaFn u₀ = alphaConst := by
      have h1 : φ ^ 2 * φ ^ (-3 : ℤ) / √5 = alphaConst := by
        rw [alphaConst_def, show φ ^ 2 = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm, phi_zpow_add,
          show (2 : ℤ) + -3 = -1 by norm_num, zpow_neg_one]
      have hle : φ ^ (-3 : ℤ) ≤ φ := by
        conv_rhs => rw [← zpow_one φ]
        exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
      have hsum := alphaConst_add_betaConst; rw [betaConst_def] at hsum
      have h2 : alphaConst ≤ 1 - φ ^ (-3 : ℤ) / √5 := by
        linarith [div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ √5)]
      rw [thetaFn_def, ← h_eq, h1, min_eq_left h2]
    have hg_r1 : g (r + 1) u₀ = thetaFn u₀ := by
      have hu1 : φ ^ (4 * (r + 1)) * u₀ = φ := by
        rw [hu0_eq, phi_zpow_add, show 4 * (r + 1) + (-3 - 4 * r) = 1 by ring, zpow_one]
      have hsum := alphaConst_add_betaConst; rw [betaConst_def] at hsum
      have h1' : φ⁻¹ ≤ φ ^ 2 * φ := by
        have := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le.trans Real.one_lt_goldenRatio.le
        have := one_le_pow₀ (n := 2) Real.one_lt_goldenRatio.le; nlinarith
      have h2 : alphaConst ≤ φ ^ 2 * φ / √5 := by
        rw [alphaConst_def]; exact div_le_div_of_nonneg_right h1' (by positivity)
      dsimp [g]; rw [hu1, halpha, show 1 - φ / √5 = alphaConst by linarith, min_eq_right h2]
    have hR : ContinuousWithinAt thetaFn (Set.Ici u₀) u₀ := by
      have hev : thetaFn =ᶠ[𝓝[≥] u₀] g r := by
        filter_upwards [Ico_mem_nhdsGE (show u₀ < φ ^ (1 - 4 * r) by
          rw [hu0_eq]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega))]
          with u hu
        have hr_u : r = thetaShift u := (thetaShift_unique (lt_of_lt_of_le hu0 hu.1) r).mp
          ⟨by calc φ ^ (-3 : ℤ) = φ ^ (4 * r) * u₀ := h_eq
              _ ≤ φ ^ (4 * r) * u := by gcongr; exact hu.1,
           by calc φ ^ (4 * r) * u < φ ^ (4 * r) * φ ^ (1 - 4 * r) := by gcongr; exact hu.2
              _ = φ := by rw [phi_zpow_add, show 4 * r + (1 - 4 * r) = 1 by ring, zpow_one]⟩
        rw [thetaFn_def, thetaXi_def, ← hr_u]
      exact ((hg_cont r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have hL : ContinuousWithinAt thetaFn (Set.Iio u₀) u₀ := by
      have hev : thetaFn =ᶠ[𝓝[<] u₀] g (r + 1) := by
        filter_upwards [Ioo_mem_nhdsLT (show φ ^ (-7 - 4 * r) < u₀ by
          rw [hu0_eq]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega))]
          with u hu
        exact thetaFn_eq_on_Ioo (r + 1) (zpow_pos hphi_pos _)
          (by rw [phi_zpow_add, show 4 * (r + 1) + (-7 - 4 * r) = -3 by ring])
          (by rw [hu0_eq, phi_zpow_add, show 4 * (r + 1) + (-3 - 4 * r) = 1 by ring, zpow_one]) hu
      have htend : ContinuousWithinAt (g (r + 1)) (Set.Iio u₀) u₀ :=
        ((hg_cont (r + 1)).continuousAt (x := u₀)).continuousWithinAt
      rw [ContinuousWithinAt, hg_r1] at htend; exact htend.congr' hev.symm
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨hL, continuousWithinAt_Ioi_iff_Ici.mpr hR⟩
  · have hmem_oo : u₀ ∈ Set.Ioo (φ ^ (-3 - 4 * r)) (φ ^ (1 - 4 * r)) := ⟨by
      calc φ ^ (-3 - 4 * r) = φ ^ (-(4 * r)) * φ ^ (-3 : ℤ) := by
            rw [phi_zpow_add, show -(4 * r) + -3 = -3 - 4 * r by ring]
        _ < φ ^ (-(4 * r)) * (φ ^ (4 * r) * u₀) := by gcongr; exact h_lt
        _ = u₀ := by rw [phi_zpow_mul_assoc, neg_add_cancel, zpow_zero, one_mul], by
      calc u₀ = φ ^ (-(4 * r)) * (φ ^ (4 * r) * u₀) := by
            rw [phi_zpow_mul_assoc, neg_add_cancel, zpow_zero, one_mul]
        _ < φ ^ (-(4 * r)) * φ := by gcongr; exact hmem.2
        _ = φ ^ (1 - 4 * r) := by rw [phi_zpow_mul_phi, show -(4 * r) + 1 = 1 - 4 * r by ring]⟩
    have hev : thetaFn =ᶠ[𝓝 u₀] g r := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hmem_oo] with u hu
      exact thetaFn_eq_on_Ioo r (zpow_pos hphi_pos _)
        (by rw [phi_zpow_add, show 4 * r + (-3 - 4 * r) = -3 by ring])
        (by rw [phi_zpow_add, show 4 * r + (1 - 4 * r) = 1 by ring, zpow_one]) hu
    exact (hg_cont r).continuousAt.congr_of_eventuallyEq hev

/-- Exact range `Θ '' (0, ∞) = J`. -/
theorem thetaFn_image_Ioi : thetaFn '' Set.Ioi 0 = JInterval := by
  have hne := Real.goldenRatio_ne_zero; have hsqrt_pos : (0 : ℝ) < √5 := by positivity
  ext y; rw [JInterval_def, Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨u, hu, rfl⟩; have hmem := thetaXi_mem_Ico hu; rw [thetaFn_eq_ite]; split_ifs with hle
    · refine ⟨?_, ?_⟩
      · calc alphaConst = φ ^ 2 * φ ^ (-3 : ℤ) / √5 := by
              rw [alphaConst_def, show φ ^ 2 = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm,
                phi_zpow_add, show (2 : ℤ) + -3 = -1 by norm_num, zpow_neg_one]
          _ ≤ φ ^ 2 * thetaXi u / √5 := by gcongr; exact hmem.1
      · calc φ ^ 2 * thetaXi u / √5 ≤ φ ^ 2 * φ⁻¹ / √5 := by gcongr
          _ = betaConst := by rw [betaConst_def, sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    · have hsum := alphaConst_add_betaConst; refine ⟨?_, ?_⟩
      · calc alphaConst = 1 - φ / √5 := by rw [betaConst_def] at hsum; linarith
          _ ≤ 1 - thetaXi u / √5 := by gcongr; exact hmem.2.le
      · calc 1 - thetaXi u / √5 ≤ 1 - φ⁻¹ / √5 := by gcongr; exact (lt_of_not_ge hle).le
          _ = betaConst := by rw [alphaConst_def] at hsum; linarith
  · rintro ⟨hy1, hy2⟩; let u : ℝ := √5 * y / φ ^ 2
    have hu_pos : 0 < u := div_pos (mul_pos hsqrt_pos (lt_of_lt_of_le alphaConst_pos hy1))
      (sq_pos_of_pos Real.goldenRatio_pos)
    have hu_lo : φ ^ (-3 : ℤ) ≤ u := by
      have h1 : √5 * alphaConst / φ ^ 2 = φ ^ (-3 : ℤ) := by
        rw [alphaConst_def, mul_div_cancel₀ _ hsqrt_pos.ne', div_eq_mul_inv, ← zpow_neg_one,
          show (φ ^ 2)⁻¹ = φ ^ (-2 : ℤ) by rw [zpow_neg]; norm_cast, phi_zpow_add]; norm_num
      rw [← h1]; dsimp [u]; gcongr
    have hu_hi_inv : u ≤ φ⁻¹ := by
      have h1 : √5 * betaConst / φ ^ 2 = φ⁻¹ := by
        rw [betaConst_def, mul_div_cancel₀ _ hsqrt_pos.ne', sq, div_mul_cancel_left₀ hne,
          inv_eq_one_div]
      rw [← h1]; dsimp [u]; gcongr
    refine ⟨u, hu_pos, ?_⟩
    rw [thetaFn_eq_left hu_lo hu_hi_inv]
    dsimp [u]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hne), mul_div_cancel_left₀ _ hsqrt_pos.ne']

/-- Membership `Θ(u) ∈ J` for all `u > 0`. -/
theorem thetaFn_mem_JInterval {u : ℝ} (hu : 0 < u) : thetaFn u ∈ JInterval :=
  thetaFn_image_Ioi ▸ Set.mem_image_of_mem thetaFn hu

end ThetaFn

/-! ### 3. Universal phase bounds on `D` and `U` -/
section PhaseBounds

/-- Strict upper bound `ε_n < β` for every `n ≥ 2`. -/
theorem eps_lt_betaConst {n : ℕ} (hn : 2 ≤ n) : eps n < betaConst := by
  obtain ⟨ha1, _, hbF, _⟩ := canonicalRep_spec hn
  set t := canonicalIndex n
  have ht : 2 ≤ t := two_le_canonicalIndex hn
  have ha_r : (1 : ℝ) ≤ canonicalA n := by exact_mod_cast ha1
  have hb_r : (canonicalB n : ℝ) ≤ Nat.fib t := by exact_mod_cast hbF
  have hphi_pos := Real.goldenRatio_pos
  have h1 : eps n ≤ φ ^ (-(t : ℤ)) * (φ * Nat.fib t - 1) := by
    rw [eps_eq_formula hn]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (zpow_pos hphi_pos _).le
  have h2 : φ * (Nat.fib t : ℝ) - 1 < betaConst * φ ^ t := by
    have hbin : (Nat.fib t : ℝ) = (φ ^ t - ψ ^ t) / √5 := Real.coe_fib_eq t
    have hpsi : ψ = -(φ⁻¹) := by rw [Real.inv_goldenRatio, neg_neg]
    have habs : |ψ ^ t| ≤ φ ^ (-2 : ℤ) := by
      rw [hpsi, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hphi_pos), inv_pow,
        show (φ ^ t)⁻¹ = φ ^ (-(t : ℤ)) by rw [zpow_neg, zpow_natCast]]
      exact (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    have hdiff : betaConst * φ ^ t - (φ * (Nat.fib t : ℝ) - 1) =
        1 + φ * ψ ^ t / √5 := by
      rw [betaConst_def, hbin]; ring
    have hbound : |φ * ψ ^ t / √5| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos hphi_pos, abs_of_pos (by positivity : (0 : ℝ) < √5),
        div_lt_one (by positivity : (0 : ℝ) < √5)]
      have hmul : φ * |ψ ^ t| ≤ φ⁻¹ := calc
        φ * |ψ ^ t| ≤ φ * φ ^ (-2 : ℤ) := by gcongr
        _ = φ ^ (1 : ℤ) * φ ^ (-2 : ℤ) := by rw [zpow_one]
        _ = φ ^ (-1 : ℤ) := by rw [phi_zpow_add]; norm_num
        _ = φ⁻¹ := zpow_neg_one φ
      have hsqrt : (1 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hinv : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
      linarith
    have := (abs_lt.mp hbound).1; linarith
  calc eps n ≤ φ ^ (-(t : ℤ)) * (φ * Nat.fib t - 1) := h1
    _ < φ ^ (-(t : ℤ)) * (betaConst * φ ^ t) := by gcongr
    _ = betaConst := by
        rw [zpow_neg, zpow_natCast, mul_comm betaConst, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero t Real.goldenRatio_ne_zero), one_mul]

/-- Down-integer phase bound: `0 < δ_n < β` for `n ∈ D`. -/
theorem delta_bounds_of_mem_downSet {n : ℕ} (hn : n ∈ downSet) :
    0 < delta n ∧ delta n < betaConst := by
  have hn2 : 2 ≤ n := (mem_downSet_iff.mp hn).1
  refine ⟨delta_pos_of_pos (by omega), ?_⟩
  rw [← eps_eq_delta_of_mem_downSet hn]; exact eps_lt_betaConst hn2

/-- Up-integer phase bound: `α < δ_n < 1` for `n ∈ U`. -/
theorem delta_bounds_of_mem_upSet {n : ℕ} (hn : n ∈ upSet) :
    alphaConst < delta n ∧ delta n < 1 := by
  have hn2 : 2 ≤ n := (mem_upSet_iff.mp hn).1
  refine ⟨?_, delta_lt_one n⟩
  have h1 : 1 - delta n < betaConst := by
    rw [← eps_eq_one_sub_delta_of_mem_upSet hn]; exact eps_lt_betaConst hn2
  linarith [alphaConst_add_betaConst]

end PhaseBounds

end Papers.arxiv_2608_19886
