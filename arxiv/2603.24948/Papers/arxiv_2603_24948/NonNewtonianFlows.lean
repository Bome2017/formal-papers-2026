module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Non-Newtonian Flows: Channel Flow and Lid-Driven Cavity Flow

Lean 4 formalization of the power-law constitutive relation, the 2D non-Newtonian channel flow
analytical solution and exact closed-form discrepancy, and the 2D steady non-Newtonian
lid-driven cavity Navier--Stokes formulation from Section 4.3 of Zhou, Feng, Guo, and Wu
(`arXiv:2603.24948`).

## Main declarations

* **Power-law fluid constitutive relation**:
  - `Papers.arxiv_2603_24948.shearRateTensor`, `Papers.arxiv_2603_24948.frobeniusInner`,
    `Papers.arxiv_2603_24948.shearRateNorm`, `Papers.arxiv_2603_24948.powerLawViscosity`.
  - `Papers.arxiv_2603_24948.shearRateTensor_isSymm`,
    `Papers.arxiv_2603_24948.shearRateNorm_nonneg`,
    `Papers.arxiv_2603_24948.shearRateNorm_channelGrad`,
    `Papers.arxiv_2603_24948.powerLawViscosity_channelGrad`.
* **2D non-Newtonian channel flow**:
  - `Papers.arxiv_2603_24948.channelVelocity`, `Papers.arxiv_2603_24948.channelDeriv`,
    `Papers.arxiv_2603_24948.channelExactDiscrepancy`.
  - `Papers.arxiv_2603_24948.channelVelocity_neg`,
    `Papers.arxiv_2603_24948.channelVelocity_boundary_left`,
    `Papers.arxiv_2603_24948.channelVelocity_boundary_right`,
    `Papers.arxiv_2603_24948.channelVelocity_nonneg`.
  - `Papers.arxiv_2603_24948.hasDerivAt_channelVelocity`,
    `Papers.arxiv_2603_24948.channelShearFlux_eq`,
    `Papers.arxiv_2603_24948.channelVelocity_solves_powerLaw_pde`,
    `Papers.arxiv_2603_24948.hasDerivAt_channelDeriv`.
  - `Papers.arxiv_2603_24948.channelVelocity_solves_corrected_newtonian`,
    `Papers.arxiv_2603_24948.channelExactDiscrepancy_n_quarter`,
    `Papers.arxiv_2603_24948.not_exists_const_viscosity_newtonian_channel`,
    `Papers.arxiv_2603_24948.channelExactDiscrepancy_benchmark`.
* **2D steady non-Newtonian lid-driven cavity flow**:
  - `Papers.arxiv_2603_24948.cavityLidVelocity`,
    `Papers.arxiv_2603_24948.cavityLidVelocity_zero`,
    `Papers.arxiv_2603_24948.cavityLidVelocity_length`,
    `Papers.arxiv_2603_24948.cavityLidVelocity_symm`,
    `Papers.arxiv_2603_24948.cavityLidVelocity_mem_Icc`.
  - `Papers.arxiv_2603_24948.partialDeriv2D`, `Papers.arxiv_2603_24948.velGrad2D`,
    `Papers.arxiv_2603_24948.div2D`, `Papers.arxiv_2603_24948.gradScalar2D`,
    `Papers.arxiv_2603_24948.convective2D`, `Papers.arxiv_2603_24948.divTensor2D`,
    `Papers.arxiv_2603_24948.laplacianVec2D`.
  - `Papers.arxiv_2603_24948.SolvesNonNewtonianNavierStokes`,
    `Papers.arxiv_2603_24948.SolvesCorrectedNewtonianNavierStokes`,
    `Papers.arxiv_2603_24948.constitutiveDiscrepancy2D`,
    `Papers.arxiv_2603_24948.solvesCorrectedNewtonian_of_nonNewtonian`,
    `Papers.arxiv_2603_24948.constitutiveDiscrepancy2D_eq_zero_of_const_viscosity`.

## Source correspondence

* `LVM_GP_CM_modified_version.tex`:
  - Section 4.3, power-law constitutive relation (line 766) — `shearRateTensor`,
    `frobeniusInner`, `shearRateNorm`, `powerLawViscosity`.
  - Section 4.3.1, and
    exact discrepancy formula (lines 767–835) — `channelVelocity`, `channelDeriv`,
    `channelExactDiscrepancy`, `channelVelocity_solves_powerLaw_pde`,
    `channelVelocity_solves_corrected_newtonian`, `channelExactDiscrepancy_n_quarter`,
    `not_exists_const_viscosity_newtonian_channel`.
  - Section 4.3.2, lid velocity profile, `\label{eq:correct_Rom}` (lines 877–899) —
    `cavityLidVelocity`, `SolvesNonNewtonianNavierStokes`,
    `SolvesCorrectedNewtonianNavierStokes`, `constitutiveDiscrepancy2D`,
    `solvesCorrectedNewtonian_of_nonNewtonian`,
    `constitutiveDiscrepancy2D_eq_zero_of_const_viscosity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2603_24948

/-! ### Power-law fluid constitutive relation -/

/-- The 2D shear rate (rate-of-strain) tensor `S = ∇u + (∇u)ᵀ` associated to a velocity
gradient matrix `J`. -/
def shearRateTensor (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  J + Jᵀ

/-- Unfolding lemma for `shearRateTensor`. -/
theorem shearRateTensor_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    shearRateTensor J = J + Jᵀ :=
  rfl

@[simp]
theorem shearRateTensor_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    shearRateTensor J i j = J i j + J j i :=
  rfl

/-- The shear rate tensor `J + Jᵀ` is always symmetric. -/
theorem shearRateTensor_isSymm (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (shearRateTensor J).IsSymm := by
  ext i j
  simp [add_comm]

/-- The Frobenius inner product `A : B = ∑ᵢ ∑ⱼ Aᵢⱼ Bᵢⱼ` of two `2 × 2` real matrices. -/
def frobeniusInner (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Unfolding lemma for `frobeniusInner`. -/
theorem frobeniusInner_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j :=
  rfl

/-- The Frobenius self-inner product `A : A` is nonnegative. -/
theorem frobeniusInner_self_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ frobeniusInner A A := by
  unfold frobeniusInner
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- The shear rate magnitude `|S| = √((S : S) / 2)`. -/
noncomputable def shearRateNorm (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (frobeniusInner S S / 2)

/-- Unfolding lemma for `shearRateNorm`. -/
theorem shearRateNorm_def (S : Matrix (Fin 2) (Fin 2) ℝ) :
    shearRateNorm S = Real.sqrt (frobeniusInner S S / 2) :=
  rfl

/-- The shear rate magnitude `|S|` is always nonnegative. -/
theorem shearRateNorm_nonneg (S : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ shearRateNorm S :=
  Real.sqrt_nonneg _

/-- The power-law dynamic viscosity `μ = μ₀ |S|^(n - 1)` for consistency index `μ₀`,
power-law index `n`, and velocity gradient matrix `J`. -/
noncomputable def powerLawViscosity (μ₀ n : ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  μ₀ * (shearRateNorm (shearRateTensor J)) ^ (n - 1)

/-- Unfolding lemma for `powerLawViscosity`. -/
theorem powerLawViscosity_def (μ₀ n : ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    powerLawViscosity μ₀ n J = μ₀ * (shearRateNorm (shearRateTensor J)) ^ (n - 1) :=
  rfl

/-- For a unidirectional 1D channel velocity field `(u(y), 0)` with velocity gradient
`J = [[0, u'], [0, 0]]`, the shear rate magnitude equals `|u'|`. -/
theorem shearRateNorm_channelGrad (u' : ℝ) :
    shearRateNorm
      (shearRateTensor (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then u' else 0)) =
      |u'| := by
  rw [shearRateNorm_def, frobeniusInner_def]
  have hsum :
      (∑ i : Fin 2, ∑ j : Fin 2,
        shearRateTensor (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then u' else 0) i j *
        shearRateTensor (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then u' else 0) i j) / 2 =
        u' ^ 2 := by
    simp [Fin.sum_univ_two]
    ring
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- For a unidirectional 1D channel velocity field `(u(y), 0)` with velocity gradient
`J = [[0, u'], [0, 0]]`, the power-law viscosity simplifies to `μ₀ |u'|^(n - 1)`. -/
theorem powerLawViscosity_channelGrad (μ₀ n u' : ℝ) :
    powerLawViscosity μ₀ n
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then u' else 0) =
      μ₀ * |u'| ^ (n - 1) := by
  rw [powerLawViscosity_def, shearRateNorm_channelGrad]

/-! ### Section 4.3.1: 2D Non-Newtonian Channel Flow -/

/-- Analytical velocity profile `u(y)` for 2D steady power-law channel flow on `[-H/2, H/2]`
with consistency index `μ₀`, constant pressure gradient `c = ∂P/∂x`, and power-law index `n`:
`u(y) = (n / (n + 1)) * (-c / μ₀)^(1 / n) * ((H / 2)^(1 + 1 / n) - |y|^(1 + 1 / n))`. -/
noncomputable def channelVelocity (H μ₀ c n y : ℝ) : ℝ :=
  (n / (n + 1)) * (-c / μ₀) ^ (1 / n) * ((H / 2) ^ (1 + 1 / n) - |y| ^ (1 + 1 / n))

/-- Unfolding lemma for `channelVelocity`. -/
theorem channelVelocity_def (H μ₀ c n y : ℝ) :
    channelVelocity H μ₀ c n y =
      (n / (n + 1)) * (-c / μ₀) ^ (1 / n) * ((H / 2) ^ (1 + 1 / n) - |y| ^ (1 + 1 / n)) :=
  rfl

/-- Exact first derivative `u'(y) = -sign(y) * (-c / μ₀)^(1 / n) * |y|^(1 / n)` of the
analytical power-law channel velocity profile. -/
noncomputable def channelDeriv (μ₀ c n y : ℝ) : ℝ :=
  -(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)

/-- Unfolding lemma for `channelDeriv`. -/
theorem channelDeriv_def (μ₀ c n y : ℝ) :
    channelDeriv μ₀ c n y = -(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n) :=
  rfl

/-- The analytical channel velocity profile is even: `u(-y) = u(y)`. -/
theorem channelVelocity_neg (H μ₀ c n y : ℝ) :
    channelVelocity H μ₀ c n (-y) = channelVelocity H μ₀ c n y := by
  simp [channelVelocity_def]

/-- No-slip boundary condition at the lower wall `y = -H / 2` (for `0 ≤ H`). -/
theorem channelVelocity_boundary_left {H : ℝ} (hH : 0 ≤ H) (μ₀ c n : ℝ) :
    channelVelocity H μ₀ c n (-H / 2) = 0 := by
  rw [channelVelocity_def]
  have habs : |-H / 2| = H / 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (by linarith)]
  rw [habs, sub_self, mul_zero]

/-- No-slip boundary condition at the upper wall `y = H / 2` (for `0 ≤ H`). -/
theorem channelVelocity_boundary_right {H : ℝ} (hH : 0 ≤ H) (μ₀ c n : ℝ) :
    channelVelocity H μ₀ c n (H / 2) = 0 := by
  rw [channelVelocity_def, abs_of_nonneg (by linarith), sub_self, mul_zero]

/-- The analytical channel velocity profile is nonnegative across the channel `|y| ≤ H / 2`
whenever `0 < n`, `0 < μ₀`, and `c < 0`. -/
theorem channelVelocity_nonneg {H μ₀ c n y : ℝ} (hn : 0 < n) (hμ₀ : 0 < μ₀) (hc : c < 0)
    (hy : |y| ≤ H / 2) :
    0 ≤ channelVelocity H μ₀ c n y := by
  rw [channelVelocity_def]
  have hnegc : 0 < -c := neg_pos.mpr hc
  have h1 : 0 ≤ n / (n + 1) := by positivity
  have h2 : 0 ≤ (-c / μ₀) ^ (1 / n) := Real.rpow_nonneg (by positivity) _
  have hexp : 0 ≤ 1 + 1 / n := by positivity
  have h3 : 0 ≤ (H / 2) ^ (1 + 1 / n) - |y| ^ (1 + 1 / n) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg y) hy hexp)
  exact mul_nonneg (mul_nonneg h1 h2) h3

private lemma hasDerivAt_abs_rpow_of_pos_exp {p : ℝ} (hp : 1 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ p) (p * Real.sign y * |y| ^ (p - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h_ev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 y] (fun z : ℝ ↦ (-z) ^ p) := by
      filter_upwards [eventually_lt_nhds hy] with z hz
      rw [abs_of_neg hz]
    have h_neg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have h_pow : HasDerivAt (fun z : ℝ ↦ (-z) ^ p) (p * (-y) ^ (p - 1) * (-1)) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hy).ne')).comp y h_neg
    refine (h_pow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [Real.sign_of_neg hy, abs_of_neg hy]
    ring
  · rw [Real.sign_zero, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h_eq :
        (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ p - |0| ^ p)) =ᶠ[𝓝[≠] 0]
          (fun t : ℝ ↦ Real.sign t * |t| ^ (p - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
      simp only [zero_add, abs_zero, h0p, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne ht_ne with htn | htp
      · rw [Real.sign_of_neg htn, abs_of_neg htn]
        have hpos : 0 < -t := neg_pos.mpr htn
        have hmul : (-t) ^ p = (-t) * (-t) ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
        rw [hmul]
        field_simp [ht_ne]
      · rw [Real.sign_of_pos htp, abs_of_pos htp, one_mul]
        have hmul : t ^ p = t * t ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add htp, Real.rpow_one]
        rw [hmul]
        field_simp [ht_ne]
    refine Filter.Tendsto.congr' h_eq.symm ?_
    have h_abs_tendsto : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
      have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith)]
      have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        simpa only [h0] using hcont.tendsto 0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t| ^ (p - 1)) ?_ h_abs_tendsto
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    have hsign_le : |Real.sign t| ≤ 1 := by
      rcases Real.sign_apply_eq t with h | h | h <;> simp [h]
    nlinarith [Real.rpow_nonneg (abs_nonneg t) (p - 1)]
  · have h_ev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 y] (fun z : ℝ ↦ z ^ p) := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      rw [abs_of_pos hz]
    have h_pow : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    refine (h_pow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [Real.sign_of_pos hy, abs_of_pos hy]
    ring

/-- The analytical channel velocity profile is differentiable everywhere on `ℝ` with derivative
`channelDeriv μ₀ c n y`, for any `0 < n`. -/
theorem hasDerivAt_channelVelocity {H μ₀ c n : ℝ} (hn : 0 < n) (y : ℝ) :
    HasDerivAt (channelVelocity H μ₀ c n) (channelDeriv μ₀ c n y) y := by
  have hp : 1 < 1 + 1 / n := by
    have : 0 < 1 / n := by positivity
    linarith
  have h_abs := hasDerivAt_abs_rpow_of_pos_exp hp y
  have h_sub :
      HasDerivAt (fun z : ℝ ↦ (H / 2) ^ (1 + 1 / n) - |z| ^ (1 + 1 / n))
        (-((1 + 1 / n) * Real.sign y * |y| ^ (1 + 1 / n - 1))) y := by
    simpa only [zero_sub] using (hasDerivAt_const y ((H / 2) ^ (1 + 1 / n))).fun_sub h_abs
  have h_mul := h_sub.const_mul ((n / (n + 1)) * (-c / μ₀) ^ (1 / n))
  refine h_mul.congr_deriv ?_
  rw [channelDeriv_def]
  have hexp : 1 + 1 / n - 1 = 1 / n := by ring
  rw [hexp]
  have hn_ne : n ≠ 0 := hn.ne'
  have hn1_ne : n + 1 ≠ 0 := by linarith
  field_simp [hn_ne, hn1_ne]

/-- The power-law shear stress flux `μ(y) u'(y) = μ₀ |u'(y)|^(n - 1) u'(y)` equals `c y`
identically on `ℝ`, for all `0 < n`, `0 < μ₀`, and `c < 0`. -/
theorem channelShearFlux_eq {μ₀ c n : ℝ} (hn : 0 < n) (hμ₀ : 0 < μ₀) (hc : c < 0) (y : ℝ) :
    μ₀ * |channelDeriv μ₀ c n y| ^ (n - 1) * channelDeriv μ₀ c n y = c * y := by
  rw [channelDeriv_def]
  by_cases hy : y = 0
  · subst hy
    simp
  · have hnegc : 0 < -c := neg_pos.mpr hc
    have hA_pos : 0 < (-c / μ₀) ^ (1 / n) := Real.rpow_pos_of_pos (by positivity) _
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hY_pos : 0 < |y| ^ (1 / n) := Real.rpow_pos_of_pos hy_pos _
    have hsign_abs : |-(Real.sign y)| = 1 := by
      rw [abs_neg]
      rcases Real.sign_apply_eq_of_ne_zero y hy with h | h <;> simp [h]
    have habs_u' :
        |-(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)| =
          (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n) := by
      rw [abs_mul, abs_mul, hsign_abs, one_mul, abs_of_pos hA_pos, abs_of_pos hY_pos]
    rw [habs_u']
    have hbase_pos : 0 < (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n) := mul_pos hA_pos hY_pos
    have hcombine :
        ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
          (-(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) =
          -(Real.sign y) * ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ n := by
      have hpow :
          ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
            ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) =
            ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ n := by
        have h1 :
            ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ ((n - 1) + 1) =
              ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
                ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) := by
          rw [Real.rpow_add hbase_pos, Real.rpow_one]
        rw [← h1]
        congr 1
        ring
      calc
        ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
            (-(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n))
            = -(Real.sign y) * (((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
                ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n))) := by ring
        _ = -(Real.sign y) * ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ n := by rw [hpow]
    have hrpow_n :
        ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ n = (-c / μ₀) * |y| := by
      have hdiv_nonneg : 0 ≤ -c / μ₀ := by positivity
      rw [Real.mul_rpow hA_pos.le hY_pos.le,
        ← Real.rpow_mul hdiv_nonneg,
        ← Real.rpow_mul (abs_nonneg y),
        one_div_mul_cancel hn.ne', Real.rpow_one, Real.rpow_one]
    have hsign_mul_abs : Real.sign y * |y| = y := by
      rcases lt_or_gt_of_ne hy with hyn | hyp
      · rw [Real.sign_of_neg hyn, abs_of_neg hyn]; ring
      · rw [Real.sign_of_pos hyp, abs_of_pos hyp]; ring
    calc
      μ₀ * ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
          (-(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n))
          = μ₀ * (((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ (n - 1) *
              (-(Real.sign y) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n))) := by ring
      _ = μ₀ * (-(Real.sign y) * ((-c / μ₀) ^ (1 / n) * |y| ^ (1 / n)) ^ n) := by rw [hcombine]
      _ = μ₀ * (-(Real.sign y) * ((-c / μ₀) * |y|)) := by rw [hrpow_n]
      _ = c * (Real.sign y * |y|) := by field_simp [hμ₀.ne']
      _ = c * y := by rw [hsign_mul_abs]

/-- The analytical channel velocity profile satisfies the power-law channel flow PDE
`d/dy (μ(y) u'(y)) - c = 0` everywhere on `ℝ` for all `0 < n`, `0 < μ₀`, and `c < 0`. -/
theorem channelVelocity_solves_powerLaw_pde {μ₀ c n : ℝ} (hn : 0 < n) (hμ₀ : 0 < μ₀)
    (hc : c < 0) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ μ₀ * |channelDeriv μ₀ c n z| ^ (n - 1) * channelDeriv μ₀ c n z)
      c y := by
  have hfun :
      (fun z : ℝ ↦ μ₀ * |channelDeriv μ₀ c n z| ^ (n - 1) * channelDeriv μ₀ c n z) =
        (fun z : ℝ ↦ c * z) :=
    funext (channelShearFlux_eq hn hμ₀ hc)
  rw [hfun]
  simpa using (hasDerivAt_id y).const_mul c

private lemma hasDerivAt_sign_mul_abs_rpow {p : ℝ} (hp : 1 < p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.sign z * |z| ^ p) (p * |y| ^ (p - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h_ev : (fun z : ℝ ↦ Real.sign z * |z| ^ p) =ᶠ[𝓝 y] (fun z : ℝ ↦ -((-z) ^ p)) := by
      filter_upwards [eventually_lt_nhds hy] with z hz
      rw [Real.sign_of_neg hz, abs_of_neg hz]
      ring
    have h_neg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have h_pow : HasDerivAt (fun z : ℝ ↦ -((-z) ^ p)) (-(p * (-y) ^ (p - 1) * (-1))) y :=
      ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hy).ne')).comp y h_neg).neg
    refine (h_pow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_neg hy]
    ring
  · have h0 : p * |(0 : ℝ)| ^ (p - 1) = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have h_eq :
        (fun t : ℝ ↦ t⁻¹ • (Real.sign (0 + t) * |0 + t| ^ p - Real.sign 0 * |0| ^ p)) =ᶠ[𝓝[≠] 0]
          (fun t : ℝ ↦ |t| ^ (p - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      simp only [zero_add, Real.sign_zero, zero_mul, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne ht_ne with htn | htp
      · rw [Real.sign_of_neg htn, abs_of_neg htn]
        have hpos : 0 < -t := neg_pos.mpr htn
        have hmul : (-t) ^ p = (-t) * (-t) ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hpos, Real.rpow_one]
        rw [hmul]
        field_simp [ht_ne]
      · rw [Real.sign_of_pos htp, abs_of_pos htp, one_mul]
        have hmul : t ^ p = t * t ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add htp, Real.rpow_one]
        rw [hmul]
        field_simp [ht_ne]
    refine Filter.Tendsto.congr' h_eq.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have h0' : |(0 : ℝ)| ^ (p - 1) = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith)]
    have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa only [h0'] using hcont.tendsto 0
    exact ht0.mono_left nhdsWithin_le_nhds
  · have h_ev : (fun z : ℝ ↦ Real.sign z * |z| ^ p) =ᶠ[𝓝 y] (fun z : ℝ ↦ z ^ p) := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      rw [Real.sign_of_pos hz, abs_of_pos hz, one_mul]
    have h_pow : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    refine (h_pow.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_pos hy]

/-- For shear-thinning fluids (`0 < n < 1`), the channel velocity derivative `u'` is
differentiable everywhere on `ℝ` with exact second derivative
`u''(y) = -(1 / n) * (-c / μ₀)^(1 / n) * |y|^(1 / n - 1)`. -/
theorem hasDerivAt_channelDeriv {μ₀ c n : ℝ} (hn : 0 < n) (hn1 : n < 1) (y : ℝ) :
    HasDerivAt (channelDeriv μ₀ c n)
      (-(1 / n) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n - 1)) y := by
  have hp : 1 < 1 / n := (one_lt_div hn).mpr hn1
  have hbase := hasDerivAt_sign_mul_abs_rpow hp y
  have hfun :
      channelDeriv μ₀ c n =
        fun z : ℝ ↦ (-((-c / μ₀) ^ (1 / n))) * (Real.sign z * |z| ^ (1 / n)) := by
    ext z
    rw [channelDeriv_def]
    ring
  rw [hfun]
  refine (hbase.const_mul (-((-c / μ₀) ^ (1 / n)))).congr_deriv ?_
  ring

/-- Exact closed-form model discrepancy `s(y)` compensating the misspecified constant-viscosity
Newtonian model `μ₁ u''(y) - c + s(y) = 0` for the power-law channel flow solution:
`s(y) = μ₁ * (1 / n) * (-c / μ₀)^(1 / n) * |y|^(1 / n - 1) + c`. -/
noncomputable def channelExactDiscrepancy (μ₀ μ₁ c n y : ℝ) : ℝ :=
  μ₁ * (1 / n) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n - 1) + c

/-- Unfolding lemma for `channelExactDiscrepancy`. -/
theorem channelExactDiscrepancy_def (μ₀ μ₁ c n y : ℝ) :
    channelExactDiscrepancy μ₀ μ₁ c n y =
      μ₁ * (1 / n) * (-c / μ₀) ^ (1 / n) * |y| ^ (1 / n - 1) + c :=
  rfl

/-- Substituting the shear-thinning (`0 < n < 1`) analytical solution and exact discrepancy
`channelExactDiscrepancy` satisfies the corrected Newtonian equation
`μ₁ u''(y) - c + s(y) = 0` identically on `ℝ`. -/
theorem channelVelocity_solves_corrected_newtonian {μ₀ μ₁ c n : ℝ} (hn : 0 < n) (hn1 : n < 1)
    (y : ℝ) :
    μ₁ * deriv (channelDeriv μ₀ c n) y - c + channelExactDiscrepancy μ₀ μ₁ c n y = 0 := by
  rw [(hasDerivAt_channelDeriv hn hn1 y).deriv, channelExactDiscrepancy_def]
  ring

/-- For `n = 1 / 4` (with `0 < μ₀`), the exact closed-form discrepancy reduces to
`s(y) = 4 μ₁ c⁴ |y|³ / μ₀⁴ + c`. -/
theorem channelExactDiscrepancy_n_quarter {μ₀ μ₁ c : ℝ} (hμ₀ : 0 < μ₀) (y : ℝ) :
    channelExactDiscrepancy μ₀ μ₁ c (1 / 4) y = 4 * μ₁ * c ^ 4 * |y| ^ 3 / μ₀ ^ 4 + c := by
  rw [channelExactDiscrepancy_def]
  have h4 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
  have h3 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [h4, h3]
  have hrpow4 : (-c / μ₀) ^ (4 : ℝ) = c ^ 4 / μ₀ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    have hneg : (-c) ^ 4 = c ^ 4 := by ring
    rw [hneg]
  have hrpow3 : |y| ^ (3 : ℝ) = |y| ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow4, hrpow3]
  field_simp [hμ₀.ne']

/-- No constant Newtonian viscosity `μ₁` can make the shear-thinning power-law channel flow
solution satisfy the uncorrected Newtonian equation `μ₁ u''(y) - c = 0` on `[-H/2, H/2]`
when `0 < n < 1`, `c < 0`, and `0 < H`. -/
theorem not_exists_const_viscosity_newtonian_channel {H μ₀ c n : ℝ} (hn : 0 < n) (hn1 : n < 1)
    (hH : 0 < H) (hc : c < 0) :
    ¬ ∃ μ₁ : ℝ, ∀ y ∈ Set.Icc (-H / 2) (H / 2),
      μ₁ * deriv (channelDeriv μ₀ c n) y - c = 0 := by
  rintro ⟨μ₁, hμ₁⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-H / 2) (H / 2) := ⟨by linarith, by linarith⟩
  have h0 := hμ₁ 0 h0_mem
  rw [(hasDerivAt_channelDeriv hn hn1 0).deriv] at h0
  have hexp_pos : 0 < 1 / n - 1 := by
    have : 1 < 1 / n := (one_lt_div hn).mpr hn1
    linarith
  rw [abs_zero, Real.zero_rpow hexp_pos.ne', mul_zero, mul_zero, zero_sub, neg_eq_zero] at h0
  exact hc.ne h0

/-- Evaluation of the exact discrepancy at the benchmark parameters
`μ₀ = 1/2`, `μ₁ = 1/10`, `c = -1`, `n = 1/4`: `s(y) = (32 / 5) |y|³ - 1`. -/
theorem channelExactDiscrepancy_benchmark (y : ℝ) :
    channelExactDiscrepancy (1 / 2) (1 / 10) (-1) (1 / 4) y = (32 / 5) * |y| ^ 3 - 1 := by
  rw [channelExactDiscrepancy_n_quarter (by norm_num)]
  ring

/-! ### Section 4.3.2: 2D Steady Non-Newtonian Lid-Driven Cavity Flow -/

/-- Upper-lid horizontal velocity profile for the 2D lid-driven cavity:
`u(x) = U (1 - cosh(r (x - L / 2)) / cosh(r L / 2))`. -/
noncomputable def cavityLidVelocity (U r L x : ℝ) : ℝ :=
  U * (1 - Real.cosh (r * (x - L / 2)) / Real.cosh (r * L / 2))

/-- Unfolding lemma for `cavityLidVelocity`. -/
theorem cavityLidVelocity_def (U r L x : ℝ) :
    cavityLidVelocity U r L x =
      U * (1 - Real.cosh (r * (x - L / 2)) / Real.cosh (r * L / 2)) :=
  rfl

/-- The lid velocity vanishes at the left corner `x = 0`. -/
theorem cavityLidVelocity_zero (U r L : ℝ) :
    cavityLidVelocity U r L 0 = 0 := by
  rw [cavityLidVelocity_def]
  have harg : r * (0 - L / 2) = -(r * L / 2) := by ring
  rw [harg, Real.cosh_neg, div_self (Real.cosh_pos _).ne', sub_self, mul_zero]

/-- The lid velocity vanishes at the right corner `x = L`. -/
theorem cavityLidVelocity_length (U r L : ℝ) :
    cavityLidVelocity U r L L = 0 := by
  rw [cavityLidVelocity_def]
  have harg : r * (L - L / 2) = r * L / 2 := by ring
  rw [harg, div_self (Real.cosh_pos _).ne', sub_self, mul_zero]

/-- The lid velocity profile is symmetric about the cavity center `x = L / 2`. -/
theorem cavityLidVelocity_symm (U r L x : ℝ) :
    cavityLidVelocity U r L (L - x) = cavityLidVelocity U r L x := by
  rw [cavityLidVelocity_def, cavityLidVelocity_def]
  have harg : r * (L - x - L / 2) = -(r * (x - L / 2)) := by ring
  rw [harg, Real.cosh_neg]

/-- On the lid interval `x ∈ [0, L]` (with `0 ≤ U`, `0 ≤ r`, `0 ≤ L`), the lid velocity
remains in `[0, U]`. -/
theorem cavityLidVelocity_mem_Icc {U r L x : ℝ} (hU : 0 ≤ U) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hx : x ∈ Set.Icc 0 L) :
    cavityLidVelocity U r L x ∈ Set.Icc 0 U := by
  rw [cavityLidVelocity_def]
  have hcosh_pos : 0 < Real.cosh (r * L / 2) := Real.cosh_pos _
  have hcosh_num_pos : 0 < Real.cosh (r * (x - L / 2)) := Real.cosh_pos _
  have habs : |r * (x - L / 2)| ≤ |r * L / 2| := by
    have hrL : 0 ≤ r * L / 2 := by positivity
    rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg hrL]
    have hx_abs : |x - L / 2| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc
      r * |x - L / 2| ≤ r * (L / 2) := mul_le_mul_of_nonneg_left hx_abs hr
      _ = r * L / 2 := by ring
  have hle : Real.cosh (r * (x - L / 2)) ≤ Real.cosh (r * L / 2) :=
    Real.cosh_le_cosh.mpr habs
  have hdiv_le : Real.cosh (r * (x - L / 2)) / Real.cosh (r * L / 2) ≤ 1 :=
    (div_le_one hcosh_pos).mpr hle
  have hdiv_nonneg : 0 ≤ Real.cosh (r * (x - L / 2)) / Real.cosh (r * L / 2) :=
    div_nonneg hcosh_num_pos.le hcosh_pos.le
  refine ⟨mul_nonneg hU (by linarith), ?_⟩
  nlinarith

/-! #### 2D vector calculus operators and Navier--Stokes formulations -/

/-- Partial derivative `∂g/∂x_j(p)` of a scalar field `g : EuclideanSpace ℝ (Fin 2) → ℝ`
evaluated via the Fréchet derivative along the `j`-th standard basis vector. -/
noncomputable def partialDeriv2D (g : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ g p (EuclideanSpace.single j 1)

/-- Unfolding lemma for `partialDeriv2D`. -/
theorem partialDeriv2D_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2D g j p = fderiv ℝ g p (EuclideanSpace.single j 1) :=
  rfl

/-- Velocity gradient matrix `(∇u)_{i,j}(p) = ∂u_i/∂x_j(p)` of a 2D vector field `u`. -/
noncomputable def velGrad2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ partialDeriv2D (fun q ↦ u q i) j p

/-- Unfolding lemma for `velGrad2D`. -/
theorem velGrad2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    velGrad2D u p = Matrix.of fun i j ↦ partialDeriv2D (fun q ↦ u q i) j p :=
  rfl

@[simp]
theorem velGrad2D_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    velGrad2D u p i j = partialDeriv2D (fun q ↦ u q i) j p :=
  rfl

/-- Divergence `∇ · u = ∑_j ∂u_j/∂x_j` of a 2D vector field `u`. -/
noncomputable def div2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 2, partialDeriv2D (fun q ↦ u q j) j p

/-- Unfolding lemma for `div2D`. -/
theorem div2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    div2D u p = ∑ j : Fin 2, partialDeriv2D (fun q ↦ u q j) j p :=
  rfl

/-- Gradient `∇P` of a 2D scalar field `P`, returned as a vector in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gradScalar2D (P : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ partialDeriv2D P i p)

/-- Unfolding lemma for `gradScalar2D`. -/
theorem gradScalar2D_def (P : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    gradScalar2D P p = WithLp.toLp 2 (fun i ↦ partialDeriv2D P i p) :=
  rfl

@[simp]
theorem gradScalar2D_apply (P : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradScalar2D P p i = partialDeriv2D P i p :=
  rfl

/-- Convective acceleration `(u · ∇) u` of a 2D vector field `u`, with `i`-th component
`∑_j u_j(p) ∂u_i/∂x_j(p)`. -/
noncomputable def convective2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, u p j * partialDeriv2D (fun q ↦ u q i) j p)

/-- Unfolding lemma for `convective2D`. -/
theorem convective2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    convective2D u p =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, u p j * partialDeriv2D (fun q ↦ u q i) j p) :=
  rfl

@[simp]
theorem convective2D_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    convective2D u p i = ∑ j : Fin 2, u p j * partialDeriv2D (fun q ↦ u q i) j p :=
  rfl

/-- Row-wise divergence `(∇ · T)_i(p) = ∑_j ∂T_{i,j}/∂x_j(p)` of a `2 × 2` matrix field `T`. -/
noncomputable def divTensor2D (T : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, partialDeriv2D (fun q ↦ T q i j) j p)

/-- Unfolding lemma for `divTensor2D`. -/
theorem divTensor2D_def (T : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    divTensor2D T p =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, partialDeriv2D (fun q ↦ T q i j) j p) :=
  rfl

@[simp]
theorem divTensor2D_apply (T : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    divTensor2D T p i = ∑ j : Fin 2, partialDeriv2D (fun q ↦ T q i j) j p :=
  rfl

/-- Componentwise Laplacian `(∇²u)_i(p) = ∑_j ∂/∂x_j (∂u_i/∂x_j)(p)` of a 2D vector field `u`. -/
noncomputable def laplacianVec2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦
    ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p)

/-- Unfolding lemma for `laplacianVec2D`. -/
theorem laplacianVec2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    laplacianVec2D u p =
      WithLp.toLp 2 (fun i ↦
        ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p) :=
  rfl

@[simp]
theorem laplacianVec2D_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    laplacianVec2D u p i =
      ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p :=
  rfl

/-- Pointwise solution predicate for the steady 2D incompressible non-Newtonian Navier--Stokes
equations on a domain `Ω`:
`∇ · u = 0` and `(u · ∇) u = -∇P + ∇ · [ν (∇u + (∇u)ᵀ)] + f`. -/
def SolvesNonNewtonianNavierStokes (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ p ∈ Ω,
    div2D u p = 0 ∧
      convective2D u p =
        -gradScalar2D P p + divTensor2D (fun q ↦ ν q • shearRateTensor (velGrad2D u q)) p + f p

/-- Unfolding lemma for `SolvesNonNewtonianNavierStokes`. -/
theorem solvesNonNewtonianNavierStokes_iff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SolvesNonNewtonianNavierStokes Ω ν u f P ↔
      ∀ p ∈ Ω,
        div2D u p = 0 ∧
          convective2D u p =
            -gradScalar2D P p +
              divTensor2D (fun q ↦ ν q • shearRateTensor (velGrad2D u q)) p + f p :=
  Iff.rfl

/-- Pointwise solution predicate for the corrected steady 2D incompressible Newtonian
Navier--Stokes equations on a domain `Ω`:
`∇ · u = 0` and `(u · ∇) u = -∇P + ν₀ ∇²u + f + s`. -/
def SolvesCorrectedNewtonianNavierStokes (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (ν₀ : ℝ)
    (u f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ p ∈ Ω,
    div2D u p = 0 ∧
      convective2D u p = -gradScalar2D P p + ν₀ • laplacianVec2D u p + f p + s p

/-- Unfolding lemma for `SolvesCorrectedNewtonianNavierStokes`. -/
theorem solvesCorrectedNewtonianNavierStokes_iff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (ν₀ : ℝ)
    (u f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SolvesCorrectedNewtonianNavierStokes Ω ν₀ u f s P ↔
      ∀ p ∈ Ω,
        div2D u p = 0 ∧
          convective2D u p = -gradScalar2D P p + ν₀ • laplacianVec2D u p + f p + s p :=
  Iff.rfl

/-- The exact constitutive discrepancy vector field
`s = ∇ · [ν (∇u + (∇u)ᵀ)] - ν₀ ∇²u` between the non-Newtonian viscous stress divergence and
the constant-viscosity Newtonian Laplacian term. -/
noncomputable def constitutiveDiscrepancy2D (ν : EuclideanSpace ℝ (Fin 2) → ℝ) (ν₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  divTensor2D (fun q ↦ ν q • shearRateTensor (velGrad2D u q)) p - ν₀ • laplacianVec2D u p

/-- Unfolding lemma for `constitutiveDiscrepancy2D`. -/
theorem constitutiveDiscrepancy2D_def (ν : EuclideanSpace ℝ (Fin 2) → ℝ) (ν₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    constitutiveDiscrepancy2D ν ν₀ u p =
      divTensor2D (fun q ↦ ν q • shearRateTensor (velGrad2D u q)) p - ν₀ • laplacianVec2D u p :=
  rfl

/-- Every solution of the non-Newtonian incompressible Navier--Stokes equations on `Ω` solves
the corrected Newtonian Navier--Stokes equations with source correction
`s = constitutiveDiscrepancy2D ν ν₀ u`. -/
theorem solvesCorrectedNewtonian_of_nonNewtonian {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {ν : EuclideanSpace ℝ (Fin 2) → ℝ} {ν₀ : ℝ}
    {u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : SolvesNonNewtonianNavierStokes Ω ν u f P) :
    SolvesCorrectedNewtonianNavierStokes Ω ν₀ u f (constitutiveDiscrepancy2D ν ν₀ u) P := by
  intro p hp
  rcases h p hp with ⟨hdiv, hmom⟩
  refine ⟨hdiv, ?_⟩
  rw [hmom, constitutiveDiscrepancy2D_def]
  abel

private lemma contDiff_coord2D {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) :
    ContDiff ℝ 2 (fun q ↦ u q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu

private lemma differentiableAt_partialDeriv2D_of_contDiff
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 g) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (partialDeriv2D g j) p := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) p := (h1.differentiable one_ne_zero).differentiableAt
  exact h2.clm_apply (differentiableAt_const (EuclideanSpace.single j 1))

private lemma partialDeriv2D_comm_of_contDiff
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv2D (partialDeriv2D g i) j p = partialDeriv2D (partialDeriv2D g j) i p := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (h1.differentiable one_ne_zero).differentiableAt
  have heval (k m : Fin 2) :
      partialDeriv2D (partialDeriv2D g k) m p =
        fderiv ℝ (fderiv ℝ g) p (EuclideanSpace.single m 1) (EuclideanSpace.single k 1) := by
    rw [partialDeriv2D_def]
    have hclm := fderiv_clm_apply hdiff (differentiableAt_const (EuclideanSpace.single k 1))
    change fderiv ℝ (fun q ↦ (fderiv ℝ g q) (EuclideanSpace.single k 1)) p
        (EuclideanSpace.single m 1) = _
    rw [hclm]
    simp
  rw [heval i j, heval j i]
  have hsymm : IsSymmSndFDerivAt ℝ g p :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- For a `C²` divergence-free 2D velocity field `u` and spatially uniform viscosity `ν ≡ ν₀`,
the constitutive discrepancy `∇ · [ν₀ (∇u + (∇u)ᵀ)] - ν₀ ∇²u` vanishes identically everywhere. -/
theorem constitutiveDiscrepancy2D_eq_zero_of_const_viscosity
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ q, div2D u q = 0) (ν₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    constitutiveDiscrepancy2D (fun _ ↦ ν₀) ν₀ u p = 0 := by
  ext i
  rw [constitutiveDiscrepancy2D_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    divTensor2D_apply, laplacianVec2D_apply]
  have hterm (j : Fin 2) :
      partialDeriv2D (fun q ↦ (ν₀ • shearRateTensor (velGrad2D u q)) i j) j p =
        ν₀ * partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p +
          ν₀ * partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) i p := by
    have hfun :
        (fun q ↦ (ν₀ • shearRateTensor (velGrad2D u q)) i j) =
          fun q ↦ ν₀ • (partialDeriv2D (fun r ↦ u r i) j q +
            partialDeriv2D (fun r ↦ u r j) i q) := by
      ext q
      simp [shearRateTensor_apply, velGrad2D_apply]
    rw [hfun, partialDeriv2D_def]
    have hd1 : DifferentiableAt ℝ (partialDeriv2D (fun r ↦ u r i) j) p :=
      differentiableAt_partialDeriv2D_of_contDiff (contDiff_coord2D hu i) j p
    have hd2 : DifferentiableAt ℝ (partialDeriv2D (fun r ↦ u r j) i) p :=
      differentiableAt_partialDeriv2D_of_contDiff (contDiff_coord2D hu j) i p
    have hd12 :
        DifferentiableAt ℝ
          (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q + partialDeriv2D (fun r ↦ u r j) i q) p :=
      hd1.fun_add hd2
    rw [fderiv_fun_const_smul hd12 ν₀, fderiv_fun_add hd1 hd2]
    simp only [smul_apply, add_apply, smul_eq_mul]
    rw [← partialDeriv2D_def, ← partialDeriv2D_def,
      partialDeriv2D_comm_of_contDiff (contDiff_coord2D hu j) i j p, mul_add]
  have hdiv_deriv :
      ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) i p = 0 := by
    have hsum_diff :
        ∀ j ∈ (Finset.univ : Finset (Fin 2)),
          DifferentiableAt ℝ (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) p :=
      fun j _ ↦ differentiableAt_partialDeriv2D_of_contDiff (contDiff_coord2D hu j) j p
    have hderiv_sum :
        partialDeriv2D (div2D u) i p =
          ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) i p := by
      rw [partialDeriv2D_def]
      have hdiv_eq :
          div2D u = fun q ↦ ∑ j : Fin 2, partialDeriv2D (fun r ↦ u r j) j q := by
        ext q
        exact div2D_def u q
      rw [hdiv_eq, fderiv_fun_sum hsum_diff]
      simp [partialDeriv2D_def]
    rw [← hderiv_sum]
    have hzero : div2D u = fun _ ↦ (0 : ℝ) := funext hdiv
    rw [hzero, partialDeriv2D_def, fderiv_fun_const]
    simp
  calc
    (∑ j : Fin 2, partialDeriv2D (fun q ↦ (ν₀ • shearRateTensor (velGrad2D u q)) i j) j p) -
        ν₀ * ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p
        = (∑ j : Fin 2,
            (ν₀ * partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p +
              ν₀ * partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) i p)) -
          ν₀ * ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r i) j q) j p := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ν₀ * ∑ j : Fin 2, partialDeriv2D (fun q ↦ partialDeriv2D (fun r ↦ u r j) j q) i p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
    _ = 0 := by rw [hdiv_deriv, mul_zero]

end Papers.arxiv_2603_24948
