module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.Setup
public import Papers.arxiv_2609_09449.DriftAndSetLimits

/-!
# Primal–Dual Hybrid Gradient (PDHG) for Linear Conic Programming

Operator-theoretic, variational, and perturbation analysis of the Chambolle–Pock Primal–Dual
Hybrid Gradient (PDHG) method for linear conic programming (`arXiv:2609.09449v1`), proved under
standard Lean axioms:

1. **PDHG state space, update map, and coupled dynamic metric**:
   the $L^2$ primal–dual state space `PDHGState X Y = WithLp 2 (X × Y)`, primal cone-projection
   step `pdhgXPlus`, extrapolated dual step `pdhgYPlus`, full fixed-point operator `pdhgMap`,
   and self-adjoint block metric operator `pdhgMetricOp`
   $G_\theta = \begin{bmatrix} \eta_x^{-1} \mathrm{Id}_X & \mathcal{A}^* \\
   \mathcal{A} & \eta_y^{-1} \mathrm{Id}_Y \end{bmatrix}$.
2. **Spectral positive-definiteness, $G_\theta$-firm nonexpansiveness, and $(1/2)$-averagedness**:
   step-size coupling supremum `pdhgGamma`, uniform spectral bounds
   $((1 - \gamma) \max\{\eta_x, \eta_y\}^{-1}, (1 + \gamma) \min\{\eta_x, \eta_y\}^{-1})$
   for `pdhgMetricOp`, $G_\theta$-firm nonexpansiveness `isMetricFirmlyNonexpansive_pdhgMap`,
   and $(1/2)$-averagedness `isMetricAveraged_pdhgMap`.
3. **Parameter-Lipschitz affine modulus and linear-growth necessity**:
   explicit affine state modulus `pdhgAffineModulus`, parameter perturbation bound
   `norm_pdhgMap_sub_le`, and necessity of linear growth in $\|z\|$ along `ProperCone.nonnegOrthant`
   whenever $\theta.\mathrm{op} \ne \theta'.\mathrm{op}$ (`exists_tendsto_norm_pdhgMap_sub_atTop`).
4. **Fixed-point / KKT equivalence and standing assumptions**:
   `mem_fixedPoints_pdhgMap_iff`, `fixedPoints_pdhgMap_nonempty_iff`, and full verification of
   `StandingAssumptions` on compact parameter sets with $\gamma_U < 1$ (`standingAssumptions_pdhg`).
5. **Partial superposition principles and KKT-residual bridge**:
   state-uniform residual Lipschitz continuity for fixed $\mathcal{A}$
   (`hasUniformResidualLip_pdhg`), state-constant linear residual differences for fixed
   $(\mathcal{A}, c)$ (`hasConstantResidualDiff_pdhg`), recovered dual slack `pdhgRecoveredSlack`,
   KKT residual `pdhgKKTResidual`, exact cone complementarity, and two-sided norm equivalence with
   the spatial residual (`pdhgKKTResidual_bounds`).

## Main declarations

- State space, update map, & metric operator: `PDHGState`, `pdhgXPlus`, `pdhgYPlus`, `pdhgMap`,
  `pdhgMetricOp`, `pdhgGamma`.
- Metric & averagedness properties: `isMetricOperator_pdhgMetricOp`,
  `isMetricFirmlyNonexpansive_pdhgMap`, `isMetricAveraged_pdhgMap`.
- Parameter Lipschitz & linear growth: `pdhgAffineModulus`,
  `isNonnegAffineModulus_pdhgAffineModulus`, `norm_pdhgXPlus_sub_le`, `norm_pdhgMap_sub_le`,
  `exists_tendsto_norm_pdhgMap_sub_atTop`, `not_bddAbove_norm_pdhgMap_sub_of_op_ne`.
- Fixed points & standing assumptions: `mem_fixedPoints_pdhgMap_iff`,
  `fixedPoints_pdhgMap_nonempty_iff`, `standingAssumptions_pdhg_affineModulus`,
  `standingAssumptions_pdhg`.
- Partial superposition & KKT bridge: `hasUniformResidualLip_pdhg_const`,
  `hasUniformResidualLip_pdhg`, `residualMap_pdhgMap_sub_eq`, `hasConstantResidualDiff_pdhg`,
  `pdhgRecoveredSlack`, `pdhgKKTResidual`, `pdhgXPlus_and_pdhgRecoveredSlack_spec`,
  `pdhgKKTResidual_bounds_of_op_le`, `pdhgKKTResidual_bounds`, `pdhgKKTResidual_eq_zero_iff`,
  `exists_nontrivial_pdhg_standingAssumptions_witness`.

## Source correspondence

Anchored to `sections/afterimage.tex`,
`tables/fom.tex`, and
`sections/appendix.tex`:
- `\label{tab:fom}`,
  `\label{eq:app:fom:pdhg-y-update}`: `PDHGState`, `pdhgXPlus`, `pdhgYPlus`, `pdhgMap`,
  `pdhgMetricOp`, `pdhgGamma`, `isMetricOperator_pdhgMetricOp`,
  `isMetricFirmlyNonexpansive_pdhgMap`, `isMetricAveraged_pdhgMap`,
  `standingAssumptions_pdhg_affineModulus`, `standingAssumptions_pdhg`.
- `\label{eq:app:fom:pdhg-x-param}`, `\label{eq:app:fom:pdhg-LU}` & Appendix A.1 linear-growth
  construction: `pdhgAffineModulus`, `isNonnegAffineModulus_pdhgAffineModulus`,
  `norm_pdhgXPlus_sub_le`, `norm_pdhgMap_sub_le`, `exists_tendsto_norm_pdhgMap_sub_atTop`,
  `not_bddAbove_norm_pdhgMap_sub_of_op_ne`.
- `\label{thm:asr:partial-superposition}`(ii): `hasUniformResidualLip_pdhg_const`,
  `hasUniformResidualLip_pdhg`, `residualMap_pdhgMap_sub_eq`, `hasConstantResidualDiff_pdhg`.
- `\label{lem:app:fom:fix-kkt}` (PDHG): `mem_fixedPoints_pdhgMap_iff`,
  `fixedPoints_pdhgMap_nonempty_iff`.
- `\label{lem:app:fom:kkt-bridge}`, `\label{eq:app:fom:kkt-bridge-pdhg}` (PDHG):
  `pdhgRecoveredSlack`, `pdhgKKTResidual`, `pdhgXPlus_and_pdhgRecoveredSlack_spec`,
  `pdhgKKTResidual_bounds_of_op_le`, `pdhgKKTResidual_bounds`, `pdhgKKTResidual_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_09449

/-! ### 1. PDHG State Space, Update Map, and Dynamic Metric Operator -/

/-- Primal–dual $L^2$ product state space $\mathcal{H} = \mathcal{X} \times \mathcal{Y}$ for the
Primal–Dual Hybrid Gradient (PDHG) method. -/
abbrev PDHGState (X Y : Type*) := WithLp 2 (X × Y)

namespace PDHGState

section NormHelpers

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Squared Euclidean product norm on `PDHGState X Y`:
$\|z\|^2 = \|z_x\|^2 + \|z_y\|^2$. -/
theorem norm_sq (z : PDHGState X Y) : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

/-- Primal coordinate norm bound $\|z_x\| \le \|z\|$. -/
theorem norm_fst_le (z : PDHGState X Y) : ‖z.ofLp.1‖ ≤ ‖z‖ := by
  have hsq : ‖z.ofLp.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq]; linarith [sq_nonneg ‖z.ofLp.2‖]
  nlinarith [norm_nonneg z, norm_nonneg z.ofLp.1]

/-- Dual coordinate norm bound $\|z_y\| \le \|z\|$. -/
theorem norm_snd_le (z : PDHGState X Y) : ‖z.ofLp.2‖ ≤ ‖z‖ := by
  have hsq : ‖z.ofLp.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq]; linarith [sq_nonneg ‖z.ofLp.1‖]
  nlinarith [norm_nonneg z, norm_nonneg z.ofLp.2]

/-- Subadditive coordinate norm bound $\|z\| \le \|z_x\| + \|z_y\|$. -/
theorem norm_le_add (z : PDHGState X Y) : ‖z‖ ≤ ‖z.ofLp.1‖ + ‖z.ofLp.2‖ := by
  have hnn : 0 ≤ ‖z.ofLp.1‖ + ‖z.ofLp.2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : ‖z‖ ^ 2 ≤ (‖z.ofLp.1‖ + ‖z.ofLp.2‖) ^ 2 := by
    rw [norm_sq]; nlinarith [mul_nonneg (norm_nonneg z.ofLp.1) (norm_nonneg z.ofLp.2)]
  nlinarith [norm_nonneg z]

end NormHelpers

end PDHGState

section PDHGOperators

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal cone-projection update of PDHG at state $z = (x, y)$:
$x_\theta^+(z) = \Pi_K\bigl(x - \eta_x (c - \mathcal{A}^* y)\bigr)$. -/
noncomputable def pdhgXPlus (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : X :=
  K.proj (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2))

/-- Definitional formula for `pdhgXPlus`. -/
theorem pdhgXPlus_def (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgXPlus K ηx θ z =
      K.proj (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)) := rfl

/-- Unfolding formula for `pdhgXPlus`. -/
@[simp, grind =]
theorem pdhgXPlus_apply (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgXPlus K ηx θ z =
      K.proj (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)) := rfl

/-- The updated primal iterate `pdhgXPlus K ηx θ z` always lies in the proper cone $K$. -/
theorem pdhgXPlus_mem (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : pdhgXPlus K ηx θ z ∈ K :=
  K.proj_mem _

/-- Extrapolated dual update of PDHG at state $z = (x, y)$:
$y_\theta^+(z) = y + \eta_y \bigl(b - \mathcal{A}(2 x_\theta^+(z) - x)\bigr)$. -/
noncomputable def pdhgYPlus (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : Y :=
  z.ofLp.2 + ηy • (θ.rhs - θ.op ((2 : ℝ) • pdhgXPlus K ηx θ z - z.ofLp.1))

/-- Definitional formula for `pdhgYPlus`. -/
theorem pdhgYPlus_def (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgYPlus K ηx ηy θ z =
      z.ofLp.2 + ηy • (θ.rhs - θ.op ((2 : ℝ) • pdhgXPlus K ηx θ z - z.ofLp.1)) := rfl

/-- Unfolding formula for `pdhgYPlus`. -/
@[simp, grind =]
theorem pdhgYPlus_apply (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgYPlus K ηx ηy θ z =
      z.ofLp.2 + ηy • (θ.rhs - θ.op ((2 : ℝ) • pdhgXPlus K ηx θ z - z.ofLp.1)) := rfl

/-- One-step PDHG fixed-point map $T_\theta(z) = (x_\theta^+(z), y_\theta^+(z))$ on
`PDHGState X Y`. -/
noncomputable def pdhgMap (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : PDHGState X Y :=
  WithLp.toLp 2 (pdhgXPlus K ηx θ z, pdhgYPlus K ηx ηy θ z)

/-- Definitional formula for `pdhgMap`. -/
theorem pdhgMap_def (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgMap K ηx ηy θ z = WithLp.toLp 2 (pdhgXPlus K ηx θ z, pdhgYPlus K ηx ηy θ z) := rfl

/-- Primal coordinate of `pdhgMap`. -/
@[simp, grind =]
theorem pdhgMap_fst (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    (pdhgMap K ηx ηy θ z).fst = pdhgXPlus K ηx θ z := rfl

/-- Dual coordinate of `pdhgMap`. -/
@[simp, grind =]
theorem pdhgMap_snd (K : ProperCone ℝ X) (ηx ηy : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    (pdhgMap K ηx ηy θ z).snd = pdhgYPlus K ηx ηy θ z := rfl

/-- Coupled self-adjoint block metric operator for PDHG on `PDHGState X Y`:
$G_\theta(x, y) = (\eta_x^{-1} x + \mathcal{A}^* y,\ \mathcal{A} x + \eta_y^{-1} y)$. -/
noncomputable def pdhgMetricOp (ηx ηy : ℝ) (θ : ConicLPParam X Y) :
    PDHGState X Y →L[ℝ] PDHGState X Y :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
  let M₀ : (X × Y) →L[ℝ] (X × Y) :=
    (ηx⁻¹ • ContinuousLinearMap.id ℝ X).prodMap (ηy⁻¹ • ContinuousLinearMap.id ℝ Y) +
      ContinuousLinearMap.coprod
        (ContinuousLinearMap.inr ℝ X Y ∘L θ.op)
        (ContinuousLinearMap.inl ℝ X Y ∘L ContinuousLinearMap.adjoint θ.op)
  e.symm.toContinuousLinearMap ∘L M₀ ∘L e.toContinuousLinearMap

/-- Definitional formula for `pdhgMetricOp`. -/
theorem pdhgMetricOp_def (ηx ηy : ℝ) (θ : ConicLPParam X Y) :
    pdhgMetricOp ηx ηy θ =
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
      let M₀ : (X × Y) →L[ℝ] (X × Y) :=
        (ηx⁻¹ • ContinuousLinearMap.id ℝ X).prodMap (ηy⁻¹ • ContinuousLinearMap.id ℝ Y) +
          ContinuousLinearMap.coprod
            (ContinuousLinearMap.inr ℝ X Y ∘L θ.op)
            (ContinuousLinearMap.inl ℝ X Y ∘L ContinuousLinearMap.adjoint θ.op)
      e.symm.toContinuousLinearMap ∘L M₀ ∘L e.toContinuousLinearMap := rfl

/-- Coordinatewise application formula for `pdhgMetricOp`. -/
@[simp, grind =]
theorem pdhgMetricOp_apply (ηx ηy : ℝ) (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    pdhgMetricOp ηx ηy θ z =
      WithLp.toLp 2
        (ηx⁻¹ • z.ofLp.1 + ContinuousLinearMap.adjoint θ.op z.ofLp.2,
          θ.op z.ofLp.1 + ηy⁻¹ • z.ofLp.2) := by
  rw [pdhgMetricOp_def]
  exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp [add_comm]))

end PDHGOperators

/-! ### 2. Spectral Positivity, $G_\theta$-Firm Nonexpansiveness, and $(1/2)$-Averagedness -/

section PDHGGamma

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dimensionless step-size coupling supremum
$\gamma_U = \sup_{\theta \in U} \sqrt{\eta_x \eta_y} \|\theta.\mathrm{op}\|_{\mathrm{op}}$. -/
noncomputable def pdhgGamma (ηx ηy : ℝ) (U : Set (ConicLPParam X Y)) : ℝ :=
  sSup ((fun θ : ConicLPParam X Y ↦ √(ηx * ηy) * ‖θ.op‖) '' U)

/-- Definitional equality for `pdhgGamma`. -/
theorem pdhgGamma_def (ηx ηy : ℝ) (U : Set (ConicLPParam X Y)) :
    pdhgGamma ηx ηy U = sSup ((fun θ : ConicLPParam X Y ↦ √(ηx * ηy) * ‖θ.op‖) '' U) := rfl

/-- `pdhgGamma` on the empty parameter set evaluates to $0$. -/
@[simp]
theorem pdhgGamma_empty (ηx ηy : ℝ) : pdhgGamma ηx ηy (∅ : Set (ConicLPParam X Y)) = 0 := by
  simp [pdhgGamma_def]

/-- Nonnegativity $0 \le \gamma_U$ for every parameter set $U$ (including $U = \emptyset$). -/
theorem pdhgGamma_nonneg (ηx ηy : ℝ) (U : Set (ConicLPParam X Y)) :
    0 ≤ pdhgGamma ηx ηy U :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦
    hr ▸ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

end PDHGGamma

section MetricAndAveragedness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Spectral positive-definiteness and uniform eigenvalue bounds for `pdhgMetricOp`: whenever
$\eta_x, \eta_y > 0$, $\gamma < 1$, and $\sqrt{\eta_x \eta_y} \|\theta.\mathrm{op}\| \le \gamma$,
$G_\theta$ is a self-adjoint metric operator with lower bound
$(1 - \gamma) \max\{\eta_x, \eta_y\}^{-1}$ and upper bound
$(1 + \gamma) \min\{\eta_x, \eta_y\}^{-1}$. -/
theorem isMetricOperator_pdhgMetricOp {ηx ηy γ : ℝ} {θ : ConicLPParam X Y}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hγ_lt : γ < 1)
    (hstep : √(ηx * ηy) * ‖θ.op‖ ≤ γ) :
    IsMetricOperator (pdhgMetricOp ηx ηy θ)
      ((1 - γ) * (max ηx ηy)⁻¹) ((1 + γ) * (min ηx ηy)⁻¹) := by
  have hγ_nn : 0 ≤ γ := (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans hstep
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hmax_pos : 0 < max ηx ηy := lt_max_of_lt_left hηx
  have hmin_pos : 0 < min ηx ηy := lt_min hηx hηy
  have hquad_id : ∀ z : PDHGState X Y, ⟪z, pdhgMetricOp ηx ηy θ z⟫_ℝ =
      ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + 2 * ⟪θ.op z.ofLp.1, z.ofLp.2⟫_ℝ + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
    intro z
    simp only [pdhgMetricOp_apply, WithLp.prod_inner_apply, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (θ.op z.ofLp.1) z.ofLp.2]
    ring
  have hcross : ∀ z : PDHGState X Y, |2 * ⟪θ.op z.ofLp.1, z.ofLp.2⟫_ℝ| ≤
      γ * (ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2) := by
    intro z
    let a : ℝ := ‖z.ofLp.1‖ / √ηx
    let b : ℝ := ‖z.ofLp.2‖ / √ηy
    have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hsq : a ^ 2 + b ^ 2 = ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
      dsimp only [a, b]
      rw [div_pow, div_pow, Real.sq_sqrt hηx.le, Real.sq_sqrt hηy.le]
      ring
    have hmul_ab : (√(ηx * ηy) * ‖θ.op‖) * (2 * (a * b)) =
        2 * (‖θ.op‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) := by
      dsimp only [a, b]
      rw [Real.sqrt_mul hηx.le]
      field_simp [(Real.sqrt_pos.mpr hηx).ne', (Real.sqrt_pos.mpr hηy).ne']
    have hinner_le : |⟪θ.op z.ofLp.1, z.ofLp.2⟫_ℝ| ≤ ‖θ.op‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (θ.op.le_opNorm _) (norm_nonneg _))
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, ← hsq]
    calc 2 * |⟪θ.op z.ofLp.1, z.ofLp.2⟫_ℝ|
        ≤ 2 * (‖θ.op‖ * ‖z.ofLp.1‖ * ‖z.ofLp.2‖) :=
          mul_le_mul_of_nonneg_left hinner_le (by norm_num)
      _ = (√(ηx * ηy) * ‖θ.op‖) * (2 * (a * b)) := hmul_ab.symm
      _ ≤ (√(ηx * ηy) * ‖θ.op‖) * (a ^ 2 + b ^ 2) :=
          mul_le_mul_of_nonneg_left hab (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ ≤ γ * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right hstep (by positivity)
  refine ⟨fun u v ↦ ?_, mul_pos h1γ (inv_pos.mpr hmax_pos), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, pdhgMetricOp_apply, WithLp.prod_inner_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  · have hlow : (1 - γ) * (ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2) ≤
        ⟪z, pdhgMetricOp ηx ηy θ z⟫_ℝ := by
      linarith [hquad_id z, (abs_le.mp (hcross z)).1]
    have hnorm_sum : (max ηx ηy)⁻¹ * ‖z‖ ^ 2 ≤
        ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
      rw [PDHGState.norm_sq, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (inv_anti₀ hηx (le_max_left ηx ηy)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (inv_anti₀ hηy (le_max_right ηx ηy)) (sq_nonneg _))
    calc (1 - γ) * (max ηx ηy)⁻¹ * ‖z‖ ^ 2
        = (1 - γ) * ((max ηx ηy)⁻¹ * ‖z‖ ^ 2) := by ring
      _ ≤ (1 - γ) * (ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum h1γ.le
      _ ≤ ⟪z, pdhgMetricOp ηx ηy θ z⟫_ℝ := hlow
  · have hupp : ⟪z, pdhgMetricOp ηx ηy θ z⟫_ℝ ≤
        (1 + γ) * (ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2) := by
      linarith [hquad_id z, (abs_le.mp (hcross z)).2]
    have hnorm_sum : ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2 ≤
        (min ηx ηy)⁻¹ * ‖z‖ ^ 2 := by
      rw [PDHGState.norm_sq, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos (min_le_left ηx ηy)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos (min_le_right ηx ηy)) (sq_nonneg _))
    calc ⟪z, pdhgMetricOp ηx ηy θ z⟫_ℝ
        ≤ (1 + γ) * (ηx⁻¹ * ‖z.ofLp.1‖ ^ 2 + ηy⁻¹ * ‖z.ofLp.2‖ ^ 2) := hupp
      _ ≤ (1 + γ) * ((min ηx ηy)⁻¹ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by linarith)
      _ = (1 + γ) * (min ηx ηy)⁻¹ * ‖z‖ ^ 2 := by ring

/-- **Firm nonexpansiveness of PDHG in the coupled $G_\theta$-metric**: for $\eta_x > 0$ and
$\eta_y > 0$, `pdhgMap K ηx ηy θ` is `pdhgMetricOp ηx ηy θ`-firmly nonexpansive on
`PDHGState X Y`. -/
theorem isMetricFirmlyNonexpansive_pdhgMap (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (θ : ConicLPParam X Y) :
    IsMetricFirmlyNonexpansive (pdhgMetricOp ηx ηy θ) (pdhgMap K ηx ηy θ) := by
  intro z₁ z₂
  set w₁ : X := z₁.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z₁.ofLp.2)
  set w₂ : X := z₂.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z₂.ofLp.2)
  set x₁p : X := pdhgXPlus K ηx θ z₁
  set x₂p : X := pdhgXPlus K ηx θ z₂
  set y₁p : Y := pdhgYPlus K ηx ηy θ z₁
  set y₂p : Y := pdhgYPlus K ηx ηy θ z₂
  set dx : X := z₁.ofLp.1 - z₂.ofLp.1
  set dy : Y := z₁.ofLp.2 - z₂.ofLp.2
  set dxp : X := x₁p - x₂p
  set dyp : Y := y₁p - y₂p
  have hvi₁ : ⟪w₁ - x₁p, x₂p - x₁p⟫_ℝ ≤ 0 :=
    ProperCone.inner_sub_proj_le_zero (z := w₁) (K.proj_mem w₂)
  have hvi₂ : ⟪w₂ - x₂p, x₁p - x₂p⟫_ℝ ≤ 0 :=
    ProperCone.inner_sub_proj_le_zero (z := w₂) (K.proj_mem w₁)
  rw [show x₂p - x₁p = -dxp by dsimp only [dxp]; abel, inner_neg_right] at hvi₁
  have hw_diff : (w₁ - x₁p) - (w₂ - x₂p) =
      (dx - dxp) + ηx • ContinuousLinearMap.adjoint θ.op dy := by
    dsimp only [w₁, w₂, dx, dy, dxp]
    rw [map_sub]
    module
  have hx_nonneg : 0 ≤ ⟪dxp, (dx - dxp) + ηx • ContinuousLinearMap.adjoint θ.op dy⟫_ℝ := by
    rw [← hw_diff, real_inner_comm, inner_sub_left]; linarith
  have hx_scaled : 0 ≤ ⟪dxp, ηx⁻¹ • (dx - dxp) + ContinuousLinearMap.adjoint θ.op dy⟫_ℝ := by
    have hmul := mul_nonneg (inv_nonneg.mpr hηx.le) hx_nonneg
    have hrew : ηx⁻¹ • ((dx - dxp) + ηx • ContinuousLinearMap.adjoint θ.op dy) =
        ηx⁻¹ • (dx - dxp) + ContinuousLinearMap.adjoint θ.op dy := by
      rw [smul_add, inv_smul_smul₀ hηx.ne']
    rwa [← real_inner_smul_right, hrew] at hmul
  have hy_sub : dy - dyp = ηy • θ.op ((2 : ℝ) • dxp - dx) := by
    dsimp only [dy, dyp, y₁p, y₂p, dxp, dx]
    rw [pdhgYPlus_def, pdhgYPlus_def]
    simp only [map_sub, map_smul]
    module
  have hy_block : θ.op (dx - dxp) + ηy⁻¹ • (dy - dyp) = θ.op dxp := by
    rw [hy_sub, inv_smul_smul₀ hηy.ne', ← map_add]
    congr 1; module
  have hdiff : 0 ≤ ⟪pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂,
      pdhgMetricOp ηx ηy θ ((z₁ - z₂) - (pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂))⟫_ℝ := by
    have hf₁ : (pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂).ofLp.1 = dxp := rfl
    have hf₂ : (pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂).ofLp.2 = dyp := rfl
    have hg₁ : ((z₁ - z₂) - (pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂)).ofLp.1 =
        dx - dxp := rfl
    have hg₂ : ((z₁ - z₂) - (pdhgMap K ηx ηy θ z₁ - pdhgMap K ηx ηy θ z₂)).ofLp.2 =
        dy - dyp := rfl
    rw [pdhgMetricOp_apply, WithLp.prod_inner_apply, hf₁, hf₂]
    simp only [hg₁, hg₂, hy_block]
    rw [map_sub, ← add_sub_assoc, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right θ.op dxp dyp, real_inner_comm dyp (θ.op dxp)]
    linarith
  rw [map_sub, inner_sub_right] at hdiff
  linarith

/-- **$(1/2)$-averagedness of PDHG in the coupled $G_\theta$-metric**: under $\eta_x > 0$,
$\eta_y > 0$, $\gamma < 1$, and $\sqrt{\eta_x \eta_y} \|\theta.\mathrm{op}\| \le \gamma$,
`pdhgMap K ηx ηy θ` is $(1/2)$-averaged with respect to `pdhgMetricOp ηx ηy θ`. -/
theorem isMetricAveraged_pdhgMap (K : ProperCone ℝ X) {ηx ηy γ : ℝ} {θ : ConicLPParam X Y}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (hγ_lt : γ < 1)
    (hstep : √(ηx * ηy) * ‖θ.op‖ ≤ γ) :
    IsMetricAveraged (pdhgMetricOp ηx ηy θ) (1 / 2) (pdhgMap K ηx ηy θ) :=
  (isMetricFirmlyNonexpansive_pdhgMap K hηx hηy θ).isMetricAveraged_half
    (isMetricOperator_pdhgMetricOp hηx hηy hγ_lt hstep)

end MetricAndAveragedness

/-! ### 3. Parameter-Lipschitz Affine Modulus and Linear-Growth Necessity -/

/-- Explicit nonnegative affine parameter-Lipschitz modulus for PDHG:
$L_U(r) = \bigl(\eta_x + \eta_y (1 + 2 \eta_x M_{\mathcal{A}} + 2 \eta_x M_c)\bigr) +
\bigl(\eta_x + \eta_y (3 + 4 \eta_x M_{\mathcal{A}})\bigr) r$. -/
def pdhgAffineModulus (ηx ηy M_A M_c r : ℝ) : ℝ :=
  (ηx + ηy * (1 + 2 * ηx * M_A + 2 * ηx * M_c)) + (ηx + ηy * (3 + 4 * ηx * M_A)) * r

/-- Definitional formula for `pdhgAffineModulus`. -/
theorem pdhgAffineModulus_def (ηx ηy M_A M_c r : ℝ) :
    pdhgAffineModulus ηx ηy M_A M_c r =
      (ηx + ηy * (1 + 2 * ηx * M_A + 2 * ηx * M_c)) +
        (ηx + ηy * (3 + 4 * ηx * M_A)) * r := rfl

/-- Evaluation formula for `pdhgAffineModulus`. -/
@[simp, grind =]
theorem pdhgAffineModulus_apply (ηx ηy M_A M_c r : ℝ) :
    pdhgAffineModulus ηx ηy M_A M_c r =
      (ηx + ηy * (1 + 2 * ηx * M_A + 2 * ηx * M_c)) +
        (ηx + ηy * (3 + 4 * ηx * M_A)) * r := rfl

/-- For nonnegative step sizes and parameter bounds, `pdhgAffineModulus ηx ηy M_A M_c` belongs to
$\mathrm{Aff}_+$ (`IsNonnegAffineModulus`). -/
theorem isNonnegAffineModulus_pdhgAffineModulus {ηx ηy M_A M_c : ℝ}
    (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy) (hMA : 0 ≤ M_A) (hMc : 0 ≤ M_c) :
    IsNonnegAffineModulus (pdhgAffineModulus ηx ηy M_A M_c) :=
  ⟨ηx + ηy * (1 + 2 * ηx * M_A + 2 * ηx * M_c), by positivity,
    ηx + ηy * (3 + 4 * ηx * M_A), by positivity, fun _ ↦ rfl⟩

section ParameterLipschitz

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal-block parameter perturbation bound for PDHG:
$\|x_\theta^+(z) - x_{\theta'}^+(z)\| \le \eta_x (1 + \|z\|) \|\theta - \theta'\|$. -/
theorem norm_pdhgXPlus_sub_le (K : ProperCone ℝ X) {ηx : ℝ} (hηx : 0 ≤ ηx)
    (θ θ' : ConicLPParam X Y) (z : PDHGState X Y) :
    ‖pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z‖ ≤ ηx * (1 + ‖z‖) * ‖θ - θ'‖ := by
  have hproj := K.lipschitzWith_one_proj.dist_le_mul
    (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2))
    (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2))
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
  have hdiff :
      (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)) -
        (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2)) =
      ηx • (ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2 - (θ.cost - θ'.cost)) := by
    rw [map_sub, sub_apply]
    module
  have hadj_norm : ‖ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2‖ ≤
      ‖θ - θ'‖ * ‖z‖ := by
    calc ‖ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2‖
        ≤ ‖ContinuousLinearMap.adjoint (θ.op - θ'.op)‖ * ‖z.ofLp.2‖ :=
          (ContinuousLinearMap.adjoint (θ.op - θ'.op)).le_opNorm _
      _ = ‖θ.op - θ'.op‖ * ‖z.ofLp.2‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖θ - θ'‖ * ‖z‖ :=
          mul_le_mul (ConicLPParam.op_norm_le_norm (θ - θ')) (PDHGState.norm_snd_le z)
            (norm_nonneg _) (norm_nonneg _)
  have hcost_norm : ‖θ.cost - θ'.cost‖ ≤ ‖θ - θ'‖ :=
    ConicLPParam.norm_cost_le_norm (θ - θ')
  calc ‖pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z‖
      ≤ ‖ηx • (ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2 - (θ.cost - θ'.cost))‖ := by
        simpa only [pdhgXPlus_def, hdiff] using hproj
    _ = ηx * ‖ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2 - (θ.cost - θ'.cost)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hηx]
    _ ≤ ηx * (‖ContinuousLinearMap.adjoint (θ.op - θ'.op) z.ofLp.2‖ + ‖θ.cost - θ'.cost‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hηx
    _ ≤ ηx * (‖θ - θ'‖ * ‖z‖ + ‖θ - θ'‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hadj_norm hcost_norm) hηx
    _ = ηx * (1 + ‖z‖) * ‖θ - θ'‖ := by ring

/-- Full parameter-Lipschitz estimate for PDHG with affine state modulus `pdhgAffineModulus`:
whenever $\eta_x, \eta_y \ge 0$, $\|\theta.\mathrm{op}\| \le M_{\mathcal{A}}$,
$\|\theta'.\mathrm{op}\| \le M_{\mathcal{A}}$, and $\|\theta'.\mathrm{cost}\| \le M_c$,
$\|T_\theta z - T_{\theta'} z\| \le
\mathrm{pdhgAffineModulus}(\eta_x, \eta_y, M_{\mathcal{A}}, M_c, \|z\|) \|\theta - \theta'\|$. -/
theorem norm_pdhgMap_sub_le (K : ProperCone ℝ X) {ηx ηy M_A M_c : ℝ}
    {θ θ' : ConicLPParam X Y} (hηx : 0 ≤ ηx) (hηy : 0 ≤ ηy)
    (hθ_op : ‖θ.op‖ ≤ M_A) (hθ'_op : ‖θ'.op‖ ≤ M_A) (hθ'_cost : ‖θ'.cost‖ ≤ M_c)
    (z : PDHGState X Y) :
    ‖pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z‖ ≤
      pdhgAffineModulus ηx ηy M_A M_c ‖z‖ * ‖θ - θ'‖ := by
  have hMA_nn : 0 ≤ M_A := (norm_nonneg _).trans hθ_op
  have hx_diff := norm_pdhgXPlus_sub_le K hηx θ θ' z
  have hxp'_bound : ‖pdhgXPlus K ηx θ' z‖ ≤ (1 + ηx * M_A) * ‖z‖ + ηx * M_c := by
    have hproj0 := K.lipschitzWith_one_proj.dist_le_mul
      (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2)) 0
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, K.proj_zero, sub_zero] at hproj0
    have hadj' : ‖ContinuousLinearMap.adjoint θ'.op z.ofLp.2‖ ≤ M_A * ‖z‖ := by
      calc ‖ContinuousLinearMap.adjoint θ'.op z.ofLp.2‖
          ≤ ‖ContinuousLinearMap.adjoint θ'.op‖ * ‖z.ofLp.2‖ :=
            (ContinuousLinearMap.adjoint θ'.op).le_opNorm _
        _ = ‖θ'.op‖ * ‖z.ofLp.2‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ M_A * ‖z‖ :=
            mul_le_mul hθ'_op (PDHGState.norm_snd_le z) (norm_nonneg _) hMA_nn
    calc ‖pdhgXPlus K ηx θ' z‖
        ≤ ‖z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2)‖ := hproj0
      _ ≤ ‖z.ofLp.1‖ + ‖ηx • (θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2)‖ :=
          norm_sub_le _ _
      _ = ‖z.ofLp.1‖ + ηx * ‖θ'.cost - ContinuousLinearMap.adjoint θ'.op z.ofLp.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg hηx]
      _ ≤ ‖z‖ + ηx * (‖θ'.cost‖ + ‖ContinuousLinearMap.adjoint θ'.op z.ofLp.2‖) :=
          add_le_add (PDHGState.norm_fst_le z)
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hηx)
      _ ≤ ‖z‖ + ηx * (M_c + M_A * ‖z‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hθ'_cost hadj') hηx)
      _ = (1 + ηx * M_A) * ‖z‖ + ηx * M_c := by ring
  have hextrap_bound : ‖(2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1‖ ≤
      (3 + 2 * ηx * M_A) * ‖z‖ + 2 * ηx * M_c := by
    calc ‖(2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1‖
        ≤ ‖(2 : ℝ) • pdhgXPlus K ηx θ' z‖ + ‖z.ofLp.1‖ := norm_sub_le _ _
      _ = 2 * ‖pdhgXPlus K ηx θ' z‖ + ‖z.ofLp.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      _ ≤ 2 * ((1 + ηx * M_A) * ‖z‖ + ηx * M_c) + ‖z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hxp'_bound zero_le_two) (PDHGState.norm_fst_le z)
      _ = (3 + 2 * ηx * M_A) * ‖z‖ + 2 * ηx * M_c := by ring
  have hy_id : pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z =
      ηy • ((θ.rhs - θ'.rhs) -
        ((2 : ℝ) • θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z) +
          (θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1))) := by
    simp only [pdhgYPlus_def, sub_apply, map_sub, map_smul]
    module
  have hy_diff : ‖pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z‖ ≤
      ηy * ((1 + 2 * ηx * M_A + 2 * ηx * M_c) + (3 + 4 * ηx * M_A) * ‖z‖) * ‖θ - θ'‖ := by
    have h1 : ‖(2 : ℝ) • θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z)‖ ≤
        2 * M_A * (ηx * (1 + ‖z‖) * ‖θ - θ'‖) := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      calc 2 * ‖θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z)‖
          ≤ 2 * (‖θ.op‖ * ‖pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z‖) :=
            mul_le_mul_of_nonneg_left (θ.op.le_opNorm _) zero_le_two
        _ ≤ 2 * (M_A * (ηx * (1 + ‖z‖) * ‖θ - θ'‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hθ_op hx_diff (norm_nonneg _) hMA_nn) zero_le_two
        _ = 2 * M_A * (ηx * (1 + ‖z‖) * ‖θ - θ'‖) := by ring
    have h2 : ‖(θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1)‖ ≤
        ‖θ - θ'‖ * ((3 + 2 * ηx * M_A) * ‖z‖ + 2 * ηx * M_c) := by
      calc ‖(θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1)‖
          ≤ ‖θ.op - θ'.op‖ * ‖(2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1‖ :=
            (θ.op - θ'.op).le_opNorm _
        _ ≤ ‖θ - θ'‖ * ((3 + 2 * ηx * M_A) * ‖z‖ + 2 * ηx * M_c) :=
            mul_le_mul (ConicLPParam.op_norm_le_norm (θ - θ')) hextrap_bound
              (norm_nonneg _) (norm_nonneg _)
    have hrhs : ‖θ.rhs - θ'.rhs‖ ≤ ‖θ - θ'‖ := ConicLPParam.norm_rhs_le_norm (θ - θ')
    rw [hy_id, norm_smul, Real.norm_of_nonneg hηy]
    have hinner :
        ‖(θ.rhs - θ'.rhs) -
            ((2 : ℝ) • θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z) +
              (θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1))‖ ≤
          ((1 + 2 * ηx * M_A + 2 * ηx * M_c) + (3 + 4 * ηx * M_A) * ‖z‖) * ‖θ - θ'‖ := by
      have htri1 := norm_sub_le (θ.rhs - θ'.rhs)
        ((2 : ℝ) • θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z) +
          (θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1))
      have htri2 := norm_add_le
        ((2 : ℝ) • θ.op (pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z))
        ((θ.op - θ'.op) ((2 : ℝ) • pdhgXPlus K ηx θ' z - z.ofLp.1))
      linarith
    exact (mul_le_mul_of_nonneg_left hinner hηy).trans_eq (by ring)
  calc ‖pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z‖
      ≤ ‖(pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z).ofLp.1‖ +
          ‖(pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z).ofLp.2‖ :=
        PDHGState.norm_le_add _
    _ = ‖pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z‖ +
          ‖pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z‖ := rfl
    _ ≤ ηx * (1 + ‖z‖) * ‖θ - θ'‖ +
          ηy * ((1 + 2 * ηx * M_A + 2 * ηx * M_c) + (3 + 4 * ηx * M_A) * ‖z‖) * ‖θ - θ'‖ :=
        add_le_add hx_diff hy_diff
    _ = pdhgAffineModulus ηx ηy M_A M_c ‖z‖ * ‖θ - θ'‖ := by
        rw [pdhgAffineModulus_apply]; ring

end ParameterLipschitz

section LinearGrowthNecessity

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma abs_max_zero_sub_le (p q : ℝ) : |max (p - q) 0 - max p 0| ≤ |q| := by
  rw [abs_le]
  have h1 := le_abs_self q
  have h2 := neg_le_abs q
  rcases le_total (p - q) 0 with hpq | hpq <;> rcases le_total p 0 with hp | hp
  · rw [max_eq_right hpq, max_eq_right hp]; constructor <;> linarith
  · rw [max_eq_right hpq, max_eq_left hp]; constructor <;> linarith
  · rw [max_eq_left hpq, max_eq_right hp]; constructor <;> linarith
  · rw [max_eq_left hpq, max_eq_left hp]; constructor <;> linarith

/-- **Necessity of linear state growth in the PDHG parameter modulus**: on
$X = \mathbb{R}^n$ with $K = \mathbb{R}^n_+$ (`ProperCone.nonnegOrthant (Fin n)`), whenever
$\eta_x > 0$ and $\theta.\mathrm{op} \ne \theta'.\mathrm{op}$ (in particular when
$\theta.\mathrm{rhs} = \theta'.\mathrm{rhs}$ and $\theta.\mathrm{cost} = \theta'.\mathrm{cost}$),
there exists a dual direction $y \in Y$ along which
$\|T_\theta(0, t y) - T_{\theta'}(0, t y)\| \to \infty$ as $t \to \infty$. -/
theorem exists_tendsto_norm_pdhgMap_sub_atTop {n : ℕ} {ηx : ℝ} (ηy : ℝ)
    {θ θ' : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y}
    (hηx : 0 < ηx) (hA : θ.op ≠ θ'.op) :
    ∃ y : Y, Tendsto (fun t : ℝ ↦
      ‖pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ (WithLp.toLp 2 (0, t • y)) -
        pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' (WithLp.toLp 2 (0, t • y))‖)
      atTop atTop := by
  have hadj_ne : ContinuousLinearMap.adjoint θ.op ≠ ContinuousLinearMap.adjoint θ'.op :=
    fun h ↦ hA (ContinuousLinearMap.adjoint.injective h)
  obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hadj_ne
  have hy₀_fn : (ContinuousLinearMap.adjoint θ.op y₀).ofLp ≠
      (ContinuousLinearMap.adjoint θ'.op y₀).ofLp :=
    fun h ↦ hy₀ (WithLp.ofLp_injective 2 h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy₀_fn
  have hex_pos_part : ∃ y : Y,
      max ((ContinuousLinearMap.adjoint θ.op y).ofLp i) 0 ≠
        max ((ContinuousLinearMap.adjoint θ'.op y).ofLp i) 0 := by
    by_cases hpos : max ((ContinuousLinearMap.adjoint θ.op y₀).ofLp i) 0 ≠
        max ((ContinuousLinearMap.adjoint θ'.op y₀).ofLp i) 0
    · exact ⟨y₀, hpos⟩
    · push Not at hpos
      refine ⟨-y₀, fun hneg ↦ hi ?_⟩
      simp only [map_neg, WithLp.ofLp_neg, Pi.neg_apply] at hneg
      have hdecomp : ∀ r : ℝ, r = max r 0 - max (-r) 0 := fun r ↦ by
        rcases le_total r 0 with hr | hr
        · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]; ring
        · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]; ring
      rw [hdecomp ((ContinuousLinearMap.adjoint θ.op y₀).ofLp i),
        hdecomp ((ContinuousLinearMap.adjoint θ'.op y₀).ofLp i), hpos, hneg]
  obtain ⟨y, hy⟩ := hex_pos_part
  refine ⟨y, tendsto_atTop_atTop.mpr fun R ↦ ?_⟩
  set a : ℝ := (ContinuousLinearMap.adjoint θ.op y).ofLp i
  set a' : ℝ := (ContinuousLinearMap.adjoint θ'.op y).ofLp i
  set c : ℝ := θ.cost.ofLp i
  set c' : ℝ := θ'.cost.ofLp i
  set m : ℝ := ηx * |max a 0 - max a' 0|
  have hm_pos : 0 < m := mul_pos hηx (abs_pos.mpr (sub_ne_zero.mpr hy))
  set C : ℝ := ηx * (|c| + |c'|)
  refine ⟨max 0 ((R + C) / m), fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_left _ _).trans ht
  have ht_bound : R + C ≤ t * m :=
    (div_le_iff₀ hm_pos).mp ((le_max_right _ _).trans ht)
  set zt : PDHGState (EuclideanSpace ℝ (Fin n)) Y := WithLp.toLp 2 (0, t • y)
  have hcoord : ∀ (ϑ : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y),
      (pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx ϑ zt).ofLp i =
        max (t * ηx * ((ContinuousLinearMap.adjoint ϑ.op y).ofLp i) -
          ηx * (ϑ.cost.ofLp i)) 0 := by
    intro ϑ
    rw [pdhgXPlus_def, ProperCone.nonnegOrthant_proj_apply]
    congr 1
    simp only [zt, map_smul, WithLp.ofLp_sub, WithLp.ofLp_zero, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hhom : ∀ r : ℝ, max (t * ηx * r) 0 = t * ηx * max r 0 := fun r ↦ by
    have htn : 0 ≤ t * ηx := mul_nonneg ht_nn hηx.le
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos htn hr), max_eq_right hr, mul_zero]
    · rw [max_eq_left (mul_nonneg htn hr), max_eq_left hr]
  have herr₁ : |(pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ zt).ofLp i -
      t * ηx * max a 0| ≤ ηx * |c| := by
    rw [hcoord θ, ← hhom a]
    exact (abs_max_zero_sub_le (t * ηx * a) (ηx * c)).trans_eq
      (by rw [abs_mul, abs_of_pos hηx])
  have herr₂ : |(pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ' zt).ofLp i -
      t * ηx * max a' 0| ≤ ηx * |c'| := by
    rw [hcoord θ', ← hhom a']
    exact (abs_max_zero_sub_le (t * ηx * a') (ηx * c')).trans_eq
      (by rw [abs_mul, abs_of_pos hηx])
  set u₁ : ℝ := (pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ zt).ofLp i
  set u₂ : ℝ := (pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ' zt).ofLp i
  have hmain_abs : t * m - C ≤ |u₁ - u₂| := by
    have htm : t * m = |t * ηx * max a 0 - t * ηx * max a' 0| := by
      rw [show t * ηx * max a 0 - t * ηx * max a' 0 = (t * ηx) * (max a 0 - max a' 0) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg ht_nn hηx.le)]
      dsimp only [m]; ring
    have htri : |t * ηx * max a 0 - t * ηx * max a' 0| ≤
        |u₁ - u₂| + |u₁ - t * ηx * max a 0| + |u₂ - t * ηx * max a' 0| := by
      have hsplit : t * ηx * max a 0 - t * ηx * max a' 0 =
          (u₁ - u₂) - (u₁ - t * ηx * max a 0) + (u₂ - t * ηx * max a' 0) := by ring
      calc |t * ηx * max a 0 - t * ηx * max a' 0|
          = |(u₁ - u₂) - (u₁ - t * ηx * max a 0) + (u₂ - t * ηx * max a' 0)| := by rw [hsplit]
        _ ≤ |(u₁ - u₂) - (u₁ - t * ηx * max a 0)| + |u₂ - t * ηx * max a' 0| := abs_add_le _ _
        _ ≤ |u₁ - u₂| + |u₁ - t * ηx * max a 0| + |u₂ - t * ηx * max a' 0| :=
            add_le_add_left (abs_sub _ _) _
    dsimp only [C]
    linarith
  have hpi_le : |u₁ - u₂| ≤
      ‖pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ zt -
        pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ' zt‖ := by
    simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
      PiLp.norm_apply_le
        (pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ zt -
          pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ' zt) i
  have hfst_le :
      ‖pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ zt -
        pdhgXPlus (ProperCone.nonnegOrthant (Fin n)) ηx θ' zt‖ ≤
      ‖pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ zt -
        pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' zt‖ :=
    PDHGState.norm_fst_le
      (pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ zt -
        pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' zt)
  linarith

/-- Whenever $\eta_x > 0$ and $\theta.\mathrm{op} \ne \theta'.\mathrm{op}$ on
$K = \mathbb{R}^n_+$, the state-perturbation norms
$\{\|T_\theta z - T_{\theta'} z\| \mid z \in \mathcal{H}\}$ are unbounded above (so no
state-independent Lipschitz constant exists). -/
theorem not_bddAbove_norm_pdhgMap_sub_of_op_ne {n : ℕ} {ηx : ℝ} (ηy : ℝ)
    {θ θ' : ConicLPParam (EuclideanSpace ℝ (Fin n)) Y}
    (hηx : 0 < ηx) (hA : θ.op ≠ θ'.op) :
    ¬ BddAbove (Set.range fun z : PDHGState (EuclideanSpace ℝ (Fin n)) Y ↦
      ‖pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ z -
        pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' z‖) := by
  rintro ⟨B, hB⟩
  obtain ⟨y, hy⟩ := exists_tendsto_norm_pdhgMap_sub_atTop ηy hηx hA
  obtain ⟨t, ht⟩ := tendsto_atTop_atTop.mp hy (B + 1)
  have hgt : B + 1 ≤
      ‖pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ (WithLp.toLp 2 (0, t • y)) -
        pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' (WithLp.toLp 2 (0, t • y))‖ :=
    ht t le_rfl
  have hle : ‖pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ (WithLp.toLp 2 (0, t • y)) -
      pdhgMap (ProperCone.nonnegOrthant (Fin n)) ηx ηy θ' (WithLp.toLp 2 (0, t • y))‖ ≤ B :=
    hB (Set.mem_range_self _)
  linarith

end LinearGrowthNecessity

/-! ### 4. Fixed-Point / KKT Correspondence and Verification of Standing Assumptions -/

section FixedPointsKKT

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Fixed-point / KKT characterization for PDHG**: for $\eta_x > 0$ and $\eta_y > 0$, a state
$z = (x, y)$ is a fixed point of `pdhgMap K ηx ηy θ` if and only if
$(x, y, c - \mathcal{A}^* y)$ is a KKT point of $\theta$ over $K$. -/
theorem mem_fixedPoints_pdhgMap_iff (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    z ∈ fixedPoints (pdhgMap K ηx ηy θ) ↔
      IsKKTPoint K θ (z.ofLp.1, z.ofLp.2, θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2) := by
  set x : X := z.ofLp.1
  set y : Y := z.ofLp.2
  set s : X := θ.cost - ContinuousLinearMap.adjoint θ.op y
  have hfix_iff : z ∈ fixedPoints (pdhgMap K ηx ηy θ) ↔
      pdhgXPlus K ηx θ z = x ∧ pdhgYPlus K ηx ηy θ z = y := by
    change pdhgMap K ηx ηy θ z = z ↔ _
    rw [WithLp.ext_iff 2, Prod.ext_iff]
    rfl
  rw [hfix_iff, isKKTPoint_iff]
  dsimp only
  constructor
  · rintro ⟨hxp, hyp⟩
    have hproj : x = K.proj (x - ηx • s) := hxp.symm
    rw [ProperCone.eq_proj_iff] at hproj
    obtain ⟨hxK, horth, hpol⟩ := hproj
    have hsub : (x - ηx • s) - x = -(ηx • s) := by abel
    rw [hsub, inner_neg_left, real_inner_smul_left] at horth
    have hxs : ⟪x, s⟫_ℝ = 0 := by
      rw [real_inner_comm]
      have h0 : ηx * ⟪s, x⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hηx.ne'
    rw [hsub, ProperCone.neg_mem_polar_iff_mem_innerDual] at hpol
    have hsK : s ∈ ProperCone.innerDual (K : Set X) := by
      have hsm := (ProperCone.innerDual (K : Set X)).smul_mem hpol (inv_nonneg.mpr hηx.le)
      rwa [inv_smul_smul₀ hηx.ne'] at hsm
    have hy_eq : θ.op x = θ.rhs := by
      rw [pdhgYPlus_def, hxp, show (2 : ℝ) • x - x = x by module] at hyp
      have hsmul0 : ηy • (θ.rhs - θ.op x) = 0 := by
        calc ηy • (θ.rhs - θ.op x)
            = (y + ηy • (θ.rhs - θ.op x)) - y := (add_sub_cancel_left _ _).symm
          _ = 0 := by rw [hyp, sub_self]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsmul0).resolve_left hηy.ne')).symm
    exact ⟨hy_eq, add_sub_cancel _ _, hxs, hxK, hsK⟩
  · rintro ⟨hAx, -, hxs, hxK, hsK⟩
    have hxp : pdhgXPlus K ηx θ z = x := by
      symm
      rw [pdhgXPlus_def, ProperCone.eq_proj_iff]
      have hsub : (x - ηx • s) - x = -(ηx • s) := by abel
      refine ⟨hxK, ?_, ?_⟩
      · rw [hsub, inner_neg_left, real_inner_smul_left, real_inner_comm x s, hxs, mul_zero,
          neg_zero]
      · rw [hsub, ProperCone.neg_mem_polar_iff_mem_innerDual]
        exact (ProperCone.innerDual (K : Set X)).smul_mem hsK hηx.le
    refine ⟨hxp, ?_⟩
    rw [pdhgYPlus_def, hxp, show (2 : ℝ) • x - x = x by module, hAx, sub_self, smul_zero, add_zero]

/-- **Nonempty fixed-point set equivalence for PDHG**: for $\eta_x > 0$ and $\eta_y > 0$,
`pdhgMap K ηx ηy θ` admits a fixed point if and only if $\theta \in \mathcal{D}_{\mathrm{KKT}}$. -/
theorem fixedPoints_pdhgMap_nonempty_iff (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (θ : ConicLPParam X Y) :
    (fixedPoints (pdhgMap K ηx ηy θ)).Nonempty ↔ θ ∈ kktDomain K := by
  rw [mem_kktDomain_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(z.ofLp.1, z.ofLp.2, θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2),
      (mem_fixedPoints_pdhgMap_iff K hηx hηy θ z).mp hz⟩
  · rintro ⟨⟨x, y, s⟩, hp⟩
    rw [mem_kktSet_iff] at hp
    refine ⟨WithLp.toLp 2 (x, y), ?_⟩
    rw [mem_fixedPoints_pdhgMap_iff K hηx hηy θ]
    simpa only [WithLp.ofLp_toLp, ← hp.dualSlack_eq] using hp

end FixedPointsKKT

section StandingAssumptionsPDHG

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma bddAbove_op_norm_image_of_isCompact {U : Set (ConicLPParam X Y)}
    (hU : IsCompact U) : BddAbove ((fun θ : ConicLPParam X Y ↦ ‖θ.op‖) '' U) :=
  (hU.image (continuous_norm.comp ConicLPParam.opCLM.continuous)).bddAbove

private lemma bddAbove_cost_norm_image_of_isCompact {U : Set (ConicLPParam X Y)}
    (hU : IsCompact U) : BddAbove ((fun θ : ConicLPParam X Y ↦ ‖θ.cost‖) '' U) :=
  (hU.image (continuous_norm.comp ConicLPParam.costCLM.continuous)).bddAbove

private lemma le_pdhgGamma_of_isCompact {ηx ηy : ℝ} {U : Set (ConicLPParam X Y)}
    (hU : IsCompact U) {θ : ConicLPParam X Y} (hθ : θ ∈ U) :
    √(ηx * ηy) * ‖θ.op‖ ≤ pdhgGamma ηx ηy U :=
  le_csSup
    ((hU.image ((continuous_const.mul
      (continuous_norm.comp ConicLPParam.opCLM.continuous)))).bddAbove)
    ⟨θ, hθ, rfl⟩

/-- Explicit verification of all four standing assumptions for PDHG on any compact parameter set
$U \subseteq \mathcal{D}$ (empty or nonempty) with $\eta_x, \eta_y > 0$ and $\gamma_U < 1$,
using the concrete affine modulus `pdhgAffineModulus`. -/
theorem standingAssumptions_pdhg_affineModulus (K : ProperCone ℝ X)
    {U : Set (ConicLPParam X Y)} {ηx ηy : ℝ}
    (hU : IsCompact U) (hηx : 0 < ηx) (hηy : 0 < ηy) (hγ : pdhgGamma ηx ηy U < 1) :
    StandingAssumptions K U (pdhgMap K ηx ηy) (pdhgMetricOp ηx ηy) (fun _ ↦ 1 / 2)
      ((1 - pdhgGamma ηx ηy U) * (max ηx ηy)⁻¹)
      ((1 + pdhgGamma ηx ηy U) * (min ηx ηy)⁻¹)
      (pdhgAffineModulus ηx ηy
        (sSup ((fun θ : ConicLPParam X Y ↦ ‖θ.op‖) '' U))
        (sSup ((fun θ : ConicLPParam X Y ↦ ‖θ.cost‖) '' U))) := by
  set M_A : ℝ := sSup ((fun θ : ConicLPParam X Y ↦ ‖θ.op‖) '' U)
  set M_c : ℝ := sSup ((fun θ : ConicLPParam X Y ↦ ‖θ.cost‖) '' U)
  have hMA_nn : 0 ≤ M_A := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hMc_nn : 0 ≤ M_c := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hγ_nn : 0 ≤ pdhgGamma ηx ηy U := pdhgGamma_nonneg ηx ηy U
  have h1γ_pos : 0 < 1 - pdhgGamma ηx ηy U := sub_pos.mpr hγ
  have hmin_pos : 0 < min ηx ηy := lt_min hηx hηy
  have hmax_pos : 0 < max ηx ηy := lt_max_of_lt_left hηx
  have hinv_le : (max ηx ηy)⁻¹ ≤ (min ηx ηy)⁻¹ :=
    inv_anti₀ hmin_pos ((min_le_left ηx ηy).trans (le_max_left ηx ηy))
  refine
    { fix_nonempty_iff := fun θ _ ↦ fixedPoints_pdhgMap_nonempty_iff K hηx hηy θ
      metric_averaged := fun θ hθ ↦
        isMetricAveraged_pdhgMap K hηx hηy hγ (le_pdhgGamma_of_isCompact hU hθ)
      pos_m_U := mul_pos h1γ_pos (inv_pos.mpr hmax_pos)
      le_metric_bounds := mul_le_mul (by linarith) hinv_le (inv_nonneg.mpr hmax_pos.le)
        (by linarith)
      metric_op := fun θ hθ ↦
        isMetricOperator_pdhgMetricOp hηx hηy hγ (le_pdhgGamma_of_isCompact hU hθ)
      affine_modulus :=
        isNonnegAffineModulus_pdhgAffineModulus hηx.le hηy.le hMA_nn hMc_nn
      param_lipschitz := fun θ hθ θ' hθ' z ↦
        norm_pdhgMap_sub_le K hηx.le hηy.le
          (le_csSup (bddAbove_op_norm_image_of_isCompact hU) ⟨θ, hθ, rfl⟩)
          (le_csSup (bddAbove_op_norm_image_of_isCompact hU) ⟨θ', hθ', rfl⟩)
          (le_csSup (bddAbove_cost_norm_image_of_isCompact hU) ⟨θ', hθ', rfl⟩) z }

/-- **Verification of the standing assumptions for PDHG**: on any compact parameter set
$U \subseteq \mathcal{D}$ with $\eta_x, \eta_y > 0$ and $\gamma_U < 1$, there exists an affine
modulus $L_U \in \mathrm{Aff}_+$ satisfying `StandingAssumptions` with averaging parameter
$\alpha_\theta = 1/2$ and spectral bounds
$m_U = (1 - \gamma_U) \max\{\eta_x, \eta_y\}^{-1}$,
$M_U = (1 + \gamma_U) \min\{\eta_x, \eta_y\}^{-1}$. -/
theorem standingAssumptions_pdhg (K : ProperCone ℝ X) {U : Set (ConicLPParam X Y)}
    {ηx ηy : ℝ} (hU : IsCompact U) (hηx : 0 < ηx) (hηy : 0 < ηy)
    (hγ : pdhgGamma ηx ηy U < 1) :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions K U (pdhgMap K ηx ηy) (pdhgMetricOp ηx ηy) (fun _ ↦ 1 / 2)
        ((1 - pdhgGamma ηx ηy U) * (max ηx ηy)⁻¹)
        ((1 + pdhgGamma ηx ηy U) * (min ηx ηy)⁻¹) L_U :=
  ⟨_, standingAssumptions_pdhg_affineModulus K hU hηx hηy hγ⟩

end StandingAssumptionsPDHG

/-! ### 5. Partial Superposition Principles for PDHG -/

section PartialSuperpositionPDHG

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Explicit state-uniform residual Lipschitz constant
$l_U = \eta_x + \eta_y (1 + 2 \eta_x \|\mathcal{A}\|)$ for PDHG when every parameter in $U$
shares the same constraint operator $\mathcal{A}$. -/
theorem hasUniformResidualLip_pdhg_const (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) {A : X →L[ℝ] Y} {U : Set (ConicLPParam X Y)}
    (hU : U ⊆ {θ : ConicLPParam X Y | θ.op = A}) :
    HasUniformResidualLip U (pdhgMap K ηx ηy) (ηx + ηy * (1 + 2 * ηx * ‖A‖)) := by
  refine ⟨by positivity, fun θ hθ θ' hθ' z ↦ ?_⟩
  have hA₁ : θ.op = A := hU hθ
  have hA₂ : θ'.op = A := hU hθ'
  rw [residualMap_sub_residualMap]
  set dxp : X := pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z
  have hdxp : ‖dxp‖ ≤ ηx * ‖θ - θ'‖ := by
    have hproj := K.lipschitzWith_one_proj.dist_le_mul
      (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint A z.ofLp.2))
      (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint A z.ofLp.2))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
    have hw :
        (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint A z.ofLp.2)) -
          (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint A z.ofLp.2)) =
        -(ηx • (θ.cost - θ'.cost)) := by module
    calc ‖dxp‖
        = ‖K.proj (z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint A z.ofLp.2)) -
            K.proj (z.ofLp.1 - ηx • (θ'.cost - ContinuousLinearMap.adjoint A z.ofLp.2))‖ := by
          dsimp only [dxp]; rw [pdhgXPlus_def, pdhgXPlus_def, hA₁, hA₂]
      _ ≤ ‖-(ηx • (θ.cost - θ'.cost))‖ := by rwa [hw] at hproj
      _ = ηx * ‖θ.cost - θ'.cost‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hηx.le]
      _ ≤ ηx * ‖θ - θ'‖ :=
          mul_le_mul_of_nonneg_left (ConicLPParam.norm_cost_le_norm (θ - θ')) hηx.le
  have hdyp : ‖pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z‖ ≤
      ηy * (1 + 2 * ηx * ‖A‖) * ‖θ - θ'‖ := by
    have hy_id : pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z =
        ηy • ((θ.rhs - θ'.rhs) - (2 : ℝ) • A dxp) := by
      dsimp only [dxp]
      rw [pdhgYPlus_def, pdhgYPlus_def, hA₁, hA₂]
      simp only [map_sub, map_smul]; module
    have hAdxp : ‖(2 : ℝ) • A dxp‖ ≤ 2 * ‖A‖ * (ηx * ‖θ - θ'‖) := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      calc 2 * ‖A dxp‖
          ≤ 2 * (‖A‖ * ‖dxp‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) zero_le_two
        _ ≤ 2 * (‖A‖ * (ηx * ‖θ - θ'‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdxp (norm_nonneg _)) zero_le_two
        _ = 2 * ‖A‖ * (ηx * ‖θ - θ'‖) := by ring
    rw [hy_id, norm_smul, Real.norm_of_nonneg hηy.le]
    have hinner : ‖(θ.rhs - θ'.rhs) - (2 : ℝ) • A dxp‖ ≤
        (1 + 2 * ηx * ‖A‖) * ‖θ - θ'‖ := by
      have hrhs : ‖θ.rhs - θ'.rhs‖ ≤ ‖θ - θ'‖ := ConicLPParam.norm_rhs_le_norm (θ - θ')
      calc ‖(θ.rhs - θ'.rhs) - (2 : ℝ) • A dxp‖
          ≤ ‖θ.rhs - θ'.rhs‖ + ‖(2 : ℝ) • A dxp‖ := norm_sub_le _ _
        _ ≤ ‖θ - θ'‖ + 2 * ‖A‖ * (ηx * ‖θ - θ'‖) := add_le_add hrhs hAdxp
        _ = (1 + 2 * ηx * ‖A‖) * ‖θ - θ'‖ := by ring
    exact (mul_le_mul_of_nonneg_left hinner hηy.le).trans_eq (by ring)
  calc ‖pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z‖
      ≤ ‖(pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z).ofLp.1‖ +
          ‖(pdhgMap K ηx ηy θ z - pdhgMap K ηx ηy θ' z).ofLp.2‖ :=
        PDHGState.norm_le_add _
    _ = ‖dxp‖ + ‖pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z‖ := rfl
    _ ≤ ηx * ‖θ - θ'‖ + ηy * (1 + 2 * ηx * ‖A‖) * ‖θ - θ'‖ := add_le_add hdxp hdyp
    _ = (ηx + ηy * (1 + 2 * ηx * ‖A‖)) * ‖θ - θ'‖ := by ring

/-- **First partial superposition principle for PDHG**: when $\eta_x, \eta_y > 0$ and
$U \subseteq \{\mathcal{A}\} \times Y \times X$, the PDHG residual field satisfies a state-uniform
parameter Lipschitz bound `HasUniformResidualLip`. -/
theorem hasUniformResidualLip_pdhg (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) {A : X →L[ℝ] Y} {U : Set (ConicLPParam X Y)}
    (hU : U ⊆ {θ : ConicLPParam X Y | θ.op = A}) :
    ∃ l_U : ℝ, HasUniformResidualLip U (pdhgMap K ηx ηy) l_U :=
  ⟨ηx + ηy * (1 + 2 * ηx * ‖A‖), hasUniformResidualLip_pdhg_const K hηx hηy hU⟩

/-- Exact state-independent residual difference formula for PDHG when both $\mathcal{A}$ and $c$
are shared:
$\delta_\theta(z) - \delta_{\theta'}(z) = (0, \eta_y (b - b'))$. -/
theorem residualMap_pdhgMap_sub_eq (K : ProperCone ℝ X) (ηx ηy : ℝ)
    {A : X →L[ℝ] Y} {c : X} {U : Set (ConicLPParam X Y)}
    (hU : U ⊆ {θ : ConicLPParam X Y | θ.op = A ∧ θ.cost = c})
    {θ θ' : ConicLPParam X Y} (hθ : θ ∈ U) (hθ' : θ' ∈ U) (z : PDHGState X Y) :
    residualMap (pdhgMap K ηx ηy) θ z - residualMap (pdhgMap K ηx ηy) θ' z =
      WithLp.toLp 2 (0, ηy • (θ.rhs - θ'.rhs)) := by
  obtain ⟨hA₁, hc₁⟩ := hU hθ
  obtain ⟨hA₂, hc₂⟩ := hU hθ'
  have hxp_eq : pdhgXPlus K ηx θ z = pdhgXPlus K ηx θ' z := by
    rw [pdhgXPlus_def, pdhgXPlus_def, hA₁, hc₁, hA₂, hc₂]
  rw [residualMap_sub_residualMap]
  apply (WithLp.ext_iff 2).mpr
  refine Prod.ext ?_ ?_
  · change pdhgXPlus K ηx θ z - pdhgXPlus K ηx θ' z = 0
    rw [hxp_eq, sub_self]
  · change pdhgYPlus K ηx ηy θ z - pdhgYPlus K ηx ηy θ' z = ηy • (θ.rhs - θ'.rhs)
    rw [pdhgYPlus_def, pdhgYPlus_def, hxp_eq, hA₁, hA₂]
    module

/-- **Second partial superposition principle for PDHG**: when
$U \subseteq \{\mathcal{A}\} \times Y \times \{c\}$, the PDHG residual difference is linear in
$\theta - \theta'$ and independent of the state $z$ (`HasConstantResidualDiff`). -/
theorem hasConstantResidualDiff_pdhg (K : ProperCone ℝ X) (ηx ηy : ℝ)
    {A : X →L[ℝ] Y} {c : X} {U : Set (ConicLPParam X Y)}
    (hU : U ⊆ {θ : ConicLPParam X Y | θ.op = A ∧ θ.cost = c}) :
    HasConstantResidualDiff U (pdhgMap K ηx ηy) := by
  let B : ConicLPParam X Y →L[ℝ] PDHGState X Y :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ X Y ∘L (ηy • ConicLPParam.rhsCLM)
  refine ⟨B, fun θ hθ θ' hθ' z ↦ ?_⟩
  rw [residualMap_pdhgMap_sub_eq K ηx ηy hU hθ hθ' z]
  rfl

end PartialSuperpositionPDHG

/-! ### 6. KKT-Residual Bridge and Non-Vacuity Benchmark Witness -/

section KKTBridgePDHG

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Recovered dual slack vector for PDHG from state $z = (x, y)$:
$\tilde{s} = c - \mathcal{A}^* y + \eta_x^{-1} (x_\theta^+(z) - x)$. -/
noncomputable def pdhgRecoveredSlack (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : X :=
  θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2 +
    ηx⁻¹ • (pdhgXPlus K ηx θ z - z.ofLp.1)

/-- Definitional formula for `pdhgRecoveredSlack`. -/
theorem pdhgRecoveredSlack_def (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgRecoveredSlack K ηx θ z =
      θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2 +
        ηx⁻¹ • (pdhgXPlus K ηx θ z - z.ofLp.1) := rfl

/-- Unfolding formula for `pdhgRecoveredSlack`. -/
@[simp, grind =]
theorem pdhgRecoveredSlack_apply (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgRecoveredSlack K ηx θ z =
      θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2 +
        ηx⁻¹ • (pdhgXPlus K ηx θ z - z.ofLp.1) := rfl

/-- Observable primal–dual KKT residual of PDHG at state $z = (x, y)$ via the half-updated pair
$(x_\theta^+(z), \tilde{s})$:
$r_\theta(z) = \|\mathcal{A} x_\theta^+(z) - b\|_Y +
\|\mathcal{A}^* y + \tilde{s} - c\|_X$. -/
noncomputable def pdhgKKTResidual (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : ℝ :=
  ‖θ.op (pdhgXPlus K ηx θ z) - θ.rhs‖ +
    ‖ContinuousLinearMap.adjoint θ.op z.ofLp.2 + pdhgRecoveredSlack K ηx θ z - θ.cost‖

/-- Definitional formula for `pdhgKKTResidual`. -/
theorem pdhgKKTResidual_def (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgKKTResidual K ηx θ z =
      ‖θ.op (pdhgXPlus K ηx θ z) - θ.rhs‖ +
        ‖ContinuousLinearMap.adjoint θ.op z.ofLp.2 + pdhgRecoveredSlack K ηx θ z - θ.cost‖ := rfl

/-- Unfolding formula for `pdhgKKTResidual`. -/
@[simp, grind =]
theorem pdhgKKTResidual_apply (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) :
    pdhgKKTResidual K ηx θ z =
      ‖θ.op (pdhgXPlus K ηx θ z) - θ.rhs‖ +
        ‖ContinuousLinearMap.adjoint θ.op z.ofLp.2 + pdhgRecoveredSlack K ηx θ z - θ.cost‖ := rfl

/-- Nonnegativity of `pdhgKKTResidual`. -/
theorem pdhgKKTResidual_nonneg (K : ProperCone ℝ X) (ηx : ℝ) (θ : ConicLPParam X Y)
    (z : PDHGState X Y) : 0 ≤ pdhgKKTResidual K ηx θ z :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma pdhgRecoveredSlack_eq_smul_proj_sub (K : ProperCone ℝ X) {ηx : ℝ} (hηx : ηx ≠ 0)
    (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    let w := z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)
    pdhgRecoveredSlack K ηx θ z = ηx⁻¹ • (K.proj w - w) := by
  intro w
  rw [pdhgRecoveredSlack_def, pdhgXPlus_def,
    show K.proj w - w = (K.proj w - z.ofLp.1) +
      ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2) by dsimp only [w]; abel,
    smul_add, inv_smul_smul₀ hηx, add_comm]

/-- For $\eta_x > 0$, the recovered slack `pdhgRecoveredSlack K ηx θ z` belongs to the dual cone
$K^*$. -/
theorem pdhgRecoveredSlack_mem_innerDual (K : ProperCone ℝ X) {ηx : ℝ} (hηx : 0 < ηx)
    (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    pdhgRecoveredSlack K ηx θ z ∈ ProperCone.innerDual (K : Set X) := by
  set w : X := z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)
  have hpol : w - K.proj w ∈ K.polar := K.sub_proj_mem_polar w
  have hdual : K.proj w - w ∈ ProperCone.innerDual (K : Set X) := by
    rw [← ProperCone.neg_mem_polar_iff_mem_innerDual, show -(K.proj w - w) = w - K.proj w by abel]
    exact hpol
  rw [pdhgRecoveredSlack_eq_smul_proj_sub K hηx.ne' θ z]
  exact (ProperCone.innerDual (K : Set X)).smul_mem hdual (inv_nonneg.mpr hηx.le)

/-- For $\eta_x > 0$, the half-updated primal iterate `pdhgXPlus` and recovered slack
`pdhgRecoveredSlack` are orthogonal: $\langle x_\theta^+(z), \tilde{s} \rangle = 0$. -/
theorem inner_pdhgXPlus_pdhgRecoveredSlack (K : ProperCone ℝ X) {ηx : ℝ} (hηx : 0 < ηx)
    (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    ⟪pdhgXPlus K ηx θ z, pdhgRecoveredSlack K ηx θ z⟫_ℝ = 0 := by
  set w : X := z.ofLp.1 - ηx • (θ.cost - ContinuousLinearMap.adjoint θ.op z.ofLp.2)
  rw [pdhgRecoveredSlack_eq_smul_proj_sub K hηx.ne' θ z, pdhgXPlus_def]
  change ⟪K.proj w, ηx⁻¹ • (K.proj w - w)⟫_ℝ = 0
  rw [show K.proj w - w = -(w - K.proj w) by abel, smul_neg, inner_neg_right,
    real_inner_smul_right, real_inner_comm (w - K.proj w) (K.proj w),
    K.inner_sub_proj_self w, mul_zero, neg_zero]

/-- Exact cone feasibility and complementarity of the recovered pair
$(x_\theta^+(z), \tilde{s})$ at every state $z \in \mathcal{H}$:
$x_\theta^+(z) \in K$, $\tilde{s} \in K^*$, and $\langle x_\theta^+(z), \tilde{s} \rangle = 0$. -/
theorem pdhgXPlus_and_pdhgRecoveredSlack_spec (K : ProperCone ℝ X) {ηx : ℝ} (hηx : 0 < ηx)
    (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    pdhgXPlus K ηx θ z ∈ K ∧
      pdhgRecoveredSlack K ηx θ z ∈ ProperCone.innerDual (K : Set X) ∧
      ⟪pdhgXPlus K ηx θ z, pdhgRecoveredSlack K ηx θ z⟫_ℝ = 0 :=
  ⟨pdhgXPlus_mem K ηx θ z, pdhgRecoveredSlack_mem_innerDual K hηx θ z,
    inner_pdhgXPlus_pdhgRecoveredSlack K hηx θ z⟩

/-- Pointwise two-sided KKT-residual bridge for PDHG under any operator-norm bound
$\|\theta.\mathrm{op}\| \le M_{\mathcal{A}}$:
$(\eta_x^{-1} + \eta_y^{-1} + M_{\mathcal{A}})^{-1} r_\theta(z) \le \|\delta_\theta(z)\| \le
(\eta_x + \eta_y + \eta_x \eta_y M_{\mathcal{A}}) r_\theta(z)$. -/
theorem pdhgKKTResidual_bounds_of_op_le (K : ProperCone ℝ X) {ηx ηy M_A : ℝ}
    {θ : ConicLPParam X Y} (hηx : 0 < ηx) (hηy : 0 < ηy) (hMA : ‖θ.op‖ ≤ M_A)
    (z : PDHGState X Y) :
    (ηx⁻¹ + ηy⁻¹ + M_A)⁻¹ * pdhgKKTResidual K ηx θ z ≤
        ‖residualMap (pdhgMap K ηx ηy) θ z‖ ∧
      ‖residualMap (pdhgMap K ηx ηy) θ z‖ ≤
        (ηx + ηy + ηx * ηy * M_A) * pdhgKKTResidual K ηx θ z := by
  have hMA_nn : 0 ≤ M_A := (norm_nonneg _).trans hMA
  set δ : PDHGState X Y := residualMap (pdhgMap K ηx ηy) θ z
  set δx : X := pdhgXPlus K ηx θ z - z.ofLp.1
  set δy : Y := pdhgYPlus K ηx ηy θ z - z.ofLp.2
  have hδx_eq : δ.ofLp.1 = δx := rfl
  have hδy_eq : δ.ofLp.2 = δy := rfl
  set rp : Y := θ.op (pdhgXPlus K ηx θ z) - θ.rhs
  set rd : X := ContinuousLinearMap.adjoint θ.op z.ofLp.2 + pdhgRecoveredSlack K ηx θ z - θ.cost
  have hrd_eq : rd = ηx⁻¹ • δx := by
    dsimp only [rd, δx]; rw [pdhgRecoveredSlack_def]; abel
  have hδx_rd : δx = ηx • rd := by
    rw [hrd_eq, smul_inv_smul₀ hηx.ne']
  have hδy_rel : δy = -(ηy • (rp + θ.op δx)) := by
    dsimp only [δy, rp, δx]
    rw [pdhgYPlus_def, add_sub_cancel_left,
      show (2 : ℝ) • pdhgXPlus K ηx θ z - z.ofLp.1 =
        pdhgXPlus K ηx θ z + (pdhgXPlus K ηx θ z - z.ofLp.1) by module,
      map_add]
    module
  have hrp_rel : rp = -(ηy⁻¹ • δy + θ.op δx) := by
    rw [hδy_rel, smul_neg, inv_smul_smul₀ hηy.ne']; abel
  have hrd_le : ‖rd‖ ≤ ηx⁻¹ * ‖δ‖ := by
    rw [hrd_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hηx.le)]
    exact mul_le_mul_of_nonneg_left (hδx_eq ▸ PDHGState.norm_fst_le δ) (inv_nonneg.mpr hηx.le)
  have hrp_le : ‖rp‖ ≤ (ηy⁻¹ + M_A) * ‖δ‖ := by
    rw [hrp_rel, norm_neg]
    calc ‖ηy⁻¹ • δy + θ.op δx‖
        ≤ ‖ηy⁻¹ • δy‖ + ‖θ.op δx‖ := norm_add_le _ _
      _ ≤ ηy⁻¹ * ‖δy‖ + ‖θ.op‖ * ‖δx‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hηy.le)]
          exact add_le_add le_rfl (θ.op.le_opNorm _)
      _ ≤ ηy⁻¹ * ‖δ‖ + M_A * ‖δ‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hδy_eq ▸ PDHGState.norm_snd_le δ) (inv_nonneg.mpr hηy.le))
            (mul_le_mul hMA (hδx_eq ▸ PDHGState.norm_fst_le δ) (norm_nonneg _) hMA_nn)
      _ = (ηy⁻¹ + M_A) * ‖δ‖ := by ring
  constructor
  · have hden_pos : 0 < ηx⁻¹ + ηy⁻¹ + M_A := by positivity
    rw [inv_mul_le_iff₀ hden_pos, pdhgKKTResidual_def]
    calc ‖rp‖ + ‖rd‖
        ≤ (ηy⁻¹ + M_A) * ‖δ‖ + ηx⁻¹ * ‖δ‖ := add_le_add hrp_le hrd_le
      _ = (ηx⁻¹ + ηy⁻¹ + M_A) * ‖δ‖ := by ring
  · have hδx_norm : ‖δx‖ = ηx * ‖rd‖ := by
      rw [hδx_rd, norm_smul, Real.norm_of_nonneg hηx.le]
    have hδy_norm : ‖δy‖ ≤ ηy * ‖rp‖ + ηx * ηy * M_A * ‖rd‖ := by
      rw [hδy_rel, norm_neg, norm_smul, Real.norm_of_nonneg hηy.le]
      have hAdx : ‖θ.op δx‖ ≤ M_A * (ηx * ‖rd‖) :=
        (θ.op.le_opNorm δx).trans
          (hδx_norm ▸ mul_le_mul_of_nonneg_right hMA (norm_nonneg _))
      calc ηy * ‖rp + θ.op δx‖
          ≤ ηy * (‖rp‖ + ‖θ.op δx‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hηy.le
        _ ≤ ηy * (‖rp‖ + M_A * (ηx * ‖rd‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hAdx _) hηy.le
        _ = ηy * ‖rp‖ + ηx * ηy * M_A * ‖rd‖ := by ring
    calc ‖δ‖
        ≤ ‖δ.ofLp.1‖ + ‖δ.ofLp.2‖ := PDHGState.norm_le_add δ
      _ = ‖δx‖ + ‖δy‖ := rfl
      _ ≤ ηx * ‖rd‖ + (ηy * ‖rp‖ + ηx * ηy * M_A * ‖rd‖) := by
          linarith [hδx_norm, hδy_norm]
      _ ≤ (ηx + ηy + ηx * ηy * M_A) * (‖rp‖ + ‖rd‖) := by
          nlinarith [norm_nonneg rp, norm_nonneg rd, mul_nonneg (mul_nonneg hηx.le hηy.le) hMA_nn]
      _ = (ηx + ηy + ηx * ηy * M_A) * pdhgKKTResidual K ηx θ z := rfl

/-- Zero KKT residual characterizes fixed points of `pdhgMap` whenever $\eta_x, \eta_y > 0$. -/
theorem pdhgKKTResidual_eq_zero_iff (K : ProperCone ℝ X) {ηx ηy : ℝ}
    (hηx : 0 < ηx) (hηy : 0 < ηy) (θ : ConicLPParam X Y) (z : PDHGState X Y) :
    pdhgKKTResidual K ηx θ z = 0 ↔ z ∈ fixedPoints (pdhgMap K ηx ηy θ) := by
  obtain ⟨hlow, hupp⟩ := pdhgKKTResidual_bounds_of_op_le K hηx hηy (le_refl ‖θ.op‖) z
  rw [← residualMap_eq_zero_iff_mem_fixedPoints (pdhgMap K ηx ηy) θ z]
  constructor <;> intro h
  · rw [h, mul_zero] at hupp
    exact norm_le_zero_iff.mp hupp
  · rw [h, norm_zero] at hlow
    have hpos : 0 < (ηx⁻¹ + ηy⁻¹ + ‖θ.op‖)⁻¹ := inv_pos.mpr (by positivity)
    exact le_antisymm (nonpos_of_mul_nonpos_right hlow hpos)
      (pdhgKKTResidual_nonneg K ηx θ z)

end KKTBridgePDHG

section KKTBridgeCompact

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **KKT-residual bridge for PDHG over compact parameter sets**: for compact $U$, $\theta \in U$,
$\eta_x, \eta_y > 0$, and $M_U^{\mathcal{A}} = \sup_{\theta' \in U} \|\theta'.\mathrm{op}\|$,
$(\eta_x^{-1} + \eta_y^{-1} + M_U^{\mathcal{A}})^{-1} r_\theta(z) \le \|\delta_\theta(z)\| \le
(\eta_x + \eta_y + \eta_x \eta_y M_U^{\mathcal{A}}) r_\theta(z)$ for all $z \in \mathcal{H}$. -/
theorem pdhgKKTResidual_bounds (K : ProperCone ℝ X) {U : Set (ConicLPParam X Y)}
    {θ : ConicLPParam X Y} {ηx ηy : ℝ}
    (hU : IsCompact U) (hθ : θ ∈ U) (hηx : 0 < ηx) (hηy : 0 < ηy)
    (z : PDHGState X Y) :
    let M_A := sSup ((fun θ' : ConicLPParam X Y ↦ ‖θ'.op‖) '' U)
    (ηx⁻¹ + ηy⁻¹ + M_A)⁻¹ * pdhgKKTResidual K ηx θ z ≤
        ‖residualMap (pdhgMap K ηx ηy) θ z‖ ∧
      ‖residualMap (pdhgMap K ηx ηy) θ z‖ ≤
        (ηx + ηy + ηx * ηy * M_A) * pdhgKKTResidual K ηx θ z :=
  pdhgKKTResidual_bounds_of_op_le K hηx hηy
    (le_csSup (hU.image (continuous_norm.comp ConicLPParam.opCLM.continuous)).bddAbove
      ⟨θ, hθ, rfl⟩) z

end KKTBridgeCompact

section NonVacuityWitness

/-- Two-dimensional non-vacuity benchmark witness on
$X = Y = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $K = \mathbb{R}^2_+$: there exists a
compact neighborhood $U$ with nonempty interior, solvable center $\theta_0 \in U \cap
\mathcal{D}_{\mathrm{KKT}}$ of full rank, and step sizes $\eta_x = \eta_y = 1/4$ satisfying
$\gamma_U < 1$ and all standing PDHG assumptions simultaneously. -/
theorem exists_nontrivial_pdhg_standingAssumptions_witness :
    let K := ProperCone.nonnegOrthant (Fin 2)
    ∃ (U : Set (ConicLPParam (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (θ₀ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (L_U : ℝ → ℝ),
      IsCompact U ∧
      θ₀ ∈ interior U ∧
      θ₀ ∈ kktDomain K ∧
      θ₀.op ≠ 0 ∧
      pdhgGamma (1 / 4) (1 / 4) U < 1 ∧
      StandingAssumptions K U (pdhgMap K (1 / 4) (1 / 4))
        (pdhgMetricOp (1 / 4) (1 / 4)) (fun _ ↦ 1 / 2)
        ((1 - pdhgGamma (1 / 4) (1 / 4) U) * (max (1 / 4 : ℝ) (1 / 4))⁻¹)
        ((1 + pdhgGamma (1 / 4) (1 / 4) U) * (min (1 / 4 : ℝ) (1 / 4))⁻¹) L_U := by
  dsimp only
  set K := ProperCone.nonnegOrthant (Fin 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let θ₀ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    ⟨ContinuousLinearMap.id ℝ _, x₀, y₀⟩
  let U : Set (ConicLPParam (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
    Metric.closedBall θ₀ (1 / 4)
  have hcomp : IsCompact U := isCompact_closedBall θ₀ (1 / 4)
  have hint : θ₀ ∈ interior U := by
    have hsub : Metric.ball θ₀ (1 / 4) ⊆ interior U :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact hsub (Metric.mem_ball_self (by norm_num))
  have hkkt : θ₀ ∈ kktDomain K := by
    refine ⟨(x₀, y₀, 0), rfl, ?_, inner_zero_right x₀, ?_, (ProperCone.innerDual _).zero_mem⟩
    · simp only [θ₀, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, add_zero]
    · intro i; fin_cases i <;> simp [x₀]
  have hop_ne : θ₀.op ≠ 0 := by
    intro h0
    have h1 : θ₀.op x₀ = 0 := by rw [h0]; simp
    have h2 : (θ₀.op x₀).ofLp 0 = 1 := rfl
    rw [h1] at h2; norm_num at h2
  have hγ_lt : pdhgGamma (1 / 4) (1 / 4) U < 1 := by
    have hle : pdhgGamma (1 / 4) (1 / 4) U ≤ 5 / 16 := by
      have hne : U.Nonempty := ⟨θ₀, Metric.mem_closedBall_self (by norm_num)⟩
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hdist : ‖θ - θ₀‖ ≤ 1 / 4 := by simpa [U, dist_eq_norm] using hθ
      have hop_le : ‖θ.op‖ ≤ 5 / 4 := by
        calc ‖θ.op‖ = ‖(θ - θ₀).op + θ₀.op‖ := by rw [ConicLPParam.sub_op, sub_add_cancel]
          _ ≤ ‖(θ - θ₀).op‖ + ‖θ₀.op‖ := norm_add_le _ _
          _ ≤ ‖θ - θ₀‖ + 1 := add_le_add (ConicLPParam.op_norm_le_norm (θ - θ₀))
              ContinuousLinearMap.norm_id_le
          _ ≤ 1 / 4 + 1 := by linarith
          _ = 5 / 4 := by norm_num
      have hsq : √((1 / 4 : ℝ) * (1 / 4)) = 1 / 4 := Real.sqrt_mul_self (by norm_num)
      rw [hsq]
      linarith
    linarith
  obtain ⟨L_U, hAss⟩ := standingAssumptions_pdhg K hcomp (by norm_num) (by norm_num) hγ_lt
  exact ⟨U, θ₀, L_U, hcomp, hint, hkkt, hop_ne, hγ_lt, hAss⟩

end NonVacuityWitness

end Papers.arxiv_2609_09449
