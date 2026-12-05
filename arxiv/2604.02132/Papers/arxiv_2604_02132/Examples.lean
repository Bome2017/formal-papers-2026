module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Safe Control of Feedback-Interconnected Systems via Singular
   Perturbations", arXiv:2604.02132, https://arxiv.org/abs/2604.02132. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02132.MainTheorem

/-!
# Motivating Examples and Benchmark Instantiations

Formalization of the two motivating application architectures in Section IV
and the two-dimensional singularly perturbed benchmark system in Section V (`\eqref{eq:toy}`) of
`arXiv:2604.02132`:

1. **Robotic manipulator with actuator dynamics (Section IV-A)**:
   `diagMulCLM`, `manipulatorSlowDynamics`, `manipulatorFastDynamics`,
   `manipulatorEquilibriumCurrent`, `manipulatorEffectiveDamping`,
   `manipulatorBoundaryLyapunov`, `manipulator_isFastEquilibriumMap`,
   `manipulator_reducedDynamics_eq`, and `manipulator_isBoundaryLayerLyapunov`.
2. **Suboptimal safe control via dynamic optimization (Section IV-B)**:
   `suboptimalSlowDynamics`, `suboptimalFastDynamics`, `suboptimal_isFastEquilibriumMap`,
   `suboptimal_reducedDynamics_eq`, and `suboptimalSafeControl_safe`.
3. **Illustrative 2D singularly perturbed benchmark system (Section V, `\eqref{eq:toy}`)**:
   `toySlowDynamics`, `toyFastDynamics`, `toyEquilibrium`, `toySafeSet`, `toyBarrier`,
   `toyPolicy`, `toyBoundaryLyapunov`, `toySystem_satisfies_all_hypotheses` (unconditional joint
   non-vacuity of all hypotheses of Theorem 1), `toySystem_compositeSafeSet_forwardInvariant`, and
   `toySystem_unsafe_for_large_eps` (explicit timescale-violation counterexample).

## Main declarations

* `Papers.arxiv_2604_02132.manipulatorSlowDynamics`,
  `Papers.arxiv_2604_02132.manipulatorFastDynamics`,
  `Papers.arxiv_2604_02132.manipulatorEquilibriumCurrent`,
  `Papers.arxiv_2604_02132.manipulatorEffectiveDamping`,
  `Papers.arxiv_2604_02132.manipulator_isFastEquilibriumMap`,
  `Papers.arxiv_2604_02132.manipulator_reducedDynamics_eq`,
  `Papers.arxiv_2604_02132.manipulator_isBoundaryLayerLyapunov`
* `Papers.arxiv_2604_02132.suboptimalSlowDynamics`,
  `Papers.arxiv_2604_02132.suboptimalFastDynamics`,
  `Papers.arxiv_2604_02132.suboptimalSafeControl_safe`
* `Papers.arxiv_2604_02132.toySystem_satisfies_all_hypotheses`,
  `Papers.arxiv_2604_02132.toySystem_compositeSafeSet_forwardInvariant`,
  `Papers.arxiv_2604_02132.toySystem_unsafe_for_large_eps`

## Source correspondence

- Source file: `1st_sbm_cdc_cbf_timescale_.tex` (`arXiv:2604.02132`).
- Section IV-A, `\eqref{eq:pendulum}`–`\eqref{eq:motor_pendulum_red}` (lines 1266–1326):
  `manipulatorSlowDynamics`, `manipulatorFastDynamics`, `manipulatorEquilibriumCurrent`,
  `manipulatorEffectiveDamping`, `manipulatorBoundaryLyapunov`,
  `manipulator_isFastEquilibriumMap`, `manipulator_reducedDynamics_eq`, and
  `manipulator_isBoundaryLayerLyapunov`.
- Section IV-B, `\eqref{eq:problem}`–`\eqref{eq:plant_algo}` (lines 1354–1396):
  `suboptimalSlowDynamics`, `suboptimalFastDynamics`, `suboptimal_isFastEquilibriumMap`,
  `suboptimal_reducedDynamics_eq`, and `suboptimalSafeControl_safe`.
- Section V, `\eqref{eq:toy}` (lines 1468–1576): `toySystem_satisfies_all_hypotheses`,
  `toySystem_compositeSafeSet_forwardInvariant`, and `toySystem_unsafe_for_large_eps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02132

open Filter Function InnerProductSpace Metric ODE Set
open scoped NNReal RealInnerProductSpace Topology

/-! ## 1. Robotic Manipulator with Actuator Dynamics (Section IV-A) -/

section RoboticManipulator

/-- Diagonal scaling continuous linear operator `v ↦ (fun i ↦ d i * v i)` on
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def diagMulCLM {k : ℕ} (d : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ d i * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }

@[simp, grind =] theorem diagMulCLM_apply {k : ℕ} (d : Fin k → ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    diagMulCLM d v i = d i * v i := rfl

/-- Canonical splitting `ℝ^{2+2} ≃ ℝ^2 × ℝ^2` into joint angles `q` and velocities `ω`. -/
noncomputable def manipulatorStateEquiv :
    EuclideanSpace ℝ (Fin (2 + 2)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.finAddEquivProd

/-- Mechanical slow vector field (`\eqref{eq:pendulum}`) of the 2-DoF planar manipulator with
state `x = col(q, ω) ∈ ℝ^{2+2}`, motor currents `I ∈ ℝ^2`, inverse inertia operator `MInv q`,
diagonal friction `B`, diagonal torque constants `KI`, and Coriolis/gravity term `coriolisGrav`. -/
noncomputable def manipulatorSlowDynamics
    (MInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (coriolisGrav : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B KI : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 + 2))) (I : EuclideanSpace ℝ (Fin 2))
    (_V : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 + 2)) :=
  let q := (manipulatorStateEquiv x).1
  let ω := (manipulatorStateEquiv x).2
  manipulatorStateEquiv.symm
    (ω, MInv q (diagMulCLM KI I - diagMulCLM B ω - coriolisGrav q ω))

/-- Electrical fast vector field (`\eqref{eq:motor}`, divided by $\tilde{L}$ where
$L = \varepsilon \tilde{L}$) of the two joint motors:
`g (I, col(q, ω), V) = Ltilde⁻¹ (V - R I - Kω ω)`. -/
noncomputable def manipulatorFastDynamics (Ltilde R Kω : Fin 2 → ℝ)
    (I : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin (2 + 2)))
    (V : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ω := (manipulatorStateEquiv x).2
  diagMulCLM (fun i ↦ (Ltilde i)⁻¹) (V - diagMulCLM R I - diagMulCLM Kω ω)

/-- Fast-subsystem equilibrium current map `I_eq(col(q, ω), V) = R⁻¹ (V - Kω ω)` (line 1303). -/
noncomputable def manipulatorEquilibriumCurrent (R Kω : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 + 2))) (V : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let ω := (manipulatorStateEquiv x).2
  diagMulCLM (fun i ↦ (R i)⁻¹) (V - diagMulCLM Kω ω)

/-- Effective mechanical damping `B_f = B + K_I R⁻¹ K_ω` incorporating motor back-EMF
(line 1325). -/
noncomputable def manipulatorEffectiveDamping (B KI R Kω : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  B i + KI i * (R i)⁻¹ * Kω i

/-- Quadratic boundary-layer Lyapunov function `U(Ĩ) = (1/2) ∑ i, Ltilde i * (Ĩ i) ^ 2` for the
2-DoF actuator boundary-layer dynamics. -/
noncomputable def manipulatorBoundaryLyapunov (Ltilde : Fin 2 → ℝ)
    (Itilde : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 2, Ltilde i * (Itilde i) ^ 2

/-- For positive diagonal resistance `R`, `manipulatorEquilibriumCurrent` is a $C^1$ fast
equilibrium map for `manipulatorFastDynamics`. -/
theorem manipulator_isFastEquilibriumMap
    (Ltilde R Kω : Fin 2 → ℝ) (hR : ∀ i, 0 < R i)
    (Sx : Set (EuclideanSpace ℝ (Fin (2 + 2)))) (Uset : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFastEquilibriumMap (manipulatorFastDynamics Ltilde R Kω) Sx Uset
      (manipulatorEquilibriumCurrent R Kω) := by
  refine ⟨fun x _ u _ ↦ ?_, fun x _ u _ ↦ ?_⟩
  · let linEq : (EuclideanSpace ℝ (Fin (2 + 2)) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) :=
      (diagMulCLM (fun i ↦ (R i)⁻¹)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (2 + 2)))
          (EuclideanSpace ℝ (Fin 2))) -
          (diagMulCLM Kω).comp
            ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2))).comp
              ((manipulatorStateEquiv.toContinuousLinearMap).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (2 + 2)))
                  (EuclideanSpace ℝ (Fin 2))))))
    have heq : Function.uncurry (manipulatorEquilibriumCurrent R Kω) = linEq := by
      ext p i
      rcases p with ⟨x', u'⟩
      simp [linEq, manipulatorEquilibriumCurrent]
    rw [heq]; exact linEq.contDiff.contDiffAt
  · ext i
    simp only [manipulatorFastDynamics, manipulatorEquilibriumCurrent, PiLp.sub_apply,
      PiLp.zero_apply, diagMulCLM_apply]
    have hR' : R i * (R i)⁻¹ = 1 := mul_inv_cancel₀ (hR i).ne'
    linear_combination -(Ltilde i)⁻¹ * u.ofLp i * hR' +
      (Ltilde i)⁻¹ * (Kω i * (manipulatorStateEquiv x).2.ofLp i) * hR'

/-- Evaluating `manipulatorSlowDynamics` along `manipulatorEquilibriumCurrent` yields the exact
reduced mechanical dynamics (`\eqref{eq:motor_pendulum_red}`) with effective damping
`manipulatorEffectiveDamping B KI R Kω`. -/
theorem manipulator_reducedDynamics_eq
    (MInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (coriolisGrav : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B KI R Kω : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 + 2))) (V : EuclideanSpace ℝ (Fin 2)) :
    reducedDynamics (manipulatorSlowDynamics MInv coriolisGrav B KI)
        (manipulatorEquilibriumCurrent R Kω) x V =
      let q := (manipulatorStateEquiv x).1
      let ω := (manipulatorStateEquiv x).2
      manipulatorStateEquiv.symm
        (ω, MInv q (diagMulCLM (fun i ↦ KI i * (R i)⁻¹) V -
          diagMulCLM (manipulatorEffectiveDamping B KI R Kω) ω - coriolisGrav q ω)) := by
  rw [reducedDynamics_apply]
  dsimp only [manipulatorSlowDynamics, manipulatorEquilibriumCurrent]
  congr 3
  ext i
  simp [diagMulCLM_apply, manipulatorEffectiveDamping]
  ring

/-- For positive diagonal inductances `Ltilde` and resistances `R`, `manipulatorBoundaryLyapunov`
satisfies `IsBoundaryLayerLyapunov` uniformly in `(x, V)`. -/
theorem manipulator_isBoundaryLayerLyapunov
    (Ltilde R Kω : Fin 2 → ℝ) (hL : ∀ i, 0 < Ltilde i) (hR : ∀ i, 0 < R i)
    (Sx : Set (EuclideanSpace ℝ (Fin (2 + 2)))) (Uset : Set (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryLayerLyapunov (manipulatorFastDynamics Ltilde R Kω)
      (manipulatorEquilibriumCurrent R Kω) Sx Uset
      (manipulatorBoundaryLyapunov Ltilde)
      ((1 / 2 : ℝ) * min (Ltilde 0) (Ltilde 1))
      ((1 / 2 : ℝ) * max (Ltilde 0) (Ltilde 1))
      (min (R 0) (R 1))
      (max (Ltilde 0) (Ltilde 1)) := by
  have hLmin : 0 < min (Ltilde 0) (Ltilde 1) := lt_min (hL 0) (hL 1)
  have hLmax : 0 < max (Ltilde 0) (Ltilde 1) := lt_max_of_lt_left (hL 0)
  have hRmin : 0 < min (R 0) (R 1) := lt_min (hR 0) (hR 1)
  have hgrad : ∀ Itilde : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (manipulatorBoundaryLyapunov Ltilde)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (diagMulCLM Ltilde Itilde))
        Itilde := by
    intro Itilde
    have hsum : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, Ltilde i * (w i) ^ 2)
        (∑ i : Fin 2, (2 * Ltilde i * Itilde i) • EuclideanSpace.proj (𝕜 := ℝ) i) Itilde := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) Itilde :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w i) ^ 2)
          ((2 * Itilde i) • EuclideanSpace.proj (𝕜 := ℝ) i) Itilde := by
        simpa [pow_one] using hcoord.pow 2
      convert hsq.const_mul (Ltilde i) using 1
      ext v; simp; ring
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    convert hhalf using 1
    · ext v; simp [manipulatorBoundaryLyapunov]
    · ext v
      change ⟪diagMulCLM Ltilde Itilde, v⟫_ℝ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_two, smul_apply, add_apply,
        EuclideanSpace.proj, PiLp.proj_apply, diagMulCLM_apply, star_trivial, smul_eq_mul,
        dotProduct]
      ring
  refine ⟨fun Itilde ↦ (hgrad Itilde).differentiableAt,
    by positivity, by positivity, hRmin, hLmax, ?_, ?_, ?_⟩
  · intro Itilde
    have hnorm : ‖Itilde‖ ^ 2 = (Itilde 0) ^ 2 + (Itilde 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    dsimp only [manipulatorBoundaryLyapunov]
    rw [Fin.sum_univ_two, hnorm]
    have h0 : min (Ltilde 0) (Ltilde 1) * (Itilde 0) ^ 2 ≤ Ltilde 0 * (Itilde 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h1 : min (Ltilde 0) (Ltilde 1) * (Itilde 1) ^ 2 ≤ Ltilde 1 * (Itilde 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h0' : Ltilde 0 * (Itilde 0) ^ 2 ≤ max (Ltilde 0) (Ltilde 1) * (Itilde 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h1' : Ltilde 1 * (Itilde 1) ^ 2 ≤ max (Ltilde 0) (Ltilde 1) * (Itilde 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    constructor <;> linarith
  · intro Itilde xbar _ ubar _
    rw [inner_gradient_left, (hgrad Itilde).fderiv]
    change ⟪diagMulCLM Ltilde Itilde, _⟫_ℝ ≤ _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hnorm : ‖Itilde‖ ^ 2 = (Itilde 0) ^ 2 + (Itilde 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    have hbl0 : boundaryLayerDynamics (manipulatorFastDynamics Ltilde R Kω)
        (manipulatorEquilibriumCurrent R Kω) Itilde xbar ubar 0 =
        -(Ltilde 0)⁻¹ * R 0 * Itilde 0 := by
      have hR0 : R 0 * (R 0)⁻¹ = 1 := mul_inv_cancel₀ (hR 0).ne'
      rw [boundaryLayerDynamics_apply]
      simp [manipulatorFastDynamics, manipulatorEquilibriumCurrent]
      linear_combination
        -(Ltilde 0)⁻¹ * (ubar.ofLp 0 - Kω 0 * (manipulatorStateEquiv xbar).2.ofLp 0) * hR0
    have hbl1 : boundaryLayerDynamics (manipulatorFastDynamics Ltilde R Kω)
        (manipulatorEquilibriumCurrent R Kω) Itilde xbar ubar 1 =
        -(Ltilde 1)⁻¹ * R 1 * Itilde 1 := by
      have hR1 : R 1 * (R 1)⁻¹ = 1 := mul_inv_cancel₀ (hR 1).ne'
      rw [boundaryLayerDynamics_apply]
      simp [manipulatorFastDynamics, manipulatorEquilibriumCurrent]
      linear_combination
        -(Ltilde 1)⁻¹ * (ubar.ofLp 1 - Kω 1 * (manipulatorStateEquiv xbar).2.ofLp 1) * hR1
    simp only [diagMulCLM_apply, star_trivial, dotProduct, Fin.sum_univ_two, hbl0, hbl1]
    have hc0 : -(Ltilde 0)⁻¹ * R 0 * Itilde.ofLp 0 * (Ltilde 0 * Itilde.ofLp 0) =
        -R 0 * (Itilde.ofLp 0) ^ 2 := by
      calc -(Ltilde 0)⁻¹ * R 0 * Itilde.ofLp 0 * (Ltilde 0 * Itilde.ofLp 0)
          = -(Ltilde 0 * (Ltilde 0)⁻¹) * R 0 * (Itilde.ofLp 0) ^ 2 := by ring
        _ = -R 0 * (Itilde.ofLp 0) ^ 2 := by rw [mul_inv_cancel₀ (hL 0).ne']; ring
    have hc1 : -(Ltilde 1)⁻¹ * R 1 * Itilde.ofLp 1 * (Ltilde 1 * Itilde.ofLp 1) =
        -R 1 * (Itilde.ofLp 1) ^ 2 := by
      calc -(Ltilde 1)⁻¹ * R 1 * Itilde.ofLp 1 * (Ltilde 1 * Itilde.ofLp 1)
          = -(Ltilde 1 * (Ltilde 1)⁻¹) * R 1 * (Itilde.ofLp 1) ^ 2 := by ring
        _ = -R 1 * (Itilde.ofLp 1) ^ 2 := by rw [mul_inv_cancel₀ (hL 1).ne']; ring
    rw [hc0, hc1]
    have hr0 : min (R 0) (R 1) * (Itilde 0) ^ 2 ≤ R 0 * (Itilde 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hr1 : min (R 0) (R 1) * (Itilde 1) ^ 2 ≤ R 1 * (Itilde 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  · intro Itilde
    have hg_eq : gradient (manipulatorBoundaryLyapunov Ltilde) Itilde =
        diagMulCLM Ltilde Itilde := by
      rw [gradient, (hgrad Itilde).fderiv, LinearIsometryEquiv.symm_apply_apply]
    rw [hg_eq]
    have hsq : ‖diagMulCLM Ltilde Itilde‖ ^ 2 ≤ (max (Ltilde 0) (Ltilde 1) * ‖Itilde‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [diagMulCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
      have h0 : (Ltilde 0) ^ 2 * (Itilde 0) ^ 2 ≤
          (max (Ltilde 0) (Ltilde 1)) ^ 2 * (Itilde 0) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [hL 0, hLmax]) (le_max_left _ _)) (sq_nonneg _)
      have h1 : (Ltilde 1) ^ 2 * (Itilde 1) ^ 2 ≤
          (max (Ltilde 0) (Ltilde 1)) ^ 2 * (Itilde 1) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [hL 1, hLmax]) (le_max_right _ _)) (sq_nonneg _)
      linarith
    have hrhs_nn : 0 ≤ max (Ltilde 0) (Ltilde 1) * ‖Itilde‖ :=
      mul_nonneg hLmax.le (norm_nonneg _)
    nlinarith [norm_nonneg (diagMulCLM Ltilde Itilde)]

end RoboticManipulator

/-! ## 2. Suboptimal Safe Control Architecture (Section IV-B) -/

section SuboptimalSafeControl

variable {n p m : ℕ}

/-- Plant dynamics in the plant-algorithm interconnection (`\eqref{eq:plant}`):
`dx/dt = f_plant x (a z)`. -/
def suboptimalSlowDynamics
    (f_plant : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (_u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  f_plant x (a z)

/-- Optimization-algorithm flow in the plant-algorithm interconnection (`\eqref{eq:algo}`):
`ε dz/dt = alg z x`. -/
def suboptimalFastDynamics
    (alg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (_u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  alg z x

/-- If `zeq₀ : ℝ^n → ℝ^p` is $C^1$ on `Sx` and satisfies `alg (zeq₀ x) x = 0` on `Sx`, then
`(x, u) ↦ zeq₀ x` satisfies `IsFastEquilibriumMap` for `suboptimalFastDynamics alg`. -/
theorem suboptimal_isFastEquilibriumMap
    {alg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} (Uset : Set (EuclideanSpace ℝ (Fin m)))
    {zeq₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hzeq_cd : ∀ x ∈ Sx, ContDiffAt ℝ 1 zeq₀ x)
    (hzeq_zero : ∀ x ∈ Sx, alg (zeq₀ x) x = 0) :
    IsFastEquilibriumMap (suboptimalFastDynamics alg) Sx Uset (fun x _ ↦ zeq₀ x) :=
  ⟨fun x hx _ _ ↦ (hzeq_cd x hx).comp (x, _) contDiffAt_fst,
    fun x hx _ _ ↦ hzeq_zero x hx⟩

/-- Along `a (zeq₀ x) = uStar x`, the reduced plant dynamics match `f_plant x (uStar x)`
(Section IV-B, line 1391). -/
theorem suboptimal_reducedDynamics_eq
    (f_plant : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (zeq₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {uStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : a (zeq₀ x) = uStar x)
    (u : EuclideanSpace ℝ (Fin m)) :
    reducedDynamics (suboptimalSlowDynamics f_plant a) (fun x' _ ↦ zeq₀ x') x u =
      f_plant x (uStar x) := by
  rw [reducedDynamics_apply]
  simp [suboptimalSlowDynamics, ha]

/-- **Suboptimal Safe Control Safety Theorem (Section IV-B,
`\eqref{eq:problem}`–`\eqref{eq:plant_algo}`)**:
When a $C^1$ optimal policy `uStar` satisfies the robust CBF constraint `\eqref{eq:problem}(b)` on
`zeroSuperlevelSet h`, an optimization flow `alg` admits an equilibrium map `zeq₀` with
`a (zeq₀ x) = uStar x` on `zeroSuperlevelSet h` and uniform quadratic boundary-layer Lyapunov
function `U`, there exists `εbar > 0` such that `compositeSafeSet` is forward invariant for the
closed-loop plant-algorithm interconnection for all `ε ∈ (0, εbar)`. -/
theorem suboptimalSafeControl_safe
    {f_plant : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {alg : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin p) → ℝ}
    {zeq₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {uStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α : ℝ → ℝ} {Lf Lg Lu Lα η b₁ b₂ b₃ b₄ : ℝ}
    (hlip : IsLipschitzInterconnected (suboptimalSlowDynamics f_plant a)
      (suboptimalFastDynamics alg) Lf Lg)
    (hzeq_cd : ∀ x ∈ Sx, ContDiffAt ℝ 1 zeq₀ x)
    (hzeq_zero : ∀ x ∈ Sx, alg (zeq₀ x) x = 0)
    (ha_eq : ∀ x ∈ zeroSuperlevelSet h, a (zeq₀ x) = uStar x)
    (hh : ContDiff ℝ 1 h) (hcomp : IsCompact (zeroSuperlevelSet h))
    (hsub : zeroSuperlevelSet h ⊆ Sx) (hLu : 0 ≤ Lu)
    (hu_maps : MapsTo uStar (zeroSuperlevelSet h) Uset)
    (hu_lip : ∀ x ∈ zeroSuperlevelSet h, ∀ y ∈ zeroSuperlevelSet h,
      ‖uStar x - uStar y‖ ≤ Lu * ‖x - y‖)
    (hu_diff : DifferentiableOn ℝ uStar (zeroSuperlevelSet h))
    (hu_loc : LocallyLipschitz uStar)
    (hLα : 0 ≤ Lα) (hα : IsClassKInf α)
    (hα_lip : ∀ r₁ ∈ Ici (0 : ℝ), ∀ r₂ ∈ Ici (0 : ℝ), |α r₁ - α r₂| ≤ Lα * |r₁ - r₂|)
    (hη : 0 < η)
    (hrcbf : ∀ x ∈ zeroSuperlevelSet h, -α (h x) + η ≤ ⟪gradient h x, f_plant x (uStar x)⟫_ℝ)
    (hU : IsBoundaryLayerLyapunov (suboptimalFastDynamics alg) (fun x _ ↦ zeq₀ x)
      Sx Uset U b₁ b₂ b₃ b₄) :
    ∃ εbar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εbar →
      IsForwardInvariant
        (closedLoopInterconnectedField (suboptimalSlowDynamics f_plant a)
          (suboptimalFastDynamics alg) uStar ε)
        (compositeSafeSet h U (fun x _ ↦ zeq₀ x) uStar) := by
  have heq := suboptimal_isFastEquilibriumMap Uset hzeq_cd hzeq_zero
  have hcbf : IsReducedOrderRobustCBF (suboptimalSlowDynamics f_plant a) (fun x _ ↦ zeq₀ x)
      Sx Uset h uStar α Lu Lα η :=
    ⟨hh, hcomp, hsub, hLu, hu_maps, hu_lip, hu_diff, hLα, hα, hα_lip, hη, fun x hx ↦ by
      rw [suboptimal_reducedDynamics_eq f_plant a zeq₀ (ha_eq x hx) (uStar x)]
      exact hrcbf x hx⟩
  exact exists_eps_bar_isForwardInvariant_compositeSafeSet hlip heq hcbf hU hu_loc

end SuboptimalSafeControl

/-! ## 3. Illustrative 2D Singularly Perturbed Benchmark System (Section V) -/

section BenchmarkSystem

/-- Slow dynamics `\eqref{eq:slow_toy}`: `dx/dt = z - x` on `EuclideanSpace ℝ (Fin 1)`. -/
def toySlowDynamics (x z _u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  z - x

/-- Fast dynamics `\eqref{eq:fast_toy}`: `ε dz/dt = u + x - z` on `EuclideanSpace ℝ (Fin 1)`. -/
def toyFastDynamics (z x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  u + x - z

/-- Equilibrium map `z_eq(x, u) = u + x` of `\eqref{eq:fast_toy}` (line 1482). -/
def toyEquilibrium (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  u + x

/-- Safe set `S_x = {x ∈ ℝ^1 | β^2 - x_0^2 ≥ 0}` (line 1491). -/
def toySafeSet (β : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ β ^ 2 - (x 0) ^ 2}

/-- Reduced-order CBF `h(x) = β^2 - x_0^2` (line 1497). -/
def toyBarrier (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  β ^ 2 - (x 0) ^ 2

/-- Linear reduced-order safe feedback policy `π(x) = -(1/2) • x`. -/
noncomputable def toyPolicy (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (-(1 / 2 : ℝ)) • x

/-- Quadratic boundary-layer Lyapunov function `U(z̃) = (1/2) ‖z̃‖^2`. -/
noncomputable def toyBoundaryLyapunov (ztilde : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖ztilde‖ ^ 2

/-- **Unconditional Joint Non-Vacuity of Theorem 1 on `\eqref{eq:toy}`**:
For every `β > 0`, the 2D singularly perturbed system `\eqref{eq:toy}` simultaneously satisfies
`IsLipschitzInterconnected`, `IsFastEquilibriumMap`, `IsReducedOrderRobustCBF`,
`IsBoundaryLayerLyapunov`, `LocallyLipschitz toyPolicy`, and nonemptiness of `compositeSafeSet`.
-/
theorem toySystem_satisfies_all_hypotheses {β : ℝ} (hβ : 0 < β) :
    IsLipschitzInterconnected toySlowDynamics toyFastDynamics 2 2 ∧
      IsFastEquilibriumMap toyFastDynamics (toySafeSet β) univ toyEquilibrium ∧
      IsReducedOrderRobustCBF toySlowDynamics toyEquilibrium (toySafeSet β) univ
        (toyBarrier β) toyPolicy id (1 / 2) 1 (β ^ 2) ∧
      IsBoundaryLayerLyapunov toyFastDynamics toyEquilibrium (toySafeSet β) univ
        toyBoundaryLyapunov (1 / 2) (1 / 2) 1 1 ∧
      LocallyLipschitz toyPolicy ∧
      (0, 0) ∈ compositeSafeSet (toyBarrier β) toyBoundaryLyapunov toyEquilibrium toyPolicy := by
  have hlip : IsLipschitzInterconnected toySlowDynamics toyFastDynamics 2 2 := by
    refine ⟨by norm_num, by norm_num, fun x₁ z₁ u₁ x₂ z₂ u₂ ↦ ?_, fun z₁ x₁ u₁ z₂ x₂ u₂ ↦ ?_⟩
    · simp only [toySlowDynamics]
      have htri : ‖(z₁ - x₁) - (z₂ - x₂)‖ ≤ ‖x₁ - x₂‖ + ‖z₁ - z₂‖ := by
        have hrew : (z₁ - x₁) - (z₂ - x₂) = (z₁ - z₂) - (x₁ - x₂) := by abel
        rw [hrew]; linarith [norm_sub_le (z₁ - z₂) (x₁ - x₂)]
      set S := Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)
      have hx : ‖x₁ - x₂‖ ≤ S :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (u₁ - u₂)]))
      have hz : ‖z₁ - z₂‖ ≤ S :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂)]))
      linarith
    · simp only [toyFastDynamics]
      have htri : ‖(u₁ + x₁ - z₁) - (u₂ + x₂ - z₂)‖ ≤
          ‖z₁ - z₂‖ + ‖x₁ - x₂‖ + ‖u₁ - u₂‖ := by
        have hrew : (u₁ + x₁ - z₁) - (u₂ + x₂ - z₂) =
            (u₁ - u₂) + (x₁ - x₂) - (z₁ - z₂) := by abel
        rw [hrew]
        linarith [norm_sub_le ((u₁ - u₂) + (x₁ - x₂)) (z₁ - z₂),
          norm_add_le (u₁ - u₂) (x₁ - x₂)]
      set S := Real.sqrt (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)
      have hz : ‖z₁ - z₂‖ ≤ S := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂)]))
      have hx : ‖x₁ - x₂‖ ≤ S := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (u₁ - u₂)]))
      have hu : ‖u₁ - u₂‖ ≤ S := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (x₁ - x₂)]))
      have h2 : (‖z₁ - z₂‖ + ‖x₁ - x₂‖ + ‖u₁ - u₂‖) ^ 2 ≤ (2 * S) ^ 2 := by
        have hSsq : S ^ 2 = ‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 :=
          Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (‖z₁ - z₂‖ - ‖x₁ - x₂‖), sq_nonneg (‖z₁ - z₂‖ - ‖u₁ - u₂‖),
          sq_nonneg (‖x₁ - x₂‖ - ‖u₁ - u₂‖)]
      have hlin : ‖z₁ - z₂‖ + ‖x₁ - x₂‖ + ‖u₁ - u₂‖ ≤ 2 * S := by
        nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (x₁ - x₂), norm_nonneg (u₁ - u₂),
          Real.sqrt_nonneg (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)]
      linarith
  have heq : IsFastEquilibriumMap toyFastDynamics (toySafeSet β) univ toyEquilibrium := by
    refine ⟨fun x _ u _ ↦ ?_, fun x _ u _ ↦ by simp [toyFastDynamics, toyEquilibrium]⟩
    have hfn : Function.uncurry toyEquilibrium =
        fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2 + q.1 := rfl
    rw [hfn]; exact (contDiff_snd.add contDiff_fst).contDiffAt
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hh_cd : ContDiff ℝ 1 (toyBarrier β) :=
    contDiff_const.sub (proj0.contDiff.pow 2)
  have hh_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (toyBarrier β) ((-2 * x 0) • proj0) x := fun x ↦ by
    convert (hasFDerivAt_const (β ^ 2) x).sub (proj0.hasFDerivAt.pow 2) using 1
    · ext v; simp [toyBarrier, proj0]
    · ext v; simp [proj0]
  have hpi_clm : toyPolicy =
      (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext x i; simp [toyPolicy]
  have hcbf : IsReducedOrderRobustCBF toySlowDynamics toyEquilibrium (toySafeSet β) univ
      (toyBarrier β) toyPolicy id (1 / 2) 1 (β ^ 2) := by
    refine ⟨hh_cd, ?_, fun x hx ↦ hx, by norm_num, mapsTo_univ _ _,
      fun x _ y _ ↦ ?_, ?_, zero_le_one, isClassKInf_id,
      fun r₁ _ r₂ _ ↦ by simp, sq_pos_of_pos hβ, fun x hx ↦ ?_⟩
    · refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_zeroSuperlevelSet hh_cd.continuous) ?_
      refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := β)).subset
        fun x hx ↦ mem_closedBall_zero_iff.mpr ?_
      have h0 : 0 ≤ β ^ 2 - (x 0) ^ 2 := mem_zeroSuperlevelSet_iff.mp hx
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      have habs : |x 0| ^ 2 ≤ β ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (x 0)]
    · rw [hpi_clm]
      have hsub : ((-(1 / 2 : ℝ)) • ⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) x -
          ((-(1 / 2 : ℝ)) • ⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) y =
          (-(1 / 2 : ℝ)) • (x - y) := by
        simp [smul_sub]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      norm_num
    · rw [hpi_clm]
      exact ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ _).differentiable.differentiableOn
    · rw [inner_gradient_left, (hh_grad x).fderiv]
      simp only [smul_apply, proj0, EuclideanSpace.proj, PiLp.proj_apply,
        smul_eq_mul, reducedDynamics_apply, toySlowDynamics, toyEquilibrium, toyPolicy,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, id_eq, toyBarrier]
      ring_nf; nlinarith
  have hU : IsBoundaryLayerLyapunov toyFastDynamics toyEquilibrium (toySafeSet β) univ
      toyBoundaryLyapunov (1 / 2) (1 / 2) 1 1 := by
    have hgradU : ∀ ztilde : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt toyBoundaryLyapunov
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ztilde) ztilde := fun ztilde ↦ by
      have hnorm_eq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) = fun w ↦ (w 0) ^ 2 := by
        ext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ztilde) ztilde := by
        rw [hnorm_eq]
        convert proj0.hasFDerivAt.pow 2 using 1
        · ext v; simp [proj0]
        · ext v
          change (2 : ℝ) * ⟪ztilde, v⟫_ℝ = _
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [proj0, dotProduct]
          ring
      convert hsq.const_mul (1 / 2 : ℝ) using 1
      · ext v; simp [toyBoundaryLyapunov]
      · ext v; simp
    refine ⟨fun ztilde ↦ (hgradU ztilde).differentiableAt,
      by norm_num, by norm_num, by norm_num, by norm_num,
      fun ztilde ↦ ⟨le_rfl, le_rfl⟩, fun ztilde xbar _ ubar _ ↦ ?_, fun ztilde ↦ ?_⟩
    · rw [inner_gradient_left, (hgradU ztilde).fderiv]
      change ⟪ztilde, boundaryLayerDynamics toyFastDynamics toyEquilibrium ztilde xbar ubar⟫_ℝ ≤ _
      have hbl :
          boundaryLayerDynamics toyFastDynamics toyEquilibrium ztilde xbar ubar = -ztilde := by
        rw [boundaryLayerDynamics_apply]
        ext i; simp [toyFastDynamics, toyEquilibrium]
      rw [hbl, inner_neg_right, real_inner_self_eq_norm_sq]; ring_nf; linarith [sq_nonneg ‖ztilde‖]
    · have hg_eq : gradient toyBoundaryLyapunov ztilde = ztilde := by
        rw [gradient, (hgradU ztilde).fderiv, LinearIsometryEquiv.symm_apply_apply]
      rw [hg_eq, one_mul]
  have hpi_loc : LocallyLipschitz toyPolicy := by
    rw [hpi_clm]
    exact ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ _).lipschitzWith.locallyLipschitz
  have hmem0 :
      (0, 0) ∈ compositeSafeSet (toyBarrier β) toyBoundaryLyapunov toyEquilibrium toyPolicy := by
    rw [mem_compositeSafeSet_iff, compositeBarrier_apply]
    simp only [toyBarrier, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, toyEquilibrium, toyPolicy, smul_zero, add_zero, toyBoundaryLyapunov,
      norm_zero, mul_zero]
    positivity
  exact ⟨hlip, heq, hcbf, hU, hpi_loc, hmem0⟩

/-- **Forward Invariance of Composite Safe Set on `\eqref{eq:toy}` (Section V)**:
Direct application of Theorem 1 to `\eqref{eq:toy}` for any `β > 0`. -/
theorem toySystem_compositeSafeSet_forwardInvariant {β : ℝ} (hβ : 0 < β) :
    ∃ εbar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εbar →
      IsForwardInvariant (closedLoopInterconnectedField toySlowDynamics toyFastDynamics toyPolicy ε)
        (compositeSafeSet (toyBarrier β) toyBoundaryLyapunov toyEquilibrium toyPolicy) := by
  obtain ⟨hlip, heq, hcbf, hU, hpi_loc, _⟩ := toySystem_satisfies_all_hypotheses hβ
  exact exists_eps_bar_isForwardInvariant_compositeSafeSet hlip heq hcbf hU hpi_loc

/-- **Sharpness / Large-`ε` Constraint Violation on `\eqref{eq:toy}` (Section V, Fig. 3)**:
For `β = 1` and `ε = 4900 / 99`, an explicit closed-loop trajectory initialized inside
`compositeSafeSet` at `(x₀, z₀) = (4/5, 6/5)` violates both the composite safe set and the
original slow safe set `toySafeSet 1` at `t = 1`. -/
theorem toySystem_unsafe_for_large_eps :
    let ε : ℝ := 4900 / 99
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (4 / 5 : ℝ)
    let z₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (6 / 5 : ℝ)
    ∃ (x z : ℝ → EuclideanSpace ℝ (Fin 1)),
      (x₀, z₀) ∈ compositeSafeSet (toyBarrier 1) toyBoundaryLyapunov toyEquilibrium toyPolicy ∧
      IsClosedLoopInterconnectedSol toySlowDynamics toyFastDynamics toyPolicy ε x₀ z₀ x z ∧
      (x 1, z 1) ∉ compositeSafeSet (toyBarrier 1) toyBoundaryLyapunov toyEquilibrium toyPolicy ∧
      x 1 ∉ toySafeSet 1 := by
  intro ε x₀ z₀
  let single0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.toContinuousLinearMap
    { toFun := EuclideanSpace.single 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp }
  let xs : ℝ → ℝ := fun t ↦
    (5920 / 4901 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) -
      (9996 / 24505 : ℝ) * Real.exp (-(99 / 98 : ℝ) * t)
  let zs : ℝ → ℝ := fun t ↦
    (5920 / 4901 : ℝ) * (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) +
      (9996 / 24505 : ℝ) * (1 / 98 : ℝ) * Real.exp (-(99 / 98 : ℝ) * t)
  refine ⟨fun t ↦ single0 (xs t), fun t ↦ single0 (zs t), ?_, ?_, ?_, ?_⟩
  · rw [mem_compositeSafeSet_iff, compositeBarrier_apply, toyBarrier, toyBoundaryLyapunov,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [x₀, z₀, toyEquilibrium, toyPolicy, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  · rw [isClosedLoopInterconnectedSol_iff]
    refine ⟨?_, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · ext i; fin_cases i; simp [xs, single0, x₀]; norm_num
    · ext i; fin_cases i; simp [zs, single0, z₀]; norm_num
    · have hdx : HasDerivAt xs (zs t - xs t) t := by
        have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * s))
            (-(1 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-(1 / 100 : ℝ))).exp using 1
          · rfl
          · simp only [id_eq]; ring
        have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(99 / 98 : ℝ) * s))
            (-(99 / 98 : ℝ) * Real.exp (-(99 / 98 : ℝ) * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-(99 / 98 : ℝ))).exp using 1
          · rfl
          · simp only [id_eq]; ring
        convert (he1.const_mul (5920 / 4901 : ℝ)).sub (he2.const_mul (9996 / 24505 : ℝ)) using 1
        dsimp only [xs, zs]; ring
      exact (single0.hasFDerivAt.comp_hasDerivAt t hdx).hasDerivWithinAt.congr_deriv
        (by ext i; fin_cases i; simp [toySlowDynamics, single0])
    · have hdz : HasDerivAt zs (ε⁻¹ * ((-(1 / 2 : ℝ)) * xs t + xs t - zs t)) t := by
        have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * s))
            (-(1 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-(1 / 100 : ℝ))).exp using 1
          · rfl
          · simp only [id_eq]; ring
        have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(99 / 98 : ℝ) * s))
            (-(99 / 98 : ℝ) * Real.exp (-(99 / 98 : ℝ) * t)) t := by
          convert ((hasDerivAt_id t).const_mul (-(99 / 98 : ℝ))).exp using 1
          · rfl
          · simp only [id_eq]; ring
        convert (he1.const_mul ((5920 / 4901 : ℝ) * (99 / 100 : ℝ))).add
          (he2.const_mul ((9996 / 24505 : ℝ) * (1 / 98 : ℝ))) using 1
        dsimp only [xs, zs, ε]; ring
      exact (single0.hasFDerivAt.comp_hasDerivAt t hdz).hasDerivWithinAt.congr_deriv
        (by ext i; fin_cases i; simp [toyFastDynamics, toyPolicy, single0])
  · have hx1 : 1 < xs 1 := by
      have hexp1 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * 1) := by
        linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * 1)]
      have hexp2_pos : 0 < Real.exp ((99 / 98 : ℝ) * 1) := Real.exp_pos _
      have hexp2_inv : Real.exp (-(99 / 98 : ℝ) * 1) = (Real.exp ((99 / 98 : ℝ) * 1))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ (99 / 98 : ℝ) * 1 by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one] at hsum3
      have hexp2 : Real.exp (-(99 / 98 : ℝ) * 1) ≤ (2 / 5 : ℝ) := by
        rw [hexp2_inv, inv_le_comm₀ hexp2_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        linarith
      dsimp only [xs]; nlinarith
    intro hmem
    have hslow := fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet
      (fun _ ↦ by dsimp [toyBoundaryLyapunov]; positivity) hmem
    rw [mem_zeroSuperlevelSet_iff, toyBarrier] at hslow
    have hx1_val : (single0 (xs 1)) 0 = xs 1 := by simp [single0]
    rw [hx1_val] at hslow
    nlinarith
  · have hx1 : 1 < xs 1 := by
      have hexp1 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * 1) := by
        linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * 1)]
      have hexp2_pos : 0 < Real.exp ((99 / 98 : ℝ) * 1) := Real.exp_pos _
      have hexp2_inv : Real.exp (-(99 / 98 : ℝ) * 1) = (Real.exp ((99 / 98 : ℝ) * 1))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ (99 / 98 : ℝ) * 1 by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one] at hsum3
      have hexp2 : Real.exp (-(99 / 98 : ℝ) * 1) ≤ (2 / 5 : ℝ) := by
        rw [hexp2_inv, inv_le_comm₀ hexp2_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        linarith
      dsimp only [xs]; nlinarith
    simp only [toySafeSet, mem_ofPred_eq, not_le, single0, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_eq_same]
    nlinarith

end BenchmarkSystem

end Papers.arxiv_2604_02132
