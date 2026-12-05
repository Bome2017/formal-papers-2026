module
/- Source paper attribution (adapted work):
   Adapted from Navot Israeli, Vitaly Shaferman, Oded Golan (https://arxiv.org/abs/2606.13012v1);
   copyright (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2606_13012/README.md. -/
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Navot Israeli, Vitaly Shaferman, and Oded Golan,
"Flyby Distance Pursuit for Guarding a Target with an Inferior Guard", arXiv:2606.13012 (v1),
https://arxiv.org/abs/2606.13012v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2606_13012.BZBGeometry
public import Papers.arxiv_2606_13012.FlybyDistance
public import Papers.arxiv_2606_13012.Kinematics

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Head-On Scenario Symmetry, Bang-Zero-Bang Engagement Trajectories, and Costate Sensitivity

Formalizes head-on engagement reflection symmetry and initial lateral acceleration comparison,
analytical three-segment Bang-Zero-Bang (BZB) Attacker and constant-control Guard trajectories,
Guard-minimized BZB flyby value and disappearance of the short-branch local saddle point at
$L \ge \sqrt{8}$, and Jacobian-transpose BZB costate sensitivity equations (`arXiv:2606.13012v1`).

## Main declarations

- **Symmetry & lateral acceleration**: `Dynamics.reflectX`, `Dynamics.scaledAccel_neg_reflectX`,
  `Dynamics.headOn_reflectX_symmetry`, `Dynamics.abs_lateral_scaledAccel_eq`,
  `Dynamics.constControlSpeed_constControlFlightTime`,
  `Dynamics.lateral_scaledAccel_attacker_range_three_gt_two_mul_guard_ref`.
- **Analytical BZB & Guard trajectories**: `Dynamics.bzbAttackerPosByArc`,
  `Dynamics.bzbAttackerTangentByArc`, `Dynamics.bzbThirdArcLength`, `Dynamics.bzbFinalTime`,
  `Dynamics.bzbAttackerPos`, `Dynamics.bzbAttackerVel`, `Dynamics.bzbGuardPos`,
  `Dynamics.bzbGuardVel`.
- **Guard-minimized flyby & short-branch saddle disappearance**: `Dynamics.bzbFlybyDist`,
  `Dynamics.bzbGuardMinFlyby`, `Dynamics.bzbFeasibleSet`, `Dynamics.continuousOn_bzbFlybyDist`,
  `Dynamics.exists_mem_Icc_eq_bzbGuardMinFlyby`,
  `Dynamics.bzbLongL2_mem_bzbFeasibleSet_of_mem_Icc_bzbLeftCoincidenceL1`,
  `Dynamics.not_isLocalMaxOn_bzbShortL2_of_bzbOffset_eq_one`,
  `Dynamics.not_isLocalMaxOn_bzbShortL2_of_strict_path`.
- **BZB costate sensitivity**: `Dynamics.BZBKinState`, `Dynamics.bzbKinState`,
  `Dynamics.bzb_firstOrder_variation_iff_adjoint`,
  `Dynamics.hasFDerivAt_bzb_sensitivity_iff_adjoint`,
  `Dynamics.bzb_costate_eq_symm_adjoint_iff`, `Dynamics.bzb_orthogonal_decomp_ker_adjoint`,
  `Dynamics.bzb_min_norm_solution_ker_adjoint`, `Dynamics.bzb_costate_preFlyby_iff`,
  `Dynamics.bzb_costate_postFlyby_ker_and_minNorm`, `Dynamics.bzb_costate_terminal_transversality`.

## Source correspondence

- `sec:Scenario` (lines 445–449): `Dynamics.reflectX`, `Dynamics.headOn_reflectX_symmetry`,
  `Dynamics.lateral_scaledAccel_attacker_range_three_gt_two_mul_guard_ref`.
- `sec:TypeCSolutions` & `sec:AppendixBZB` (`eq:bzb_traveled_distance`, `eq:bzb_flight_time`,
  lines 547–564, 612–690): `Dynamics.bzbAttackerPosByArc`, `Dynamics.bzbThirdArcLength`,
  `Dynamics.bzbAttackerPos`, `Dynamics.bzbGuardPos`, `Dynamics.exists_mem_Icc_eq_bzbGuardMinFlyby`,
  `Dynamics.not_isLocalMaxOn_bzbShortL2_of_bzbOffset_eq_one`.
- `sec:AppendixBZB` (`eq:costatesapprox1`–`eq:costatesapprox3`, lines 705–738):
  `Dynamics.BZBKinState`, `Dynamics.hasFDerivAt_bzb_sensitivity_iff_adjoint`,
  `Dynamics.bzb_min_norm_solution_ker_adjoint`, `Dynamics.bzb_costate_preFlyby_iff`,
  `Dynamics.bzb_costate_postFlyby_ker_and_minNorm`, `Dynamics.bzb_costate_terminal_transversality`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_13012.Dynamics

/-! ### 1. Head-On Engagement Reflection Symmetry and Lateral Acceleration -/

section ReflectionAndLateralAccel

private noncomputable def reflectXLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight (vec2 1 0) -
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight (vec2 0 1)

private theorem reflectXLinearMap_apply (z : EuclideanSpace ℝ (Fin 2)) :
    reflectXLinearMap z = vec2 (z.ofLp 0) (-z.ofLp 1) := by
  change (z.ofLp 0) • vec2 1 0 - (z.ofLp 1) • vec2 0 1 = vec2 (z.ofLp 0) (-z.ofLp 1)
  rw [smul_vec2, smul_vec2, vec2_sub, vec2_eq_iff]; constructor <;> ring

private noncomputable def reflectXLinearEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofInvolutive reflectXLinearMap fun z ↦ by
    rw [reflectXLinearMap_apply, reflectXLinearMap_apply, vec2_ofLp_zero, vec2_ofLp_one, neg_neg,
      ← eq_vec2_ofLp]

/-- Planar reflection across the $x$-axis sending $[x, y]^T \mapsto [x, -y]^T$ as a linear isometry
equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { reflectXLinearEquiv with
    norm_map' := fun z ↦ by
      change ‖reflectXLinearMap z‖ = ‖z‖
      rw [reflectXLinearMap_apply, eq_vec2_ofLp z, vec2_ofLp_zero, vec2_ofLp_one, norm_vec2,
        norm_vec2]
      congr 1; ring }

/-- Explicit coordinate formula for `reflectX`. -/
theorem reflectX_def (z : EuclideanSpace ℝ (Fin 2)) :
    reflectX z = vec2 (z.ofLp 0) (-z.ofLp 1) := by exact reflectXLinearMap_apply z

@[simp, grind =] theorem reflectX_vec2 (x y : ℝ) : reflectX (vec2 x y) = vec2 x (-y) := by
  rw [reflectX_def, vec2_ofLp_zero, vec2_ofLp_one]

@[simp, grind =] theorem reflectX_ofLp_zero (z : EuclideanSpace ℝ (Fin 2)) :
    (reflectX z).ofLp 0 = z.ofLp 0 := by rw [reflectX_def, vec2_ofLp_zero]

@[simp, grind =] theorem reflectX_ofLp_one (z : EuclideanSpace ℝ (Fin 2)) :
    (reflectX z).ofLp 1 = -z.ofLp 1 := by rw [reflectX_def, vec2_ofLp_one]

@[simp, grind =] theorem reflectX_reflectX (z : EuclideanSpace ℝ (Fin 2)) :
    reflectX (reflectX z) = z := by rw [eq_vec2_ofLp z, reflectX_vec2, reflectX_vec2, neg_neg]

@[simp, grind =] theorem reflectX_symm : reflectX.symm = reflectX := by
  ext z i; have h := reflectX.symm_apply_apply (reflectX z); rw [reflectX_reflectX] at h; rw [h]

@[simp, grind =] theorem perp2D_reflectX (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (reflectX v) = -reflectX (perp2D v) := by
  rw [eq_vec2_ofLp v, reflectX_vec2, perp2D_vec2, perp2D_vec2, reflectX_vec2, vec2_neg,
    neg_neg, neg_neg]

/-- Time derivative of `s ↦ reflectX (f s)` along any differentiable planar curve `f`. -/
theorem hasDerivAt_reflectX {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ reflectX (f s)) (reflectX f') t :=
  reflectX.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Reflection equivariance of `scaledAccel` under $(u, v) \mapsto (-u, \mathrm{reflectX}(v))$. -/
theorem scaledAccel_neg_reflectX (ζ Cd0 Cd u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    scaledAccel ζ Cd0 Cd (-u) (reflectX v) = reflectX (scaledAccel ζ Cd0 Cd u v) := by
  rw [scaledAccel_def, scaledAccel_def, reflectX.norm_map, perp2D_reflectX, totalDragCoeff_neg,
    neg_smul_neg, map_smul, map_sub, map_smul, map_smul]

@[simp, grind =] theorem smoothedSep_reflectX (δ : ℝ) (r_a r_g : EuclideanSpace ℝ (Fin 2)) :
    smoothedSep δ (reflectX r_a) (reflectX r_g) = smoothedSep δ r_a r_g := by
  rw [smoothedSep_def, smoothedSep_def, ← map_sub, reflectX.norm_map]

@[simp] theorem runningMinSep_reflectX (r_a r_g : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    runningMinSep (fun s ↦ reflectX (r_a s)) (fun s ↦ reflectX (r_g s)) t =
      runningMinSep r_a r_g t := by
  simp only [runningMinSep_def, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Reflection invariance of `initialFlybyValue` across the $x$-axis. -/
theorem initialFlybyValue_reflectX (τ δ : ℝ) (r_a0 r_g0 v_a0 v_g0 : EuclideanSpace ℝ (Fin 2)) :
    initialFlybyValue τ δ (reflectX r_a0) (reflectX r_g0) (reflectX v_a0) (reflectX v_g0) =
      initialFlybyValue τ δ r_a0 r_g0 v_a0 v_g0 := by
  rw [initialFlybyValue_def, initialFlybyValue_def, smoothedSep_reflectX, ← map_sub, ← map_sub,
    reflectX.inner_map_map]

/-- Trajectory-level head-on reflection symmetry: reflecting positions and velocities via `reflectX`
while negating controls $(u_a, u_g) \mapsto (-u_a, -u_g)$ and keeping $\mu$ unchanged preserves
head-on launch conditions, Target arrival at `0`, terminal speed norms, the scaled EOM, and the
smoothed flyby ODE. -/
theorem headOn_reflectX_symmetry
    {r_a v_a r_g v_g : ℝ → EuclideanSpace ℝ (Fin 2)} {u_a u_g μ : ℝ → ℝ}
    {S : Set ℝ} {ζ_a Cd0_a Cd_a ζ_g Cd0_g Cd_g τ δ L v_a0 v_g0 t_f : ℝ}
    (hra0 : r_a 0 = vec2 L 0) (hva0 : v_a 0 = vec2 (-v_a0) 0)
    (hrg0 : r_g 0 = 0) (hvg0 : v_g 0 = vec2 v_g0 0) (hratf : r_a t_f = 0)
    (heom : ∀ t ∈ S, HasDerivAt r_a (v_a t) t ∧
      HasDerivAt v_a (scaledAccel ζ_a Cd0_a Cd_a (u_a t) (v_a t)) t ∧
      HasDerivAt r_g (v_g t) t ∧
      HasDerivAt v_g (scaledAccel ζ_g Cd0_g Cd_g (u_g t) (v_g t)) t ∧
      HasDerivAt μ (flybyRHS τ δ (μ t) (smoothedSep δ (r_a t) (r_g t))) t) :
    let r_a' := fun t ↦ reflectX (r_a t); let v_a' := fun t ↦ reflectX (v_a t)
    let r_g' := fun t ↦ reflectX (r_g t); let v_g' := fun t ↦ reflectX (v_g t)
    r_a' 0 = vec2 L 0 ∧ v_a' 0 = vec2 (-v_a0) 0 ∧ r_g' 0 = 0 ∧ v_g' 0 = vec2 v_g0 0 ∧
      r_a' t_f = 0 ∧ ‖v_a' t_f‖ = ‖v_a t_f‖ ∧ ‖v_g' t_f‖ = ‖v_g t_f‖ ∧
      ∀ t ∈ S, HasDerivAt r_a' (v_a' t) t ∧
        HasDerivAt v_a' (scaledAccel ζ_a Cd0_a Cd_a (-u_a t) (v_a' t)) t ∧
        HasDerivAt r_g' (v_g' t) t ∧
        HasDerivAt v_g' (scaledAccel ζ_g Cd0_g Cd_g (-u_g t) (v_g' t)) t ∧
        HasDerivAt μ (flybyRHS τ δ (μ t) (smoothedSep δ (r_a' t) (r_g' t))) t := by
  intro r_a' v_a' r_g' v_g'
  refine ⟨by simp [r_a', hra0], by simp [v_a', hva0], by simp [r_g', hrg0], by simp [v_g', hvg0],
    by simp [r_a', hratf], reflectX.norm_map _, reflectX.norm_map _, fun t ht ↦ ?_⟩
  obtain ⟨hra, hva, hrg, hvg, hμ⟩ := heom t ht
  refine ⟨hasDerivAt_reflectX hra, ?_, hasDerivAt_reflectX hrg, ?_, ?_⟩
  · rw [scaledAccel_neg_reflectX]; exact hasDerivAt_reflectX hva
  · rw [scaledAccel_neg_reflectX]; exact hasDerivAt_reflectX hvg
  · simpa [r_a', r_g', smoothedSep_reflectX] using hμ

/-- Projection of `scaledAccel` onto `perp2D v`, isolating $\zeta u \|v\|^3$. -/
theorem inner_scaledAccel_perp2D (ζ Cd0 Cd u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (scaledAccel ζ Cd0 Cd u v) (perp2D v) = ζ * u * ‖v‖ ^ 3 := by
  rw [inner_scaledAccel_left, inner_perp2D_perp2D, real_inner_self_eq_norm_sq, inner_self_perp2D]
  ring

/-- Under maximal turning control $|u| = 1$ and $v \ne 0$ with $\zeta \ge 0$, the lateral
acceleration magnitude $|a \cdot v_\perp| / \|v\|$ equals $\zeta \|v\|^2$. -/
theorem abs_lateral_scaledAccel_eq {ζ : ℝ} (hζ : 0 ≤ ζ) (Cd0 Cd : ℝ) {u : ℝ} (hu : |u| = 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    |inner ℝ (scaledAccel ζ Cd0 Cd u v) (perp2D v)| / ‖v‖ = ζ * ‖v‖ ^ 2 := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [inner_scaledAccel_perp2D, abs_mul, abs_mul, abs_of_nonneg hζ, hu, mul_one,
    abs_of_pos (pow_pos hnorm_pos 3)]
  field_simp [hnorm_pos.ne']

/-- Closed-form speed as a function of traveled arc length $l$: evaluating `constControlSpeed` at
`constControlFlightTime` yields $v_0 \exp(-\zeta C_d (l - l_0))$. -/
theorem constControlSpeed_constControlFlightTime {ζ C_d v₀ : ℝ}
    (hζ : ζ ≠ 0) (hCd : C_d ≠ 0) (hv₀ : v₀ ≠ 0) (l₀ t₀ l : ℝ) :
    constControlSpeed ζ C_d v₀ t₀ (constControlFlightTime ζ C_d v₀ l₀ t₀ l) =
      v₀ * Real.exp (-ζ * C_d * (l - l₀)) := by
  rw [constControlSpeed_def, constControlFlightTime_def, add_sub_cancel_left]
  have hden : ζ * C_d * ((1 / (ζ * C_d * v₀)) * (Real.exp (ζ * C_d * (l - l₀)) - 1)) + v₀⁻¹ =
      Real.exp (ζ * C_d * (l - l₀)) / v₀ := by field_simp [hζ, hCd, hv₀]; ring
  rw [hden, inv_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

/-- At unit launch speed $\|v_a(0)\| = 1$ ($\zeta_a = 1$), the Attacker's maximal lateral
acceleration $1$ exceeds twice the Guard's $2 \cdot (2 \cdot (2 / 5)^2) = 16 / 25$. -/
theorem lateral_scaledAccel_attacker_launch_gt_two_mul_guard_ref :
    2 * (2 * (2 / 5 : ℝ) ^ 2) = 16 / 25 ∧ 2 * (2 * (2 / 5 : ℝ) ^ 2) < 1 * (1 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Reference scenario lateral-maneuver comparison at $L = 3$ after straight-line deceleration from
detection range $6$: under $Cd_{0_a} = \mathrm{scaledCd0}(\tilde{C}d_0, \tilde{C}l_\alpha,
\tilde{U}_a)$, the Attacker's maximal lateral acceleration $(\exp(-3 Cd_{0_a}))^2$ strictly exceeds
twice the Guard's $16 / 25$. -/
theorem lateral_scaledAccel_attacker_range_three_gt_two_mul_guard_ref :
    let Cd0_a := scaledCd0 origCd0Ref origClRef umaxAttackerRef
    let v_a_at_three := constControlSpeed 1 Cd0_a 1 0 (constControlFlightTime 1 Cd0_a 1 0 0 3)
    v_a_at_three = Real.exp (-3 * Cd0_a) ∧
      2 * (2 * (2 / 5 : ℝ) ^ 2) < 1 * v_a_at_three ^ 2 := by
  intro Cd0_a v_a_at_three
  have hCd0_pos : 0 < Cd0_a := scaled_drag_ref_pos.1
  have hv_eq : v_a_at_three = Real.exp (-3 * Cd0_a) := by
    dsimp [v_a_at_three]
    rw [constControlSpeed_constControlFlightTime one_ne_zero hCd0_pos.ne' one_ne_zero, one_mul]
    congr 1; ring
  refine ⟨hv_eq, ?_⟩
  rw [hv_eq, one_mul]
  have hCd0_val : Cd0_a = (24 / 125 : ℝ) / Real.pi := by
    simp only [Cd0_a, scaledCd0_def, origCd0Ref_def, origClRef_def, umaxAttackerRef_def]
    field_simp [Real.pi_ne_zero]; norm_num
  have h3Cd0_lt : 3 * Cd0_a < 1 / 5 := by
    rw [hCd0_val, show 3 * ((24 / 125 : ℝ) / Real.pi) = (72 / 125 : ℝ) / Real.pi by ring,
      div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hlin : (4 / 5 : ℝ) < Real.exp (-3 * Cd0_a) := by
    linarith [Real.add_one_le_exp (-3 * Cd0_a)]
  linarith [pow_lt_pow_left₀ hlin (by norm_num) (by norm_num : 2 ≠ 0)]

end ReflectionAndLateralAccel

/-! ### 2. Analytical 3-Segment BZB Attacker Trajectory and Constant-Control Guard Trajectory -/

section BZBTrajectories

/-- Attacker position along a three-segment Bang-Zero-Bang maneuver parameterized by traveled arc
length $l$: maximal right turn ($l \le L_1$), straight flight ($L_1 < l \le L_1 + L_2$), and
maximal left turn around `bzbPivot L L₁ L₂` ($l > L_1 + L_2$). -/
noncomputable def bzbAttackerPosByArc (L L₁ L₂ l : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if l ≤ L₁ then vec2 (L - Real.sin l) (1 - Real.cos l)
  else if l ≤ L₁ + L₂ then bzbFirstTurnEnd L L₁ + (l - L₁) • vec2 (-Real.cos L₁) (Real.sin L₁)
  else bzbPivot L L₁ L₂ + vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂))))

lemma bzbAttackerPosByArc_def (L L₁ L₂ l : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ l =
      if l ≤ L₁ then vec2 (L - Real.sin l) (1 - Real.cos l)
      else if l ≤ L₁ + L₂ then bzbFirstTurnEnd L L₁ + (l - L₁) • vec2 (-Real.cos L₁) (Real.sin L₁)
      else bzbPivot L L₁ L₂ +
        vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂)))) := by rfl

/-- Unit velocity tangent along the three-segment BZB maneuver parameterized by arc length $l$. -/
noncomputable def bzbAttackerTangentByArc (L₁ L₂ l : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if l ≤ L₁ then vec2 (-Real.cos l) (Real.sin l)
  else if l ≤ L₁ + L₂ then vec2 (-Real.cos L₁) (Real.sin L₁)
  else vec2 (-Real.cos (L₁ - (l - (L₁ + L₂)))) (Real.sin (L₁ - (l - (L₁ + L₂))))

lemma bzbAttackerTangentByArc_def (L₁ L₂ l : ℝ) :
    bzbAttackerTangentByArc L₁ L₂ l =
      if l ≤ L₁ then vec2 (-Real.cos l) (Real.sin l)
      else if l ≤ L₁ + L₂ then vec2 (-Real.cos L₁) (Real.sin L₁)
      else vec2 (-Real.cos (L₁ - (l - (L₁ + L₂)))) (Real.sin (L₁ - (l - (L₁ + L₂)))) := by rfl

/-- Evaluation of `bzbAttackerPosByArc` on Segment 1 (`l ≤ L₁`). -/
theorem bzbAttackerPosByArc_of_le_first {l L₁ : ℝ} (hl : l ≤ L₁) (L L₂ : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ l = vec2 (L - Real.sin l) (1 - Real.cos l) := by
  rw [bzbAttackerPosByArc_def, ite_eq_left hl]

/-- Evaluation of `bzbAttackerPosByArc` on Segment 2 (`L₁ < l ≤ L₁ + L₂`). -/
theorem bzbAttackerPosByArc_of_mem_Ioc {l L₁ L₂ : ℝ} (hl : l ∈ Ioc L₁ (L₁ + L₂)) (L : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ l =
      bzbFirstTurnEnd L L₁ + (l - L₁) • vec2 (-Real.cos L₁) (Real.sin L₁) := by
  rw [bzbAttackerPosByArc_def, ite_eq_right (not_le.mpr hl.1), ite_eq_left hl.2]

/-- Evaluation of `bzbAttackerPosByArc` strictly inside Segment 3 (`L₁ + L₂ < l`) when `0 ≤ L₂`. -/
theorem bzbAttackerPosByArc_of_gt {l L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hl : L₁ + L₂ < l) (L : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ l = bzbPivot L L₁ L₂ +
      vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂)))) := by
  rw [bzbAttackerPosByArc_def, ite_eq_right (not_le.mpr (by linarith)),
    ite_eq_right (not_le.mpr hl)]

@[simp, grind =] theorem bzbAttackerPosByArc_firstTurnEnd (L L₁ L₂ : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ L₁ = bzbFirstTurnEnd L L₁ := by
  rw [bzbAttackerPosByArc_of_le_first le_rfl, eq_vec2_ofLp (bzbFirstTurnEnd L L₁), vec2_eq_iff,
    bzbFirstTurnEnd_ofLp_zero, bzbFirstTurnEnd_ofLp_one]
  exact ⟨rfl, rfl⟩

/-- At `l = 0` with `0 ≤ L₁`, `bzbAttackerPosByArc` starts at `[L, 0]^T`. -/
theorem bzbAttackerPosByArc_zero {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (L L₂ : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ 0 = vec2 L 0 := by
  rw [bzbAttackerPosByArc_of_le_first hL₁, Real.sin_zero, Real.cos_zero, sub_zero, sub_self]

private theorem bzbFirstTurnEnd_add_straight (L L₁ L₂ : ℝ) :
    bzbFirstTurnEnd L L₁ + L₂ • vec2 (-Real.cos L₁) (Real.sin L₁) =
      bzbSecondTurnStart L L₁ L₂ := by
  rw [eq_vec2_ofLp (bzbFirstTurnEnd L L₁), smul_vec2, vec2_add,
    eq_vec2_ofLp (bzbSecondTurnStart L L₁ L₂), vec2_eq_iff, bzbFirstTurnEnd_ofLp_zero,
    bzbFirstTurnEnd_ofLp_one, bzbSecondTurnStart_ofLp_zero, bzbSecondTurnStart_ofLp_one]
  constructor <;> ring

private theorem bzbPivot_add_sin_cos (L L₁ L₂ : ℝ) :
    bzbPivot L L₁ L₂ + vec2 (Real.sin L₁) (Real.cos L₁) = bzbSecondTurnStart L L₁ L₂ := by
  rw [eq_vec2_ofLp (bzbPivot L L₁ L₂), vec2_add, eq_vec2_ofLp (bzbSecondTurnStart L L₁ L₂),
    vec2_eq_iff, bzbPivot_ofLp_zero, bzbPivot_ofLp_one, bzbSecondTurnStart_ofLp_zero,
    bzbSecondTurnStart_ofLp_one]
  constructor <;> ring

/-- At `l = L₁ + L₂` with `0 ≤ L₂`, `bzbAttackerPosByArc` reaches `bzbSecondTurnStart L L₁ L₂`. -/
theorem bzbAttackerPosByArc_secondTurnStart {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (L L₁ : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ (L₁ + L₂) = bzbSecondTurnStart L L₁ L₂ := by
  rcases eq_or_lt_of_le hL₂ with rfl | hpos
  · rw [add_zero, bzbAttackerPosByArc_firstTurnEnd, bzbSecondTurnStart_zero]
  · rw [bzbAttackerPosByArc_of_mem_Ioc ⟨by linarith, le_rfl⟩, add_sub_cancel_left,
      bzbFirstTurnEnd_add_straight]

/-- Evaluation of `bzbAttackerPosByArc` throughout `[L₁ + L₂, ∞)` when `0 ≤ L₂`. -/
theorem bzbAttackerPosByArc_of_ge {l L₁ L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hl : L₁ + L₂ ≤ l) (L : ℝ) :
    bzbAttackerPosByArc L L₁ L₂ l = bzbPivot L L₁ L₂ +
      vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂)))) := by
  rcases eq_or_lt_of_le hl with rfl | hgt
  · rw [bzbAttackerPosByArc_secondTurnStart hL₂, sub_self, sub_zero, bzbPivot_add_sin_cos]
  · exact bzbAttackerPosByArc_of_gt hL₂ hgt L

private theorem continuous_vec2 {X : Type*} [TopologicalSpace X] {fx fy : X → ℝ}
    (hfx : Continuous fx) (hfy : Continuous fy) : Continuous (fun x ↦ vec2 (fx x) (fy x)) := by
  have hfun : (fun x ↦ vec2 (fx x) (fy x)) = fun x ↦ fx x • vec2 1 0 + fy x • vec2 0 1 := by
    funext x; rw [smul_vec2, smul_vec2, vec2_add, vec2_eq_iff]; constructor <;> ring
  rw [hfun]; exact (hfx.smul continuous_const).add (hfy.smul continuous_const)

/-- Global continuity of `l ↦ bzbAttackerPosByArc L L₁ L₂ l` whenever `0 ≤ L₂`. -/
theorem continuous_bzbAttackerPosByArc {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (L L₁ : ℝ) :
    Continuous (bzbAttackerPosByArc L L₁ L₂) := by
  have hc1 : Continuous (fun l ↦ vec2 (L - Real.sin l) (1 - Real.cos l)) :=
    continuous_vec2 (continuous_const.sub Real.continuous_sin)
      (continuous_const.sub Real.continuous_cos)
  have hc2 : Continuous (fun l ↦
      bzbFirstTurnEnd L L₁ + (l - L₁) • vec2 (-Real.cos L₁) (Real.sin L₁)) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hc3 : Continuous (fun l ↦ bzbPivot L L₁ L₂ +
      vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂))))) :=
    continuous_const.add (continuous_vec2
      (Real.continuous_sin.comp (continuous_const.sub (continuous_id.sub continuous_const)))
      (Real.continuous_cos.comp (continuous_const.sub (continuous_id.sub continuous_const))))
  have hc23 : Continuous (fun l ↦
      if l ≤ L₁ + L₂ then bzbFirstTurnEnd L L₁ + (l - L₁) • vec2 (-Real.cos L₁) (Real.sin L₁)
      else bzbPivot L L₁ L₂ +
        vec2 (Real.sin (L₁ - (l - (L₁ + L₂)))) (Real.cos (L₁ - (l - (L₁ + L₂))))) :=
    continuous_if_le continuous_id continuous_const hc2.continuousOn hc3.continuousOn
      fun l (hl : l = L₁ + L₂) ↦ by
        rw [hl, add_sub_cancel_left, sub_self, sub_zero, bzbFirstTurnEnd_add_straight,
          bzbPivot_add_sin_cos]
  refine continuous_if_le continuous_id continuous_const hc1.continuousOn hc23.continuousOn
    fun l (hl : l = L₁) ↦ ?_
  rw [hl, ite_eq_left (by linarith : L₁ ≤ L₁ + L₂), sub_self, zero_smul, add_zero,
    eq_vec2_ofLp (bzbFirstTurnEnd L L₁), bzbFirstTurnEnd_ofLp_zero, bzbFirstTurnEnd_ofLp_one]

/-- Evaluation of `bzbAttackerTangentByArc` at `l = 0` when `0 ≤ L₁`. -/
theorem bzbAttackerTangentByArc_zero {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (L₂ : ℝ) :
    bzbAttackerTangentByArc L₁ L₂ 0 = vec2 (-1) 0 := by
  rw [bzbAttackerTangentByArc_def, ite_eq_left hL₁, Real.cos_zero, Real.sin_zero]

@[simp, grind =] theorem norm_bzbAttackerTangentByArc (L₁ L₂ l : ℝ) :
    ‖bzbAttackerTangentByArc L₁ L₂ l‖ = 1 := by
  rw [bzbAttackerTangentByArc_def]
  split_ifs <;> rw [norm_vec2, neg_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Global continuity of `l ↦ bzbAttackerTangentByArc L₁ L₂ l` whenever `0 ≤ L₂`. -/
theorem continuous_bzbAttackerTangentByArc {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (L₁ : ℝ) :
    Continuous (bzbAttackerTangentByArc L₁ L₂) := by
  have hc1 := continuous_vec2 Real.continuous_cos.neg Real.continuous_sin
  have hc3 : Continuous (fun l ↦
      vec2 (-Real.cos (L₁ - (l - (L₁ + L₂)))) (Real.sin (L₁ - (l - (L₁ + L₂))))) :=
    continuous_vec2
      (Real.continuous_cos.comp (continuous_const.sub (continuous_id.sub continuous_const))).neg
      (Real.continuous_sin.comp (continuous_const.sub (continuous_id.sub continuous_const)))
  have hc23 := continuous_if_le continuous_id continuous_const continuous_const.continuousOn
    hc3.continuousOn fun l (hl : l = L₁ + L₂) ↦ by rw [hl, sub_self, sub_zero]
  exact continuous_if_le continuous_id continuous_const hc1.continuousOn hc23.continuousOn
    fun l (hl : l = L₁) ↦ by rw [hl, ite_eq_left (by linarith : L₁ ≤ L₁ + L₂)]

/-- Final left-turn arc length $L_3 \in [0, 2\pi)$ bringing the third BZB segment onto `0`. -/
noncomputable def bzbThirdArcLength (L L₁ L₂ : ℝ) : ℝ :=
  let raw := L₁ + atan2Real ((bzbPivot L L₁ L₂).ofLp 0) (-(bzbPivot L L₁ L₂).ofLp 1)
  raw - 2 * Real.pi * ⌊raw / (2 * Real.pi)⌋

lemma bzbThirdArcLength_def (L L₁ L₂ : ℝ) :
    bzbThirdArcLength L L₁ L₂ =
      let raw := L₁ + atan2Real ((bzbPivot L L₁ L₂).ofLp 0) (-(bzbPivot L L₁ L₂).ofLp 1)
      raw - 2 * Real.pi * ⌊raw / (2 * Real.pi)⌋ := by rfl

/-- Nonnegativity `0 ≤ bzbThirdArcLength L L₁ L₂`. -/
theorem bzbThirdArcLength_nonneg (L L₁ L₂ : ℝ) : 0 ≤ bzbThirdArcLength L L₁ L₂ := by
  rw [bzbThirdArcLength_def]; dsimp only
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmul := mul_le_mul_of_nonneg_left (Int.floor_le
    ((L₁ + atan2Real ((bzbPivot L L₁ L₂).ofLp 0) (-(bzbPivot L L₁ L₂).ofLp 1)) / (2 * Real.pi)))
    h2pi.le
  rw [mul_div_cancel₀ _ h2pi.ne'] at hmul; linarith

/-- Upper bound `bzbThirdArcLength L L₁ L₂ < 2 * Real.pi`. -/
theorem bzbThirdArcLength_lt_two_pi (L L₁ L₂ : ℝ) : bzbThirdArcLength L L₁ L₂ < 2 * Real.pi := by
  rw [bzbThirdArcLength_def]; dsimp only
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one
    ((L₁ + atan2Real ((bzbPivot L L₁ L₂).ofLp 0) (-(bzbPivot L L₁ L₂).ofLp 1)) / (2 * Real.pi)))
    h2pi
  rw [mul_div_cancel₀ _ h2pi.ne'] at hmul; linarith

/-- Target-arrival theorem in arc-length coordinates when `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`. -/
theorem bzbAttackerPosByArc_target {L L₁ L₂ : ℝ}
    (hp : ‖bzbPivot L L₁ L₂‖ ^ 2 = 1) (hL₂ : 0 ≤ L₂) :
    bzbAttackerPosByArc L L₁ L₂ (L₁ + L₂ + bzbThirdArcLength L L₁ L₂) = 0 := by
  have hl : L₁ + L₂ ≤ L₁ + L₂ + bzbThirdArcLength L L₁ L₂ := by
    linarith [bzbThirdArcLength_nonneg L L₁ L₂]
  rw [bzbAttackerPosByArc_of_ge hL₂ hl, add_sub_cancel_left]
  set p := bzbPivot L L₁ L₂; set φ := atan2Real (p.ofLp 0) (-(p.ofLp 1))
  have hp_eq : ‖p‖ ^ 2 = (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 := by
    conv_lhs => rw [eq_vec2_ofLp p]; exact norm_sq_vec2 _ _
  have hsqrt : Real.sqrt ((-(p.ofLp 1)) ^ 2 + (p.ofLp 0) ^ 2) = 1 := by
    rw [show (-(p.ofLp 1)) ^ 2 + (p.ofLp 0) ^ 2 = 1 by linarith, Real.sqrt_one]
  have hsinφ : Real.sin φ = p.ofLp 0 := by
    have h := norm_mul_sin_atan2Real (p.ofLp 0) (-(p.ofLp 1)); rwa [hsqrt, one_mul] at h
  have hcosφ : Real.cos φ = -(p.ofLp 1) := by
    have h := norm_mul_cos_atan2Real (p.ofLp 0) (-(p.ofLp 1)); rwa [hsqrt, one_mul] at h
  have hang : L₁ - bzbThirdArcLength L L₁ L₂ =
      -φ + ⌊(L₁ + φ) / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    rw [bzbThirdArcLength_def]; dsimp only; ring
  rw [hang, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_neg, Real.cos_neg,
    hsinφ, hcosφ, eq_vec2_ofLp p, vec2_add]; simp

/-- First BZB switching time $t_1 = t(L_1)$ at the end of the initial maximal right turn. -/
noncomputable def bzbSwitchTime1 (Cd0_a Cd_a L₁ : ℝ) : ℝ :=
  constControlFlightTime 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0 L₁

/-- Attacker speed $v_a(t_1)$ at the end of the first maximal turn. -/
noncomputable def bzbSwitchSpeed1 (Cd0_a Cd_a L₁ : ℝ) : ℝ :=
  constControlSpeed 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 (bzbSwitchTime1 Cd0_a Cd_a L₁)

/-- Second BZB switching time $t_2 = t(L_1 + L_2)$ at the end of the straight-flight segment. -/
noncomputable def bzbSwitchTime2 (Cd0_a Cd_a L₁ L₂ : ℝ) : ℝ :=
  constControlFlightTime 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁
    (bzbSwitchTime1 Cd0_a Cd_a L₁) (L₁ + L₂)

/-- Attacker speed $v_a(t_2)$ at the beginning of the final maximal left turn. -/
noncomputable def bzbSwitchSpeed2 (Cd0_a Cd_a L₁ L₂ : ℝ) : ℝ :=
  constControlSpeed 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁)
    (bzbSwitchTime1 Cd0_a Cd_a L₁) (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂)

/-- Terminal flight time $t_f = t(L_1 + L_2 + L_3)$ when the BZB Attacker reaches the Target. -/
noncomputable def bzbFinalTime (Cd0_a Cd_a L L₁ L₂ : ℝ) : ℝ :=
  constControlFlightTime 1 (totalDragCoeff Cd0_a Cd_a 1)
    (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂)
    (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂ + bzbThirdArcLength L L₁ L₂)

lemma bzbFinalTime_def (Cd0_a Cd_a L L₁ L₂ : ℝ) :
    bzbFinalTime Cd0_a Cd_a L L₁ L₂ = constControlFlightTime 1 (totalDragCoeff Cd0_a Cd_a 1)
      (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂)
      (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂ + bzbThirdArcLength L L₁ L₂) := by rfl

/-- Exponential formulas and strict positivity of `bzbSwitchSpeed1` and `bzbSwitchSpeed2`. -/
theorem bzbSwitchSpeeds_eq_exp_and_pos {Cd0_a Cd_a : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (L₁ L₂ : ℝ) :
    bzbSwitchSpeed1 Cd0_a Cd_a L₁ = Real.exp (-totalDragCoeff Cd0_a Cd_a 1 * L₁) ∧
      0 < bzbSwitchSpeed1 Cd0_a Cd_a L₁ ∧
      bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂ =
        Real.exp (-totalDragCoeff Cd0_a Cd_a 1 * L₁ - Cd0_a * L₂) ∧
      0 < bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂ := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a 1 := totalDragCoeff_pos hCd0 hCd 1
  have heq1 : bzbSwitchSpeed1 Cd0_a Cd_a L₁ = Real.exp (-totalDragCoeff Cd0_a Cd_a 1 * L₁) := by
    rw [bzbSwitchSpeed1, bzbSwitchTime1,
      constControlSpeed_constControlFlightTime one_ne_zero hCdt.ne' one_ne_zero]; simp
  have hpos1 : 0 < bzbSwitchSpeed1 Cd0_a Cd_a L₁ := heq1 ▸ Real.exp_pos _
  have heq2 : bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂ =
      Real.exp (-totalDragCoeff Cd0_a Cd_a 1 * L₁ - Cd0_a * L₂) := by
    rw [bzbSwitchSpeed2, bzbSwitchTime2,
      constControlSpeed_constControlFlightTime one_ne_zero hCd0.ne' hpos1.ne', heq1,
      ← Real.exp_add]
    congr 1; ring
  exact ⟨heq1, hpos1, heq2, heq2 ▸ Real.exp_pos _⟩

/-- Ordering `0 ≤ bzbSwitchTime1 ≤ bzbSwitchTime2 ≤ bzbFinalTime` whenever `0 < Cd0_a`, `0 ≤ Cd_a`,
`0 ≤ L₁`, and `0 ≤ L₂`. -/
theorem bzbSwitchTimes_mono {Cd0_a Cd_a L₁ L₂ : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (L : ℝ) :
    0 ≤ bzbSwitchTime1 Cd0_a Cd_a L₁ ∧
      bzbSwitchTime1 Cd0_a Cd_a L₁ ≤ bzbSwitchTime2 Cd0_a Cd_a L₁ L₂ ∧
      bzbSwitchTime2 Cd0_a Cd_a L₁ L₂ ≤ bzbFinalTime Cd0_a Cd_a L L₁ L₂ := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a 1 := totalDragCoeff_pos hCd0 hCd 1
  obtain ⟨-, hv1, -, hv2⟩ := bzbSwitchSpeeds_eq_exp_and_pos hCd0 hCd L₁ L₂
  refine ⟨?_, ?_, ?_⟩
  · rw [bzbSwitchTime1]
    conv_lhs => rw [← constControlFlightTime_self 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0]
    exact (strictMono_constControlFlightTime zero_lt_one hCdt zero_lt_one 0 0).monotone hL₁
  · rw [bzbSwitchTime2]
    conv_lhs =>
      rw [← constControlFlightTime_self 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁
        (bzbSwitchTime1 Cd0_a Cd_a L₁)]
    exact (strictMono_constControlFlightTime zero_lt_one hCd0 hv1 L₁ _).monotone (by linarith)
  · rw [bzbFinalTime]
    conv_lhs =>
      rw [← constControlFlightTime_self 1 (totalDragCoeff Cd0_a Cd_a 1)
        (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂) (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂)]
    exact (strictMono_constControlFlightTime zero_lt_one hCdt hv2 (L₁ + L₂) _).monotone
      (by linarith [bzbThirdArcLength_nonneg L L₁ L₂])

/-- Piecewise analytical arc length $l_a(t)$ of the BZB Attacker as a function of scaled time. -/
noncomputable def bzbAttackerArcLength (Cd0_a Cd_a L₁ L₂ t : ℝ) : ℝ :=
  let Cd_turn := totalDragCoeff Cd0_a Cd_a 1
  let t₁ := bzbSwitchTime1 Cd0_a Cd_a L₁; let t₂ := bzbSwitchTime2 Cd0_a Cd_a L₁ L₂
  if t ≤ t₁ then constControlArcLength 1 Cd_turn 1 0 0 t
  else if t ≤ t₂ then constControlArcLength 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁ t₁ t
  else constControlArcLength 1 Cd_turn (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂) t₂ t

/-- Piecewise analytical speed $v_a(t)$ of the BZB Attacker as a function of scaled time. -/
noncomputable def bzbAttackerSpeed (Cd0_a Cd_a L₁ L₂ t : ℝ) : ℝ :=
  let Cd_turn := totalDragCoeff Cd0_a Cd_a 1
  let t₁ := bzbSwitchTime1 Cd0_a Cd_a L₁; let t₂ := bzbSwitchTime2 Cd0_a Cd_a L₁ L₂
  if t ≤ t₁ then constControlSpeed 1 Cd_turn 1 0 t
  else if t ≤ t₂ then constControlSpeed 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) t₁ t
  else constControlSpeed 1 Cd_turn (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) t₂ t

/-- Time-domain BZB Attacker position trajectory $r_a(t)$. -/
noncomputable def bzbAttackerPos (Cd0_a Cd_a L L₁ L₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  bzbAttackerPosByArc L L₁ L₂ (bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ t)

lemma bzbAttackerPos_def (Cd0_a Cd_a L L₁ L₂ t : ℝ) :
    bzbAttackerPos Cd0_a Cd_a L L₁ L₂ t =
      bzbAttackerPosByArc L L₁ L₂ (bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ t) := by rfl

/-- Time-domain BZB Attacker velocity trajectory $v_a(t)$. -/
noncomputable def bzbAttackerVel (Cd0_a Cd_a L₁ L₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  bzbAttackerSpeed Cd0_a Cd_a L₁ L₂ t •
    bzbAttackerTangentByArc L₁ L₂ (bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ t)

lemma bzbAttackerVel_def (Cd0_a Cd_a L₁ L₂ t : ℝ) :
    bzbAttackerVel Cd0_a Cd_a L₁ L₂ t = bzbAttackerSpeed Cd0_a Cd_a L₁ L₂ t •
      bzbAttackerTangentByArc L₁ L₂ (bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ t) := by rfl

private theorem strictMonoOn_constControlArcLength {ζ C_d v₀ : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (l₀ t₀ : ℝ) :
    StrictMonoOn (constControlArcLength ζ C_d v₀ l₀ t₀) (Ici t₀) := by
  intro t₁ ht₁ t₂ _ hlt
  rw [constControlArcLength_def, constControlArcLength_def]
  have hd1 : 0 < ζ * C_d * (t₁ - t₀) + v₀⁻¹ := by
    linarith [mul_nonneg (mul_pos hζ hCd).le (sub_nonneg.mpr ht₁), inv_pos.mpr hv₀]
  have hd_lt : ζ * C_d * (t₁ - t₀) + v₀⁻¹ < ζ * C_d * (t₂ - t₀) + v₀⁻¹ := by
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt t₀) (mul_pos hζ hCd)]
  have hlog := Real.log_lt_log hd1 hd_lt
  have hfac : 0 < 1 / (ζ * C_d) := by positivity
  linarith [mul_lt_mul_of_pos_left (add_lt_add_right hlog (Real.log v₀)) hfac]

private theorem continuous_constControlArcLength_max {ζ C_d v₀ : ℝ}
    (hζ : 0 < ζ) (hCd : 0 < C_d) (hv₀ : 0 < v₀) (l₀ t₀ : ℝ) :
    Continuous (fun t ↦ constControlArcLength ζ C_d v₀ l₀ t₀ (max t₀ t)) := by
  have hc : ContinuousOn (constControlArcLength ζ C_d v₀ l₀ t₀) (Ici t₀) :=
    fun _ ht ↦ (hasDerivAt_constControlArcLength hζ hCd hv₀ ht).continuousAt.continuousWithinAt
  exact hc.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _

/-- Evaluation of `bzbAttackerArcLength` at the switching times `0, t₁, t₂, t_f`. -/
theorem bzbAttackerArcLength_switches {Cd0_a Cd_a L₁ L₂ : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (L : ℝ) :
    bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ 0 = 0 ∧
      bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ (bzbSwitchTime1 Cd0_a Cd_a L₁) = L₁ ∧
      bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂) = L₁ + L₂ ∧
      bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ (bzbFinalTime Cd0_a Cd_a L L₁ L₂) =
        L₁ + L₂ + bzbThirdArcLength L L₁ L₂ := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a 1 := totalDragCoeff_pos hCd0 hCd 1
  obtain ⟨-, hv1, -, hv2⟩ := bzbSwitchSpeeds_eq_exp_and_pos hCd0 hCd L₁ L₂
  obtain ⟨ht1_nonneg, ht12, -⟩ := bzbSwitchTimes_mono hCd0 hCd hL₁ hL₂ L
  have hflt_lt : ∀ {C_d v₀ l₀ t₀ Δl : ℝ}, 0 < C_d → 0 < v₀ → 0 < Δl →
      t₀ < constControlFlightTime 1 C_d v₀ l₀ t₀ (l₀ + Δl) :=
    fun {C_d v₀ l₀ t₀ Δl} hC hv hΔ ↦ by
      conv_lhs => rw [← constControlFlightTime_self 1 C_d v₀ l₀ t₀]
      exact strictMono_constControlFlightTime zero_lt_one hC hv l₀ t₀ (by linarith)
  have h_at_t1 : constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0
      (bzbSwitchTime1 Cd0_a Cd_a L₁) = L₁ :=
    constControlArcLength_constControlFlightTime zero_lt_one hCdt zero_lt_one 0 0 L₁
  have h_at_t2 : bzbAttackerArcLength Cd0_a Cd_a L₁ L₂ (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂) =
      L₁ + L₂ := by
    rw [bzbAttackerArcLength]
    rcases eq_or_lt_of_le hL₂ with rfl | hL₂_pos
    · have ht2_eq : bzbSwitchTime2 Cd0_a Cd_a L₁ 0 = bzbSwitchTime1 Cd0_a Cd_a L₁ := by
        rw [bzbSwitchTime2, add_zero, constControlFlightTime_self]
      rw [ht2_eq, ite_eq_left le_rfl, add_zero, h_at_t1]
    · have ht12_lt : bzbSwitchTime1 Cd0_a Cd_a L₁ < bzbSwitchTime2 Cd0_a Cd_a L₁ L₂ :=
        hflt_lt hCd0 hv1 hL₂_pos
      rw [ite_eq_right (not_le.mpr ht12_lt), ite_eq_left le_rfl, bzbSwitchTime2]
      exact constControlArcLength_constControlFlightTime zero_lt_one hCd0 hv1 L₁ _ (L₁ + L₂)
  refine ⟨?_, ?_, h_at_t2, ?_⟩
  · rw [bzbAttackerArcLength, ite_eq_left ht1_nonneg, constControlArcLength_self]
  · rw [bzbAttackerArcLength, ite_eq_left le_rfl, h_at_t1]
  · rcases eq_or_lt_of_le (bzbThirdArcLength_nonneg L L₁ L₂) with hL3_zero | hL3_pos
    · have htf_eq : bzbFinalTime Cd0_a Cd_a L L₁ L₂ = bzbSwitchTime2 Cd0_a Cd_a L₁ L₂ := by
        rw [bzbFinalTime, ← hL3_zero, add_zero, constControlFlightTime_self]
      rw [htf_eq, ← hL3_zero, add_zero, h_at_t2]
    · have ht2f_lt : bzbSwitchTime2 Cd0_a Cd_a L₁ L₂ < bzbFinalTime Cd0_a Cd_a L L₁ L₂ :=
        hflt_lt hCdt hv2 hL3_pos
      rw [bzbAttackerArcLength, ite_eq_right (not_le.mpr (lt_of_le_of_lt ht12 ht2f_lt)),
        ite_eq_right (not_le.mpr ht2f_lt), bzbFinalTime]
      exact constControlArcLength_constControlFlightTime zero_lt_one hCdt hv2 (L₁ + L₂) _ _

/-- Continuity of `bzbAttackerArcLength` on `[0, ∞)` when `0 < Cd0_a`, `0 ≤ Cd_a`, `0 ≤ L₁`, and
`0 ≤ L₂`. -/
theorem continuousOn_bzbAttackerArcLength {Cd0_a Cd_a L₁ L₂ : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ContinuousOn (bzbAttackerArcLength Cd0_a Cd_a L₁ L₂) (Ici 0) := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a 1 := totalDragCoeff_pos hCd0 hCd 1
  obtain ⟨-, hv1, -, hv2⟩ := bzbSwitchSpeeds_eq_exp_and_pos hCd0 hCd L₁ L₂
  obtain ⟨ht1_nonneg, ht12, -⟩ := bzbSwitchTimes_mono hCd0 hCd hL₁ hL₂ 0
  let t₁ := bzbSwitchTime1 Cd0_a Cd_a L₁; let t₂ := bzbSwitchTime2 Cd0_a Cd_a L₁ L₂
  have hc1 := continuous_constControlArcLength_max zero_lt_one hCdt zero_lt_one 0 0
  have hc2 := continuous_constControlArcLength_max zero_lt_one hCd0 hv1 L₁ t₁
  have hc3 := continuous_constControlArcLength_max zero_lt_one hCdt hv2 (L₁ + L₂) t₂
  have hc23 : Continuous (fun t ↦
      if t ≤ t₂ then constControlArcLength 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁ t₁ (max t₁ t)
      else constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1)
        (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂) t₂ (max t₂ t)) :=
    continuous_if_le continuous_id continuous_const hc2.continuousOn hc3.continuousOn
      fun s (hs : s = t₂) ↦ by
        rw [hs, max_eq_right ht12, max_self, constControlArcLength_self]
        exact constControlArcLength_constControlFlightTime zero_lt_one hCd0 hv1 L₁ t₁ (L₁ + L₂)
  have hfull : Continuous (fun t ↦
      if t ≤ t₁ then constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0 (max 0 t)
      else if t ≤ t₂ then
        constControlArcLength 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁ t₁ (max t₁ t)
      else constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1)
        (bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂) (L₁ + L₂) t₂ (max t₂ t)) :=
    continuous_if_le continuous_id continuous_const hc1.continuousOn hc23.continuousOn
      fun s (hs : s = t₁) ↦ by
        rw [hs, max_eq_right ht1_nonneg, ite_eq_left ht12, max_self, constControlArcLength_self]
        exact constControlArcLength_constControlFlightTime zero_lt_one hCdt zero_lt_one 0 0 L₁
  refine hfull.continuousOn.congr fun s (hs : 0 ≤ s) ↦ ?_
  dsimp only [t₁, t₂]; rw [bzbAttackerArcLength]
  by_cases h1 : s ≤ t₁
  · rw [ite_eq_left h1, ite_eq_left h1, max_eq_right hs]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : s ≤ t₂
    · rw [ite_eq_left h2, ite_eq_left h2, max_eq_right (not_le.mp h1).le]
    · rw [ite_eq_right h2, ite_eq_right h2, max_eq_right (not_le.mp h2).le]

/-- Continuity of `bzbAttackerPos` on `[0, bzbFinalTime]` when `0 < Cd0_a`, `0 ≤ Cd_a`, `0 ≤ L₁`,
and `0 ≤ L₂`. -/
theorem continuousOn_bzbAttackerPos {Cd0_a Cd_a L₁ L₂ : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (L : ℝ) :
    ContinuousOn (bzbAttackerPos Cd0_a Cd_a L L₁ L₂)
      (Icc 0 (bzbFinalTime Cd0_a Cd_a L L₁ L₂)) :=
  ((continuous_bzbAttackerPosByArc hL₂ L L₁).comp_continuousOn
    (continuousOn_bzbAttackerArcLength hCd0 hCd hL₁ hL₂)).mono Icc_subset_Ici_self

/-- Initial BZB Attacker state `r_a(0) = [L, 0]^T`, `v_a(0) = [-1, 0]^T`, and Target arrival
`r_a(t_f) = 0` when `‖bzbPivot L L₁ L₂‖ ^ 2 = 1`. -/
theorem bzbAttacker_boundary_values {Cd0_a Cd_a L L₁ L₂ : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    bzbAttackerPos Cd0_a Cd_a L L₁ L₂ 0 = vec2 L 0 ∧
      bzbAttackerVel Cd0_a Cd_a L₁ L₂ 0 = vec2 (-1) 0 ∧
      (‖bzbPivot L L₁ L₂‖ ^ 2 = 1 →
        bzbAttackerPos Cd0_a Cd_a L L₁ L₂ (bzbFinalTime Cd0_a Cd_a L L₁ L₂) = 0) := by
  obtain ⟨ht1_nonneg, -, -⟩ := bzbSwitchTimes_mono hCd0 hCd hL₁ hL₂ L
  have hsw := bzbAttackerArcLength_switches hCd0 hCd hL₁ hL₂ L
  refine ⟨?_, ?_, fun hp ↦ ?_⟩
  · rw [bzbAttackerPos_def, hsw.1, bzbAttackerPosByArc_zero hL₁]
  · rw [bzbAttackerVel, hsw.1, bzbAttackerTangentByArc_zero hL₁, bzbAttackerSpeed,
      ite_eq_left ht1_nonneg, constControlSpeed_self, one_smul]
  · rw [bzbAttackerPos_def, hsw.2.2.2, bzbAttackerPosByArc_target hp hL₂]

/-- Exact aerodynamic equations of motion on Segment 1 (`t ∈ (0, bzbSwitchTime1)`): maximal right
turn (`u_a = -1`). -/
theorem hasDerivAt_bzbAttacker_segment1 {Cd0_a Cd_a L L₁ L₂ t : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a)
    (ht : t ∈ Ioo 0 (bzbSwitchTime1 Cd0_a Cd_a L₁)) :
    HasDerivAt (bzbAttackerPos Cd0_a Cd_a L L₁ L₂) (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t) t ∧
      HasDerivAt (bzbAttackerVel Cd0_a Cd_a L₁ L₂)
        (scaledAccel 1 Cd0_a Cd_a (-1) (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t)) t := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a (-1) := totalDragCoeff_pos hCd0 hCd (-1)
  have hCdt_eq : totalDragCoeff Cd0_a Cd_a (-1) = totalDragCoeff Cd0_a Cd_a 1 :=
    totalDragCoeff_neg Cd0_a Cd_a 1
  have hr_raw := hasDerivAt_constControl_turnPos (vec2 L 0) zero_lt_one hCdt zero_lt_one
    (by norm_num : (-1 : ℝ) ≠ 0) ht.1.le (l₀ := 0) (t₀ := 0) (θ₀ := Real.pi)
  have hv_raw := hasDerivAt_constControl_vel zero_lt_one hCdt zero_lt_one ht.1.le
    (l₀ := 0) (t₀ := 0) (θ₀ := Real.pi)
  dsimp only at hr_raw hv_raw
  let θ := fun s ↦
    Real.pi + 1 * (-1) * (constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a (-1)) 1 0 0 s - 0)
  let v_seg := fun s ↦ constControlSpeed 1 (totalDragCoeff Cd0_a Cd_a (-1)) 1 0 s •
    vec2 (Real.cos (θ s)) (Real.sin (θ s))
  have hl_le : ∀ s ∈ Ioo 0 (bzbSwitchTime1 Cd0_a Cd_a L₁),
      constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0 s ≤ L₁ := fun s hs ↦ by
    conv_rhs => rw [← constControlArcLength_constControlFlightTime zero_lt_one
      (totalDragCoeff_pos hCd0 hCd 1) zero_lt_one 0 0 L₁, ← bzbSwitchTime1]
    exact (strictMonoOn_constControlArcLength zero_lt_one (totalDragCoeff_pos hCd0 hCd 1)
      zero_lt_one 0 0 hs.1.le (hs.1.trans hs.2).le hs.2).le
  have hvel : ∀ s ∈ Ioo 0 (bzbSwitchTime1 Cd0_a Cd_a L₁),
      bzbAttackerVel Cd0_a Cd_a L₁ L₂ s = v_seg s := by
    intro s hs; dsimp only [v_seg, θ]
    rw [bzbAttackerVel, bzbAttackerArcLength, bzbAttackerSpeed]
    rw [ite_eq_left hs.2.le, ite_eq_left hs.2.le, bzbAttackerTangentByArc_def,
      ite_eq_left (hl_le s hs), hCdt_eq]
    set ls := constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0 s
    rw [show Real.pi + 1 * (-1) * (ls - 0) = Real.pi - ls by ring, Real.cos_pi_sub, Real.sin_pi_sub]
  refine ⟨?_, ?_⟩
  · rw [hvel t ht]
    refine hr_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [bzbAttackerPos_def, bzbAttackerArcLength]
    rw [ite_eq_left hs.2.le, bzbAttackerPosByArc_of_le_first (hl_le s hs), hCdt_eq]
    set ls := constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) 1 0 0 s
    rw [show Real.pi + 1 * (-1) * (ls - 0) = Real.pi - ls by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi, Real.cos_pi, smul_vec2, vec2_add, vec2_eq_iff]
    constructor <;> ring
  · rw [hvel t ht]
    exact hv_raw.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] using hvel)

/-- Exact aerodynamic equations of motion on Segment 2 (`t ∈ (bzbSwitchTime1, bzbSwitchTime2)`):
straight flight (`u_a = 0`). -/
theorem hasDerivAt_bzbAttacker_segment2 {Cd0_a Cd_a L L₁ L₂ t : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a)
    (ht : t ∈ Ioo (bzbSwitchTime1 Cd0_a Cd_a L₁) (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂)) :
    HasDerivAt (bzbAttackerPos Cd0_a Cd_a L L₁ L₂) (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t) t ∧
      HasDerivAt (bzbAttackerVel Cd0_a Cd_a L₁ L₂)
        (scaledAccel 1 Cd0_a Cd_a 0 (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t)) t := by
  obtain ⟨-, hv1, -, -⟩ := bzbSwitchSpeeds_eq_exp_and_pos hCd0 hCd L₁ L₂
  have hCd0_tot : 0 < totalDragCoeff Cd0_a Cd_a 0 := by simpa using hCd0
  let t₁ := bzbSwitchTime1 Cd0_a Cd_a L₁; let v₁ := bzbSwitchSpeed1 Cd0_a Cd_a L₁
  have hr_raw := hasDerivAt_constControl_straightPos (bzbFirstTurnEnd L L₁)
    zero_lt_one hCd0 hv1 ht.1.le (l₀ := L₁) (θ₀ := Real.pi - L₁)
  have hv_raw := hasDerivAt_constControl_vel zero_lt_one hCd0_tot hv1 ht.1.le
    (l₀ := L₁) (t₀ := t₁) (θ₀ := Real.pi - L₁)
  dsimp only at hr_raw hv_raw
  let θ := fun s ↦
    Real.pi - L₁ + 1 * 0 * (constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 0) v₁ L₁ t₁ s - L₁)
  let v_seg := fun s ↦ constControlSpeed 1 (totalDragCoeff Cd0_a Cd_a 0) v₁ t₁ s •
    vec2 (Real.cos (θ s)) (Real.sin (θ s))
  have hl_mem : ∀ s ∈ Ioo t₁ (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂),
      constControlArcLength 1 Cd0_a v₁ L₁ t₁ s ∈ Ioc L₁ (L₁ + L₂) := fun s hs ↦ by
    have hmono := strictMonoOn_constControlArcLength zero_lt_one hCd0 hv1 L₁ t₁
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← constControlArcLength_self 1 Cd0_a v₁ L₁ t₁]
      exact hmono le_rfl hs.1.le hs.1
    · conv_rhs => rw [← constControlArcLength_constControlFlightTime zero_lt_one hCd0 hv1 L₁ t₁
        (L₁ + L₂), ← bzbSwitchTime2]
      exact (hmono hs.1.le (hs.1.trans hs.2).le hs.2).le
  have hvel : ∀ s ∈ Ioo t₁ (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂),
      bzbAttackerVel Cd0_a Cd_a L₁ L₂ s = v_seg s := by
    intro s hs; dsimp only [v_seg, θ]; have hmem := hl_mem s hs
    rw [bzbAttackerVel, bzbAttackerArcLength, bzbAttackerSpeed]
    rw [ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2.le,
      ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2.le,
      bzbAttackerTangentByArc_def, ite_eq_right (not_le.mpr hmem.1), ite_eq_left hmem.2,
      totalDragCoeff_zero]
    simp [Real.cos_pi_sub, Real.sin_pi_sub, t₁, v₁]
  refine ⟨?_, ?_⟩
  · have hvt := hvel t ht; dsimp only [v_seg, θ] at hvt
    simp only [totalDragCoeff_zero, mul_zero, zero_mul, add_zero] at hvt; rw [hvt]
    refine hr_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [bzbAttackerPos_def, bzbAttackerArcLength]
    rw [ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2.le,
      bzbAttackerPosByArc_of_mem_Ioc (hl_mem s hs), Real.cos_pi_sub, Real.sin_pi_sub]
  · rw [hvel t ht]
    exact hv_raw.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] using hvel)

/-- Exact aerodynamic equations of motion on Segment 3 (`t ∈ (bzbSwitchTime2, ∞)`): maximal left
turn (`u_a = 1`). -/
theorem hasDerivAt_bzbAttacker_segment3 {Cd0_a Cd_a L L₁ L₂ t : ℝ}
    (hCd0 : 0 < Cd0_a) (hCd : 0 ≤ Cd_a) (hL₂ : 0 ≤ L₂)
    (ht : t ∈ Ioi (bzbSwitchTime2 Cd0_a Cd_a L₁ L₂)) :
    HasDerivAt (bzbAttackerPos Cd0_a Cd_a L L₁ L₂) (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t) t ∧
      HasDerivAt (bzbAttackerVel Cd0_a Cd_a L₁ L₂)
        (scaledAccel 1 Cd0_a Cd_a 1 (bzbAttackerVel Cd0_a Cd_a L₁ L₂ t)) t := by
  have hCdt : 0 < totalDragCoeff Cd0_a Cd_a 1 := totalDragCoeff_pos hCd0 hCd 1
  obtain ⟨-, hv1, -, hv2⟩ := bzbSwitchSpeeds_eq_exp_and_pos hCd0 hCd L₁ L₂
  let t₂ := bzbSwitchTime2 Cd0_a Cd_a L₁ L₂; let v₂ := bzbSwitchSpeed2 Cd0_a Cd_a L₁ L₂
  have ht12 : bzbSwitchTime1 Cd0_a Cd_a L₁ ≤ t₂ := by
    dsimp [t₂]; rw [bzbSwitchTime2]
    conv_lhs =>
      rw [← constControlFlightTime_self 1 Cd0_a (bzbSwitchSpeed1 Cd0_a Cd_a L₁) L₁
        (bzbSwitchTime1 Cd0_a Cd_a L₁)]
    exact (strictMono_constControlFlightTime zero_lt_one hCd0 hv1 L₁ _).monotone (by linarith)
  have ht_gt : t₂ < t := ht
  have hr_raw := hasDerivAt_constControl_turnPos (bzbSecondTurnStart L L₁ L₂)
    zero_lt_one hCdt hv2 one_ne_zero ht_gt.le (l₀ := L₁ + L₂) (t₀ := t₂) (θ₀ := Real.pi - L₁)
  have hv_raw := hasDerivAt_constControl_vel zero_lt_one hCdt hv2 ht_gt.le
    (l₀ := L₁ + L₂) (t₀ := t₂) (θ₀ := Real.pi - L₁)
  dsimp only at hr_raw hv_raw
  let θ := fun s ↦ Real.pi - L₁ + 1 * 1 *
    (constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ (L₁ + L₂) t₂ s - (L₁ + L₂))
  let v_seg := fun s ↦ constControlSpeed 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ t₂ s •
    vec2 (Real.cos (θ s)) (Real.sin (θ s))
  have hl_gt : ∀ s ∈ Ioi t₂,
      L₁ + L₂ < constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ (L₁ + L₂) t₂ s := by
    intro s (hs : t₂ < s)
    conv_lhs => rw [← constControlArcLength_self 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ (L₁ + L₂) t₂]
    exact strictMonoOn_constControlArcLength zero_lt_one hCdt hv2 (L₁ + L₂) t₂ le_rfl hs.le hs
  have hvel : ∀ s ∈ Ioi t₂, bzbAttackerVel Cd0_a Cd_a L₁ L₂ s = v_seg s := by
    intro s (hs : t₂ < s); dsimp only [v_seg, θ]; have hl2 := hl_gt s hs
    rw [bzbAttackerVel, bzbAttackerArcLength, bzbAttackerSpeed]
    rw [ite_eq_right (not_le.mpr (lt_of_le_of_lt ht12 hs)), ite_eq_right (not_le.mpr hs),
      ite_eq_right (not_le.mpr (lt_of_le_of_lt ht12 hs)), ite_eq_right (not_le.mpr hs),
      bzbAttackerTangentByArc_def, ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr hl2)]
    set ls := constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ (L₁ + L₂) t₂ s
    rw [show Real.pi - L₁ + 1 * 1 * (ls - (L₁ + L₂)) = Real.pi - (L₁ - (ls - (L₁ + L₂))) by ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
  refine ⟨?_, ?_⟩
  · rw [hvel t ht]
    refine hr_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s (hs : t₂ < s)
    rw [bzbAttackerPos_def, bzbAttackerArcLength]
    rw [ite_eq_right (not_le.mpr (lt_of_le_of_lt ht12 hs)), ite_eq_right (not_le.mpr hs),
      bzbAttackerPosByArc_of_gt hL₂ (hl_gt s hs)]
    set ls := constControlArcLength 1 (totalDragCoeff Cd0_a Cd_a 1) v₂ (L₁ + L₂) t₂ s
    rw [show Real.pi - L₁ + 1 * 1 * (ls - (L₁ + L₂)) = Real.pi - (L₁ - (ls - (L₁ + L₂))) by ring,
      Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub, neg_neg,
      eq_vec2_ofLp (bzbPivot L L₁ L₂), vec2_add, eq_vec2_ofLp (bzbSecondTurnStart L L₁ L₂),
      smul_vec2, vec2_add, vec2_eq_iff, bzbPivot_ofLp_zero, bzbPivot_ofLp_one,
      bzbSecondTurnStart_ofLp_zero, bzbSecondTurnStart_ofLp_one]
    constructor <;> ring
  · rw [hvel t ht]
    exact hv_raw.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds ht] using hvel)

/-- Analytical traveled arc length $l_g(t)$ of the Guard under constant control $u_g$. -/
noncomputable def bzbGuardArcLength (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) : ℝ :=
  constControlArcLength ζ_g (totalDragCoeff Cd0_g Cd_g u_g) v_g0 0 0 t

lemma bzbGuardArcLength_def (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) :
    bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t =
      constControlArcLength ζ_g (totalDragCoeff Cd0_g Cd_g u_g) v_g0 0 0 t := by rfl

/-- Analytical Guard position trajectory $r_g(t)$ starting at `0` with initial velocity
`[v_g0, 0]^T` under constant control $u_g$ (handling $u_g = 0$ and $u_g \ne 0$). -/
noncomputable def bzbGuardPos (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let l := bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t
  if u_g = 0 then vec2 l 0
  else (1 / (ζ_g * u_g)) • vec2 (Real.sin (ζ_g * u_g * l)) (1 - Real.cos (ζ_g * u_g * l))

lemma bzbGuardPos_def (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) :
    bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g t =
      let l := bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t
      if u_g = 0 then vec2 l 0
      else (1 / (ζ_g * u_g)) • vec2 (Real.sin (ζ_g * u_g * l)) (1 - Real.cos (ζ_g * u_g * l)) := by
  rfl

/-- Analytical Guard velocity trajectory $v_g(t)$ starting with `[v_g0, 0]^T` at $t = 0$. -/
noncomputable def bzbGuardVel (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let C_d := totalDragCoeff Cd0_g Cd_g u_g; let l := bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t
  constControlSpeed ζ_g C_d v_g0 0 t • vec2 (Real.cos (ζ_g * u_g * l)) (Real.sin (ζ_g * u_g * l))

lemma bzbGuardVel_def (ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ) :
    bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g t =
      constControlSpeed ζ_g (totalDragCoeff Cd0_g Cd_g u_g) v_g0 0 t •
        vec2 (Real.cos (ζ_g * u_g * bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t))
          (Real.sin (ζ_g * u_g * bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t)) := by rfl

@[simp, grind =] theorem bzbGuardPos_zero (ζ_g Cd0_g Cd_g v_g0 u_g : ℝ) :
    bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g 0 = 0 := by
  rw [bzbGuardPos_def, bzbGuardArcLength_def]; dsimp only
  rw [constControlArcLength_self]; split_ifs <;> simp

@[simp, grind =] theorem bzbGuardVel_zero (ζ_g Cd0_g Cd_g v_g0 u_g : ℝ) :
    bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g 0 = vec2 v_g0 0 := by
  rw [bzbGuardVel_def, bzbGuardArcLength_def, constControlArcLength_self, constControlSpeed_self,
    mul_zero, Real.cos_zero, Real.sin_zero, smul_vec2, mul_one, mul_zero]

/-- Exact time derivatives `HasDerivAt` for `bzbGuardPos` and `bzbGuardVel` under arbitrary
constant control $u_g \in \mathbb{R}$ for all $t \ge 0$. -/
theorem hasDerivAt_bzbGuard {ζ_g Cd0_g Cd_g v_g0 u_g t : ℝ}
    (hζ : 0 < ζ_g) (hCd0 : 0 < Cd0_g) (hCd : 0 ≤ Cd_g) (hv0 : 0 < v_g0) (ht : 0 ≤ t) :
    HasDerivAt (bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g) (bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g t) t ∧
      HasDerivAt (bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g)
        (scaledAccel ζ_g Cd0_g Cd_g u_g (bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g t)) t := by
  have hCdt : 0 < totalDragCoeff Cd0_g Cd_g u_g := totalDragCoeff_pos hCd0 hCd u_g
  have hv_raw := hasDerivAt_constControl_vel hζ hCdt hv0 ht (l₀ := 0) (t₀ := 0) (θ₀ := 0)
  dsimp only at hv_raw
  let θ := fun s ↦
    0 + ζ_g * u_g * (constControlArcLength ζ_g (totalDragCoeff Cd0_g Cd_g u_g) v_g0 0 0 s - 0)
  have hvel_pt : ∀ s,
      constControlSpeed ζ_g (totalDragCoeff Cd0_g Cd_g u_g) v_g0 0 s •
          vec2 (Real.cos (θ s)) (Real.sin (θ s)) =
        bzbGuardVel ζ_g Cd0_g Cd_g v_g0 u_g s :=
    fun s ↦ by simp [θ, bzbGuardVel_def, bzbGuardArcLength_def]
  refine ⟨?_, ?_⟩
  · by_cases hu : u_g = 0
    · subst hu
      have hr_raw := hasDerivAt_constControl_straightPos 0 hζ hCd0 hv0 ht
        (l₀ := 0) (t₀ := 0) (θ₀ := 0)
      dsimp only at hr_raw
      have hpos_eq : (fun s ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
          (constControlArcLength ζ_g Cd0_g v_g0 0 0 s - 0) • vec2 (Real.cos 0) (Real.sin 0)) =
          bzbGuardPos ζ_g Cd0_g Cd_g v_g0 0 := by
        funext s; simp [bzbGuardPos_def, bzbGuardArcLength_def]
      have hvt_eq : constControlSpeed ζ_g Cd0_g v_g0 0 t • vec2 (Real.cos 0) (Real.sin 0) =
          bzbGuardVel ζ_g Cd0_g Cd_g v_g0 0 t := by simp [bzbGuardVel_def]
      rwa [hpos_eq, hvt_eq] at hr_raw
    · have hr_raw := hasDerivAt_constControl_turnPos 0 hζ hCdt hv0 hu ht
        (l₀ := 0) (t₀ := 0) (θ₀ := 0)
      dsimp only at hr_raw
      have hpos_eq : (fun s ↦ (0 : EuclideanSpace ℝ (Fin 2)) + (1 / (ζ_g * u_g)) •
          vec2 (Real.sin (θ s) - Real.sin 0) (-Real.cos (θ s) + Real.cos 0)) =
          bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g := by
        funext s; dsimp only [θ]
        rw [bzbGuardPos_def, bzbGuardArcLength_def]; dsimp only
        rw [ite_eq_right hu, zero_add, zero_add, sub_zero, Real.sin_zero, Real.cos_zero, sub_zero,
          smul_vec2, smul_vec2, vec2_eq_iff]
        constructor <;> ring
      rwa [hpos_eq, hvel_pt t] at hr_raw
  · rw [funext hvel_pt, hvel_pt t] at hv_raw; exact hv_raw

private noncomputable def guardUnitTurnVec (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.sin x) (1 - Real.cos x)

private theorem guardPos_eq_dslope {ζ_g : ℝ} (hζ : 0 < ζ_g) (Cd0_g Cd_g v_g0 u_g t : ℝ) :
    bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g t = bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t •
      dslope guardUnitTurnVec 0 (ζ_g * u_g * bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t) := by
  have hF0 : guardUnitTurnVec 0 = 0 := by simp [guardUnitTurnVec]
  have hderiv : deriv guardUnitTurnVec 0 = vec2 1 0 := by
    have hd : HasDerivAt guardUnitTurnVec (vec2 (Real.cos 0) (0 - -Real.sin 0)) 0 :=
      hasDerivAt_vec2 (Real.hasDerivAt_sin 0)
        ((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_cos 0))
    simpa using hd.deriv
  set l := bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 u_g t; rw [bzbGuardPos_def]
  change (if u_g = 0 then vec2 l 0 else (1 / (ζ_g * u_g)) • guardUnitTurnVec (ζ_g * u_g * l)) =
    l • dslope guardUnitTurnVec 0 (ζ_g * u_g * l)
  by_cases hu : u_g = 0
  · rw [ite_eq_left hu, hu, mul_zero, zero_mul, dslope_same, hderiv, smul_vec2, mul_one, mul_zero]
  · rw [ite_eq_right hu]
    have hκ : ζ_g * u_g ≠ 0 := mul_ne_zero hζ.ne' hu
    have hsub := sub_smul_dslope_of_zero hF0 (ζ_g * u_g * l); rw [sub_zero] at hsub
    rw [← hsub, smul_smul, show (1 / (ζ_g * u_g)) * (ζ_g * u_g * l) = l by field_simp [hκ]]

/-- Joint continuity of `(u_g, t) ↦ bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g t` on `[-1, 1] × [0, ∞)`. -/
theorem continuousOn_bzbGuardPos {ζ_g Cd0_g Cd_g v_g0 : ℝ}
    (hζ : 0 < ζ_g) (hCd0 : 0 < Cd0_g) (hCd : 0 ≤ Cd_g) (hv0 : 0 < v_g0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bzbGuardPos ζ_g Cd0_g Cd_g v_g0 p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Ici 0) := by
  have hdslope : Continuous (dslope guardUnitTurnVec 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨(continuous_vec2 Real.continuous_sin
          (continuous_const.sub Real.continuous_cos)).continuousOn,
        (hasDerivAt_vec2 (Real.hasDerivAt_sin 0)
          ((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_cos 0))).differentiableAt⟩)
  have hCdt_cont : Continuous (fun u : ℝ ↦ totalDragCoeff Cd0_g Cd_g u) := by
    rw [funext (totalDragCoeff_def Cd0_g Cd_g)]
    exact continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  have harc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Ici 0) := by
    rw [show (fun p : ℝ × ℝ ↦ bzbGuardArcLength ζ_g Cd0_g Cd_g v_g0 p.1 p.2) =
      fun p : ℝ × ℝ ↦ (1 / (ζ_g * totalDragCoeff Cd0_g Cd_g p.1)) *
        (Real.log (ζ_g * totalDragCoeff Cd0_g Cd_g p.1 * p.2 + v_g0⁻¹) + Real.log v_g0) by
      funext ⟨u, t⟩; rw [bzbGuardArcLength_def, constControlArcLength_def, zero_add, sub_zero]]
    intro p hp
    have hCdp : 0 < totalDragCoeff Cd0_g Cd_g p.1 := totalDragCoeff_pos hCd0 hCd p.1
    have hden_ne : ζ_g * totalDragCoeff Cd0_g Cd_g p.1 * p.2 + v_g0⁻¹ ≠ 0 := by
      linarith [mul_nonneg (mul_pos hζ hCdp).le (hp.2 : 0 ≤ p.2), inv_pos.mpr hv0]
    have hc_prod : Continuous (fun q : ℝ × ℝ ↦ ζ_g * totalDragCoeff Cd0_g Cd_g q.1) :=
      continuous_const.mul (hCdt_cont.comp continuous_fst)
    exact ((continuousAt_const.div hc_prod.continuousAt (mul_pos hζ hCdp).ne').mul
      ((((hc_prod.mul continuous_snd).add continuous_const).continuousAt.log hden_ne).add
        continuousAt_const)).continuousWithinAt
  refine (harc_cont.smul (hdslope.comp_continuousOn
    (((continuous_const.mul continuous_fst).continuousOn).mul harc_cont))).congr
    fun ⟨u, t⟩ _ ↦ guardPos_eq_dslope hζ Cd0_g Cd_g v_g0 u t

end BZBTrajectories

/-! ### 3. Guard-Minimized BZB Flyby Value and Disappearance of Short-Branch Saddle Point -/

section BZBFlybyOptimization

/-- Exact BZB engagement flyby distance $\min_{t \in [0, t_f]} \|r_a(t) - r_g(t)\|$. -/
noncomputable def bzbFlybyDist (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g : ℝ) : ℝ :=
  runningMinSep (bzbAttackerPos Cd0_a Cd_a L L₁ L₂)
    (bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g) (bzbFinalTime Cd0_a Cd_a L L₁ L₂)

lemma bzbFlybyDist_def (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g : ℝ) :
    bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g =
      runningMinSep (bzbAttackerPos Cd0_a Cd_a L L₁ L₂)
        (bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g) (bzbFinalTime Cd0_a Cd_a L L₁ L₂) := by rfl

/-- Nonnegativity of `bzbFlybyDist`. -/
theorem bzbFlybyDist_nonneg (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g : ℝ) :
    0 ≤ bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g := runningMinSep_nonneg _ _ _

/-- Guard-minimized BZB flyby value $\inf_{u_g \in [-1, 1]} \mathrm{bzbFlybyDist}(\dots, u_g)$. -/
noncomputable def bzbGuardMinFlyby (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ : ℝ) : ℝ :=
  sInf (bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ '' Icc (-1 : ℝ) 1)

lemma bzbGuardMinFlyby_def (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ : ℝ) :
    bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ =
      sInf (bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ '' Icc (-1 : ℝ) 1) := by rfl

/-- Nonnegativity of `bzbGuardMinFlyby` and lower-bound property on `[-1, 1]`. -/
theorem bzbGuardMinFlyby_nonneg_and_le (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ : ℝ) :
    0 ≤ bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ ∧
      ∀ u_g ∈ Icc (-1 : ℝ) 1, bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ ≤
        bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g :=
  ⟨Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact bzbFlybyDist_nonneg _ _ _ _ _ _ _ _ _ u),
    fun u_g hu ↦ csInf_le
      ⟨0, by rintro _ ⟨u, -, rfl⟩; exact bzbFlybyDist_nonneg _ _ _ _ _ _ _ _ _ u⟩ ⟨u_g, hu, rfl⟩⟩

private theorem continuousOn_sInf_Icc {F : ℝ → ℝ → ℝ} {K : Set ℝ} {T : ℝ}
    (hK : IsCompact K) (hT : 0 ≤ T) (hF_nonneg : ∀ u ∈ K, ∀ t ∈ Icc 0 T, 0 ≤ F u t)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (K ×ˢ Icc 0 T)) :
    ContinuousOn (fun u ↦ sInf (F u '' Icc 0 T)) K := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc; rw [Metric.continuousOn_iff]
  intro u₁ hu₁ ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun u₂ hu₂ hdist ↦ ?_⟩
  have hle : ∀ a ∈ K, ∀ b ∈ K, dist a b < δ →
      sInf (F a '' Icc 0 T) - ε / 2 ≤ sInf (F b '' Icc 0 T) := fun a ha b hb hab ↦ by
    refine le_csInf ((nonempty_Icc.mpr hT).image _) ?_; rintro _ ⟨t, ht, rfl⟩
    have hpdist : dist (a, t) (b, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hab
    have hpt : |F a t - F b t| < ε / 2 := by
      simpa [Real.dist_eq] using hδ (a, t) ⟨ha, ht⟩ (b, t) ⟨hb, ht⟩ hpdist
    have hbdd : BddBelow (F a '' Icc 0 T) :=
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hF_nonneg a ha s hs⟩
    linarith [csInf_le hbdd ⟨t, ht, rfl⟩, (abs_lt.mp hpt).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hle u₁ hu₁ u₂ hu₂ (dist_comm u₂ u₁ ▸ hdist)],
    by linarith [hle u₂ hu₂ u₁ hu₁ hdist]⟩

/-- Continuity of the BZB flyby distance `u_g ↦ bzbFlybyDist ... u_g` on `[-1, 1]`. -/
theorem continuousOn_bzbFlybyDist {Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ : ℝ}
    (hCd0_a : 0 < Cd0_a) (hCd_a : 0 ≤ Cd_a)
    (hζ_g : 0 < ζ_g) (hCd0_g : 0 < Cd0_g) (hCd_g : 0 ≤ Cd_g) (hv_g0 : 0 < v_g0)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ContinuousOn (bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂) (Icc (-1 : ℝ) 1) := by
  set t_f := bzbFinalTime Cd0_a Cd_a L L₁ L₂
  obtain ⟨ht1, ht12, ht2f⟩ := bzbSwitchTimes_mono hCd0_a hCd_a hL₁ hL₂ L
  have ha : ContinuousOn (fun p : ℝ × ℝ ↦ bzbAttackerPos Cd0_a Cd_a L L₁ L₂ p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 t_f) :=
    (continuousOn_bzbAttackerPos hCd0_a hCd_a hL₁ hL₂ L).comp continuousOn_snd fun _ hp ↦ hp.2
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ bzbGuardPos ζ_g Cd0_g Cd_g v_g0 p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 t_f) :=
    (continuousOn_bzbGuardPos hζ_g hCd0_g hCd_g hv_g0).mono
      (prod_mono Subset.rfl Icc_subset_Ici_self)
  exact (continuousOn_sInf_Icc
    (F := fun u t ↦ ‖bzbAttackerPos Cd0_a Cd_a L L₁ L₂ t - bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u t‖)
    isCompact_Icc (by linarith) (fun _ _ _ _ ↦ norm_nonneg _)
    (continuous_norm.comp_continuousOn (ha.sub hg))).congr
    fun _ _ ↦ by rw [bzbFlybyDist_def, runningMinSep_def]

/-- Existence of an optimal Guard constant control $u_g^* \in [-1, 1]$ and flyby time
$t_{\mathrm{fb}} \in [0, t_f]$ attaining `bzbGuardMinFlyby`. -/
theorem exists_mem_Icc_eq_bzbGuardMinFlyby {Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ : ℝ}
    (hCd0_a : 0 < Cd0_a) (hCd_a : 0 ≤ Cd_a)
    (hζ_g : 0 < ζ_g) (hCd0_g : 0 < Cd0_g) (hCd_g : 0 ≤ Cd_g) (hv_g0 : 0 < v_g0)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ u_g ∈ Icc (-1 : ℝ) 1,
      bzbFlybyDist Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ u_g =
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ ∧
      ∃ t_fb ∈ Icc 0 (bzbFinalTime Cd0_a Cd_a L L₁ L₂),
        ‖bzbAttackerPos Cd0_a Cd_a L L₁ L₂ t_fb - bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g t_fb‖ =
          bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ L₂ := by
  have hcont := continuousOn_bzbFlybyDist hCd0_a hCd_a hζ_g hCd0_g hCd_g hv_g0 hL₁ hL₂ (L := L)
  obtain ⟨u_g, hu_g, heq⟩ := (isCompact_Icc.image_of_continuousOn hcont).sInf_mem
    ((nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).image _)
  rw [← bzbGuardMinFlyby_def] at heq
  obtain ⟨ht1, ht12, ht2f⟩ := bzbSwitchTimes_mono hCd0_a hCd_a hL₁ hL₂ L
  have hg_cont : ContinuousOn (bzbGuardPos ζ_g Cd0_g Cd_g v_g0 u_g)
      (Icc 0 (bzbFinalTime Cd0_a Cd_a L L₁ L₂)) :=
    (continuousOn_bzbGuardPos hζ_g hCd0_g hCd_g hv_g0).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hu_g, hs.1⟩
  obtain ⟨t_fb, ht_fb, hfb_eq⟩ := exists_mem_Icc_eq_runningMinSep_of_continuousOn (by linarith)
    (continuousOn_bzbAttackerPos hCd0_a hCd_a hL₁ hL₂ L) hg_cont
  rw [← bzbFlybyDist_def, heq] at hfb_eq
  exact ⟨u_g, hu_g, heq, t_fb, ht_fb, hfb_eq⟩

/-- Physically feasible BZB Attacker parameter locus. -/
def bzbFeasibleSet (L : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ‖bzbPivot L p.1 p.2‖ ^ 2 = 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}

@[simp, grind =] theorem mem_bzbFeasibleSet (L : ℝ) (p : ℝ × ℝ) :
    p ∈ bzbFeasibleSet L ↔ ‖bzbPivot L p.1 p.2‖ ^ 2 = 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- Feasibility of the long and short BZB branches when `0 ≤ bzbDiscriminant L L₁`. -/
theorem bzbBranches_mem_bzbFeasibleSet {L L₁ : ℝ}
    (hΔ : 0 ≤ bzbDiscriminant L L₁) (hL₁ : 0 ≤ L₁) :
    (0 ≤ bzbLongL2 L L₁ → (L₁, bzbLongL2 L L₁) ∈ bzbFeasibleSet L) ∧
      (0 ≤ bzbShortL2 L L₁ → (L₁, bzbShortL2 L L₁) ∈ bzbFeasibleSet L) :=
  ⟨fun h ↦ ⟨bzbPivot_norm_sq_bzbLongL2 hΔ, hL₁, h⟩,
    fun h ↦ ⟨bzbPivot_norm_sq_bzbShortL2 hΔ, hL₁, h⟩⟩

/-- Branch coincidence of `bzbGuardMinFlyby` whenever `bzbOffset L L₁ = 1`, specialized at
`L = √8, L₁ = bzbCriticalL1` and `√8 < L, L₁ = bzbLeftCoincidenceL1 L`. -/
theorem bzbGuardMinFlyby_branch_coincidence (Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 : ℝ) :
    (∀ {L L₁ : ℝ}, bzbOffset L L₁ = 1 →
      bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbShortL2 L L₁) =
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbLongL2 L L₁)) ∧
    ((bzbCriticalL1, bzbShortL2 (Real.sqrt 8) bzbCriticalL1) ∈ bzbFeasibleSet (Real.sqrt 8) ∧
      bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 (Real.sqrt 8) bzbCriticalL1
          (bzbShortL2 (Real.sqrt 8) bzbCriticalL1) =
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 (Real.sqrt 8) bzbCriticalL1
          (bzbLongL2 (Real.sqrt 8) bzbCriticalL1)) ∧
    (∀ {L : ℝ}, Real.sqrt 8 < L →
      (bzbLeftCoincidenceL1 L, bzbShortL2 L (bzbLeftCoincidenceL1 L)) ∈ bzbFeasibleSet L ∧
        0 < bzbShortL2 L (bzbLeftCoincidenceL1 L) ∧
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L (bzbLeftCoincidenceL1 L)
            (bzbShortL2 L (bzbLeftCoincidenceL1 L)) =
          bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L (bzbLeftCoincidenceL1 L)
            (bzbLongL2 L (bzbLeftCoincidenceL1 L))) := by
  have hgen : ∀ {L L₁ : ℝ}, bzbOffset L L₁ = 1 →
      bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbShortL2 L L₁) =
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbLongL2 L L₁) := by
    intro L L₁ hoff
    have hΔ : bzbDiscriminant L L₁ = 0 := (bzbDiscriminant_eq_zero_iff L L₁).mpr (Or.inl hoff)
    rw [(bzbShortL2_eq_bzbLongL2_iff (le_of_eq hΔ.symm)).mpr hΔ]
  refine ⟨hgen, ⟨(bzbBranches_mem_bzbFeasibleSet (by simp) bzbCriticalL1_mem_Ioo_pi.1.le).2
    (by simp), hgen bzbOffset_sqrt_eight_bzbCriticalL1⟩, fun {L} hL ↦ ?_⟩
  obtain ⟨hpos, _, _, _⟩ := bzbLeftCoincidenceL1_lt_bzbCriticalL1_lt_bzbRightCoincidenceL1 hL
  obtain ⟨_, hshort, hs_pos⟩ := bzbBranches_bzbLeftCoincidenceL1 hL
  have hoff := bzbOffset_bzbLeftCoincidenceL1 hL
  have hΔ : bzbDiscriminant L (bzbLeftCoincidenceL1 L) = 0 :=
    (bzbDiscriminant_eq_zero_iff L _).mpr (Or.inl hoff)
  exact ⟨(bzbBranches_mem_bzbFeasibleSet (le_of_eq hΔ.symm) hpos.le).2 (hshort ▸ hs_pos.le),
    hshort ▸ hs_pos, hgen hoff⟩

private theorem strictAntiOn_bzbCriticalFunc :
    StrictAntiOn bzbCriticalFunc (Ioc 0 bzbCriticalL1) := fun x hx y hy hxy ↦ by
  have hpi := bzbCriticalL1_mem_Ioo_pi_div_two
  have hy_lt_pi : y < Real.pi := by linarith [hy.2, hpi.2, Real.pi_pos]
  have hsin_pos_on : ∀ z, x ≤ z → z ≤ y → 0 < Real.sin z := fun z hxz hzy ↦
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hx.1 hxz) (lt_of_le_of_lt hzy hy_lt_pi)
  have hf_cont : ContinuousOn bzbCriticalFunc (Icc x y) := by
    rw [funext bzbCriticalFunc_def]
    exact (continuous_const.sub Real.continuous_cos).continuousOn.div
      Real.continuous_sin.continuousOn fun z hz ↦ (hsin_pos_on z hz.1 hz.2).ne'
  have hf_deriv : ∀ z ∈ Ioo x y,
      HasDerivAt bzbCriticalFunc ((1 - 3 * Real.cos z) / Real.sin z ^ 2) z := fun z hz ↦ by
    have hsin_ne := (hsin_pos_on z hz.1.le hz.2.le).ne'
    rw [funext bzbCriticalFunc_def]
    have hd := ((hasDerivAt_const z (3 : ℝ)).sub (Real.hasDerivAt_cos z)).div
      (Real.hasDerivAt_sin z) hsin_ne
    have hval : ((0 - -Real.sin z) * Real.sin z - (3 - Real.cos z) * Real.cos z) /
        Real.sin z ^ 2 = (1 - 3 * Real.cos z) / Real.sin z ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq z; field_simp [hsin_ne]; linear_combination hid
    exact hval ▸ hd
  obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope bzbCriticalFunc
    (fun z ↦ (1 - 3 * Real.cos z) / Real.sin z ^ 2) hxy hf_cont hf_deriv
  have hcos_gt : 1 / 3 < Real.cos z := by
    rw [← cos_bzbCriticalL1]
    exact Real.strictAntiOn_cos ⟨(lt_trans hx.1 hz.1).le, by linarith [hz.2, hy_lt_pi]⟩
      ⟨hpi.1.le, by linarith [hpi.2, Real.pi_pos]⟩ (lt_of_lt_of_le hz.2 hy.2)
  have hderiv_neg : (1 - 3 * Real.cos z) / Real.sin z ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (hsin_pos_on z hz.1.le hz.2.le))
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hderiv_neg; linarith

/-- Supercritical feasibility along the long-branch interval `[0, bzbLeftCoincidenceL1 L]`. -/
theorem bzbLongL2_mem_bzbFeasibleSet_of_mem_Icc_bzbLeftCoincidenceL1 {L L₁ : ℝ}
    (hL : Real.sqrt 8 < L) (hL₁ : L₁ ∈ Icc 0 (bzbLeftCoincidenceL1 L)) :
    0 < bzbLongL2 L L₁ ∧ (L₁, bzbLongL2 L L₁) ∈ bzbFeasibleSet L := by
  have hL_pos : 0 < L := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hL
  obtain ⟨ha_pos, ha_lt_c, hc_lt_b, hb_lt_max⟩ :=
    bzbLeftCoincidenceL1_lt_bzbCriticalL1_lt_bzbRightCoincidenceL1 hL
  have ha_lt_max : bzbLeftCoincidenceL1 L < bzbMaxL1 L :=
    lt_trans (lt_trans ha_lt_c hc_lt_b) hb_lt_max
  rcases eq_or_lt_of_le hL₁.1 with rfl | hL₁_pos
  · exact ⟨by simpa using hL_pos,
      (bzbBranches_mem_bzbFeasibleSet (by simp) le_rfl).1 (by simpa using hL_pos.le)⟩
  · rcases eq_or_lt_of_le hL₁.2 with rfl | hL₁_lt_a
    · obtain ⟨hlong, _, hs_pos⟩ := bzbBranches_bzbLeftCoincidenceL1 hL
      have hΔ : bzbDiscriminant L (bzbLeftCoincidenceL1 L) = 0 :=
        (bzbDiscriminant_eq_zero_iff L _).mpr (Or.inl (bzbOffset_bzbLeftCoincidenceL1 hL))
      exact ⟨hlong ▸ hs_pos,
        (bzbBranches_mem_bzbFeasibleSet (le_of_eq hΔ.symm) ha_pos.le).1 (hlong ▸ hs_pos.le)⟩
    · have hpi := bzbCriticalL1_mem_Ioo_pi_div_two
      have ha_pi : bzbLeftCoincidenceL1 L ∈ Ioo 0 Real.pi :=
        ⟨ha_pos, by linarith [ha_lt_c, hpi.2, Real.pi_pos]⟩
      have hLa_eq : L = bzbCriticalFunc (bzbLeftCoincidenceL1 L) :=
        (bzbOffset_eq_one_iff_eq_bzbCriticalFunc ha_pi).mp (bzbOffset_bzbLeftCoincidenceL1 hL)
      have hoff_lt : bzbOffset L L₁ < 1 := by
        rw [bzbOffset_lt_one_iff_lt_bzbCriticalFunc ⟨hL₁_pos, lt_trans hL₁_lt_a ha_pi.2⟩, hLa_eq]
        exact strictAntiOn_bzbCriticalFunc ⟨hL₁_pos, (lt_trans hL₁_lt_a ha_lt_c).le⟩
          ⟨ha_pos, ha_lt_c.le⟩ hL₁_lt_a
      have hoff_gt : -1 < bzbOffset L L₁ := by
        linarith [bzbOffset_add_one_pos_of_mem_Ioo ⟨hL₁_pos, lt_trans hL₁_lt_a ha_lt_max⟩]
      have hΔ_pos : 0 < bzbDiscriminant L L₁ :=
        (bzbDiscriminant_pos_iff L L₁).mpr (abs_lt.mpr ⟨hoff_gt, hoff_lt⟩)
      have hL₁_lt_c : L₁ < bzbCriticalL1 := lt_trans hL₁_lt_a ha_lt_c
      have hcos_gt : 1 / 3 < Real.cos L₁ := by
        rw [← cos_bzbCriticalL1]
        exact Real.strictAntiOn_cos ⟨hL₁_pos.le, by linarith [hpi.2, Real.pi_pos]⟩
          ⟨hpi.1.le, by linarith [hpi.2, Real.pi_pos]⟩ hL₁_lt_c
      have hsin_lt : Real.sin L₁ < Real.sqrt 8 / 3 := by
        rw [← sin_bzbCriticalL1]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (lt_trans hL₁_lt_c hpi.2).le⟩
          ⟨by linarith [Real.pi_pos], hpi.2.le⟩ hL₁_lt_c
      have hlong_pos : 0 < bzbLongL2 L L₁ := by
        rw [bzbLongL2_def, bzbMidpoint_def]; nlinarith [Real.sqrt_pos.mpr hΔ_pos]
      exact ⟨hlong_pos, (bzbBranches_mem_bzbFeasibleSet hΔ_pos.le hL₁_pos.le).1 hlong_pos.le⟩

/-- Short-branch saddle disappearance theorem: whenever `bzbOffset L L₁_c = 1` and feasible points
`(L₁, bzbLongL2 L L₁)` achieve strictly larger `bzbGuardMinFlyby` arbitrarily close to `L₁_c`,
`(L₁_c, bzbShortL2 L L₁_c)` is not a local maximum on `bzbFeasibleSet L`. -/
theorem not_isLocalMaxOn_bzbShortL2_of_bzbOffset_eq_one
    {Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁_c : ℝ} (hoff : bzbOffset L L₁_c = 1)
    (hfreq : ∃ᶠ L₁ in 𝓝 L₁_c, (L₁, bzbLongL2 L L₁) ∈ bzbFeasibleSet L ∧
      bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁_c (bzbLongL2 L L₁_c) <
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbLongL2 L L₁)) :
    ¬ IsLocalMaxOn
        (fun p : ℝ × ℝ ↦ bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L p.1 p.2)
        (bzbFeasibleSet L) (L₁_c, bzbShortL2 L L₁_c) := by
  have hΔ : bzbDiscriminant L L₁_c = 0 := (bzbDiscriminant_eq_zero_iff L L₁_c).mpr (Or.inl hoff)
  have hbranch : bzbShortL2 L L₁_c = bzbLongL2 L L₁_c :=
    (bzbShortL2_eq_bzbLongL2_iff (le_of_eq hΔ.symm)).mpr hΔ
  have hlong_cont : Continuous (fun L₁ : ℝ ↦ (L₁, bzbLongL2 L L₁)) := by
    refine continuous_id.prodMk ?_
    rw [show bzbLongL2 L = fun x ↦ (L * Real.cos x - Real.sin x) +
      Real.sqrt (1 - (L * Real.sin x + Real.cos x - 2) ^ 2) by
      funext x; rw [bzbLongL2_def, bzbMidpoint_def, bzbDiscriminant_def, bzbOffset_def]]
    exact ((continuous_const.mul Real.continuous_cos).sub Real.continuous_sin).add
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((((continuous_const.mul Real.continuous_sin).add Real.continuous_cos).sub
          continuous_const).pow 2)))
  intro hmax; rw [hbranch] at hmax
  have hpull := hlong_cont.continuousAt.eventually (eventually_nhdsWithin_iff.mp hmax)
  obtain ⟨L₁, ⟨hfeas, hgt⟩, hle⟩ := (hfreq.and_eventually hpull).exists
  linarith [hle hfeas]

/-- Pathwise corollary of `not_isLocalMaxOn_bzbShortL2_of_bzbOffset_eq_one` along convex
combinations `(1 - s) * L₁_c + s * L₁_Δ` for `s ∈ (0, 1]`. -/
theorem not_isLocalMaxOn_bzbShortL2_of_strict_path
    {Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁_c L₁_Δ : ℝ}
    (hoff : bzbOffset L L₁_c = 1) (hne : L₁_Δ ≠ L₁_c)
    (hpath : ∀ s ∈ Ioc (0 : ℝ) 1, let L₁ := (1 - s) * L₁_c + s * L₁_Δ
      (L₁, bzbLongL2 L L₁) ∈ bzbFeasibleSet L ∧
        bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁_c (bzbLongL2 L L₁_c) <
          bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L L₁ (bzbLongL2 L L₁)) :
    ¬ IsLocalMaxOn
        (fun p : ℝ × ℝ ↦ bzbGuardMinFlyby Cd0_a Cd_a ζ_g Cd0_g Cd_g v_g0 L p.1 p.2)
        (bzbFeasibleSet L) (L₁_c, bzbShortL2 L L₁_c) := by
  refine not_isLocalMaxOn_bzbShortL2_of_bzbOffset_eq_one hoff ?_
  rw [Filter.Frequently]; intro hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdiff_pos : 0 < |L₁_Δ - L₁_c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let s := min (1 : ℝ) (ε / (2 * |L₁_Δ - L₁_c|))
  have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  have hdist : dist ((1 - s) * L₁_c + s * L₁_Δ) L₁_c < ε := by
    rw [Real.dist_eq, show (1 - s) * L₁_c + s * L₁_Δ - L₁_c = s * (L₁_Δ - L₁_c) by ring,
      abs_mul, abs_of_pos hs_mem.1]
    calc s * |L₁_Δ - L₁_c|
        ≤ (ε / (2 * |L₁_Δ - L₁_c|)) * |L₁_Δ - L₁_c| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdiff_pos.le
      _ = ε / 2 := by field_simp [hdiff_pos.ne']
      _ < ε := half_lt_self hε
  exact hball hdist (hpath s hs_mem)

end BZBFlybyOptimization

/-! ### 4. BZB Jacobian-Transpose Costate Sensitivity Equations -/

section BZBCostateSensitivity

/-- Eight-dimensional real Hilbert space of two-player planar kinematic states
$[r_a^T, r_g^T, v_a^T, v_g^T]^T$ equipped with the Euclidean $L^2$ inner product. -/
abbrev BZBKinState : Type :=
  PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))

/-- Constructs a `BZBKinState` from planar positions and velocities `(r_a, r_g, v_a, v_g)`. -/
def bzbKinState (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) : BZBKinState :=
  WithLp.toLp 2 ![r_a, r_g, v_a, v_g]

lemma bzbKinState_def (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) :
    bzbKinState r_a r_g v_a v_g = WithLp.toLp 2 ![r_a, r_g, v_a, v_g] := by rfl

@[simp, grind =] theorem bzbKinState_ofLp_zero (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) :
    (bzbKinState r_a r_g v_a v_g).ofLp 0 = r_a := by rfl

@[simp, grind =] theorem bzbKinState_ofLp_one (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) :
    (bzbKinState r_a r_g v_a v_g).ofLp 1 = r_g := by rfl

@[simp, grind =] theorem bzbKinState_ofLp_two (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) :
    (bzbKinState r_a r_g v_a v_g).ofLp 2 = v_a := by rfl

@[simp, grind =] theorem bzbKinState_ofLp_three (r_a r_g v_a v_g : EuclideanSpace ℝ (Fin 2)) :
    (bzbKinState r_a r_g v_a v_g).ofLp 3 = v_g := by rfl

@[simp, grind =] theorem bzbKinState_zero : bzbKinState 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> rfl

/-- Coordinate decomposition of any `x : BZBKinState` into its four planar components. -/
theorem eq_bzbKinState_ofLp (x : BZBKinState) :
    x = bzbKinState (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) (x.ofLp 3) := by ext i j; fin_cases i <;> rfl

@[simp, grind =] theorem inner_bzbKinState
    (ra₁ rg₁ va₁ vg₁ ra₂ rg₂ va₂ vg₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (bzbKinState ra₁ rg₁ va₁ vg₁) (bzbKinState ra₂ rg₂ va₂ vg₂) =
      inner ℝ ra₁ ra₂ + inner ℝ rg₁ rg₂ + inner ℝ va₁ va₂ + inner ℝ vg₁ vg₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [add_assoc]

/-- Operator-algebraic equivalence between the pointwise first-order perturbation identity
`(K(t) δx₀)^T λ_kin + λ_μ (δx₀^T ∇μ(t)) = δx₀^T ∇μ(t_f)` and `K(t)^T λ_kin = ∇μ(t_f) - λ_μ ∇μ(t)`.
-/
theorem bzb_firstOrder_variation_iff_adjoint
    (K_t : BZBKinState →L[ℝ] BZBKinState) (grad_μ_t grad_μ_tf lamKin : BZBKinState) (lamMu : ℝ) :
    (∀ δx₀ : BZBKinState,
        inner ℝ (K_t δx₀) lamKin + lamMu * inner ℝ δx₀ grad_μ_t = inner ℝ δx₀ grad_μ_tf) ↔
      K_t.adjoint lamKin = grad_μ_tf - lamMu • grad_μ_t := by
  refine ⟨fun h ↦ ext_inner_left ℝ fun δx₀ ↦ ?_, fun hadj δx₀ ↦ ?_⟩
  · have hδ := h δx₀; rw [← K_t.adjoint_inner_right δx₀ lamKin] at hδ
    rw [inner_sub_right, inner_smul_right]; linarith
  · rw [← K_t.adjoint_inner_right δx₀ lamKin, hadj, inner_sub_right, inner_smul_right]; ring

/-- Chain-rule sensitivity theorem: given differentiable `Φ_t, μ_t, μ_tf` at `x₀`, the combined
value approximation `x ↦ ⟨Φ_t(x), lamKin⟩ + lamMu * μ_t(x)` matches `fderiv ℝ μ_tf x₀` iff
`K_t.adjoint lamKin = grad_μ_tf - lamMu • grad_μ_t`. -/
theorem hasFDerivAt_bzb_sensitivity_iff_adjoint
    {Φ_t : BZBKinState → BZBKinState} {K_t : BZBKinState →L[ℝ] BZBKinState}
    {μ_t μ_tf : BZBKinState → ℝ} {grad_μ_t grad_μ_tf x₀ : BZBKinState}
    (hΦ : HasFDerivAt Φ_t K_t x₀) (hμ_t : HasFDerivAt μ_t (innerSL ℝ grad_μ_t) x₀)
    (hμ_tf : HasFDerivAt μ_tf (innerSL ℝ grad_μ_tf) x₀) (lamKin : BZBKinState) (lamMu : ℝ) :
    (HasFDerivAt (fun x ↦ inner ℝ (Φ_t x) lamKin + lamMu * μ_t x) (fderiv ℝ μ_tf x₀) x₀ ↔
        (∀ δx₀ : BZBKinState,
          inner ℝ (K_t δx₀) lamKin + lamMu * inner ℝ δx₀ grad_μ_t = inner ℝ δx₀ grad_μ_tf)) ∧
      (HasFDerivAt (fun x ↦ inner ℝ (Φ_t x) lamKin + lamMu * μ_t x) (fderiv ℝ μ_tf x₀) x₀ ↔
        K_t.adjoint lamKin = grad_μ_tf - lamMu • grad_μ_t) := by
  have h1 : HasFDerivAt (fun x ↦ inner ℝ (Φ_t x) lamKin) ((innerSL ℝ lamKin).comp K_t) x₀ :=
    ((innerSL ℝ lamKin).hasFDerivAt.comp x₀ hΦ).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (real_inner_comm (Φ_t x) lamKin).symm)
  have h_lhs := h1.fun_add (hμ_t.const_mul lamMu)
  have hiff1 :
      HasFDerivAt (fun x ↦ inner ℝ (Φ_t x) lamKin + lamMu * μ_t x) (fderiv ℝ μ_tf x₀) x₀ ↔
        ∀ δx₀ : BZBKinState,
          inner ℝ (K_t δx₀) lamKin + lamMu * inner ℝ δx₀ grad_μ_t = inner ℝ δx₀ grad_μ_tf := by
    rw [hμ_tf.fderiv]
    refine ⟨fun h δx₀ ↦ ?_, fun h ↦ ?_⟩
    · simpa only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, real_inner_comm lamKin (K_t δx₀), real_inner_comm grad_μ_t δx₀,
        real_inner_comm grad_μ_tf δx₀] using ContinuousLinearMap.ext_iff.mp (h_lhs.unique h) δx₀
    · have hclm :
          (innerSL ℝ lamKin).comp K_t + lamMu • innerSL ℝ grad_μ_t = innerSL ℝ grad_μ_tf := by
        ext δx₀
        simpa only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
          smul_eq_mul, real_inner_comm lamKin (K_t δx₀), real_inner_comm grad_μ_t δx₀,
          real_inner_comm grad_μ_tf δx₀] using h δx₀
      rwa [← hclm]
  exact ⟨hiff1,
    hiff1.trans (bzb_firstOrder_variation_iff_adjoint K_t grad_μ_t grad_μ_tf lamKin lamMu)⟩

/-- Unique costate formula when the BZB Jacobian `K_t : BZBKinState ≃L[ℝ] BZBKinState` is
invertible: `K_t.adjoint lamKin = rhs` holds iff `lamKin = (K_t.symm).adjoint rhs`. -/
theorem bzb_costate_eq_symm_adjoint_iff
    (K_t : BZBKinState ≃L[ℝ] BZBKinState) (grad_μ_t grad_μ_tf lamKin : BZBKinState) (lamMu : ℝ) :
    (K_t : BZBKinState →L[ℝ] BZBKinState).adjoint lamKin = grad_μ_tf - lamMu • grad_μ_t ↔
      lamKin =
        (K_t.symm : BZBKinState →L[ℝ] BZBKinState).adjoint (grad_μ_tf - lamMu • grad_μ_t) := by
  have hcomp1 : ((K_t.symm : BZBKinState →L[ℝ] BZBKinState).adjoint).comp
      ((K_t : BZBKinState →L[ℝ] BZBKinState).adjoint) = ContinuousLinearMap.id ℝ BZBKinState := by
    rw [← ContinuousLinearMap.adjoint_comp, show (K_t : BZBKinState →L[ℝ] BZBKinState).comp
      (K_t.symm : BZBKinState →L[ℝ] BZBKinState) = ContinuousLinearMap.id ℝ BZBKinState by
      ext v; simp]
    exact ContinuousLinearMap.adjoint_id
  have hcomp2 : ((K_t : BZBKinState →L[ℝ] BZBKinState).adjoint).comp
      ((K_t.symm : BZBKinState →L[ℝ] BZBKinState).adjoint) =
      ContinuousLinearMap.id ℝ BZBKinState := by
    rw [← ContinuousLinearMap.adjoint_comp, show (K_t.symm : BZBKinState →L[ℝ] BZBKinState).comp
      (K_t : BZBKinState →L[ℝ] BZBKinState) = ContinuousLinearMap.id ℝ BZBKinState by
      ext v; simp]
    exact ContinuousLinearMap.adjoint_id
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact ContinuousLinearMap.ext_iff.mp hcomp2 _⟩
  simpa using (ContinuousLinearMap.ext_iff.mp hcomp1 lamKin).symm.trans
    (congrArg (K_t.symm : BZBKinState →L[ℝ] BZBKinState).adjoint h)

/-- Nullspace ambiguity of `K_t.adjoint`: two kinematic costate vectors have the same Jacobian-
transpose image iff their difference lies in `LinearMap.ker K_t.adjoint.toLinearMap`. -/
theorem bzb_adjoint_eq_iff_sub_mem_ker
    (K_t : BZBKinState →L[ℝ] BZBKinState) (lam₁ lam₂ : BZBKinState) :
    K_t.adjoint lam₁ = K_t.adjoint lam₂ ↔
      lam₁ - lam₂ ∈ LinearMap.ker K_t.adjoint.toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]

/-- Orthogonal decomposition of any kinematic costate vector across
`(LinearMap.ker K_t.adjoint.toLinearMap)ᗮ` and `LinearMap.ker K_t.adjoint.toLinearMap` via
`Submodule.starProjection`, preserving `K_t.adjoint` and splitting squared Euclidean norm. -/
theorem bzb_orthogonal_decomp_ker_adjoint
    (K_t : BZBKinState →L[ℝ] BZBKinState) (lamKin : BZBKinState) :
    let N : Submodule ℝ BZBKinState := LinearMap.ker K_t.adjoint.toLinearMap
    have : N.HasOrthogonalProjection := inferInstance
    have : Nᗮ.HasOrthogonalProjection := inferInstance
    lamKin = Nᗮ.starProjection lamKin + N.starProjection lamKin ∧
      Nᗮ.starProjection lamKin ∈ Nᗮ ∧ N.starProjection lamKin ∈ N ∧
      K_t.adjoint (Nᗮ.starProjection lamKin) = K_t.adjoint lamKin ∧
      ‖lamKin‖ ^ 2 = ‖Nᗮ.starProjection lamKin‖ ^ 2 + ‖N.starProjection lamKin‖ ^ 2 := by
  intro N _ _
  have hmem_orth := Submodule.starProjection_apply_mem Nᗮ lamKin
  have hmem_ker := Submodule.starProjection_apply_mem N lamKin
  have hsum : lamKin = Nᗮ.starProjection lamKin + N.starProjection lamKin := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  have hadj : K_t.adjoint (Nᗮ.starProjection lamKin) = K_t.adjoint lamKin := by
    have hker0 : K_t.adjoint (N.starProjection lamKin) = 0 := hmem_ker
    conv_rhs => rw [hsum]; rw [map_add, hker0, add_zero]
  have hinner0 : inner ℝ (Nᗮ.starProjection lamKin) (N.starProjection lamKin) = 0 :=
    (Submodule.mem_orthogonal' N _).mp hmem_orth _ hmem_ker
  have hpyth : ‖lamKin‖ ^ 2 = ‖Nᗮ.starProjection lamKin‖ ^ 2 + ‖N.starProjection lamKin‖ ^ 2 := by
    conv_lhs => rw [hsum]; rw [norm_add_sq_real, hinner0, mul_zero, add_zero]
  exact ⟨hsum, hmem_orth, hmem_ker, hadj, hpyth⟩

/-- Minimum-norm least-squares theorem: `lam₀ = (ker K_t.adjoint)ᗮ.starProjection lamPart` solves
`K_t.adjoint lam₀ = rhs` and uniquely minimizes `‖lamKin‖` among all solutions. -/
theorem bzb_min_norm_solution_ker_adjoint
    (K_t : BZBKinState →L[ℝ] BZBKinState) {lamPart rhs : BZBKinState}
    (hpart : K_t.adjoint lamPart = rhs) :
    let N : Submodule ℝ BZBKinState := LinearMap.ker K_t.adjoint.toLinearMap
    let lam₀ := Nᗮ.starProjection lamPart
    K_t.adjoint lam₀ = rhs ∧ lam₀ ∈ Nᗮ ∧
      ∀ lamKin : BZBKinState, K_t.adjoint lamKin = rhs →
        ‖lam₀‖ ≤ ‖lamKin‖ ∧ (‖lamKin‖ ≤ ‖lam₀‖ ↔ lamKin = lam₀) := by
  intro N lam₀
  obtain ⟨-, hlam₀_orth, -, hadj₀, -⟩ := bzb_orthogonal_decomp_ker_adjoint K_t lamPart
  rw [hpart] at hadj₀
  refine ⟨hadj₀, hlam₀_orth, fun lamKin hsol ↦ ?_⟩
  have hdiff_ker := (bzb_adjoint_eq_iff_sub_mem_ker K_t lamKin lam₀).mp (hsol.trans hadj₀.symm)
  have horth := (Submodule.mem_orthogonal' N lam₀).mp hlam₀_orth _ hdiff_ker
  have hpyth : ‖lamKin‖ ^ 2 = ‖lam₀‖ ^ 2 + ‖lamKin - lam₀‖ ^ 2 := by
    conv_lhs => rw [show lamKin = lam₀ + (lamKin - lam₀) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle : ‖lam₀‖ ≤ ‖lamKin‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖lamKin - lam₀‖])
  refine ⟨hle, ⟨fun hle' ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  have hsq_eq : ‖lamKin‖ ^ 2 = ‖lam₀‖ ^ 2 := by rw [le_antisymm hle' hle]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖lamKin - lam₀‖ ^ 2 = 0)))

/-- Pre-flyby BZB costate equation (`t ≤ t_fb`). -/
theorem bzb_costate_preFlyby_iff
    (K_t : BZBKinState →L[ℝ] BZBKinState) (grad_μ_t grad_μ_tf lamKin : BZBKinState)
    {τ t_fb t : ℝ} (ht : t ≤ t_fb) :
    (K_t.adjoint lamKin = grad_μ_tf - approxCostateMu τ t_fb t • grad_μ_t) ↔
      K_t.adjoint lamKin = grad_μ_tf - Real.exp ((t - t_fb) / τ) • grad_μ_t := by
  rw [approxCostateMu_of_le ht]

/-- Local post-flyby constancy `μ_t =ᶠ[𝓝 x₀] μ_tf` implies `grad_μ_t = grad_μ_tf`. -/
theorem bzb_grad_eq_of_eventuallyEq
    {μ_t μ_tf : BZBKinState → ℝ} {grad_μ_t grad_μ_tf x₀ : BZBKinState} (heq : μ_t =ᶠ[𝓝 x₀] μ_tf)
    (hμ_t : HasFDerivAt μ_t (innerSL ℝ grad_μ_t) x₀)
    (hμ_tf : HasFDerivAt μ_tf (innerSL ℝ grad_μ_tf) x₀) : grad_μ_t = grad_μ_tf :=
  ext_inner_right ℝ fun v ↦ ContinuousLinearMap.ext_iff.mp
    ((hμ_t.congr_of_eventuallyEq heq.symm).unique hμ_tf) v

/-- Post-flyby BZB costate characterization (`t_fb < t` and `grad_μ_t = grad_μ_tf`). -/
theorem bzb_costate_postFlyby_ker_and_minNorm
    (K_t : BZBKinState →L[ℝ] BZBKinState) {grad_μ_t grad_μ_tf : BZBKinState}
    {τ t_fb t : ℝ} (ht : t_fb < t) (hgrad : grad_μ_t = grad_μ_tf) :
    grad_μ_tf - approxCostateMu τ t_fb t • grad_μ_t = 0 ∧
      (∀ lamKin : BZBKinState,
        (K_t.adjoint lamKin = grad_μ_tf - approxCostateMu τ t_fb t • grad_μ_t ↔
          lamKin ∈ LinearMap.ker K_t.adjoint.toLinearMap)) ∧
      (LinearMap.ker K_t.adjoint.toLinearMap)ᗮ.starProjection (0 : BZBKinState) = 0 ∧
      ∀ lamKin : BZBKinState,
        K_t.adjoint lamKin = grad_μ_tf - approxCostateMu τ t_fb t • grad_μ_t →
          (‖lamKin‖ ≤ 0 ↔ lamKin = 0) := by
  have hrhs : grad_μ_tf - approxCostateMu τ t_fb t • grad_μ_t = 0 := by
    rw [approxCostateMu_of_gt ht, hgrad, one_smul, sub_self]
  exact ⟨hrhs, fun _ ↦ by rw [hrhs]; rfl, map_zero _,
    fun _ _ ↦ ⟨fun h ↦ norm_le_zero_iff.mp h, fun h ↦ by simp [h]⟩⟩

/-- Terminal BZB costate transversality at `t_f > t_fb` with `φ_va = φ_vg = 0`. -/
theorem bzb_costate_terminal_transversality
    (K_tf : BZBKinState →L[ℝ] BZBKinState) (grad_μ_tf : BZBKinState)
    (v_a_tf v_g_tf : EuclideanSpace ℝ (Fin 2)) {τ t_fb t_f : ℝ} (htf : t_fb < t_f) :
    let lamKin : BZBKinState := 0
    K_tf.adjoint lamKin = grad_μ_tf - approxCostateMu τ t_fb t_f • grad_μ_tf ∧
      approxCostateMu τ t_fb t_f = 1 ∧ lamKin.ofLp 1 = 0 ∧
      lamKin.ofLp 2 = (0 : ℝ) • ((1 / ‖v_a_tf‖) • v_a_tf) ∧
      lamKin.ofLp 3 = -(0 : ℝ) • ((1 / ‖v_g_tf‖) • v_g_tf) := by
  intro lamKin; rw [approxCostateMu_of_gt htf, one_smul, sub_self]; simp [lamKin]

end BZBCostateSensitivity

end Papers.arxiv_2606_13012.Dynamics

end
