module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21580.ConditionalInvariance
public import Papers.arxiv_2609_21580.ConservatismAndTilt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full-Order Wrench-Rate Chain Rule and 6-DOF Articulated Octorotor Witness

Complements the general theorems of Silano and Saska (`arXiv:2609.21580v1`) with:

1. Global $C^1$ differentiability of the signed-quadratic thrust map $\phi(r) = r|r|$ across all
   spin signs (including zero crossings) and the exact time-derivative chain rule
   $\dot{w} = J_v(v,\alpha)\dot{v} + J_\alpha(v,\alpha)\dot{\alpha}$.
2. Monotonicity of symmetric spin-acceleration capacity $\bar{a}_i(v_i)$ on $[0, \infty)$.
3. An explicit 6-DOF, 8-rotor articulated vehicle (`ArticulatedMultirotor 6 8`) jointly
   inhabiting `PositiveActuators`, full wrench-matrix row rank $6$, `IsRegularConstrainedMax` at
   $v^\star$ with a two-dimensional constant-wrench motor null space $\ker J_v$, vanishing
   motor-only ascent $\gamma = 0$, strictly positive articulated ascent $\gamma_{\mathrm{art}} > 0$,
   strictly positive feasibility margin $\rho_{\mathrm{CBF}} > 0$, and closed-loop forward
   invariance on $[0, T]$.

## Main declarations

- `Papers.arxiv_2609_21580.hasDerivAt_phi`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasDerivAt_wrench`: global differentiability of
  $\phi(r) = r|r|$ and the wrench-rate Jacobian chain rule
  $\dot{w} = J_v\dot{v} + J_\alpha\dot{\alpha}$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.aBar_antitoneOn_nonneg`: antitone decrease of
  $\bar{a}_i(v_i)$ with rotor speed on $[0, \infty)$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.octorotorVehicle`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.octorotor_joint_certificate_witness`: concrete
  6-DOF, 8-rotor articulated multirotor witness jointly satisfying the degeneracy, articulated
  ascent, QP feasibility margin, and closed-loop barrier invariance theorems.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{eq:abar}`, `\label{eq:wrenchrate}`: monotonicity of $\bar{a}_i(v_i)$ from rest to
  saturation and the wrench-rate Jacobian chain rule $\dot{w} = J_v\dot{v} + J_\alpha\dot{\alpha}$.
- `\label{prop:degeneracy}`,
  `\label{sec:sim}`: joint 6-DOF ($m = 6, n = 8$) verification of zero-sum motor degeneracy
  ($\dim \ker J_v \ge 2$, $\gamma = 0$), positive articulated ascent ($\gamma_{\mathrm{art}} > 0$),
  positive feasibility margin ($\rho_{\mathrm{CBF}} > 0$), and closed-loop barrier invariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix Topology

section WrenchRateChainRule

/-- The signed-quadratic thrust nonlinearity $\phi(r) = r|r|$ is differentiable everywhere on
$\mathbb{R}$ (including at the zero crossing $r = 0$) with derivative $2|r|$. -/
theorem hasDerivAt_phi (r : ℝ) : HasDerivAt phi (2 * |r|) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : phi =ᶠ[𝓝 r] fun t : ℝ ↦ -(t ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
      exact phi_of_nonpos (le_of_lt ht)
    have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hr]
    ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hzero : (2 : ℝ) * |(0 : ℝ)| = 0 := by simp
    rw [hzero]
    have habs : Filter.Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine Filter.Tendsto.congr' ?_ habs
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    rw [slope_def_field, phi_def, phi_zero, sub_zero, sub_zero,
      mul_comm t |t|, mul_div_cancel_right₀ _ hne]
  · have hev : phi =ᶠ[𝓝 r] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      exact phi_of_nonneg (le_of_lt ht)
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hr]

namespace ArticulatedMultirotor

variable {m n : ℕ}

/-- For $b_i \ge 0$ and $J_{m,i} > 0$, the symmetric spin-acceleration capacity
$\bar{a}_i(v_i) = (\bar{\tau}_i - b_i v_i^2)/J_{m,i}$ is antitone on $[0, \infty)$. -/
theorem aBar_antitoneOn_nonneg {V : ArticulatedMultirotor m n} {i : Fin n}
    (hj : 0 < V.jm i) (hb : 0 ≤ V.drag i) :
    AntitoneOn (V.aBar i) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [V.aBar_def, V.aBar_def]
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hmul : V.drag i * x ^ 2 ≤ V.drag i * y ^ 2 := mul_le_mul_of_nonneg_left hsq hb
  exact div_le_div_of_nonneg_right (sub_le_sub_left hmul _) hj.le

/-- Exact wrench-rate Jacobian chain rule: along differentiable spin and tilt trajectories
$v(t), \alpha(t)$, the body wrench $w(t) = A(\alpha(t))\phi(v(t))$ satisfies
$\dot{w}(t) = J_v(v(t),\alpha(t))\dot{v}(t) + J_\alpha(v(t),\alpha(t))\dot{\alpha}(t)$. -/
theorem hasDerivAt_wrench (V : ArticulatedMultirotor m n)
    {v α : ℝ → Fin n → ℝ} {v' α' : Fin n → ℝ} {t : ℝ}
    (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α t i))
    (hv : HasDerivAt v v' t) (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ V.wrench (v s) (α s))
      (V.jacV (v t) (α t) *ᵥ v' + V.jacAlpha (v t) (α t) *ᵥ α') t := by
  rw [hasDerivAt_pi]
  intro j
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s ↦ V.col i (α s i) j * phi (v s i))
        (V.jacV (v t) (α t) j i * v' i + V.jacAlpha (v t) (α t) j i * α' i) t := by
    intro i
    have hvi : HasDerivAt (fun s ↦ v s i) (v' i) t := (hasDerivAt_pi.mp hv) i
    have hαi : HasDerivAt (fun s ↦ α s i) (α' i) t := (hasDerivAt_pi.mp hα) i
    have hphi : HasDerivAt (fun s ↦ phi (v s i)) ((2 * |v t i|) * v' i) t := by
      simpa only [Function.comp_def] using (hasDerivAt_phi (v t i)).comp t hvi
    have hcj : HasDerivAt (fun s ↦ V.col i s j) (deriv (V.col i) (α t i) j) (α t i) :=
      (hasDerivAt_pi.mp (hcol i).hasDerivAt) j
    have hcol_t : HasDerivAt (fun s ↦ V.col i (α s i) j)
        (deriv (V.col i) (α t i) j * α' i) t := by
      simpa only [Function.comp_def] using hcj.comp t hαi
    convert hcol_t.fun_mul hphi using 1
    simp only [V.jacV_apply, V.jacAlpha_apply]
    ring
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Finset.sum_apply, V.wrench_apply]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

end ArticulatedMultirotor

end WrenchRateChainRule

section ArticulatedOctorotorWitness

namespace ArticulatedMultirotor

private noncomputable def octoCol (i : Fin 8) (s : ℝ) : Fin 6 → ℝ :=
  match i with
  | ⟨0, _⟩ => ![Real.cos s + Real.sin s, 0, 0, 1, 0, 0]
  | ⟨1, _⟩ => ![Real.cos s - Real.sin s, 0, 0, -1, 0, 0]
  | ⟨2, _⟩ => ![0, 1, 0, 0, 1, 0]
  | ⟨3, _⟩ => ![0, 1, 0, 0, -1, 0]
  | ⟨4, _⟩ => ![0, 0, 1, 0, 0, 1]
  | ⟨5, _⟩ => ![0, 0, 1, 0, 0, -1]
  | ⟨6, _⟩ => ![1, 0, 0, 0, 0, 0]
  | ⟨7, _⟩ => ![0, 1, 0, 0, 0, 0]

/-- Concrete 6-DOF, 8-rotor articulated multirotor (`m = 6, n = 8`) with six cant-coupled thrust
and moment arms plus two redundant force thrusters yielding a two-dimensional constant-wrench
motor null space. -/
noncomputable def octorotorVehicle : ArticulatedMultirotor 6 8 where
  jm := fun _ ↦ 1
  drag := fun _ ↦ 1
  tauBar := fun _ ↦ 3
  tauS := 1
  uBar := 1
  alphaMin := -1
  alphaMax := 1
  col := octoCol

private lemma octoCol_zero (i : Fin 8) :
    octoCol i 0 =
      match i with
      | ⟨0, _⟩ => ![1, 0, 0, 1, 0, 0]
      | ⟨1, _⟩ => ![1, 0, 0, -1, 0, 0]
      | ⟨2, _⟩ => ![0, 1, 0, 0, 1, 0]
      | ⟨3, _⟩ => ![0, 1, 0, 0, -1, 0]
      | ⟨4, _⟩ => ![0, 0, 1, 0, 0, 1]
      | ⟨5, _⟩ => ![0, 0, 1, 0, 0, -1]
      | ⟨6, _⟩ => ![1, 0, 0, 0, 0, 0]
      | ⟨7, _⟩ => ![0, 1, 0, 0, 0, 0] := by
  fin_cases i <;> simp [octoCol]

private lemma hasDerivAt_octoCol (i : Fin 8) :
    HasDerivAt (octoCol i)
      (if i = 0 then ![1, 0, 0, 0, 0, 0] else if i = 1 then ![-1, 0, 0, 0, 0, 0] else 0) 0 := by
  split_ifs with h0 h1
  · subst h0
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · simpa [octoCol] using (Real.hasDerivAt_cos (0 : ℝ)).fun_add (Real.hasDerivAt_sin (0 : ℝ))
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · subst h1
    rw [hasDerivAt_pi]
    intro j; fin_cases j
    · simpa [octoCol] using (Real.hasDerivAt_cos (0 : ℝ)).fun_sub (Real.hasDerivAt_sin (0 : ℝ))
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (-1 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [octoCol] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    all_goals
      rw [hasDerivAt_pi]
      intro j; fin_cases j <;> simpa [octoCol] using hasDerivAt_const (0 : ℝ) _

private lemma octorotor_positiveActuators : octorotorVehicle.PositiveActuators := by
  rw [octorotorVehicle.positiveActuators_iff]
  exact ⟨fun _ ↦ ⟨by norm_num [octorotorVehicle], by norm_num [octorotorVehicle],
    by norm_num [octorotorVehicle]⟩, by norm_num [octorotorVehicle],
    by norm_num [octorotorVehicle], by norm_num [octorotorVehicle]⟩

private lemma octorotor_vStar_eq_one (i : Fin 8) : octorotorVehicle.vStar i = 1 := by
  rw [octorotorVehicle.vStar_def, octorotorVehicle.vSat_def]
  have hdiv : octorotorVehicle.tauBar i / octorotorVehicle.drag i = 3 := by
    norm_num [octorotorVehicle]
  rw [hdiv, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]

private lemma octorotor_vStarVec_eq_ones : octorotorVehicle.vStarVec = fun _ ↦ 1 :=
  funext fun i ↦ octorotor_vStar_eq_one i

private lemma octorotor_rankA : (octorotorVehicle.wrenchMat 0).rank = 6 := by
  rw [← octorotorVehicle.surjective_mulVec_wrenchMat_iff_rank_eq]
  intro y
  refine ⟨![y 3, 0, (y 1 + y 4) / 2, (y 1 - y 4) / 2,
    (y 2 + y 5) / 2, (y 2 - y 5) / 2, y 0 - y 3, 0], ?_⟩
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, octorotorVehicle, octoCol_zero] <;>
    ring

private lemma octorotor_ker_basis :
    ∃ ξ₁ ξ₂ : Fin 8 → ℝ,
      ξ₁ ∈ octorotorVehicle.motorConstWrenchSet octorotorVehicle.vStarVec 0 ∧
      ξ₂ ∈ octorotorVehicle.motorConstWrenchSet octorotorVehicle.vStarVec 0 ∧
      LinearIndependent ℝ ![ξ₁, ξ₂] := by
  let ξ₁ : Fin 8 → ℝ := ![1, 1, 0, 0, 0, 0, -2, 0]
  let ξ₂ : Fin 8 → ℝ := ![0, 0, 1, 1, 0, 0, 0, -2]
  have ha2 : ∀ i : Fin 8, octorotorVehicle.aBar i (octorotorVehicle.vStarVec i) = 2 := fun i ↦ by
    rw [octorotorVehicle.vStarVec_apply,
      octorotorVehicle.aBar_vStar (octorotor_positiveActuators.tauBar_pos i).le
        (octorotor_positiveActuators.drag_pos i)]
    norm_num [octorotorVehicle]
  refine ⟨ξ₁, ξ₂, ?_, ?_, ?_⟩
  · rw [octorotorVehicle.mem_motorConstWrenchSet_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [octorotor_vStarVec_eq_ones]
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, octorotorVehicle, ξ₁, octoCol_zero]
      norm_num
    · rw [ha2]
      fin_cases i <;> norm_num [ξ₁]
  · rw [octorotorVehicle.mem_motorConstWrenchSet_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [octorotor_vStarVec_eq_ones]
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, octorotorVehicle, ξ₂, octoCol_zero]
      norm_num
    · rw [ha2]
      fin_cases i <;> norm_num [ξ₂]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_two, ξ₁, ξ₂] at h0 h2
    intro k
    fin_cases k <;> simp [h0, h2]

private lemma octorotor_gram_eq :
    octorotorVehicle.wrenchMat 0 * (octorotorVehicle.wrenchMat 0)ᵀ =
      Matrix.diagonal ![3, 3, 2, 2, 2, 2] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, octorotorVehicle, octoCol_zero] <;>
    norm_num

private lemma octorotor_gram_inv :
    (octorotorVehicle.wrenchMat 0 * (octorotorVehicle.wrenchMat 0)ᵀ)⁻¹ =
      Matrix.diagonal ![1 / 3, 1 / 3, 1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  rw [octorotor_gram_eq]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext j k
  fin_cases j <;> fin_cases k <;> simp

private lemma octorotor_wrenchMatDeriv_zero (j : Fin 6) :
    octorotorVehicle.wrenchMatDeriv 0 j 0 = (![1, 0, 0, 0, 0, 0] : Fin 6 → ℝ) j := by
  rw [octorotorVehicle.wrenchMatDeriv_apply]
  change deriv (octoCol 0) 0 j = _
  rw [(hasDerivAt_octoCol 0).deriv]
  simp

private lemma octorotor_coMetric_eq :
    octorotorVehicle.coMetric octorotorVehicle.vStarVec 0 =
      Matrix.diagonal ![48, 48, 32, 32, 32, 32] := by
  have hpsi4 : ∀ i : Fin 8, octorotorVehicle.psi i (octorotorVehicle.vStar i) = 4 := fun i ↦ by
    rw [octorotorVehicle.psi_def, octorotorVehicle.aBar_def, octorotor_vStar_eq_one i]
    change 1 ^ 2 * ((3 - 1 * 1 ^ 2) / 1) ^ 2 = 4
    ring
  have hpsi_mat : octorotorVehicle.psiDiag octorotorVehicle.vStarVec =
      (4 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext a b
    rw [octorotorVehicle.psiDiag_def, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp [hpsi4]
    · simp [hab]
  rw [octorotorVehicle.coMetric_eq_four_mul_psi, hpsi_mat, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, octorotor_gram_eq]
  ext j k
  fin_cases j <;> fin_cases k <;> simp <;> norm_num

private lemma octorotor_artAscentGamma_pos :
    let V := octorotorVehicle
    let v₀ := V.vStarVec
    0 < V.artAscentGamma (V.gradVReadiness v₀ 0) (V.gradAlphaReadiness v₀ 0) v₀ 0 := by
  intro V v₀
  have hV := octorotor_positiveActuators
  have hreg := V.isRegularConstrainedMax_vStarVec hV octorotor_rankA
  have hD := hreg.coMetric_posDef hV
  have hcert := V.certified_articulated_ascent_readiness hV hD
    ((V.mem_speedEnvelope_iff _).mp (V.vStarVec_mem_speedEnvelope hV))
  have hβ_pos : 0 < V.artFeasibilityBeta (V.gradVReadiness v₀ 0)
      (V.gradAlphaReadiness v₀ 0) v₀ 0 :=
    V.artFeasibilityBeta_pos_of_pos _ _
      (fun i ↦ V.aBar_pos_of_abs_lt_vSat (hV.jm_pos i) (hV.drag_pos i)
        (by
          rw [show v₀ i = V.vStar i from rfl,
            abs_of_pos (V.vStar_pos (hV.tauBar_pos i) (hV.drag_pos i))]
          exact V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i)))
      hV.uBar_pos.le
  have hgt0 : V.reducedTiltGrad (V.gradVReadiness v₀ 0)
      (V.gradAlphaReadiness v₀ 0) v₀ 0 0 = 2 / 3 := by
    have hgeom := V.reducedTiltGrad_vStarVec_eq_two_mul_inv hV
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) octorotor_rankA 0
    change V.reducedTiltGrad (V.gradVReadiness v₀ 0)
      (V.gradAlphaReadiness v₀ 0) v₀ 0 0 = _ at hgeom
    have hcol0 : V.col 0 0 = ![1, 0, 0, 1, 0, 0] := octoCol_zero 0
    have hderiv0 : deriv (V.col 0) 0 = ![1, 0, 0, 0, 0, 0] := by
      simpa [V, octorotorVehicle] using (hasDerivAt_octoCol 0).deriv
    rw [hgeom, octorotor_gram_inv, dotProduct, Fin.sum_univ_six]
    simp [Matrix.mulVec_diagonal, hcol0, hderiv0]
    norm_num
  have hl1_pos : 0 < l1Norm (V.reducedTiltGrad (V.gradVReadiness v₀ 0)
      (V.gradAlphaReadiness v₀ 0) v₀ 0) := by
    rw [l1Norm_def]
    exact lt_of_lt_of_le (by rw [hgt0]; norm_num)
      (Finset.single_le_sum (f := fun i ↦ |V.reducedTiltGrad (V.gradVReadiness v₀ 0)
        (V.gradAlphaReadiness v₀ 0) v₀ 0 i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 0))
  exact lt_of_lt_of_le (mul_pos (mul_pos hβ_pos hl1_pos) hV.uBar_pos) hcert

private lemma octorotor_barrier_pos :
    0 < octorotorVehicle.barrier 0 octorotorVehicle.vStarVec 0 := by
  rw [octorotorVehicle.barrier_def, sub_zero, octorotorVehicle.readinessLevel_def,
    octorotor_coMetric_eq, Matrix.det_diagonal, Fin.prod_univ_six]
  refine Real.log_pos ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

private lemma octorotor_trim_feasible :
    let V := octorotorVehicle
    let v₀ := V.vStarVec
    V.trimCommand v₀ 0 ∈ V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, 0) := by
  intro V v₀
  have hV := octorotor_positiveActuators
  have hD := (V.isRegularConstrainedMax_vStarVec hV octorotor_rankA).coMetric_posDef hV
  have hbar_pos : 0 < V.barrier 0 v₀ 0 := octorotor_barrier_pos
  have hcol_diff : ∀ i : Fin 8, DifferentiableAt ℝ (V.col i) (0 : ℝ) := fun i ↦
    (hasDerivAt_octoCol i).differentiableAt
  have hbar_diff : DifferentiableAt ℝ
      (fun z : (Fin 8 → ℝ) × (Fin 8 → ℝ) ↦ V.barrier 0 z.1 z.2) (v₀, 0) :=
    (V.hasFDerivAt_barrier 0 hD hcol_diff).differentiableAt
  rw [V.barrierFeasibleSetOf_def, V.mem_upcqpFeasibleSet_iff]
  refine ⟨?_, ?_⟩
  · rw [V.mem_commandBox_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hphi1 : phi (v₀ i) = 1 := by
        have hvi : v₀ i = 1 := congrFun octorotor_vStarVec_eq_ones i
        rw [hvi, phi_of_nonneg zero_le_one]
        norm_num
      simp [hphi1, V, octorotorVehicle]
    · simp [V, octorotorVehicle]
  · have hrate := V.fderiv_barrier_plantField 0 hbar_diff (V.trimCommand v₀ 0)
    simp only [V.plantField_trimCommand, Prod.mk_zero_zero, map_zero] at hrate
    rw [V.gradVOf_barrier, V.gradAlphaOf_barrier, ← V.aCBF_def, ← V.barrierDrift_def]
    linarith

private lemma octorotor_rho_pos :
    let V := octorotorVehicle
    let v₀ := V.vStarVec
    0 < V.barrierFeasibilityMargin 0 1 v₀ 0 := by
  intro V v₀
  have hV := octorotor_positiveActuators
  have hα₀_box : ∀ i : Fin 8, (0 : Fin 8 → ℝ) i ∈ Set.Icc V.alphaMin V.alphaMax := fun i ↦ by
    simp only [Pi.zero_apply, Set.mem_Icc, V, octorotorVehicle]; norm_num
  have hne_box : (V.commandBox 0).Nonempty := V.commandBox_nonempty hV hα₀_box
  have hbar_pos : 0 < V.barrier 0 v₀ 0 := octorotor_barrier_pos
  have hD := (V.isRegularConstrainedMax_vStarVec hV octorotor_rankA).coMetric_posDef hV
  have hbar_diff : DifferentiableAt ℝ
      (fun z : (Fin 8 → ℝ) × (Fin 8 → ℝ) ↦ V.barrier 0 z.1 z.2) (v₀, 0) :=
    (V.hasFDerivAt_barrier 0 hD fun i ↦ (hasDerivAt_octoCol i).differentiableAt).differentiableAt
  have hrate := V.fderiv_barrier_plantField 0 hbar_diff (V.trimCommand v₀ 0)
  simp only [V.plantField_trimCommand, Prod.mk_zero_zero, map_zero] at hrate
  rw [V.barrierFeasibilityMargin_def, V.feasibilityMargin_eq_closedForm hne_box]
  have hle := V.marginMaximizer_eval_eq_closedForm hne_box
    (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0)
  have hmem_trim :
      V.trimCommand v₀ 0 ∈ V.upcqpFeasibleSet 0
        (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0) := by
    have h : V.trimCommand v₀ 0 ∈
        V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, 0) :=
      octorotor_trim_feasible
    rw [V.barrierFeasibleSetOf_def] at h
    change V.trimCommand v₀ 0 ∈
      V.upcqpFeasibleSet 0
        (V.cbfRowVec (gradVOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))
          (gradAlphaOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0)))
        1 (V.barrier 0 v₀ 0)
        (V.barrierDriftOf v₀ 0 (gradVOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))
          (gradAlphaOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))) at h
    rwa [V.gradVOf_barrier, V.gradAlphaOf_barrier, ← V.aCBF_def, ← V.barrierDrift_def] at h
  have hmax_le :
      V.aCBF v₀ 0 ⬝ᵥ V.trimCommand v₀ 0 ≤
        V.aCBF v₀ 0 ⬝ᵥ V.marginMaximizer 0 (V.aCBF v₀ 0) := by
    have hf_cont : Continuous fun u : Fin 8 ⊕ Fin 8 → ℝ ↦
        V.aCBF v₀ 0 ⬝ᵥ u + 1 * V.barrier 0 v₀ 0 - V.barrierDrift v₀ 0 :=
      ((continuous_const.dotProduct continuous_id).add continuous_const).sub continuous_const
    have hbdd : BddAbove ((fun u : Fin 8 ⊕ Fin 8 → ℝ ↦
        V.aCBF v₀ 0 ⬝ᵥ u + 1 * V.barrier 0 v₀ 0 - V.barrierDrift v₀ 0) '' V.commandBox 0) :=
      ((V.isCompact_commandBox 0).image hf_cont).bddAbove
    have hsup := le_csSup hbdd
      ⟨V.trimCommand v₀ 0, ((V.mem_upcqpFeasibleSet_iff _ _ _ _ _ _).mp hmem_trim).1, rfl⟩
    rw [← V.feasibilityMargin_def, V.feasibilityMargin_eq_closedForm hne_box, ← hle] at hsup
    linarith
  linarith

private lemma octorotor_uStar_eq_trim :
    let V := octorotorVehicle
    let v₀ := V.vStarVec
    V.upcqpSolution 1 1 1 0 1 (V.wrench v₀ 0) (v₀, 0) = V.trimCommand v₀ 0 := by
  intro V v₀
  have hset_eq :
      V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, 0) =
        V.upcqpFeasibleSet 0 (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0) := by
    rw [V.barrierFeasibleSetOf_def]
    change V.upcqpFeasibleSet 0
      (V.cbfRowVec (gradVOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))
        (gradAlphaOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0)))
      1 (V.barrier 0 v₀ 0)
      (V.barrierDriftOf v₀ 0 (gradVOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))
        (gradAlphaOf (fun z ↦ V.barrier 0 z.1 z.2) (v₀, 0))) = _
    rw [V.gradVOf_barrier, V.gradAlphaOf_barrier, ← V.aCBF_def, ← V.barrierDrift_def]
  have hfeas0 : (V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, 0)).Nonempty :=
    ⟨V.trimCommand v₀ 0, octorotor_trim_feasible⟩
  have huniq := V.existsUnique_upcqp_minimizer (m := 6) (n := 8)
    (W := 1) (R := 1) Matrix.PosDef.one Matrix.PosDef.one v₀ 0
    (V.targetWrenchRate 1 (V.wrench v₀ 0) v₀ 0)
    (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0)
    (hset_eq ▸ hfeas0)
  have hspec := V.upcqpSolutionOf_spec (m := 6) (n := 8)
    (W := 1) (R := 1) Matrix.PosDef.one Matrix.PosDef.one
    (fun z ↦ V.barrier 0 z.1 z.2) 1 (fun z ↦ V.targetWrenchRate 1 (V.wrench v₀ 0) z.1 z.2)
    hfeas0
  rw [← V.upcqpSolution_def, hset_eq] at hspec
  have htrim_in :
      V.trimCommand v₀ 0 ∈ V.upcqpFeasibleSet 0
        (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0) :=
    hset_eq ▸ (octorotor_trim_feasible :
      V.trimCommand v₀ 0 ∈ V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, 0))
  have htrim_min :
      IsMinOn (V.upcqpObjective 1 1 v₀ 0 (V.targetWrenchRate 1 (V.wrench v₀ 0) v₀ 0))
        (V.upcqpFeasibleSet 0 (V.aCBF v₀ 0) 1 (V.barrier 0 v₀ 0) (V.barrierDrift v₀ 0))
        (V.trimCommand v₀ 0) := by
    intro u _
    have h0 : V.upcqpObjective 1 1 v₀ 0 (V.targetWrenchRate 1 (V.wrench v₀ 0) v₀ 0)
        (V.trimCommand v₀ 0) = 0 := by
      rw [V.upcqpObjective_def, V.targetWrenchRate_def]
      dsimp only
      rw [sub_self, smul_zero, sub_self,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
      have hMd : V.inputMapM v₀ 0 *ᵥ V.trimCommand v₀ 0 + V.driftVec v₀ 0 = 0 := by
        have := V.inputMapM_mulVec_add_driftVec_eq_plantField (v₀, 0) (V.trimCommand v₀ 0)
        rw [V.plantField_trimCommand, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at this
        exact this
      rw [hMd, sub_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
    have hnn : 0 ≤
        V.upcqpObjective 1 1 v₀ 0 (V.targetWrenchRate 1 (V.wrench v₀ 0) v₀ 0) u := by
      rw [V.upcqpObjective_def]
      exact add_nonneg
        (mul_nonneg (by norm_num) (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg _))
        (mul_nonneg (by norm_num) (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg _))
    exact h0.trans_le hnn
  exact huniq.unique hspec ⟨htrim_in, htrim_min⟩

/-- Joint 6-DOF ($m = 6, n = 8$) non-vacuity certificate on `octorotorVehicle`:
at $\alpha_0 = 0$ and $v_0 = v^\star$, the platform satisfies `PositiveActuators`, full row rank
$\mathrm{rank}\,A(\alpha_0) = 6$, `IsRegularConstrainedMax`, a two-dimensional constant-wrench
motor null space ($\xi_1, \xi_2 \in \mathrm{motorConstWrenchSet}$ linearly independent), zero
motor-only ascent $\gamma = 0$, strictly positive articulated ascent $\gamma_{\mathrm{art}} > 0$,
strictly positive CBF feasibility margin $\rho_{\mathrm{CBF}} > 0$, nonempty UPC-QP feasible set,
and closed-loop forward invariance on $[0, T]$ for every $T \ge 0$. -/
theorem octorotor_joint_certificate_witness :
    let V := octorotorVehicle
    let α₀ : Fin 8 → ℝ := 0
    let v₀ : Fin 8 → ℝ := V.vStarVec
    V.PositiveActuators ∧
      (V.wrenchMat α₀).rank = 6 ∧
      V.IsRegularConstrainedMax α₀ v₀ ∧
      (∃ ξ₁ ξ₂ : Fin 8 → ℝ,
        ξ₁ ∈ V.motorConstWrenchSet v₀ α₀ ∧
        ξ₂ ∈ V.motorConstWrenchSet v₀ α₀ ∧
        LinearIndependent ℝ ![ξ₁, ξ₂]) ∧
      V.motorAscentGamma (V.gradVReadiness v₀ α₀) v₀ α₀ = 0 ∧
      0 < V.artAscentGamma (V.gradVReadiness v₀ α₀) (V.gradAlphaReadiness v₀ α₀) v₀ α₀ ∧
      0 < V.barrierFeasibilityMargin 0 1 v₀ α₀ ∧
      (V.barrierFeasibleSetOf (fun z ↦ V.barrier 0 z.1 z.2) 1 (v₀, α₀)).Nonempty ∧
      ∀ T : ℝ, 0 ≤ T →
        ∃ x : ℝ → (Fin 8 → ℝ) × (Fin 8 → ℝ),
          ODE.IsLocalForwardODESol
            (V.closedLoopField (V.upcqpSolution 1 1 1 0 1 (V.wrench v₀ α₀)))
            {z | (V.coMetric z.1 z.2).PosDef} (v₀, α₀) T x ∧
          ∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrier 0 (x t).1 (x t).2 := by
  intro V α₀ v₀
  have hV := octorotor_positiveActuators
  have hreg := V.isRegularConstrainedMax_vStarVec hV octorotor_rankA
  have hD := hreg.coMetric_posDef hV
  have hbar_pos : 0 < V.barrier 0 v₀ α₀ := octorotor_barrier_pos
  refine ⟨hV, octorotor_rankA, hreg, octorotor_ker_basis,
    (V.zero_sum_authority_degeneracy hV hreg).2.2.2.2, octorotor_artAscentGamma_pos,
    octorotor_rho_pos, ⟨V.trimCommand v₀ α₀, octorotor_trim_feasible⟩, fun T hT ↦ ?_⟩
  have hfield0 : V.closedLoopField (V.upcqpSolution 1 1 1 0 1 (V.wrench v₀ α₀)) (v₀, α₀) = 0 := by
    rw [V.closedLoopField_def, octorotor_uStar_eq_trim, V.plantField_trimCommand]
    rfl
  refine ⟨fun _ ↦ (v₀, α₀), ⟨hT, rfl, fun _ _ ↦ hD, fun s _ ↦ ?_⟩,
    fun _ _ ↦ hbar_pos.le⟩
  rw [hfield0]
  exact hasDerivWithinAt_const s (Set.Icc 0 T) (v₀, α₀)

end ArticulatedMultirotor

end ArticulatedOctorotorWitness

end Papers.arxiv_2609_21580
