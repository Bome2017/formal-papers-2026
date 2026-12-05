module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. T. Feng, "Hidden Harmonic Structure,
   Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics", arXiv:2604.02533
   (v1), https://arxiv.org/abs/2604.02533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_02533/README.md.
-/

public import Papers.arxiv_2604_02533.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Energy-Based Harmonic Regularisation and Universal Damping

This module formalizes the exact energy-based harmonic regularisation of conservative contact
oscillators, the scale-invariance of physical observables with respect to the virtual reference
scales $(K, M)$, and the unique universal damping law for dissipative contact oscillators from
*Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*
(`arXiv:2604.02533v1`).
-/

public section

namespace Papers.arxiv_2604_02533

noncomputable section

open Set Filter Topology

/-! ### Energy Coordinate and Time-Reparametrisation Rate -/

/-- Energy coordinate $x(q) = \sqrt{2 U(q) / K}$ for virtual stiffness scale $K > 0$. -/
@[expose] def energyCoord (K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  Real.sqrt (2 * U q / K)

lemma energyCoord_def (K : ℝ) (U : ℝ → ℝ) :
    energyCoord K U = fun q ↦ Real.sqrt (2 * U q / K) := rfl

@[simp]
lemma energyCoord_apply (K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    energyCoord K U q = Real.sqrt (2 * U q / K) := rfl

/-- Instantaneous time-reparametrisation rate
$\frac{d\tau}{dt} = \sqrt{\frac{M}{m}} \frac{U'(q)}{\sqrt{2 K U(q)}}$. -/
@[expose] def timeReparamRate (m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  Real.sqrt (M / m) * (deriv U q / Real.sqrt (2 * K * U q))

lemma timeReparamRate_def (m M K : ℝ) (U : ℝ → ℝ) :
    timeReparamRate m M K U =
      fun q ↦ Real.sqrt (M / m) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

@[simp]
lemma timeReparamRate_apply (m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    timeReparamRate m M K U q =
      Real.sqrt (M / m) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

theorem energyCoord_zero {K : ℝ} {U : ℝ → ℝ} (hU0 : U 0 = 0) : energyCoord K U 0 = 0 := by
  simp [hU0]

theorem energyCoord_nonneg (K : ℝ) (U : ℝ → ℝ) (q : ℝ) : 0 ≤ energyCoord K U q :=
  Real.sqrt_nonneg _

theorem energyCoord_pos {K R : ℝ} {U : ℝ → ℝ} (hK : 0 < K)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    0 < energyCoord K U q := by
  rw [energyCoord_apply, Real.sqrt_pos]
  exact div_pos (mul_pos two_pos (hU.pos_of_mem_Ioo hq)) hK

/-- Potential-energy recovery identity $U(q) = \frac{1}{2} K x(q)^2$ on $[0, R)$. -/
theorem half_mul_sq_energyCoord {K R : ℝ} {U : ℝ → ℝ} (hK : 0 < K)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ico 0 R) :
    1 / 2 * K * energyCoord K U q ^ 2 = U q := by
  rw [energyCoord_apply,
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (hU.nonneg_of_mem_Ico hq)) hK.le)]
  have hK0 : K ≠ 0 := hK.ne'
  field_simp

private lemma mul_energyCoord_eq_sqrt {K : ℝ} (hK : 0 < K) (U : ℝ → ℝ) (q : ℝ) :
    K * energyCoord K U q = Real.sqrt (2 * K * U q) := by
  have hK0 : K ≠ 0 := hK.ne'
  calc
    K * energyCoord K U q
      = Real.sqrt (K ^ 2) * Real.sqrt (2 * U q / K) := by
          rw [Real.sqrt_sq hK.le, energyCoord_apply]
    _ = Real.sqrt (K ^ 2 * (2 * U q / K)) := (Real.sqrt_mul (sq_nonneg K) _).symm
    _ = Real.sqrt (2 * K * U q) := by congr 1; field_simp

private lemma sqrt_div_mul_sqrt_div_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le)]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have h1 : a / b * (b / a) = 1 := by field_simp
  rw [h1, Real.sqrt_one]

private lemma sqrt_two_mul_mul {K u : ℝ} (hK : 0 < K) :
    Real.sqrt (2 * K * u) = Real.sqrt K * Real.sqrt (2 * u) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [show 2 * K * u = K * (2 * u) by ring, Real.sqrt_mul hK.le]
  · have h1 : 2 * K * u ≤ 0 := by nlinarith
    have h2 : 2 * u ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, mul_zero]

/-- Derivative of the energy coordinate:
$\frac{dx}{dq}(q) = \frac{U'(q)}{\sqrt{2 K U(q)}}$ for $q \in (0, R)$. -/
theorem hasDerivAt_energyCoord {K R : ℝ} {U : ℝ → ℝ} (hK : 0 < K)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    HasDerivAt (energyCoord K U) (deriv U q / Real.sqrt (2 * K * U q)) q := by
  have harg_pos : 0 < 2 * U q / K := div_pos (mul_pos two_pos (hU.pos_of_mem_Ioo hq)) hK
  have hd_sqrt : HasDerivAt (energyCoord K U)
      ((2 * deriv U q / K) / (2 * Real.sqrt (2 * U q / K))) q :=
    (((hU.hasDerivAt_of_mem_Ioo hq).const_mul 2).div_const K).sqrt harg_pos.ne'
  convert hd_sqrt using 1
  rw [← mul_energyCoord_eq_sqrt hK U q, energyCoord_apply]
  have hK0 : K ≠ 0 := hK.ne'
  have hs0 : Real.sqrt (2 * U q / K) ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
  field_simp

theorem deriv_energyCoord {K R : ℝ} {U : ℝ → ℝ} (hK : 0 < K)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    deriv (energyCoord K U) q = deriv U q / Real.sqrt (2 * K * U q) :=
  (hasDerivAt_energyCoord hK hU hq).deriv

theorem deriv_energyCoord_pos {K R : ℝ} {U : ℝ → ℝ} (hK : 0 < K)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    0 < deriv (energyCoord K U) q := by
  rw [deriv_energyCoord hK hU hq]
  exact div_pos (hU.hDerivPos q hq)
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hK) (hU.pos_of_mem_Ioo hq)))

theorem timeReparamRate_eq_sqrt_mul_deriv_energyCoord {m M K R : ℝ} {U : ℝ → ℝ}
    (hK : 0 < K) (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    timeReparamRate m M K U q = Real.sqrt (M / m) * deriv (energyCoord K U) q := by
  rw [timeReparamRate_apply, deriv_energyCoord hK hU hq]

theorem timeReparamRate_pos {m M K R : ℝ} {U : ℝ → ℝ} (hm : 0 < m) (hM : 0 < M)
    (hK : 0 < K) (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    0 < timeReparamRate m M K U q := by
  rw [timeReparamRate_eq_sqrt_mul_deriv_energyCoord hK hU hq]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hM hm)) (deriv_energyCoord_pos hK hU hq)

/-! ### Time Reparametrisation and Exact Harmonic Regularisation (Theorem 2) -/

/-- Smooth time reparametrisation $\tau : I_t \to I_\tau$ with inverse
$t_{\mathrm{inv}} : I_\tau \to I_t$ satisfying
$\frac{d\tau}{dt}(t) = \sqrt{\frac{M}{m}} \frac{dx}{dq}(q(t))$ along a contact trajectory
$q(t) \in (0, R)$. -/
structure TimeReparametrisation (sys : ContactSystem) (R M K : ℝ) (q : ℝ → ℝ)
    (I_t : Set ℝ) (τ t_inv : ℝ → ℝ) (I_τ : Set ℝ) : Prop where
  /-- Positivity of the virtual reference mass $M > 0$. -/
  hM : 0 < M
  /-- Positivity of the virtual reference stiffness $K > 0$. -/
  hK : 0 < K
  /-- Physical time domain $I_t$ is open. -/
  hOpen_t : IsOpen I_t
  /-- Physical time domain $I_t$ is convex (an interval). -/
  hConvex_t : Convex ℝ I_t
  /-- Virtual time domain $I_\tau$ is open. -/
  hOpen_τ : IsOpen I_τ
  /-- Virtual time domain $I_\tau$ is convex (an interval). -/
  hConvex_τ : Convex ℝ I_τ
  /-- Trajectory remains in the positive contact interior $(0, R)$ on $I_t$. -/
  hRange_q : ∀ t ∈ I_t, q t ∈ Ioo 0 R
  /-- Forward reparametrisation maps $I_t$ into $I_\tau$. -/
  hMapsTo_τ : MapsTo τ I_t I_τ
  /-- Inverse reparametrisation maps $I_\tau$ into $I_t$. -/
  hMapsTo_inv : MapsTo t_inv I_τ I_t
  /-- Left inverse identity $t_{\mathrm{inv}}(\tau(t)) = t$ on $I_t$. -/
  hLeftInv : ∀ t ∈ I_t, t_inv (τ t) = t
  /-- Right inverse identity $\tau(t_{\mathrm{inv}}(\sigma)) = \sigma$ on $I_\tau$. -/
  hRightInv : ∀ σ ∈ I_τ, τ (t_inv σ) = σ
  /-- Reparametrisation derivative $\frac{d\tau}{dt}(t) = \sqrt{M/m}\, \frac{dx}{dq}(q(t))$. -/
  hDeriv_τ : ∀ t ∈ I_t,
    HasDerivAt τ (Real.sqrt (M / sys.m) * deriv (energyCoord K sys.U) (q t)) t

/-- Transformed trajectory $\tilde{x}(\sigma) = x(q(t_{\mathrm{inv}}(\sigma)))$ in regularised
coordinates. -/
@[expose] def transformedCoord (K : ℝ) (U q t_inv : ℝ → ℝ) (σ : ℝ) : ℝ :=
  energyCoord K U (q (t_inv σ))

lemma transformedCoord_def (K : ℝ) (U q t_inv : ℝ → ℝ) :
    transformedCoord K U q t_inv = fun σ ↦ energyCoord K U (q (t_inv σ)) := rfl

@[simp]
lemma transformedCoord_apply (K : ℝ) (U q t_inv : ℝ → ℝ) (σ : ℝ) :
    transformedCoord K U q t_inv σ = energyCoord K U (q (t_inv σ)) := rfl

theorem TimeReparametrisation.strictMonoOn_τ {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ) :
    StrictMonoOn τ I_t := by
  refine strictMonoOn_of_deriv_pos tr.hConvex_t
    (fun t ht ↦ (tr.hDeriv_τ t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [tr.hOpen_t.interior_eq] at ht
  rw [(tr.hDeriv_τ t ht).deriv,
    ← timeReparamRate_eq_sqrt_mul_deriv_energyCoord tr.hK hU (tr.hRange_q t ht)]
  exact timeReparamRate_pos sys.hm tr.hM tr.hK hU (tr.hRange_q t ht)

theorem TimeReparametrisation.continuousAt_inv {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ) {σ : ℝ} (hσ : σ ∈ I_τ) :
    ContinuousAt t_inv σ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t₀ : ℝ := t_inv σ
  have ht₀ : t₀ ∈ I_t := tr.hMapsTo_inv hσ
  have hτt₀ : τ t₀ = σ := tr.hRightInv σ hσ
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp tr.hOpen_t t₀ ht₀
  set δ : ℝ := min (r / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hε)
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hlo_mem : t₀ - δ ∈ I_t := hr_ball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hhi_mem : t₀ + δ ∈ I_t := hr_ball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hmono := tr.strictMonoOn_τ hU
  have hτ_lo : τ (t₀ - δ) < σ := hτt₀ ▸ hmono hlo_mem ht₀ (by linarith)
  have hτ_hi : σ < τ (t₀ + δ) := hτt₀ ▸ hmono ht₀ hhi_mem (by linarith)
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.isOpen_iff.mp tr.hOpen_τ σ hσ
  refine ⟨min η₀ (min (σ - τ (t₀ - δ)) (τ (t₀ + δ) - σ)),
    lt_min hη₀_pos (lt_min (by linarith) (by linarith)), fun σ' hσ' ↦ ?_⟩
  have hσ'_mem : σ' ∈ I_τ := hη₀_ball (lt_of_lt_of_le hσ' (min_le_left _ _))
  have hσ'_abs : |σ' - σ| < min (σ - τ (t₀ - δ)) (τ (t₀ + δ) - σ) :=
    Real.dist_eq σ' σ ▸ lt_of_lt_of_le hσ' (min_le_right _ _)
  rw [abs_lt] at hσ'_abs
  have hlo_lt : τ (t₀ - δ) < τ (t_inv σ') := by
    rw [tr.hRightInv σ' hσ'_mem]
    linarith [min_le_left (σ - τ (t₀ - δ)) (τ (t₀ + δ) - σ), hσ'_abs.1]
  have hhi_lt : τ (t_inv σ') < τ (t₀ + δ) := by
    rw [tr.hRightInv σ' hσ'_mem]
    linarith [min_le_right (σ - τ (t₀ - δ)) (τ (t₀ + δ) - σ), hσ'_abs.2]
  have ht'_mem : t_inv σ' ∈ I_t := tr.hMapsTo_inv hσ'_mem
  have ht'_gt : t₀ - δ < t_inv σ' := by
    rcases lt_trichotomy (t₀ - δ) (t_inv σ') with hlt | heq | hgt
    · exact hlt
    · linarith [congrArg τ heq]
    · linarith [hmono ht'_mem hlo_mem hgt]
  have ht'_lt : t_inv σ' < t₀ + δ := by
    rcases lt_trichotomy (t_inv σ') (t₀ + δ) with hlt | heq | hgt
    · exact hlt
    · linarith [congrArg τ heq]
    · linarith [hmono hhi_mem ht'_mem hgt]
  rw [Real.dist_eq, abs_lt]
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

theorem TimeReparametrisation.hasDerivAt_inv {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ) {σ : ℝ} (hσ : σ ∈ I_τ) :
    HasDerivAt t_inv ((timeReparamRate sys.m M K sys.U (q (t_inv σ)))⁻¹) σ := by
  have ht : t_inv σ ∈ I_t := tr.hMapsTo_inv hσ
  have hd_τ : HasDerivAt τ (timeReparamRate sys.m M K sys.U (q (t_inv σ))) (t_inv σ) := by
    convert tr.hDeriv_τ (t_inv σ) ht using 1
    exact timeReparamRate_eq_sqrt_mul_deriv_energyCoord tr.hK hU (tr.hRange_q (t_inv σ) ht)
  have hrate_ne : timeReparamRate sys.m M K sys.U (q (t_inv σ)) ≠ 0 :=
    (timeReparamRate_pos sys.hm tr.hM tr.hK hU (tr.hRange_q (t_inv σ) ht)).ne'
  refine HasDerivAt.of_local_left_inverse (tr.continuousAt_inv hU hσ) hd_τ hrate_ne ?_
  filter_upwards [tr.hOpen_τ.mem_nhds hσ] with σ' hσ'
  exact tr.hRightInv σ' hσ'

/-- First derivative $\tilde{x}'(\sigma) = \sqrt{m/M}\, \dot{q}(t_{\mathrm{inv}}(\sigma))$. -/
theorem hasDerivAt_transformedCoord {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t) {σ : ℝ} (hσ : σ ∈ I_τ) :
    HasDerivAt (transformedCoord K sys.U q t_inv)
      (Real.sqrt (sys.m / M) * deriv q (t_inv σ)) σ := by
  set t : ℝ := t_inv σ
  have ht : t ∈ I_t := tr.hMapsTo_inv hσ
  have hq_mem : q t ∈ Ioo 0 R := tr.hRange_q t ht
  have hcomp : HasDerivAt (transformedCoord K sys.U q t_inv)
      ((deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t))) *
        (deriv q t * (timeReparamRate sys.m M K sys.U (q t))⁻¹)) σ :=
    (hasDerivAt_energyCoord tr.hK hU hq_mem).comp σ
      ((hDeriv1 t ht).comp σ (tr.hasDerivAt_inv hU hσ))
  convert hcomp using 1
  have hrate_ne : timeReparamRate sys.m M K sys.U (q t) ≠ 0 :=
    (timeReparamRate_pos sys.hm tr.hM tr.hK hU hq_mem).ne'
  have h_inv_sqrt := sqrt_div_mul_sqrt_div_eq_one tr.hM sys.hm
  rw [timeReparamRate_apply] at hrate_ne ⊢
  calc
    Real.sqrt (sys.m / M) * deriv q t
      = (Real.sqrt (sys.m / M) * deriv q t) *
          ((Real.sqrt (M / sys.m) *
              (deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t)))) *
            (Real.sqrt (M / sys.m) *
              (deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t))))⁻¹) := by
          rw [mul_inv_cancel₀ hrate_ne, mul_one]
    _ = (Real.sqrt (M / sys.m) * Real.sqrt (sys.m / M)) *
          ((deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t))) *
            (deriv q t *
              (Real.sqrt (M / sys.m) *
                (deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t))))⁻¹)) := by ring
    _ = _ := by rw [h_inv_sqrt, one_mul]

/-- Kinematic velocity identity $\dot{q}(t) = \sqrt{\frac{M}{m}}\, \tilde{x}'(\tau(t))$. -/
theorem kinematic_velocity_eq {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t) {t : ℝ} (ht : t ∈ I_t) :
    deriv q t = Real.sqrt (M / sys.m) * deriv (transformedCoord K sys.U q t_inv) (τ t) := by
  rw [(hasDerivAt_transformedCoord hU tr hDeriv1 (tr.hMapsTo_τ ht)).deriv, tr.hLeftInv t ht,
    ← mul_assoc, sqrt_div_mul_sqrt_div_eq_one tr.hM sys.hm, one_mul]

/-- Transformed energy identity:
$H(q(t_{\mathrm{inv}}(\sigma)), m \dot{q}(t_{\mathrm{inv}}(\sigma))) =
\frac{1}{2} M \tilde{x}'(\sigma)^2 + \frac{1}{2} K \tilde{x}(\sigma)^2$. -/
theorem transformed_hamiltonian_eq {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t) {σ : ℝ} (hσ : σ ∈ I_τ) :
    contactHamiltonian sys (q (t_inv σ)) (sys.m * deriv q (t_inv σ)) =
      1 / 2 * M * deriv (transformedCoord K sys.U q t_inv) σ ^ 2 +
        1 / 2 * K * transformedCoord K sys.U q t_inv σ ^ 2 := by
  have ht : t_inv σ ∈ I_t := tr.hMapsTo_inv hσ
  rw [contactHamiltonian_apply, (hasDerivAt_transformedCoord hU tr hDeriv1 hσ).deriv,
    transformedCoord_apply,
    half_mul_sq_energyCoord tr.hK hU (Ioo_subset_Ico_self (tr.hRange_q _ ht)),
    mul_pow (Real.sqrt (sys.m / M)), Real.sq_sqrt (div_nonneg sys.hm.le tr.hM.le)]
  have hm0 : sys.m ≠ 0 := sys.hm.ne'
  have hM0 : M ≠ 0 := tr.hM.ne'
  field_simp

private lemma hasDerivAt_deriv_transformedCoord {sys : ContactSystem} {R M K : ℝ}
    {q a : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (a t) t) {σ : ℝ} (hσ : σ ∈ I_τ) :
    HasDerivAt (deriv (transformedCoord K sys.U q t_inv))
      (Real.sqrt (sys.m / M) *
        (a (t_inv σ) * (timeReparamRate sys.m M K sys.U (q (t_inv σ)))⁻¹)) σ := by
  have hd_prod :=
    ((hDeriv2 (t_inv σ) (tr.hMapsTo_inv hσ)).comp σ (tr.hasDerivAt_inv hU hσ)).const_mul
      (Real.sqrt (sys.m / M))
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [tr.hOpen_τ.mem_nhds hσ] with s hs
  exact (hasDerivAt_transformedCoord hU tr hDeriv1 hs).deriv

private lemma mass_mul_second_deriv_transformedCoord {sys : ContactSystem} {R M K : ℝ}
    {q a : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (a t) t) {σ : ℝ} (hσ : σ ∈ I_τ) :
    M * deriv (deriv (transformedCoord K sys.U q t_inv)) σ =
      (sys.m * a (t_inv σ)) *
        (Real.sqrt (2 * K * sys.U (q (t_inv σ))) / deriv sys.U (q (t_inv σ))) := by
  set t : ℝ := t_inv σ
  rw [(hasDerivAt_deriv_transformedCoord hU tr hDeriv1 hDeriv2 hσ).deriv, timeReparamRate_apply]
  have hm0 : sys.m ≠ 0 := sys.hm.ne'
  have hM0 : M ≠ 0 := tr.hM.ne'
  have h_eq : Real.sqrt (sys.m / M) = (Real.sqrt (M / sys.m))⁻¹ :=
    eq_inv_of_mul_eq_one_right (sqrt_div_mul_sqrt_div_eq_one tr.hM sys.hm)
  have h_ratio : Real.sqrt (sys.m / M) * (Real.sqrt (M / sys.m))⁻¹ = sys.m / M := by
    rw [h_eq, ← mul_inv, ← sq, Real.sq_sqrt (div_nonneg tr.hM.le sys.hm.le), inv_div]
  calc
    M * (Real.sqrt (sys.m / M) *
        (a t * (Real.sqrt (M / sys.m) * (deriv sys.U (q t) / Real.sqrt (2 * K * sys.U (q t))))⁻¹))
      = (M * (Real.sqrt (sys.m / M) * (Real.sqrt (M / sys.m))⁻¹)) * a t *
          (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) := by rw [mul_inv, inv_div]; ring
    _ = (sys.m * a t) * (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) := by
          rw [h_ratio]; field_simp

/-- **Theorem 2 (Exact Energy-Based Harmonic Regularisation)**:
Along every conservative contact trajectory $m \ddot{q} + U'(q) = 0$ in $(0, R)$, the transformed
coordinate $\tilde{x}(\sigma)$ satisfies the exact linear harmonic oscillator equation
$M \tilde{x}''(\sigma) + K \tilde{x}(\sigma) = 0$ uniformly on all of $I_\tau$ (including at
turning points where $\tilde{x}'(\sigma) = 0$). -/
theorem harmonic_regularisation {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (hmot : IsConservativeMotionOn sys R q I_t)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ) {σ : ℝ} (hσ : σ ∈ I_τ) :
    M * deriv (deriv (transformedCoord K sys.U q t_inv)) σ +
      K * transformedCoord K sys.U q t_inv σ = 0 := by
  have hq_mem : q (t_inv σ) ∈ Ioo 0 R := tr.hRange_q (t_inv σ) (tr.hMapsTo_inv hσ)
  rw [mass_mul_second_deriv_transformedCoord hU tr hmot.hDeriv1 hmot.hDeriv2 hσ,
    transformedCoord_apply, mul_energyCoord_eq_sqrt tr.hK sys.U (q (t_inv σ))]
  have hm0 : sys.m ≠ 0 := sys.hm.ne'
  have hU'_ne : deriv sys.U (q (t_inv σ)) ≠ 0 := (hU.hDerivPos (q (t_inv σ)) hq_mem).ne'
  field_simp; ring

/-- Converse of Theorem 2: if the transformed trajectory $\tilde{x}(\sigma)$ solves the linear
harmonic oscillator equation $M \tilde{x}''(\sigma) + K \tilde{x}(\sigma) = 0$ on $I_\tau$, then
the physical trajectory $q(t)$ solves $m \ddot{q}(t) + U'(q(t)) = 0$ on $I_t$. -/
theorem isConservativeMotionOn_of_harmonic {sys : ContactSystem} {R M K : ℝ}
    {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (hharm : ∀ σ ∈ I_τ,
      M * deriv (deriv (transformedCoord K sys.U q t_inv)) σ +
        K * transformedCoord K sys.U q t_inv σ = 0) :
    IsConservativeMotionOn sys R q I_t where
  hOpen := tr.hOpen_t
  hConvex := tr.hConvex_t
  hRange t ht := Ioo_subset_Ico_self (tr.hRange_q t ht)
  hDeriv1 := hDeriv1
  hDeriv2 t ht := by
    have hτt : τ t ∈ I_τ := tr.hMapsTo_τ ht
    have hq_mem : q t ∈ Ioo 0 R := tr.hRange_q t ht
    have heq := hharm (τ t) hτt
    rw [mass_mul_second_deriv_transformedCoord hU tr hDeriv1 hDeriv2 hτt,
      transformedCoord_apply, tr.hLeftInv t ht, mul_energyCoord_eq_sqrt tr.hK sys.U (q t)] at heq
    have hU'_ne : deriv sys.U (q t) ≠ 0 := (hU.hDerivPos (q t) hq_mem).ne'
    have hsU_ne : Real.sqrt (2 * K * sys.U (q t)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos tr.hK) (hU.pos_of_mem_Ioo hq_mem))).ne'
    have hprod :
        (sys.m * deriv (deriv q) t + deriv sys.U (q t)) *
          (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) = 0 := by
      convert heq using 1; field_simp
    have hnewt : sys.m * deriv (deriv q) t + deriv sys.U (q t) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (div_ne_zero hsU_ne hU'_ne)
    have hacc : deriv (deriv q) t = -(deriv sys.U (q t)) / sys.m :=
      eq_div_of_mul_eq sys.hm.ne' (by linarith)
    rw [← hacc]; exact hDeriv2 t ht

/-! ### Dissipative Extension and Unique Universal Damping Law (Theorem 3) -/

/-- Transformed damping coefficient
$C_*(q) = C(q) \sqrt{\frac{M}{m}} \frac{\sqrt{2 K U(q)}}{U'(q)}$. -/
@[expose] def transformedDamping (m M K : ℝ) (U C : ℝ → ℝ) (q : ℝ) : ℝ :=
  C q * Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)

lemma transformedDamping_def (m M K : ℝ) (U C : ℝ → ℝ) :
    transformedDamping m M K U C =
      fun q ↦ C q * Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q) := rfl

@[simp]
lemma transformedDamping_apply (m M K : ℝ) (U C : ℝ → ℝ) (q : ℝ) :
    transformedDamping m M K U C q =
      C q * Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q) := rfl

/-- Universal physical damping law
$C(q) = C_0 \sqrt{\frac{m}{M}} \frac{U'(q)}{\sqrt{2 K U(q)}}$. -/
@[expose] def universalDamping (m M K C₀ : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q))

lemma universalDamping_def (m M K C₀ : ℝ) (U : ℝ → ℝ) :
    universalDamping m M K C₀ U =
      fun q ↦ C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

@[simp]
lemma universalDamping_apply (m M K C₀ : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    universalDamping m M K C₀ U q =
      C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

theorem transformedDamping_eq_mul_inv_deriv_energyCoord {m M K R : ℝ} {U C : ℝ → ℝ}
    (hK : 0 < K) (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    transformedDamping m M K U C q =
      C q * Real.sqrt (M / m) * (deriv (energyCoord K U) q)⁻¹ := by
  rw [transformedDamping_apply, deriv_energyCoord hK hU hq, inv_div]

theorem universalDamping_eq_mul_deriv_energyCoord {m M K C₀ R : ℝ} {U : ℝ → ℝ}
    (hK : 0 < K) (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    universalDamping m M K C₀ U q =
      C₀ * Real.sqrt (m / M) * deriv (energyCoord K U) q := by
  rw [universalDamping_apply, deriv_energyCoord hK hU hq]

/-- Transformed dissipative ODE identity:
$M \tilde{x}''(\tau(t)) + C_*(q(t)) \tilde{x}'(\tau(t)) + K \tilde{x}(\tau(t)) =
(m \ddot{q}(t) + C(q(t)) \dot{q}(t) + U'(q(t))) \frac{\sqrt{2 K U(q(t))}}{U'(q(t))}$. -/
theorem dissipative_ode_transformed_eq {sys : ContactSystem} {R M K : ℝ}
    {q C : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (deriv (deriv q) t) t)
    {t : ℝ} (ht : t ∈ I_t) :
    M * deriv (deriv (transformedCoord K sys.U q t_inv)) (τ t) +
        transformedDamping sys.m M K sys.U C (q t) *
          deriv (transformedCoord K sys.U q t_inv) (τ t) +
        K * transformedCoord K sys.U q t_inv (τ t) =
      (sys.m * deriv (deriv q) t + C (q t) * deriv q t + deriv sys.U (q t)) *
        (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) := by
  have hτt : τ t ∈ I_τ := tr.hMapsTo_τ ht
  have hq_mem : q t ∈ Ioo 0 R := tr.hRange_q t ht
  rw [mass_mul_second_deriv_transformedCoord hU tr hDeriv1 hDeriv2 hτt,
    (hasDerivAt_transformedCoord hU tr hDeriv1 hτt).deriv,
    transformedCoord_apply, tr.hLeftInv t ht,
    transformedDamping_apply, mul_energyCoord_eq_sqrt tr.hK sys.U (q t)]
  have hU'_ne : deriv sys.U (q t) ≠ 0 := (hU.hDerivPos (q t) hq_mem).ne'
  have h_inv_sqrt := sqrt_div_mul_sqrt_div_eq_one tr.hM sys.hm
  calc
    (sys.m * deriv (deriv q) t) * (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) +
        C (q t) * Real.sqrt (M / sys.m) *
          (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) *
          (Real.sqrt (sys.m / M) * deriv q t) +
        Real.sqrt (2 * K * sys.U (q t))
      = (sys.m * deriv (deriv q) t) * (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) +
          (Real.sqrt (M / sys.m) * Real.sqrt (sys.m / M)) *
            (C (q t) * deriv q t) * (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) +
          deriv sys.U (q t) * (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) := by
          rw [mul_div_cancel₀ _ hU'_ne]; ring
    _ = (sys.m * deriv (deriv q) t + C (q t) * deriv q t + deriv sys.U (q t)) *
          (Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t)) := by
          rw [h_inv_sqrt, one_mul]; ring

/-- Equivalence between the physical dissipative equation of motion and the transformed
dissipative oscillator equation. -/
theorem dissipative_ode_iff {sys : ContactSystem} {R M K : ℝ}
    {q C : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (deriv (deriv q) t) t)
    {t : ℝ} (ht : t ∈ I_t) :
    sys.m * deriv (deriv q) t + C (q t) * deriv q t + deriv sys.U (q t) = 0 ↔
      M * deriv (deriv (transformedCoord K sys.U q t_inv)) (τ t) +
        transformedDamping sys.m M K sys.U C (q t) *
          deriv (transformedCoord K sys.U q t_inv) (τ t) +
        K * transformedCoord K sys.U q t_inv (τ t) = 0 := by
  have hq_mem : q t ∈ Ioo 0 R := tr.hRange_q t ht
  rw [dissipative_ode_transformed_eq hU tr hDeriv1 hDeriv2 ht]
  have hfac_ne : Real.sqrt (2 * K * sys.U (q t)) / deriv sys.U (q t) ≠ 0 :=
    div_ne_zero
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos tr.hK) (hU.pos_of_mem_Ioo hq_mem))).ne'
      (hU.hDerivPos (q t) hq_mem).ne'
  exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_right hfac_ne⟩

private lemma transformedDamping_eq_iff_pointwise {m M K C₀ R : ℝ} {U C : ℝ → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hU : LocalContactPotential U R)
    {q : ℝ} (hq : q ∈ Ioo 0 R) :
    transformedDamping m M K U C q = C₀ ↔ C q = universalDamping m M K C₀ U q := by
  rw [transformedDamping_apply, universalDamping_apply]
  have hU'_ne : deriv U q ≠ 0 := (hU.hDerivPos q hq).ne'
  have hsU_ne : Real.sqrt (2 * K * U q) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hK) (hU.pos_of_mem_Ioo hq))).ne'
  have h_prod_one :
      (Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)) *
        (Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q))) = 1 := by
    calc
      (Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)) *
          (Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)))
        = (Real.sqrt (M / m) * Real.sqrt (m / M)) *
            ((Real.sqrt (2 * K * U q) / deriv U q) *
              (deriv U q / Real.sqrt (2 * K * U q))) := by ring
      _ = 1 := by
          rw [sqrt_div_mul_sqrt_div_eq_one hM hm, div_mul_div_cancel₀ hU'_ne, div_self hsU_ne,
            mul_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      C q = (C q * Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)) *
            (Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q))) := by
          rw [mul_assoc (C q), mul_assoc (C q), h_prod_one, mul_one]
      _ = C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) := by rw [h]; ring
  · rw [h]
    calc
      C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) *
          Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)
        = C₀ * ((Real.sqrt (M / m) * (Real.sqrt (2 * K * U q) / deriv U q)) *
            (Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)))) := by ring
      _ = C₀ := by rw [h_prod_one, mul_one]

/-- **Theorem 3 (Unique Universal Damping Law)**:
For $m, M, K, C_0 > 0$ and a contact potential $U$ on $[0, R)$, the transformed damping
coefficient equals the constant $C_0$ throughout $(0, R)$ if and only if $C(q)$ is given by
the universal damping law $C(q) = C_0 \sqrt{\frac{m}{M}} \frac{U'(q)}{\sqrt{2 K U(q)}}$. -/
theorem universal_damping_law_iff {m M K C₀ : ℝ} {U C : ℝ → ℝ} {R : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hC₀ : 0 < C₀)
    (hU : LocalContactPotential U R) :
    (∀ q ∈ Ioo 0 R, transformedDamping m M K U C q = C₀) ↔
      (∀ q ∈ Ioo 0 R, C q = universalDamping m M K C₀ U q) :=
  have _ := hC₀
  ⟨fun h q hq ↦ (transformedDamping_eq_iff_pointwise hm hM hK hU hq).mp (h q hq),
    fun h q hq ↦ (transformedDamping_eq_iff_pointwise hm hM hK hU hq).mpr (h q hq)⟩

/-- **Theorem 3 (Exact Dissipative Linearisation)**:
Under the universal damping law $C(q) = C_0 \sqrt{\frac{m}{M}} \frac{U'(q)}{\sqrt{2 K U(q)}}$,
a $C^2$ trajectory $q(t) \in (0, R)$ solves the nonlinear dissipative equation
$m \ddot{q} + C(q)\dot{q} + U'(q) = 0$ on $I_t$ if and only if $\tilde{x}(\sigma)$ solves the
exact linear spring–dashpot oscillator equation
$M \tilde{x}''(\sigma) + C_0 \tilde{x}'(\sigma) + K \tilde{x}(\sigma) = 0$ on $I_\tau$. -/
theorem dissipative_harmonic_linearisation_iff {sys : ContactSystem} {R M K C₀ : ℝ}
    {q C : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ}
    (hU : LocalContactPotential sys.U R)
    (tr : TimeReparametrisation sys R M K q I_t τ t_inv I_τ)
    (hC₀ : 0 < C₀)
    (hC : ∀ q' ∈ Ioo 0 R, C q' = universalDamping sys.m M K C₀ sys.U q')
    (hDeriv1 : ∀ t ∈ I_t, HasDerivAt q (deriv q t) t)
    (hDeriv2 : ∀ t ∈ I_t, HasDerivAt (deriv q) (deriv (deriv q) t) t) :
    IsDissipativeMotionOn sys R C q I_t ↔
      ∀ σ ∈ I_τ,
        M * deriv (deriv (transformedCoord K sys.U q t_inv)) σ +
          C₀ * deriv (transformedCoord K sys.U q t_inv) σ +
          K * transformedCoord K sys.U q t_inv σ = 0 := by
  have hCstar : ∀ q' ∈ Ioo 0 R, transformedDamping sys.m M K sys.U C q' = C₀ :=
    (universal_damping_law_iff sys.hm tr.hM tr.hK hC₀ hU).mpr hC
  have hm0 : sys.m ≠ 0 := sys.hm.ne'
  constructor
  · intro hmot σ hσ
    have ht : t_inv σ ∈ I_t := tr.hMapsTo_inv hσ
    have hacc : deriv (deriv q) (t_inv σ) =
        -(C (q (t_inv σ)) * deriv q (t_inv σ) + deriv sys.U (q (t_inv σ))) / sys.m :=
      (hmot.hDeriv2 (t_inv σ) ht).deriv
    have hphys : sys.m * deriv (deriv q) (t_inv σ) +
        C (q (t_inv σ)) * deriv q (t_inv σ) + deriv sys.U (q (t_inv σ)) = 0 := by
      rw [hacc]; field_simp; ring
    have hlin := (dissipative_ode_iff hU tr hDeriv1 hDeriv2 ht).mp hphys
    rwa [tr.hRightInv σ hσ, hCstar (q (t_inv σ)) (tr.hRange_q (t_inv σ) ht)] at hlin
  · intro hlin
    refine
      { hOpen := tr.hOpen_t
        hConvex := tr.hConvex_t
        hRange := tr.hRange_q
        hDeriv1 := hDeriv1
        hDeriv2 := fun t ht ↦ ?_ }
    have heq : M * deriv (deriv (transformedCoord K sys.U q t_inv)) (τ t) +
        transformedDamping sys.m M K sys.U C (q t) *
          deriv (transformedCoord K sys.U q t_inv) (τ t) +
        K * transformedCoord K sys.U q t_inv (τ t) = 0 := by
      rw [hCstar (q t) (tr.hRange_q t ht)]
      exact hlin (τ t) (tr.hMapsTo_τ ht)
    have hphys := (dissipative_ode_iff hU tr hDeriv1 hDeriv2 ht).mpr heq
    have hacc : deriv (deriv q) t = -(C (q t) * deriv q t + deriv sys.U (q t)) / sys.m :=
      eq_div_of_mul_eq hm0 (by linarith)
    rw [← hacc]; exact hDeriv2 t ht

/-! ### Scale Invariance of Damping Law and Safe Timestep Bound (Section 5 Remark) -/

/-- For a fixed damping ratio $\zeta_0 = C_0 / (2\sqrt{M K})$, the physical universal damping
coefficient $C(q) = 2 \zeta_0 \sqrt{m} \frac{U'(q)}{\sqrt{2 U(q)}}$ is strictly independent
of the virtual reference scales $(K, M)$. -/
theorem universalDamping_scale_invariant {m K₁ M₁ K₂ M₂ ζ₀ R : ℝ} {U : ℝ → ℝ}
    (hm : 0 < m) (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    universalDamping m M₁ K₁ (2 * ζ₀ * Real.sqrt (M₁ * K₁)) U q =
      universalDamping m M₂ K₂ (2 * ζ₀ * Real.sqrt (M₂ * K₂)) U q := by
  have _ := (hU.pos_of_mem_Ioo hq).le
  have aux : ∀ {M K : ℝ}, 0 < M → 0 < K →
      universalDamping m M K (2 * ζ₀ * Real.sqrt (M * K)) U q =
        2 * ζ₀ * Real.sqrt m * (deriv U q / Real.sqrt (2 * U q)) := by
    intro M K hM hK
    rw [universalDamping_apply, Real.sqrt_mul hM.le, Real.sqrt_div hm.le, sqrt_two_mul_mul hK]
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp
  rw [aux hM₁ hK₁, aux hM₂ hK₂]

/-- Local admissible physical timestep ratio $\Delta\tau_{\mathrm{crit}} / (d\tau/dt)(q)$ with
$\Delta\tau_{\mathrm{crit}} = 2 / \sqrt{K/M}$. -/
@[expose] def localAdmissibleTimestep (m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  (2 / Real.sqrt (K / M)) / timeReparamRate m M K U q

lemma localAdmissibleTimestep_def (m M K : ℝ) (U : ℝ → ℝ) :
    localAdmissibleTimestep m M K U =
      fun q ↦ (2 / Real.sqrt (K / M)) / timeReparamRate m M K U q := rfl

@[simp]
lemma localAdmissibleTimestep_apply (m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    localAdmissibleTimestep m M K U q =
      (2 / Real.sqrt (K / M)) / timeReparamRate m M K U q := rfl

/-- Pointwise scale invariance of the local admissible timestep bound:
$(2 / \sqrt{K/M}) / (d\tau/dt)(q) = 2 \sqrt{m} \frac{\sqrt{2 U(q)}}{U'(q)}$ is strictly
independent of $(K, M)$. -/
theorem localAdmissibleTimestep_scale_invariant {m K₁ M₁ K₂ M₂ R : ℝ} {U : ℝ → ℝ}
    (hm : 0 < m) (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂)
    (hU : LocalContactPotential U R) {q : ℝ} (hq : q ∈ Ioo 0 R) :
    localAdmissibleTimestep m M₁ K₁ U q = localAdmissibleTimestep m M₂ K₂ U q := by
  have hU'_ne : deriv U q ≠ 0 := (hU.hDerivPos q hq).ne'
  have aux : ∀ {M K : ℝ}, 0 < M → 0 < K →
      localAdmissibleTimestep m M K U q =
        2 * Real.sqrt m * (Real.sqrt (2 * U q) / deriv U q) := by
    intro M K hM hK
    rw [localAdmissibleTimestep_apply, timeReparamRate_apply,
      Real.sqrt_div hK.le, Real.sqrt_div hM.le, sqrt_two_mul_mul hK]
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    field_simp
  rw [aux hM₁ hK₁, aux hM₂ hK₂]

/-- Global safe timestep bound
$\Delta t_{\mathrm{safe}} = \frac{2 / \sqrt{K/M}}{\sup_{q \in S} (d\tau/dt)(q)}$ over any
penetration subset $S \subseteq (0, R)$ is strictly independent of $(K, M)$. -/
theorem safeTimestep_sup_scale_invariant {m K₁ M₁ K₂ M₂ : ℝ} {U : ℝ → ℝ} (S : Set ℝ)
    (hm : 0 < m) (hK₁ : 0 < K₁) (hM₁ : 0 < M₁) (hK₂ : 0 < K₂) (hM₂ : 0 < M₂) :
    (2 / Real.sqrt (K₁ / M₁)) / sSup (timeReparamRate m M₁ K₁ U '' S) =
      (2 / Real.sqrt (K₂ / M₂)) / sSup (timeReparamRate m M₂ K₂ U '' S) := by
  have hfactor : ∀ {M K : ℝ}, 0 < M → 0 < K → ∀ q : ℝ,
      timeReparamRate m M K U q =
        Real.sqrt (M / (m * K)) * (deriv U q / Real.sqrt (2 * U q)) := by
    intro M K hM hK q
    rw [timeReparamRate_apply, sqrt_two_mul_mul hK, Real.sqrt_div hM.le m,
      Real.sqrt_div hM.le (m * K), Real.sqrt_mul hm.le]
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    field_simp
  have aux : ∀ {M K : ℝ}, 0 < M → 0 < K →
      (2 / Real.sqrt (K / M)) / sSup (timeReparamRate m M K U '' S) =
        2 * Real.sqrt m / sSup ((fun q ↦ deriv U q / Real.sqrt (2 * U q)) '' S) := by
    intro M K hM hK
    have himg : timeReparamRate m M K U '' S =
        (fun y ↦ Real.sqrt (M / (m * K)) • y) ''
          ((fun q ↦ deriv U q / Real.sqrt (2 * U q)) '' S) := by
      ext y
      simp only [mem_image, exists_exists_and_eq_and, smul_eq_mul]
      exact ⟨fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, hfactor hM hK q ▸ hy⟩,
        fun ⟨q, hq, hy⟩ ↦ ⟨q, hq, hfactor hM hK q ▸ hy⟩⟩
    rw [himg, Set.image_smul, Real.sSup_smul_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul,
      Real.sqrt_div hK.le, Real.sqrt_div hM.le (m * K), Real.sqrt_mul hm.le]
    have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    field_simp
  rw [aux hM₁ hK₁, aux hM₂ hK₂]

end

end Papers.arxiv_2604_02533
