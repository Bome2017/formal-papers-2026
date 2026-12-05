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

public import Papers.arxiv_2604_02533.ActionAngle
public import Papers.arxiv_2604_02533.Basic
public import Papers.arxiv_2604_02533.HarmonicRegularisation
public import Papers.arxiv_2604_02533.StabilityAndApplications

/-!
# Main Structural Theorem and Non-Vacuity Witnesses (Section 2)

This module formalizes the unified structural theorem of Section 2 of
*Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*
(`arXiv:2604.02533v1`), combining:
1. Canonical action–angle structure $(\theta, J)$ with $\dot{J} = 0$ and
   $\dot{\theta} = dH_{\mathrm{act}}/dJ$ (Theorem 1),
2. Exact energy-based harmonic regularisation $M \tilde{x}'' + K \tilde{x} = 0$ under
   $x(q) = \sqrt{2U(q)/K}$ and $\frac{d\tau}{dt} = \sqrt{M/m}\,\frac{dx}{dq}$ (Theorem 2), and
3. Necessary and sufficient dissipative linearisation
   $M \tilde{x}'' + C_0 \tilde{x}' + K \tilde{x} = 0 \iff
   C(q) = C_0 \sqrt{m/M}\, U'(q)/\sqrt{2KU(q)}$ (Theorem 3).

It also provides explicit non-vacuity witnesses (Hertzian power-law contact and the Section 10
ellipsoid impact system) and a formal counterexample and repair for the Section 4 period-factor
convention.
-/

public section

namespace Papers.arxiv_2604_02533

noncomputable section

open Set

/-! ### Unified Structural Theorem (Section 2) -/

/-- **Main Structural Theorem (Section 2, items 1–3)**:
Let $H(q, p) = \frac{p^2}{2m} + U(q)$ be a conservative contact Hamiltonian satisfying the
monotonicity and regularity conditions of Section 3. Then:
1. *(Action–Angle Structure, Theorem 1)*: $J(E)$ is strictly increasing on $(0, \infty)$,
   $\dot{J} = 0$ along conservative trajectories, and the canonical angle satisfies
   $\dot{\theta} = \Omega(J) = \frac{dH_{\mathrm{act}}}{dJ}(J)$.
2. *(Exact Harmonic Regularisation, Theorem 2)*: For arbitrary reference constants $K > 0$ and
   $M > 0$, under $x(q) = \sqrt{2U(q)/K}$ and $\frac{d\tau}{dt} = \sqrt{M/m}\,\frac{dx}{dq}$,
   every conservative trajectory in $(0, R)$ satisfies
   $M\tilde{x}''(\sigma) + K\tilde{x}(\sigma) = 0$.
3. *(Unique Universal Damping Law, Theorem 3)*: For any $C_0 > 0$, the transformed dissipative
   damping satisfies $C_*(q) \equiv C_0$ on $(0, R)$ if and only if
   $C(q) = C_0 \sqrt{m/M}\, U'(q)/\sqrt{2KU(q)}$, in which case
   $m\ddot{q} + C(q)\dot{q} + U'(q) = 0$ holds if and only if
   $M\tilde{x}''(\sigma) + C_0\tilde{x}'(\sigma) + K\tilde{x}(\sigma) = 0$. -/
theorem main_structural_theorem {sys : ContactSystem} {R M K C₀ : ℝ}
    (hU : ContactPotential sys.U) (hR : 0 < R) (hM : 0 < M) (hK : 0 < K) (hC₀ : 0 < C₀) :
    (StrictMonoOn (actionVariable sys) (Ioi 0) ∧
      ∀ {E : ℝ}, 0 < E → ∀ θ₀ t₀ t : ℝ,
        deriv (canonicalAngle sys E θ₀ t₀) t =
          deriv (actionHamiltonian sys) (actionVariable sys E)) ∧
    (∀ {q : ℝ → ℝ} {I_t : Set ℝ} {τ t_inv : ℝ → ℝ} {I_τ : Set ℝ},
      IsConservativeMotionOn sys R q I_t →
      TimeReparametrisation sys R M K q I_t τ t_inv I_τ →
      ∀ σ ∈ I_τ,
        M * deriv (deriv (transformedCoord K sys.U q t_inv)) σ +
          K * transformedCoord K sys.U q t_inv σ = 0) ∧
    (∀ C : ℝ → ℝ,
      (∀ q ∈ Ioo 0 R, transformedDamping sys.m M K sys.U C q = C₀) ↔
        (∀ q ∈ Ioo 0 R, C q = universalDamping sys.m M K C₀ sys.U q)) := by
  have hU_loc := hU.toLocalContactPotential hR
  refine ⟨⟨strictMonoOn_actionVariable hU, fun hE θ₀ t₀ t ↦
    deriv_canonicalAngle_eq_deriv_actionHamiltonian hU hE θ₀ t₀ t⟩, ?_, ?_⟩
  · intro q I_t τ t_inv I_τ hmot tr σ hσ
    exact harmonic_regularisation hU_loc hmot tr hσ
  · intro C
    exact universal_damping_law_iff sys.hm hM hK hC₀ hU_loc

/-! ### Non-Vacuity Witnesses on Genuine Domain Objects -/

/-- Non-vacuity witness 1: Hertzian power-law contact system $U(q) = \frac{k}{p+1} q^{p+1}$
($k = 10^6, p = 3/2, m = 0.05$) satisfies all global `ContactPotential` hypotheses, the
stiffening condition $2UU'' \ge (U')^2$, and the explicit safe timestep bound. -/
theorem nonvacuity_powerLaw_system :
    let sys : ContactSystem :=
      { m := 0.05, U := powerLawPotential (10 ^ 6) (3 / 2), hm := by norm_num }
    ContactPotential sys.U ∧
      (∀ q ∈ Ioi (0 : ℝ),
        (deriv sys.U q) ^ 2 ≤ 2 * sys.U q * deriv (deriv sys.U) q) ∧
      0 < safeTimestep sys.m (contactStiffnessRatio sys.U 0.01) := by
  intro sys
  have hk : (0 : ℝ) < 10 ^ 6 := by norm_num
  have hp : (0 : ℝ) < 3 / 2 := by norm_num
  have hU : ContactPotential sys.U := contactPotential_powerLawPotential hk hp
  refine ⟨hU, (powerLawPotential_stiffening_iff hk hp).mpr (by norm_num), ?_⟩
  have hq : (0.01 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hloc := hU.toLocalContactPotential (R := 1) (by norm_num)
  have hratio_pos : 0 < contactStiffnessRatio sys.U 0.01 := by
    rw [contactStiffnessRatio_apply]
    exact div_pos (hU.hDerivPos 0.01 (by norm_num))
      (Real.sqrt_pos.mpr (mul_pos two_pos (hloc.pos_of_mem_Ioo hq)))
  rw [safeTimestep_apply]
  exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr sys.hm)) (inv_pos.mpr hratio_pos)

/-- Non-vacuity witness 2: Section 10 ellipsoid impact system ($a = 0.015\text{ m}$,
$b = c = 0.008\text{ m}$, $m = 0.05\text{ kg}$, $K_n = 10^8\text{ Pa}$, $\alpha = 1/2$)
satisfies `LocalContactPotential` on $[0, 2a)$, monotone stiffening on $(0, 0.735a]$, and
certified safe timestep bounds for $v_0 = 0.50\text{ m/s}$. -/
theorem nonvacuity_ellipsoid_system :
    LocalContactPotential table1Potential (2 * 0.015) ∧
      (∀ δ ∈ Ioc (0 : ℝ) (0.735 * 0.015),
        (deriv table1Potential δ) ^ 2 ≤
          2 * table1Potential δ * deriv (deriv table1Potential) δ) ∧
      let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * 0.50 ^ 2)
      0.011559 < safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) := by
  refine ⟨localContactPotential_ellipsoid (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    fun δ hδ ↦ ellipsoid_stiffening_half (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ, ?_⟩
  exact table1_bounds_v0_50.2.2.2.2.1

/-! ### Section 4 Period Factor Counterexample and Sharp Repair -/

/-- Counterexample and sharp repair for the factor-of-2 period convention in Section 4 (Eqs. 99
and 108 of `arXiv:2604.02533v1`): with $J(E) = \frac{\sqrt{2m}}{\pi}\int_0^{q_{\max}(E)}
\sqrt{E - U(q)}\,dq$ (two-quarter-period contact action) and
$T(E)/4 = \sqrt{\frac{m}{2}}\int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}$, the full
four-quarter oscillation period $T(E) = 4 \cdot (T(E)/4) = 4\pi \frac{dJ}{dE}$ is strictly
larger than $2\pi \frac{dJ}{dE}$ for every contact potential and energy $E > 0$, whereas the
two-quarter-period contact duration $T_{\mathrm{contact}}(E) = 2 \cdot (T(E)/4)$ equals
$2\pi \frac{dJ}{dE}$ identically. -/
theorem contactDuration_vs_fourQuarterPeriod_counterexample {sys : ContactSystem}
    (hU : ContactPotential sys.U) {E : ℝ} (hE : 0 < E) :
    oscillationPeriod sys E ≠ 2 * Real.pi * deriv (actionVariable sys) E ∧
      2 * quarterPeriodIntegral sys E = 2 * Real.pi * deriv (actionVariable sys) E := by
  have hd_pos : 0 < deriv (actionVariable sys) E := deriv_actionVariable_pos hU hE
  refine ⟨?_, two_mul_quarterPeriodIntegral_eq_two_pi_mul_deriv hU hE⟩
  rw [oscillationPeriod_eq_four_pi_mul_deriv hU hE]
  intro h_eq
  linarith [Real.pi_pos, mul_pos Real.pi_pos hd_pos]

end

end Papers.arxiv_2604_02533
