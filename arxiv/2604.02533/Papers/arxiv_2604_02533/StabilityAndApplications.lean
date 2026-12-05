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
public import PaperLib.NumericalAnalysis.TimeIntegration.FilteredTrigonometric
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Critical Timestep Bounds, Power-Law Recovery, and Ellipsoid Impact (Sections 6, 9, 10)

This module formalizes Sections 6, 9, and 10 of *Hidden Harmonic Structure, Universal Damping, and
Stability Bounds in Nonlinear Contact Dynamics* (`arXiv:2604.02533v1`) under standard Lean axioms:

1. **Section 6**: The regularised natural frequency $\Omega_0 = \sqrt{K/M}$, virtual critical
   timestep $\Delta\tau_{\mathrm{crit}} = 2/\Omega_0$, the Störmer–Verlet / Velocity Verlet CFL
   stability and instability link, scale cancellation of $K$ and $M$ in
   $\Delta t_{\mathrm{safe}}$, monotone stiffening vs. softening regimes for $U'(q)/\sqrt{2U(q)}$,
   the kinetic energy shortcut $\Delta t_{\mathrm{safe}} = 2mv_0 / U'(q_{\max})$, and the linear
   spring limit $2\sqrt{m/k}$.
2. **Section 9**: Recovery of the power-law potential $U(q) = \frac{k}{p+1} q^{p+1}$, its
   contact stiffness ratio, the Tsuji-type universal damping exponent $(p-1)/2$, and the
   stiffening threshold $p \ge 1$.
3. **Section 10**: General $\alpha$-regularised volumetric contact potentials, exact ellipsoid
   overlap area $S_n(\delta)$ and volume $V_c(\delta)$, exact stiffening on $(0, 0.735a]$ for
   $\alpha = 1/2$, and certified interval enclosures for all entries of Table 1.
-/

public section

namespace Papers.arxiv_2604_02533

noncomputable section

open Set Filter Topology

/-! ### Section 6: Rigorous Lower Bound for the Critical Timestep -/

/-- Regularised natural frequency $\Omega_0 = \sqrt{K / M}$ in virtual coordinates (Eq. 161). -/
@[expose] def regularisedFrequency (K M : ℝ) : ℝ :=
  Real.sqrt (K / M)

theorem regularisedFrequency_def (K M : ℝ) :
    regularisedFrequency K M = Real.sqrt (K / M) := rfl

@[simp]
theorem regularisedFrequency_apply (K M : ℝ) :
    regularisedFrequency K M = Real.sqrt (K / M) := rfl

theorem regularisedFrequency_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    0 < regularisedFrequency K M :=
  Real.sqrt_pos.mpr (div_pos hK hM)

/-- Universal virtual critical timestep $\Delta\tau_{\mathrm{crit}} = 2 / \Omega_0$ for explicit
central-difference / Velocity Verlet integration (Eq. 165). -/
@[expose] def virtualCriticalTimestep (K M : ℝ) : ℝ :=
  2 / regularisedFrequency K M

theorem virtualCriticalTimestep_def (K M : ℝ) :
    virtualCriticalTimestep K M = 2 / regularisedFrequency K M := rfl

@[simp]
theorem virtualCriticalTimestep_apply (K M : ℝ) :
    virtualCriticalTimestep K M = 2 / regularisedFrequency K M := rfl

theorem virtualCriticalTimestep_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    0 < virtualCriticalTimestep K M :=
  div_pos zero_lt_two (regularisedFrequency_pos hK hM)

/-- **Velocity Verlet CFL stability link (Section 6)**: for $K, M > 0$ and
$0 < \Delta\tau < \Delta\tau_{\mathrm{crit}}$, the dimensionless step satisfies
$|\Delta\tau\,\Omega_0| < 2$, the modified Velocity Verlet energy is strictly positive definite,
and every $n$-step orbit remains uniformly bounded. -/
theorem velocityVerlet_cfl_stable {K M dtau : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hdtau₀ : 0 < dtau) (hdtau : dtau < virtualCriticalTimestep K M) :
    |dtau * regularisedFrequency K M| < 2 ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) →
        0 < NumericalAnalysis.stormerVerletModifiedEnergy dtau (regularisedFrequency K M) z) ∧
      (∀ (z : ℝ × ℝ) (n : ℕ),
        ((NumericalAnalysis.stormerVerletOscillatorStep dtau (regularisedFrequency K M))^[n] z).1
            ^ 2 ≤
          2 * NumericalAnalysis.stormerVerletModifiedEnergy dtau (regularisedFrequency K M) z /
            (regularisedFrequency K M ^ 2 *
              (1 - (dtau * regularisedFrequency K M / 2) ^ 2)) ∧
        ((NumericalAnalysis.stormerVerletOscillatorStep dtau (regularisedFrequency K M))^[n] z).2
            ^ 2 ≤
          2 * NumericalAnalysis.stormerVerletModifiedEnergy dtau (regularisedFrequency K M) z) := by
  have hΩ : 0 < regularisedFrequency K M := regularisedFrequency_pos hK hM
  have hprod_pos : 0 < dtau * regularisedFrequency K M := mul_pos hdtau₀ hΩ
  have hprod_lt : dtau * regularisedFrequency K M < 2 := by
    have h1 := (mul_lt_mul_iff_left₀ hΩ).mpr hdtau
    rwa [virtualCriticalTimestep_apply, div_mul_cancel₀ _ hΩ.ne'] at h1
  have hcfl : |dtau * regularisedFrequency K M| < 2 := by
    rwa [abs_of_pos hprod_pos]
  refine ⟨hcfl, ?_, ?_⟩
  · exact (NumericalAnalysis.stormerVerletModifiedEnergy_pos_iff
      dtau (regularisedFrequency K M)).mpr ⟨hΩ.ne', hcfl⟩
  · exact fun z n ↦
      NumericalAnalysis.stormerVerletOscillatorStep_iterate_bounded hΩ.ne' hcfl z n

/-- **Velocity Verlet CFL instability link (Section 6)**: for $K, M > 0$ and
$\Delta\tau > \Delta\tau_{\mathrm{crit}}$, the Velocity Verlet step matrix possesses a real
unstable eigenvalue $\mu < -1$. -/
theorem velocityVerlet_cfl_unstable {K M dtau : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hdtau : virtualCriticalTimestep K M < dtau) :
    NumericalAnalysis.stormerVerletUnstableEigenvalue dtau (regularisedFrequency K M) < -1 := by
  have hΩ : 0 < regularisedFrequency K M := regularisedFrequency_pos hK hM
  have hdtau₀ : 0 < dtau := (virtualCriticalTimestep_pos hK hM).trans hdtau
  have hprod_gt : 2 < dtau * regularisedFrequency K M := by
    have h1 := (mul_lt_mul_iff_left₀ hΩ).mpr hdtau
    rwa [virtualCriticalTimestep_apply, div_mul_cancel₀ _ hΩ.ne'] at h1
  have hcfl : 2 < |dtau * regularisedFrequency K M| := by
    rwa [abs_of_pos (mul_pos hdtau₀ hΩ)]
  exact NumericalAnalysis.stormerVerletUnstableEigenvalue_lt_neg_one hcfl

/-- Characteristic geometric stiffness ratio $G(q) = U'(q) / \sqrt{2U(q)}$ (Eqs. 180, 184). -/
@[expose] def contactStiffnessRatio (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  deriv U q / Real.sqrt (2 * U q)

theorem contactStiffnessRatio_def (U : ℝ → ℝ) (q : ℝ) :
    contactStiffnessRatio U q = deriv U q / Real.sqrt (2 * U q) := rfl

@[simp]
theorem contactStiffnessRatio_apply (U : ℝ → ℝ) (q : ℝ) :
    contactStiffnessRatio U q = deriv U q / Real.sqrt (2 * U q) := rfl

/-- Safe physical timestep lower bound $\Delta t_{\mathrm{safe}} = 2\sqrt{m}\,G_{\max}^{-1}$
(Eq. 184). -/
@[expose] def safeTimestep (m G_max : ℝ) : ℝ :=
  2 * Real.sqrt m * G_max⁻¹

theorem safeTimestep_def (m G_max : ℝ) :
    safeTimestep m G_max = 2 * Real.sqrt m * G_max⁻¹ := rfl

@[simp]
theorem safeTimestep_apply (m G_max : ℝ) :
    safeTimestep m G_max = 2 * Real.sqrt m * G_max⁻¹ := rfl

theorem safeTimestep_pos {m G_max : ℝ} (hm : 0 < m) (hG : 0 < G_max) :
    0 < safeTimestep m G_max := by
  rw [safeTimestep_apply]
  positivity

theorem contactStiffnessRatio_pos_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) :
    0 < contactStiffnessRatio U q := by
  rw [contactStiffnessRatio_apply]
  exact div_pos (hU.hDerivPos q hq) (Real.sqrt_pos.mpr (by linarith [hU.pos_of_mem_Ioo hq]))

/-- **Exact cancellation of virtual scales $K$ and $M$ (Eqs. 180–184)**: dividing the virtual
critical timestep $\Delta\tau_{\mathrm{crit}} = 2/\sqrt{K/M}$ by the maximum time-dilation factor
$\sqrt{M/(mK)}\,G_{\max}$ yields $\Delta t_{\mathrm{safe}} = 2\sqrt{m}\,G_{\max}^{-1}$
independently of $K$ and $M$. -/
theorem virtualCriticalTimestep_div_eq_safeTimestep {m M K G_max : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hG : 0 < G_max) :
    virtualCriticalTimestep K M / (Real.sqrt (M / (m * K)) * G_max) = safeTimestep m G_max := by
  rw [virtualCriticalTimestep_apply, regularisedFrequency_apply, safeTimestep_apply]
  have hsqrt_prod : Real.sqrt (K / M) * Real.sqrt (M / (m * K)) = (Real.sqrt m)⁻¹ := by
    rw [← Real.sqrt_mul (div_nonneg hK.le hM.le)]
    have hmul : (K / M) * (M / (m * K)) = m⁻¹ := by
      have hM0 : M ≠ 0 := hM.ne'
      have hK0 : K ≠ 0 := hK.ne'
      field_simp
    rw [hmul, Real.sqrt_inv]
  have hs1 : Real.sqrt (K / M) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hK hM)).ne'
  have hs2 : Real.sqrt (M / (m * K)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hM (mul_pos hm hK))).ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hG0 : G_max ≠ 0 := hG.ne'
  calc
    2 / Real.sqrt (K / M) / (Real.sqrt (M / (m * K)) * G_max)
        = 2 / ((Real.sqrt (K / M) * Real.sqrt (M / (m * K))) * G_max) := by
            field_simp
    _ = 2 / ((Real.sqrt m)⁻¹ * G_max) := by rw [hsqrt_prod]
    _ = 2 * Real.sqrt m * G_max⁻¹ := by field_simp

/-- **Pointwise CFL admissibility (Eqs. 170–185)**: if $G(q) \le G_{\max}$ on $(0, q_{\max}]$ and
$0 < \Delta t < \Delta t_{\mathrm{safe}}(m, G_{\max})$, then the local virtual step
$\Delta\tau(q) = \sqrt{M/(mK)}\,G(q)\,\Delta t$ satisfies
$0 < \Delta\tau(q) < \Delta\tau_{\mathrm{crit}}$ at every $q \in (0, q_{\max}]$. -/
theorem localVirtualTimestep_mem_cfl {U : ℝ → ℝ} {R m M K G_max q_max dt q : ℝ}
    (hU : LocalContactPotential U R) (hq_max : q_max < R)
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hG : 0 < G_max)
    (hbound : ∀ x ∈ Ioc 0 q_max, contactStiffnessRatio U x ≤ G_max)
    (hdt₀ : 0 < dt) (hdt : dt < safeTimestep m G_max)
    (hq : q ∈ Ioc 0 q_max) :
    0 < Real.sqrt (M / (m * K)) * contactStiffnessRatio U q * dt ∧
      Real.sqrt (M / (m * K)) * contactStiffnessRatio U q * dt <
        virtualCriticalTimestep K M := by
  have hq_ioo : q ∈ Ioo 0 R := ⟨hq.1, hq.2.trans_lt hq_max⟩
  have hGq_pos : 0 < contactStiffnessRatio U q := contactStiffnessRatio_pos_of_mem_Ioo hU hq_ioo
  have hGq_le : contactStiffnessRatio U q ≤ G_max := hbound q hq
  have hscale_pos : 0 < Real.sqrt (M / (m * K)) :=
    Real.sqrt_pos.mpr (div_pos hM (mul_pos hm hK))
  refine ⟨mul_pos (mul_pos hscale_pos hGq_pos) hdt₀, ?_⟩
  have hstep1 :
      Real.sqrt (M / (m * K)) * contactStiffnessRatio U q * dt ≤
        Real.sqrt (M / (m * K)) * G_max * dt :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGq_le hscale_pos.le) hdt₀.le
  have hcoeff_pos : 0 < Real.sqrt (M / (m * K)) * G_max := mul_pos hscale_pos hG
  have hstep2 :
      Real.sqrt (M / (m * K)) * G_max * dt <
        Real.sqrt (M / (m * K)) * G_max * safeTimestep m G_max :=
    (mul_lt_mul_iff_right₀ hcoeff_pos).mpr hdt
  have hcancel :
      Real.sqrt (M / (m * K)) * G_max * safeTimestep m G_max = virtualCriticalTimestep K M := by
    rw [← virtualCriticalTimestep_div_eq_safeTimestep hm hM hK hG,
      mul_div_cancel₀ _ hcoeff_pos.ne']
  exact hstep1.trans_lt (hcancel ▸ hstep2)

/-! #### Three Geometric Regimes and Kinetic Energy Shortcut (Lines 189–197) -/

private theorem hasDerivAt_sq_contactStiffnessRatio {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) :
    HasDerivAt (fun x ↦ (deriv U x) ^ 2 / (2 * U x))
      (deriv U q * (2 * U q * deriv (deriv U) q - (deriv U q) ^ 2) / (2 * U q ^ 2)) q := by
  have hd1 : HasDerivAt (fun x ↦ (deriv U x) ^ 2)
      (2 * deriv U q ^ (2 - 1) * deriv (deriv U) q) q :=
    (hU.hasDerivAt_deriv_of_mem_Ioo hq).pow 2
  have hd2 : HasDerivAt (fun x ↦ 2 * U x) (2 * deriv U q) q :=
    (hU.hasDerivAt_of_mem_Ioo hq).const_mul 2
  have hU_ne : 2 * U q ≠ 0 := by linarith [hU.pos_of_mem_Ioo hq]
  convert hd1.div hd2 hU_ne using 1
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp

/-- **Monotone Stiffening Contacts (Section 6, item 1)**: if $2U(q)U''(q) \ge [U'(q)]^2$ on
$(0, q_{\max}]$, then $G(q) = U'(q)/\sqrt{2U(q)}$ is monotone nondecreasing on $(0, q_{\max}]$. -/
theorem monotoneOn_contactStiffnessRatio {U : ℝ → ℝ} {R q_max : ℝ}
    (hU : LocalContactPotential U R) (hq_max : q_max < R)
    (hstiff : ∀ q ∈ Ioc 0 q_max, (deriv U q) ^ 2 ≤ 2 * U q * deriv (deriv U) q) :
    MonotoneOn (contactStiffnessRatio U) (Ioc 0 q_max) := by
  let g : ℝ → ℝ := fun q ↦ (deriv U q) ^ 2 / (2 * U q)
  have hg_mono : MonotoneOn g (Ioc 0 q_max) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 q_max) ?_ ?_ ?_
    · intro q hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, hq.2.trans_lt hq_max⟩
      exact (hasDerivAt_sq_contactStiffnessRatio hU hq').continuousAt.continuousWithinAt
    · intro q hq
      rw [interior_Ioc] at hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, lt_trans hq.2 hq_max⟩
      exact (hasDerivAt_sq_contactStiffnessRatio hU hq').differentiableAt.differentiableWithinAt
    · intro q hq
      rw [interior_Ioc] at hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, lt_trans hq.2 hq_max⟩
      rw [(hasDerivAt_sq_contactStiffnessRatio hU hq').deriv]
      have hnum : 0 ≤ deriv U q * (2 * U q * deriv (deriv U) q - (deriv U q) ^ 2) :=
        mul_nonneg (hU.hDerivPos q hq').le (sub_nonneg.mpr (hstiff q (Ioo_subset_Ioc_self hq)))
      exact div_nonneg hnum (by positivity)
  intro q₁ hq₁ q₂ hq₂ hle
  have hsq : (contactStiffnessRatio U q₁) ^ 2 ≤ (contactStiffnessRatio U q₂) ^ 2 := by
    have h1 : (contactStiffnessRatio U q₁) ^ 2 = g q₁ := by
      rw [contactStiffnessRatio_apply, div_pow,
        Real.sq_sqrt (by linarith [hU.pos_of_mem_Ioo ⟨hq₁.1, hq₁.2.trans_lt hq_max⟩])]
    have h2 : (contactStiffnessRatio U q₂) ^ 2 = g q₂ := by
      rw [contactStiffnessRatio_apply, div_pow,
        Real.sq_sqrt (by linarith [hU.pos_of_mem_Ioo ⟨hq₂.1, hq₂.2.trans_lt hq_max⟩])]
    rw [h1, h2]
    exact hg_mono hq₁ hq₂ hle
  have hG₂ : 0 ≤ contactStiffnessRatio U q₂ :=
    (contactStiffnessRatio_pos_of_mem_Ioo hU ⟨hq₂.1, hq₂.2.trans_lt hq_max⟩).le
  nlinarith [contactStiffnessRatio_pos_of_mem_Ioo hU ⟨hq₁.1, hq₁.2.trans_lt hq_max⟩]

/-- **Kinetic energy shortcut at maximum compression (Eq. 192)**: when
$U(q_{\max}) = \frac{1}{2} m v_0^2$, the safe timestep evaluated at $G_{\max} = G(q_{\max})$
simplifies to $\Delta t_{\mathrm{safe}} = 2 m v_0 / U'(q_{\max})$. -/
theorem safeTimestep_eq_two_mul_mass_mul_vel_div_deriv {U : ℝ → ℝ} {m v₀ q_max : ℝ}
    (hm : 0 < m) (hv₀ : 0 < v₀) (hE : U q_max = 1 / 2 * m * v₀ ^ 2)
    (hd : 0 < deriv U q_max) :
    safeTimestep m (contactStiffnessRatio U q_max) = 2 * m * v₀ / deriv U q_max := by
  rw [safeTimestep_apply, contactStiffnessRatio_apply, hE]
  have h2U : 2 * (1 / 2 * m * v₀ ^ 2) = m * v₀ ^ 2 := by ring
  rw [h2U, Real.sqrt_mul hm.le, Real.sqrt_sq hv₀.le]
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hv0 : v₀ ≠ 0 := hv₀.ne'
  have hd0 : deriv U q_max ≠ 0 := hd.ne'
  calc
    2 * Real.sqrt m * (deriv U q_max / (Real.sqrt m * v₀))⁻¹
        = 2 * (Real.sqrt m * Real.sqrt m) * v₀ / deriv U q_max := by field_simp
    _ = 2 * m * v₀ / deriv U q_max := by rw [Real.mul_self_sqrt hm.le]

/-- **Softening or Purely Linear Contacts (Section 6, item 2)**: if $2U(q)U''(q) \le [U'(q)]^2$ on
$(0, q_{\max}]$, then $G(q) = U'(q)/\sqrt{2U(q)}$ is antitone nonincreasing on $(0, q_{\max}]$. -/
theorem antitoneOn_contactStiffnessRatio {U : ℝ → ℝ} {R q_max : ℝ}
    (hU : LocalContactPotential U R) (hq_max : q_max < R)
    (hsoft : ∀ q ∈ Ioc 0 q_max, 2 * U q * deriv (deriv U) q ≤ (deriv U q) ^ 2) :
    AntitoneOn (contactStiffnessRatio U) (Ioc 0 q_max) := by
  let g : ℝ → ℝ := fun q ↦ (deriv U q) ^ 2 / (2 * U q)
  have hg_anti : AntitoneOn g (Ioc 0 q_max) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 q_max) ?_ ?_ ?_
    · intro q hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, hq.2.trans_lt hq_max⟩
      exact (hasDerivAt_sq_contactStiffnessRatio hU hq').continuousAt.continuousWithinAt
    · intro q hq
      rw [interior_Ioc] at hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, lt_trans hq.2 hq_max⟩
      exact (hasDerivAt_sq_contactStiffnessRatio hU hq').differentiableAt.differentiableWithinAt
    · intro q hq
      rw [interior_Ioc] at hq
      have hq' : q ∈ Ioo 0 R := ⟨hq.1, lt_trans hq.2 hq_max⟩
      rw [(hasDerivAt_sq_contactStiffnessRatio hU hq').deriv]
      have hnum : deriv U q * (2 * U q * deriv (deriv U) q - (deriv U q) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hU.hDerivPos q hq').le
          (sub_nonpos.mpr (hsoft q (Ioo_subset_Ioc_self hq)))
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  intro q₁ hq₁ q₂ hq₂ hle
  have hsq : (contactStiffnessRatio U q₂) ^ 2 ≤ (contactStiffnessRatio U q₁) ^ 2 := by
    have h1 : (contactStiffnessRatio U q₁) ^ 2 = g q₁ := by
      rw [contactStiffnessRatio_apply, div_pow,
        Real.sq_sqrt (by linarith [hU.pos_of_mem_Ioo ⟨hq₁.1, hq₁.2.trans_lt hq_max⟩])]
    have h2 : (contactStiffnessRatio U q₂) ^ 2 = g q₂ := by
      rw [contactStiffnessRatio_apply, div_pow,
        Real.sq_sqrt (by linarith [hU.pos_of_mem_Ioo ⟨hq₂.1, hq₂.2.trans_lt hq_max⟩])]
    rw [h1, h2]
    exact hg_anti hq₁ hq₂ hle
  have hG₁ : 0 ≤ contactStiffnessRatio U q₁ :=
    (contactStiffnessRatio_pos_of_mem_Ioo hU ⟨hq₁.1, hq₁.2.trans_lt hq_max⟩).le
  nlinarith [contactStiffnessRatio_pos_of_mem_Ioo hU ⟨hq₂.1, hq₂.2.trans_lt hq_max⟩]

/-- For a purely linear spring $U(q) = \frac{1}{2} k q^2$ ($k > 0$), the characteristic stiffness
ratio is constant: $G(q) = \sqrt{k}$ for every $q > 0$ (Section 6, item 2). -/
theorem linear_contactStiffnessRatio {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    contactStiffnessRatio (fun x ↦ 1 / 2 * k * x ^ 2) q = Real.sqrt k := by
  have hd : HasDerivAt (fun x ↦ 1 / 2 * k * x ^ 2) (k * q) q := by
    convert ((hasDerivAt_pow 2 q).const_mul (1 / 2 * k)) using 1
    ring
  rw [contactStiffnessRatio_apply, hd.deriv]
  have h2U : 2 * (1 / 2 * k * q ^ 2) = k * q ^ 2 := by ring
  rw [h2U, Real.sqrt_mul hk.le, Real.sqrt_sq hq.le]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hq0 : q ≠ 0 := hq.ne'
  calc
    k * q / (Real.sqrt k * q) = (Real.sqrt k * Real.sqrt k) * q / (Real.sqrt k * q) := by
      rw [Real.mul_self_sqrt hk.le]
    _ = Real.sqrt k := by field_simp

/-- For a linear spring of stiffness $k > 0$, the safe timestep recovers the classical linear CFL
bound $\Delta t_{\mathrm{safe}} = 2\sqrt{m/k}$. -/
theorem linear_safeTimestep {m k : ℝ} (hm : 0 < m) :
    safeTimestep m (Real.sqrt k) = 2 * Real.sqrt (m / k) := by
  rw [safeTimestep_apply, Real.sqrt_div hm.le, div_eq_mul_inv, mul_assoc]

/-! ### Section 9: Recovery of the Power-Law Family -/

/-- Power-law elastic contact potential $U(q) = \frac{k}{p+1} q^{p+1}$ (Eq. 256). -/
@[expose] def powerLawPotential (k p q : ℝ) : ℝ :=
  k / (p + 1) * q ^ (p + 1)

theorem powerLawPotential_def (k p q : ℝ) :
    powerLawPotential k p q = k / (p + 1) * q ^ (p + 1) := rfl

@[simp]
theorem powerLawPotential_apply (k p q : ℝ) :
    powerLawPotential k p q = k / (p + 1) * q ^ (p + 1) := rfl

/-- Universal damping coefficient $C(q) = C_0 \sqrt{\frac{m}{M}} \frac{U'(q)}{\sqrt{2 K U(q)}}$
of Theorem 3 (Eq. 245). -/
@[expose] def universalDampingCoeff (C₀ m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ :=
  C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q))

theorem universalDampingCoeff_def (C₀ m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    universalDampingCoeff C₀ m M K U q =
      C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

@[simp]
theorem universalDampingCoeff_apply (C₀ m M K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    universalDampingCoeff C₀ m M K U q =
      C₀ * Real.sqrt (m / M) * (deriv U q / Real.sqrt (2 * K * U q)) := rfl

theorem hasDerivAt_powerLawPotential {k p q : ℝ} (hp : p + 1 ≠ 0) (hq : 0 < q) :
    HasDerivAt (powerLawPotential k p) (k * q ^ p) q := by
  have hd := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hq.ne')).const_mul (k / (p + 1))
  have hmul : k / (p + 1) * ((p + 1) * q ^ (p + 1 - 1)) = k * q ^ p := by
    rw [add_sub_cancel_right]
    field_simp
  rwa [hmul] at hd

theorem deriv_powerLawPotential {k p q : ℝ} (hp : p + 1 ≠ 0) (hq : 0 < q) :
    deriv (powerLawPotential k p) q = k * q ^ p :=
  (hasDerivAt_powerLawPotential hp hq).deriv

theorem deriv_deriv_powerLawPotential {k p q : ℝ} (hp : p + 1 ≠ 0) (hq : 0 < q) :
    deriv (deriv (powerLawPotential k p)) q = k * p * q ^ (p - 1) := by
  have hev : deriv (powerLawPotential k p) =ᶠ[𝓝 q] fun x ↦ k * x ^ p := by
    filter_upwards [eventually_gt_nhds hq] with x hx
    exact deriv_powerLawPotential hp hx
  rw [hev.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hq.ne')).const_mul k
  convert hd.deriv using 1
  ring

private theorem hasDerivWithinAt_powerLawPotential_zero {k p : ℝ} (hp : 0 < p) :
    HasDerivWithinAt (powerLawPotential k p) 0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hp1 : p + 1 ≠ 0 := by linarith
  have h0 : powerLawPotential k p 0 = 0 := by
    rw [powerLawPotential_apply, Real.zero_rpow hp1, mul_zero]
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hdiff]
  have heq : EqOn (slope (powerLawPotential k p) 0) (fun q ↦ k / (p + 1) * q ^ p) (Ioi 0) := by
    intro q hq
    rw [slope_def_field, h0, sub_zero, sub_zero, powerLawPotential_apply]
    have hpow : q ^ (p + 1) = q ^ p * q := by
      rw [Real.rpow_add hq, Real.rpow_one]
    rw [hpow]
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
  refine Tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin heq.symm) ?_
  have ht : Tendsto (fun q : ℝ ↦ k / (p + 1) * q ^ p) (𝓝 0) (𝓝 (k / (p + 1) * (0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).tendsto 0).const_mul (k / (p + 1))
  rw [Real.zero_rpow hp.ne', mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- For $k > 0$ and $p > 0$, the power-law potential $U(q) = \frac{k}{p+1} q^{p+1}$ satisfies
all global regularity, positivity, and coercivity conditions of a `ContactPotential`. -/
theorem contactPotential_powerLawPotential {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    ContactPotential (powerLawPotential k p) where
  hContDiff1 := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases eq_or_lt_of_le hq with rfl | hpos
      · exact (hasDerivWithinAt_powerLawPotential_zero hp).differentiableWithinAt
      · exact (hasDerivAt_powerLawPotential
          (by linarith) hpos).differentiableAt.differentiableWithinAt
    · have heq : EqOn (derivWithin (powerLawPotential k p) (Ici 0))
          (fun q ↦ k * q ^ p) (Ici 0) := by
        intro q hq
        rcases eq_or_lt_of_le hq with rfl | hpos
        · rw [(hasDerivWithinAt_powerLawPotential_zero hp).derivWithin
            (uniqueDiffOn_Ici 0 0 (le_refl (0 : ℝ)))]
          dsimp only
          rw [Real.zero_rpow hp.ne', mul_zero]
        · rw [DifferentiableAt.derivWithin
            (hasDerivAt_powerLawPotential (by linarith) hpos).differentiableAt
            (uniqueDiffOn_Ici 0 q hq), deriv_powerLawPotential (by linarith) hpos]
      refine ContinuousOn.congr ?_ heq
      exact (continuous_const.mul (Real.continuous_rpow_const hp.le)).continuousOn
  hContDiff2 := by
    refine ContDiffOn.mul contDiffOn_const ?_
    intro q hq
    exact (Real.contDiffAt_rpow_const (Or.inl hq.ne')).contDiffWithinAt
  hZero := by
    rw [powerLawPotential_apply, Real.zero_rpow (by linarith), mul_zero]
  hDerivPos q hq := by
    rw [deriv_powerLawPotential (by linarith) hq]
    exact mul_pos hk (Real.rpow_pos_of_pos hq p)
  hCoercive E hE := by
    have hp1 : 0 < p + 1 := by linarith
    let q : ℝ := ((p + 1) * E / k) ^ (1 / (p + 1))
    have hbase : 0 < (p + 1) * E / k := div_pos (mul_pos hp1 hE) hk
    refine ⟨q, Real.rpow_pos_of_pos hbase _, ?_⟩
    rw [powerLawPotential_apply]
    have hqpow : q ^ (p + 1) = (p + 1) * E / k := by
      dsimp only [q]
      rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [hqpow]
    have hk0 : k ≠ 0 := hk.ne'
    have hp10 : p + 1 ≠ 0 := hp1.ne'
    field_simp

/-- **Power-law characteristic stiffness ratio (Eq. 260)**: for $k, p, q > 0$,
$U'(q) / \sqrt{2 U(q)} = \sqrt{\frac{k(p+1)}{2}}\, q^{(p-1)/2}$. -/
theorem contactStiffnessRatio_powerLawPotential {k p q : ℝ} (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    contactStiffnessRatio (powerLawPotential k p) q =
      Real.sqrt (k * (p + 1) / 2) * q ^ ((p - 1) / 2) := by
  have hp1 : 0 < p + 1 := by linarith
  rw [contactStiffnessRatio_apply, deriv_powerLawPotential hp1.ne' hq, powerLawPotential_apply]
  have hq_split : q ^ (p + 1) = (q ^ ((p + 1) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    ring
  have h2U : 2 * (k / (p + 1) * q ^ (p + 1)) =
      (2 * k / (p + 1)) * (q ^ ((p + 1) / 2)) ^ 2 := by
    rw [hq_split]
    ring
  rw [h2U, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hq.le _)]
  have hcoeff : k / Real.sqrt (2 * k / (p + 1)) = Real.sqrt (k * (p + 1) / 2) := by
    have h1 : 0 < k / Real.sqrt (2 * k / (p + 1)) :=
      div_pos hk (Real.sqrt_pos.mpr (by positivity))
    have h2 : 0 < Real.sqrt (k * (p + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← sq_eq_sq₀ h1.le h2.le, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hk0 : k ≠ 0 := hk.ne'
    have hp10 : p + 1 ≠ 0 := hp1.ne'
    field_simp
  have hpow : q ^ p / q ^ ((p + 1) / 2) = q ^ ((p - 1) / 2) := by
    rw [← Real.rpow_sub hq]
    congr 1
    ring
  calc
    k * q ^ p / (Real.sqrt (2 * k / (p + 1)) * q ^ ((p + 1) / 2))
        = (k / Real.sqrt (2 * k / (p + 1))) * (q ^ p / q ^ ((p + 1) / 2)) := by ring
    _ = Real.sqrt (k * (p + 1) / 2) * q ^ ((p - 1) / 2) := by rw [hcoeff, hpow]

/-- **Tsuji-type universal damping law for power-law contacts (Eq. 265)**:
$C(q) = C_0 \sqrt{\frac{m k (p + 1)}{2 M K}}\, q^{(p - 1)/2}$. -/
theorem universalDampingCoeff_powerLawPotential {C₀ m M K k p q : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) :
    universalDampingCoeff C₀ m M K (powerLawPotential k p) q =
      C₀ * Real.sqrt (m * k * (p + 1) / (2 * M * K)) * q ^ ((p - 1) / 2) := by
  have h2KU : 2 * K * powerLawPotential k p q = K * (2 * powerLawPotential k p q) := by ring
  rw [universalDampingCoeff_apply, h2KU, Real.sqrt_mul hK.le,
    ← div_div, div_right_comm, ← contactStiffnessRatio_apply,
    contactStiffnessRatio_powerLawPotential hk hp hq]
  have hsqrt :
      Real.sqrt (m / M) / Real.sqrt K * Real.sqrt (k * (p + 1) / 2) =
        Real.sqrt (m * k * (p + 1) / (2 * M * K)) := by
    rw [← Real.sqrt_div (div_nonneg hm.le hM.le),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    have hM0 : M ≠ 0 := hM.ne'
    have hK0 : K ≠ 0 := hK.ne'
    field_simp
  calc
    C₀ * Real.sqrt (m / M) *
        (Real.sqrt (k * (p + 1) / 2) * q ^ ((p - 1) / 2) / Real.sqrt K)
        = C₀ * (Real.sqrt (m / M) / Real.sqrt K * Real.sqrt (k * (p + 1) / 2)) *
            q ^ ((p - 1) / 2) := by ring
    _ = C₀ * Real.sqrt (m * k * (p + 1) / (2 * M * K)) * q ^ ((p - 1) / 2) := by rw [hsqrt]

/-- **Power-law stiffening threshold (Section 6, line 190)**: for $k > 0$ and $p > 0$, the
stiffening condition $2 U(q) U''(q) \ge [U'(q)]^2$ holds on $(0, \infty)$ if and only if
$p \ge 1$. -/
theorem powerLawPotential_stiffening_iff {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    (∀ q ∈ Ioi (0 : ℝ),
      (deriv (powerLawPotential k p) q) ^ 2 ≤
        2 * powerLawPotential k p q * deriv (deriv (powerLawPotential k p)) q) ↔ 1 ≤ p := by
  have hp1 : 0 < p + 1 := by linarith
  have h_eq : ∀ q ∈ Ioi (0 : ℝ),
      2 * powerLawPotential k p q * deriv (deriv (powerLawPotential k p)) q -
        (deriv (powerLawPotential k p) q) ^ 2 =
      (k ^ 2 * (p - 1) / (p + 1)) * q ^ (2 * p) := by
    intro q hq
    rw [powerLawPotential_apply, deriv_powerLawPotential hp1.ne' hq,
      deriv_deriv_powerLawPotential hp1.ne' hq]
    have hpow1 : q ^ (p + 1) * q ^ (p - 1) = q ^ (2 * p) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hpow2 : (q ^ p) ^ 2 = q ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 1
      ring
    calc
      2 * (k / (p + 1) * q ^ (p + 1)) * (k * p * q ^ (p - 1)) - (k * q ^ p) ^ 2
          = (2 * k ^ 2 * p / (p + 1)) * (q ^ (p + 1) * q ^ (p - 1)) - k ^ 2 * (q ^ p) ^ 2 := by
              ring
      _ = (2 * k ^ 2 * p / (p + 1)) * q ^ (2 * p) - k ^ 2 * q ^ (2 * p) := by
            rw [hpow1, hpow2]
      _ = (k ^ 2 * (p - 1) / (p + 1)) * q ^ (2 * p) := by
            have hp10 : p + 1 ≠ 0 := hp1.ne'
            field_simp
            ring
  constructor
  · intro h
    have h1 := sub_nonneg.mpr (h 1 zero_lt_one)
    rw [h_eq 1 zero_lt_one, Real.one_rpow, mul_one] at h1
    have hnum : 0 ≤ k ^ 2 * (p - 1) :=
      (div_nonneg_iff.mp h1).elim And.left (fun hneg ↦ by linarith [hneg.2])
    have hp_sub : 0 ≤ p - 1 := nonneg_of_mul_nonneg_right hnum (sq_pos_of_pos hk)
    linarith
  · intro hp_ge q hq
    rw [← sub_nonneg, h_eq q hq]
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hp_ge)) hp1.le)
      (Real.rpow_nonneg hq.le _)

/-! ### Section 10: Volumetric Contact Model, Ellipsoid Impact, and Table 1 -/

/-- $\alpha$-regularised volumetric contact potential
$U(\delta) = \frac{K_n}{\alpha+1} V_c(\delta)^{\alpha+1}$ (Eq. 273). -/
@[expose] def volumetricPotential (K_n α : ℝ) (V_c : ℝ → ℝ) (δ : ℝ) : ℝ :=
  K_n / (α + 1) * V_c δ ^ (α + 1)

theorem volumetricPotential_def (K_n α : ℝ) (V_c : ℝ → ℝ) (δ : ℝ) :
    volumetricPotential K_n α V_c δ = K_n / (α + 1) * V_c δ ^ (α + 1) := rfl

@[simp]
theorem volumetricPotential_apply (K_n α : ℝ) (V_c : ℝ → ℝ) (δ : ℝ) :
    volumetricPotential K_n α V_c δ = K_n / (α + 1) * V_c δ ^ (α + 1) := rfl

/-- Elastic restoring force $U'(\delta) = K_n V_c(\delta)^\alpha S_n(\delta)$ for the volumetric
contact model (Eq. 275). -/
theorem hasDerivAt_volumetricPotential {K_n α δ S : ℝ} {V_c : ℝ → ℝ}
    (hα : α + 1 ≠ 0) (hV_pos : 0 < V_c δ) (hV : HasDerivAt V_c S δ) :
    HasDerivAt (volumetricPotential K_n α V_c) (K_n * V_c δ ^ α * S) δ := by
  have hd := ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hV_pos.ne')).comp δ hV).const_mul
    (K_n / (α + 1))
  have hmul : K_n / (α + 1) * ((α + 1) * V_c δ ^ (α + 1 - 1) * S) = K_n * V_c δ ^ α * S := by
    rw [add_sub_cancel_right]
    field_simp
  rwa [hmul] at hd

theorem deriv_volumetricPotential {K_n α δ S : ℝ} {V_c : ℝ → ℝ}
    (hα : α + 1 ≠ 0) (hV_pos : 0 < V_c δ) (hV : HasDerivAt V_c S δ) :
    deriv (volumetricPotential K_n α V_c) δ = K_n * V_c δ ^ α * S :=
  (hasDerivAt_volumetricPotential hα hV_pos hV).deriv

/-- **Universal damping law for volumetric contact models (Eq. 284)**:
$C(\delta) = C_0 \sqrt{\frac{m K_n (\alpha + 1)}{2 M K}}\, S_n(\delta)
V_c(\delta)^{(\alpha - 1)/2}$. -/
theorem universalDampingCoeff_volumetricPotential {C₀ m M K K_n α δ S : ℝ} {V_c : ℝ → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hKn : 0 < K_n) (hα : -1 < α)
    (hV_pos : 0 < V_c δ) (hV : HasDerivAt V_c S δ) :
    universalDampingCoeff C₀ m M K (volumetricPotential K_n α V_c) δ =
      C₀ * Real.sqrt (m * K_n * (α + 1) / (2 * M * K)) * (S * V_c δ ^ ((α - 1) / 2)) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [universalDampingCoeff_apply, deriv_volumetricPotential hα1.ne' hV_pos hV,
    volumetricPotential_apply]
  have hV_split : V_c δ ^ (α + 1) = (V_c δ ^ ((α + 1) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
    congr 1
    ring
  have h2KU : 2 * K * (K_n / (α + 1) * V_c δ ^ (α + 1)) =
      (2 * K * K_n / (α + 1)) * (V_c δ ^ ((α + 1) / 2)) ^ 2 := by
    rw [hV_split]
    ring
  rw [h2KU, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hV_pos.le _)]
  have hsqrt :
      Real.sqrt (m / M) * (K_n / Real.sqrt (2 * K * K_n / (α + 1))) =
        Real.sqrt (m * K_n * (α + 1) / (2 * M * K)) := by
    have h1 : 0 < Real.sqrt (m / M) * (K_n / Real.sqrt (2 * K * K_n / (α + 1))) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity))
        (div_pos hKn (Real.sqrt_pos.mpr (by positivity)))
    have h2 : 0 < Real.sqrt (m * K_n * (α + 1) / (2 * M * K)) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [← sq_eq_sq₀ h1.le h2.le, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hM0 : M ≠ 0 := hM.ne'
    have hK0 : K ≠ 0 := hK.ne'
    have hKn0 : K_n ≠ 0 := hKn.ne'
    have hα0 : α + 1 ≠ 0 := hα1.ne'
    field_simp
  have hpow : V_c δ ^ α / V_c δ ^ ((α + 1) / 2) = V_c δ ^ ((α - 1) / 2) := by
    rw [← Real.rpow_sub hV_pos]
    congr 1
    ring
  calc
    C₀ * Real.sqrt (m / M) *
        (K_n * V_c δ ^ α * S / (Real.sqrt (2 * K * K_n / (α + 1)) * V_c δ ^ ((α + 1) / 2)))
        = C₀ * (Real.sqrt (m / M) * (K_n / Real.sqrt (2 * K * K_n / (α + 1)))) *
            (S * (V_c δ ^ α / V_c δ ^ ((α + 1) / 2))) := by ring
    _ = C₀ * Real.sqrt (m * K_n * (α + 1) / (2 * M * K)) * (S * V_c δ ^ ((α - 1) / 2)) := by
          rw [hsqrt, hpow]

/-- **Quadratic volumetric scaling ($\alpha = 1/2$, line 287)**:
$C(\delta) = C_0 \sqrt{\frac{3 m K_n}{4 M K}}\, S_n(\delta) V_c(\delta)^{-1/4}$. -/
theorem universalDampingCoeff_volumetricPotential_half {C₀ m M K K_n δ S : ℝ} {V_c : ℝ → ℝ}
    (hm : 0 < m) (hM : 0 < M) (hK : 0 < K) (hKn : 0 < K_n)
    (hV_pos : 0 < V_c δ) (hV : HasDerivAt V_c S δ) :
    universalDampingCoeff C₀ m M K (volumetricPotential K_n (1 / 2) V_c) δ =
      C₀ * Real.sqrt (3 * m * K_n / (4 * M * K)) * (S * V_c δ ^ (-(1 / 4 : ℝ))) := by
  rw [universalDampingCoeff_volumetricPotential hm hM hK hKn (by norm_num) hV_pos hV]
  congr 1
  · congr 2
    ring
  · congr 2
    ring

/-- Exact geometric cross-sectional contact area
$S_n(\delta) = \frac{\pi b c}{a^2}(2a\delta - \delta^2)$ of an ellipsoid impacting a flat wall
along the $a$-axis (Eq. 279). -/
@[expose] def ellipsoidOverlapArea (a b c δ : ℝ) : ℝ :=
  Real.pi * b * c / a ^ 2 * (2 * a * δ - δ ^ 2)

theorem ellipsoidOverlapArea_def (a b c δ : ℝ) :
    ellipsoidOverlapArea a b c δ = Real.pi * b * c / a ^ 2 * (2 * a * δ - δ ^ 2) := rfl

@[simp]
theorem ellipsoidOverlapArea_apply (a b c δ : ℝ) :
    ellipsoidOverlapArea a b c δ = Real.pi * b * c / a ^ 2 * (2 * a * δ - δ ^ 2) := rfl

/-- Exact geometric overlap volume $V_c(\delta) = \frac{\pi b c}{a^2}(a\delta^2 - \delta^3/3)$
of an ellipsoid impacting a flat wall along the $a$-axis (Eq. 279). -/
@[expose] def ellipsoidOverlapVolume (a b c δ : ℝ) : ℝ :=
  Real.pi * b * c / a ^ 2 * (a * δ ^ 2 - δ ^ 3 / 3)

theorem ellipsoidOverlapVolume_def (a b c δ : ℝ) :
    ellipsoidOverlapVolume a b c δ = Real.pi * b * c / a ^ 2 * (a * δ ^ 2 - δ ^ 3 / 3) := rfl

@[simp]
theorem ellipsoidOverlapVolume_apply (a b c δ : ℝ) :
    ellipsoidOverlapVolume a b c δ = Real.pi * b * c / a ^ 2 * (a * δ ^ 2 - δ ^ 3 / 3) := rfl

theorem hasDerivAt_ellipsoidOverlapVolume (a b c δ : ℝ) :
    HasDerivAt (ellipsoidOverlapVolume a b c) (ellipsoidOverlapArea a b c δ) δ := by
  have h1 : HasDerivAt (fun x ↦ a * x ^ 2) (a * (2 * δ ^ (2 - 1))) δ :=
    (hasDerivAt_pow 2 δ).const_mul a
  have h2 : HasDerivAt (fun x ↦ x ^ 3 / 3) (3 * δ ^ (3 - 1) / 3) δ :=
    (hasDerivAt_pow 3 δ).div_const 3
  have hd := (h1.sub h2).const_mul (Real.pi * b * c / a ^ 2)
  have heq : Real.pi * b * c / a ^ 2 * (a * (2 * δ ^ (2 - 1)) - 3 * δ ^ (3 - 1) / 3) =
      ellipsoidOverlapArea a b c δ := by
    simp only [Nat.add_one_sub_one, pow_one, ellipsoidOverlapArea_apply]
    ring
  rwa [heq] at hd

theorem deriv_ellipsoidOverlapVolume (a b c δ : ℝ) :
    deriv (ellipsoidOverlapVolume a b c) δ = ellipsoidOverlapArea a b c δ :=
  (hasDerivAt_ellipsoidOverlapVolume a b c δ).deriv

theorem hasDerivAt_ellipsoidOverlapArea (a b c δ : ℝ) :
    HasDerivAt (ellipsoidOverlapArea a b c)
      (Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ)) δ := by
  have h1 : HasDerivAt (fun x ↦ 2 * a * x) (2 * a) δ := by
    simpa using (hasDerivAt_id δ).const_mul (2 * a)
  have h2 : HasDerivAt (fun x ↦ x ^ 2) (2 * δ ^ (2 - 1)) δ := hasDerivAt_pow 2 δ
  have hd := (h1.sub h2).const_mul (Real.pi * b * c / a ^ 2)
  have heq : Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ ^ (2 - 1)) =
      Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ) := by
    simp only [Nat.add_one_sub_one, pow_one]
  rwa [heq] at hd

theorem ellipsoidOverlapArea_pos_of_mem_Ioo {a b c δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hδ : δ ∈ Ioo 0 (2 * a)) :
    0 < ellipsoidOverlapArea a b c δ := by
  rw [ellipsoidOverlapArea_apply]
  have hfac : 2 * a * δ - δ ^ 2 = δ * (2 * a - δ) := by ring
  rw [hfac]
  exact mul_pos (div_pos (mul_pos (mul_pos Real.pi_pos hb) hc) (sq_pos_of_pos ha))
    (mul_pos hδ.1 (sub_pos.mpr hδ.2))

theorem ellipsoidOverlapVolume_pos_of_mem_Ioo {a b c δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hδ : δ ∈ Ioo 0 (2 * a)) :
    0 < ellipsoidOverlapVolume a b c δ := by
  rw [ellipsoidOverlapVolume_apply]
  have hfac : a * δ ^ 2 - δ ^ 3 / 3 = δ ^ 2 * (3 * a - δ) / 3 := by ring
  rw [hfac]
  exact mul_pos (div_pos (mul_pos (mul_pos Real.pi_pos hb) hc) (sq_pos_of_pos ha))
    (div_pos (mul_pos (sq_pos_of_pos hδ.1) (by linarith [hδ.1, hδ.2])) zero_lt_three)

private theorem hasDerivAt_ellipsoidPotential_zero {a b c K_n α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hα : 0 ≤ α) :
    HasDerivAt (volumetricPotential K_n α (ellipsoidOverlapVolume a b c)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hα1 : α + 1 ≠ 0 := by linarith
  have h0 : volumetricPotential K_n α (ellipsoidOverlapVolume a b c) 0 = 0 := by
    rw [volumetricPotential_apply, ellipsoidOverlapVolume_apply]
    simp [Real.zero_rpow hα1]
  let C : ℝ := Real.pi * b * c / a ^ 2
  have hC_pos : 0 < C := div_pos (mul_pos (mul_pos Real.pi_pos hb) hc) (sq_pos_of_pos ha)
  have hslope_eq : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      slope (volumetricPotential K_n α (ellipsoidOverlapVolume a b c)) 0 δ =
        K_n / (α + 1) * (C * (a - δ / 3)) ^ (α + 1) *
          (if 0 ≤ δ then δ ^ (2 * α + 1) else -((-δ) ^ (2 * α + 1))) := by
    filter_upwards [eventually_nhdsWithin_of_forall (fun x (hx : x ≠ 0) ↦ hx),
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < 3 * a))] with δ hδ0 hδ3a
    rw [mem_Iio] at hδ3a
    rw [slope_def_field, h0, sub_zero, sub_zero, volumetricPotential_apply,
      ellipsoidOverlapVolume_apply]
    have hbase : 0 < C * (a - δ / 3) := mul_pos hC_pos (by linarith)
    have hV : C * (a * δ ^ 2 - δ ^ 3 / 3) = δ ^ 2 * (C * (a - δ / 3)) := by ring
    rw [hV, Real.mul_rpow (sq_nonneg δ) hbase.le]
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · have hpos' : 0 < -δ := neg_pos.mpr hneg
      have hsq : δ ^ 2 = (-δ) ^ 2 := by ring
      have hrpow : ((-δ) ^ 2) ^ (α + 1) = (-δ) ^ (2 * α + 1) * (-δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos'.le]
        have hexp : (↑(2 : ℕ) : ℝ) * (α + 1) = (2 * α + 1) + 1 := by push_cast; ring
        rw [hexp, Real.rpow_add hpos', Real.rpow_one]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hneg)), hsq, hrpow]
      field_simp
    · have hrpow : (δ ^ 2) ^ (α + 1) = δ ^ (2 * α + 1) * δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        have hexp : (↑(2 : ℕ) : ℝ) * (α + 1) = (2 * α + 1) + 1 := by push_cast; ring
        rw [hexp, Real.rpow_add hpos, Real.rpow_one]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos.le h), hrpow]
      field_simp
  refine Tendsto.congr' (Filter.EventuallyEq.symm hslope_eq) ?_
  have h1 : Tendsto (fun δ : ℝ ↦ K_n / (α + 1) * (C * (a - δ / 3)) ^ (α + 1))
      (𝓝 0) (𝓝 (K_n / (α + 1) * (C * (a - 0 / 3)) ^ (α + 1))) := by
    refine Tendsto.const_mul _ ((Real.continuous_rpow_const (by linarith)).tendsto _ |>.comp ?_)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_id.div_const 3))
  have h2 : Tendsto (fun δ : ℝ ↦ if 0 ≤ δ then δ ^ (2 * α + 1) else -((-δ) ^ (2 * α + 1)))
      (𝓝 0) (𝓝 0) := by
    have hcont :
        Continuous (fun δ : ℝ ↦ if 0 ≤ δ then δ ^ (2 * α + 1) else -((-δ) ^ (2 * α + 1))) := by
      refine Continuous.if_le (Real.continuous_rpow_const (by linarith))
        (Real.continuous_rpow_const (by linarith) |>.comp continuous_neg |>.neg)
        continuous_const continuous_id fun δ hδ ↦ ?_
      rw [← hδ, neg_zero, Real.zero_rpow (by linarith : 2 * α + 1 ≠ 0), neg_zero]
    have hval0 :
        (if (0 : ℝ) ≤ 0 then (0 : ℝ) ^ (2 * α + 1) else -((-(0 : ℝ)) ^ (2 * α + 1))) = 0 := by
      simp [Real.zero_rpow (by linarith : 2 * α + 1 ≠ 0)]
    have ht := hcont.tendsto 0
    rwa [hval0] at ht
  simpa only [mul_zero] using ((h1.mul h2).mono_left nhdsWithin_le_nhds)

/-- For ellipsoid semi-axes $a, b, c > 0$, stiffness $K_n > 0$, and exponent $\alpha \ge 0$, the
$\alpha$-regularised volumetric ellipsoid potential is a `LocalContactPotential` on $[0, 2a)$. -/
theorem localContactPotential_ellipsoid {a b c K_n α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hKn : 0 < K_n) (hα : 0 ≤ α) :
    LocalContactPotential (volumetricPotential K_n α (ellipsoidOverlapVolume a b c)) (2 * a) where
  hR := by linarith
  hContDiff1 := by
    have hU_diff : ∀ δ ∈ Ico 0 (2 * a),
        HasDerivAt (volumetricPotential K_n α (ellipsoidOverlapVolume a b c))
          (K_n * ellipsoidOverlapVolume a b c δ ^ α * ellipsoidOverlapArea a b c δ) δ := by
      intro δ hδ
      rcases eq_or_lt_of_le hδ.1 with rfl | hpos
      · simpa [ellipsoidOverlapArea_apply] using hasDerivAt_ellipsoidPotential_zero ha hb hc hα
      · exact hasDerivAt_volumetricPotential (by linarith)
          (ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc ⟨hpos, hδ.2⟩)
          (hasDerivAt_ellipsoidOverlapVolume a b c δ)
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 (2 * a))]
    refine ⟨fun δ hδ ↦ (hU_diff δ hδ).differentiableAt.differentiableWithinAt, ?_⟩
    have heq : EqOn (derivWithin (volumetricPotential K_n α (ellipsoidOverlapVolume a b c))
        (Ico 0 (2 * a)))
        (fun δ ↦ K_n * ellipsoidOverlapVolume a b c δ ^ α * ellipsoidOverlapArea a b c δ)
        (Ico 0 (2 * a)) := by
      intro δ hδ
      rw [DifferentiableAt.derivWithin (hU_diff δ hδ).differentiableAt
        (uniqueDiffOn_Ico 0 (2 * a) δ hδ), (hU_diff δ hδ).deriv]
    refine ContinuousOn.congr ?_ heq
    have hcontV : Continuous (ellipsoidOverlapVolume a b c) := by
      unfold ellipsoidOverlapVolume; fun_prop
    have hcontS : Continuous (ellipsoidOverlapArea a b c) := by
      unfold ellipsoidOverlapArea; fun_prop
    exact ((continuous_const.mul ((Real.continuous_rpow_const hα).comp hcontV)).mul
      hcontS).continuousOn
  hContDiff2 := by
    refine ContDiffOn.mul contDiffOn_const ?_
    intro δ hδ
    have hV_pos := ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc hδ
    have hV_cd : ContDiffWithinAt ℝ 2 (ellipsoidOverlapVolume a b c) (Ioo 0 (2 * a)) δ := by
      have hcont : ContDiff ℝ 2 (ellipsoidOverlapVolume a b c) := by
        unfold ellipsoidOverlapVolume; fun_prop
      exact hcont.contDiffWithinAt
    exact (Real.contDiffAt_rpow_const (Or.inl hV_pos.ne')).contDiffWithinAt.comp δ hV_cd
      (mapsTo_univ _ _)
  hZero := by
    rw [volumetricPotential_apply, ellipsoidOverlapVolume_apply]
    simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  hDerivPos δ hδ := by
    rw [deriv_volumetricPotential (by linarith) (ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc hδ)
      (hasDerivAt_ellipsoidOverlapVolume a b c δ)]
    exact mul_pos (mul_pos hKn (Real.rpow_pos_of_pos
      (ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc hδ) α))
      (ellipsoidOverlapArea_pos_of_mem_Ioo ha hb hc hδ)

/-- **Exact ellipsoid stiffening theorem for $\alpha = 1/2$ (Section 10, line 296)**: for any
ellipsoid with semi-axes $a, b, c > 0$ and stiffness $K_n > 0$, the quadratic volumetric potential
($\alpha = 1/2$) satisfies the stiffening condition $2 U(\delta) U''(\delta) \ge [U'(\delta)]^2$
for all $\delta \in (0, 0.735 a]$. -/
theorem ellipsoid_stiffening_half {a b c K_n δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hKn : 0 < K_n)
    (hδ : δ ∈ Ioc 0 (0.735 * a)) :
    let U := volumetricPotential K_n (1 / 2) (ellipsoidOverlapVolume a b c)
    (deriv U δ) ^ 2 ≤ 2 * U δ * deriv (deriv U) δ := by
  intro U
  have hδ_ioo : δ ∈ Ioo 0 (2 * a) := ⟨hδ.1, by linarith [hδ.2]⟩
  have hV_pos : 0 < ellipsoidOverlapVolume a b c δ :=
    ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc hδ_ioo
  have hd1 : deriv U δ =
      K_n * ellipsoidOverlapVolume a b c δ ^ (1 / 2 : ℝ) * ellipsoidOverlapArea a b c δ :=
    deriv_volumetricPotential (by norm_num) hV_pos (hasDerivAt_ellipsoidOverlapVolume a b c δ)
  have hev : deriv U =ᶠ[𝓝 δ] fun x ↦
      K_n * ellipsoidOverlapVolume a b c x ^ (1 / 2 : ℝ) * ellipsoidOverlapArea a b c x := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ_ioo] with x hx
    exact deriv_volumetricPotential (by norm_num)
      (ellipsoidOverlapVolume_pos_of_mem_Ioo ha hb hc hx)
      (hasDerivAt_ellipsoidOverlapVolume a b c x)
  have hd2_at : HasDerivAt (fun x ↦
      K_n * ellipsoidOverlapVolume a b c x ^ (1 / 2 : ℝ) * ellipsoidOverlapArea a b c x)
      (K_n * ((1 / 2 : ℝ) * ellipsoidOverlapVolume a b c δ ^ ((1 / 2 : ℝ) - 1) *
        ellipsoidOverlapArea a b c δ) * ellipsoidOverlapArea a b c δ +
        K_n * ellipsoidOverlapVolume a b c δ ^ (1 / 2 : ℝ) *
          (Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ))) δ := by
    have hV_half := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hV_pos.ne')).comp δ
      (hasDerivAt_ellipsoidOverlapVolume a b c δ)
    exact (hV_half.const_mul K_n).mul (hasDerivAt_ellipsoidOverlapArea a b c δ)
  have hd2 : deriv (deriv U) δ =
      K_n * ((1 / 2 : ℝ) * ellipsoidOverlapVolume a b c δ ^ ((1 / 2 : ℝ) - 1) *
        ellipsoidOverlapArea a b c δ) * ellipsoidOverlapArea a b c δ +
        K_n * ellipsoidOverlapVolume a b c δ ^ (1 / 2 : ℝ) *
          (Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ)) := by
    rw [hev.deriv_eq, hd2_at.deriv]
  set V := ellipsoidOverlapVolume a b c δ
  set S := ellipsoidOverlapArea a b c δ
  set S' := Real.pi * b * c / a ^ 2 * (2 * a - 2 * δ)
  have hV_rpow1 : V ^ ((1 / 2 : ℝ) + 1) * V ^ ((1 / 2 : ℝ) - 1) = V := by
    rw [← Real.rpow_add hV_pos]
    norm_num
  have hV_rpow2 : V ^ ((1 / 2 : ℝ) + 1) * V ^ (1 / 2 : ℝ) = V ^ 2 := by
    rw [← Real.rpow_add hV_pos]
    have hexp : (1 / 2 : ℝ) + 1 + 1 / 2 = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hV_rpow3 : (V ^ (1 / 2 : ℝ)) ^ 2 = V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]
    norm_num
  have hdiff_id :
      2 * U δ * deriv (deriv U) δ - (deriv U δ) ^ 2 =
        1 / 3 * K_n ^ 2 * V * (4 * V * S' - S ^ 2) := by
    rw [hd1, hd2]
    dsimp only [U]
    rw [volumetricPotential_apply]
    calc
      2 * (K_n / (1 / 2 + 1) * V ^ ((1 / 2 : ℝ) + 1)) *
          (K_n * (1 / 2 * V ^ ((1 / 2 : ℝ) - 1) * S) * S + K_n * V ^ (1 / 2 : ℝ) * S') -
          (K_n * V ^ (1 / 2 : ℝ) * S) ^ 2
          = 2 / 3 * K_n ^ 2 * (V ^ ((1 / 2 : ℝ) + 1) * V ^ ((1 / 2 : ℝ) - 1)) * S ^ 2 +
              4 / 3 * K_n ^ 2 * (V ^ ((1 / 2 : ℝ) + 1) * V ^ (1 / 2 : ℝ)) * S' -
              K_n ^ 2 * (V ^ (1 / 2 : ℝ)) ^ 2 * S ^ 2 := by ring
      _ = 2 / 3 * K_n ^ 2 * V * S ^ 2 + 4 / 3 * K_n ^ 2 * V ^ 2 * S' -
            K_n ^ 2 * V * S ^ 2 := by rw [hV_rpow1, hV_rpow2, hV_rpow3]
      _ = 1 / 3 * K_n ^ 2 * V * (4 * V * S' - S ^ 2) := by ring
  let C : ℝ := Real.pi * b * c / a ^ 2
  have hC_pos : 0 < C := div_pos (mul_pos (mul_pos Real.pi_pos hb) hc) (sq_pos_of_pos ha)
  have hpoly : 4 * V * S' - S ^ 2 =
      1 / 3 * C ^ 2 * δ ^ 2 * (12 * a ^ 2 - 20 * a * δ + 5 * δ ^ 2) := by
    dsimp only [V, S, S', C]
    rw [ellipsoidOverlapVolume_apply, ellipsoidOverlapArea_apply]
    ring
  have hquad : 0 < 12 * a ^ 2 - 20 * a * δ + 5 * δ ^ 2 := by
    have h1 : 0 ≤ 0.735 * a - δ := sub_nonneg.mpr hδ.2
    have h2 : 0 ≤ 3.265 * a - δ := by linarith [hδ.2]
    nlinarith [mul_nonneg h1 h2, sq_pos_of_pos ha]
  rw [← sub_nonneg, hdiff_id, hpoly]
  positivity

/-! #### Certified Table 1 Bounds (Lines 298–310) -/

/-- Ellipsoid contact potential for the benchmark parameters of Section 10 and Table 1:
$a = 0.015\text{ m}$, $b = c = 0.008\text{ m}$, $K_n = 10^8\text{ Pa}$, $\alpha = 1/2$. -/
@[expose] def table1Potential (δ : ℝ) : ℝ :=
  volumetricPotential (10 ^ 8) (1 / 2) (ellipsoidOverlapVolume 0.015 0.008 0.008) δ

theorem table1Potential_def (δ : ℝ) :
    table1Potential δ =
      volumetricPotential (10 ^ 8) (1 / 2) (ellipsoidOverlapVolume 0.015 0.008 0.008) δ := rfl

theorem table1Potential_apply (δ : ℝ) :
    table1Potential δ =
      volumetricPotential (10 ^ 8) (1 / 2) (ellipsoidOverlapVolume 0.015 0.008 0.008) δ := rfl

private theorem table1_volume_bounds {δ : ℝ} (hδ₀ : 0 < δ) (hδa : δ < 0.015) :
    3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ ^ 2 - δ ^ 3 / 3) <
      ellipsoidOverlapVolume 0.015 0.008 0.008 δ ∧
    ellipsoidOverlapVolume 0.015 0.008 0.008 δ <
      3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ ^ 2 - δ ^ 3 / 3) := by
  have h45 : 0 < 0.045 - δ := by linarith
  have hpoly : 0 < 0.015 * δ ^ 2 - δ ^ 3 / 3 := by
    have : 0.015 * δ ^ 2 - δ ^ 3 / 3 = δ ^ 2 * (0.045 - δ) / 3 := by ring
    rw [this]; positivity
  rw [ellipsoidOverlapVolume_apply]
  refine ⟨mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right Real.pi_gt_d6 (by norm_num)) (by norm_num))
    (by norm_num)) hpoly,
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right Real.pi_lt_d6 (by norm_num)) (by norm_num))
    (by norm_num)) hpoly⟩

private theorem table1_area_bounds {δ : ℝ} (hδ₀ : 0 < δ) (hδa : δ < 0.015) :
    3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ - δ ^ 2) <
      ellipsoidOverlapArea 0.015 0.008 0.008 δ ∧
    ellipsoidOverlapArea 0.015 0.008 0.008 δ <
      3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ - δ ^ 2) := by
  have h30 : 0 < 0.03 - δ := by linarith
  have hpoly : 0 < 2 * 0.015 * δ - δ ^ 2 := by
    have : 2 * 0.015 * δ - δ ^ 2 = δ * (0.03 - δ) := by ring
    rw [this]; positivity
  rw [ellipsoidOverlapArea_apply]
  refine ⟨mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right Real.pi_gt_d6 (by norm_num)) (by norm_num))
    (by norm_num)) hpoly,
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right Real.pi_lt_d6 (by norm_num)) (by norm_num))
    (by norm_num)) hpoly⟩

private theorem table1_delta_enclosure {v₀ δ_lo δ_hi : ℝ}
    (hv₀ : 0 < v₀) (hδ_lo_pos : 0 < δ_lo) (hδ_lohi : δ_lo < δ_hi) (hδ_hi_lt : δ_hi < 0.015)
    (hU_lo_sq :
      (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 *
        (3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3)) ^ 3 <
        (1 / 2 * 0.05 * v₀ ^ 2) ^ 2)
    (hU_hi_sq :
      (1 / 2 * 0.05 * v₀ ^ 2) ^ 2 <
        (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 *
          (3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3)) ^ 3) :
    let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * v₀ ^ 2)
    δ_lo < δ_max ∧ δ_max < δ_hi ∧ table1Potential δ_max = 1 / 2 * 0.05 * v₀ ^ 2 := by
  intro δ_max
  have hloc : LocalContactPotential table1Potential (2 * 0.015) :=
    localContactPotential_ellipsoid (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hEk_pos : (0 : ℝ) < 1 / 2 * 0.05 * v₀ ^ 2 := by positivity
  have hδ_hi_pos : 0 < δ_hi := hδ_lo_pos.trans hδ_lohi
  have hδ_lo_ioo : δ_lo ∈ Ioo 0 (2 * 0.015) := ⟨hδ_lo_pos, by linarith⟩
  have hδ_hi_ioo : δ_hi ∈ Ioo 0 (2 * 0.015) := ⟨hδ_hi_pos, by linarith⟩
  have hU_lo_lt : table1Potential δ_lo < 1 / 2 * 0.05 * v₀ ^ 2 := by
    have hV_pos := ellipsoidOverlapVolume_pos_of_mem_Ioo (a := 0.015) (b := 0.008) (c := 0.008)
      (by norm_num) (by norm_num) (by norm_num) hδ_lo_ioo
    have hV_lt := (table1_volume_bounds hδ_lo_pos (hδ_lohi.trans hδ_hi_lt)).2
    have hbase_nn : 0 ≤ 3.141593 * 0.008 * 0.008 / 0.015 ^ 2 *
        (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3) := (hV_pos.trans hV_lt).le
    let b1 := 3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3)
    have hsq : ((10 ^ 8 : ℝ) / (1 / 2 + 1) * b1 ^ ((1 / 2 : ℝ) + 1)) ^ 2 =
        (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 * b1 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (b1 ^ ((1 / 2 : ℝ) + 1)) 2, ← Real.rpow_mul hbase_nn]
      have hexp : ((1 / 2 : ℝ) + 1) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      ring
    have h2 : (10 ^ 8 : ℝ) / (1 / 2 + 1) * b1 ^ ((1 / 2 : ℝ) + 1) < 1 / 2 * 0.05 * v₀ ^ 2 := by
      have hsq_lt : ((10 ^ 8 : ℝ) / (1 / 2 + 1) * b1 ^ ((1 / 2 : ℝ) + 1)) ^ 2 <
          (1 / 2 * 0.05 * v₀ ^ 2) ^ 2 := hsq.symm ▸ hU_lo_sq
      clear hU_lo_sq hU_hi_sq hsq
      nlinarith [sq_lt_sq.mp hsq_lt]
    rw [table1Potential_apply, volumetricPotential_apply]
    exact (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hV_pos.le hV_lt (by norm_num))
      (by norm_num)).trans h2
  have hU_hi_gt : 1 / 2 * 0.05 * v₀ ^ 2 < table1Potential δ_hi := by
    have hV_gt := (table1_volume_bounds hδ_hi_pos hδ_hi_lt).1
    let b2 := 3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3)
    have h45 : 0 < 0.045 - δ_hi := by linarith
    have hV_rat_pos : 0 < b2 := by
      dsimp only [b2]
      have : 0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3 = δ_hi ^ 2 * (0.045 - δ_hi) / 3 := by ring
      rw [this]; positivity
    have hsq : ((10 ^ 8 : ℝ) / (1 / 2 + 1) * b2 ^ ((1 / 2 : ℝ) + 1)) ^ 2 =
        (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 * b2 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (b2 ^ ((1 / 2 : ℝ) + 1)) 2, ← Real.rpow_mul hV_rat_pos.le]
      have hexp : ((1 / 2 : ℝ) + 1) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      ring
    have h1 : 1 / 2 * 0.05 * v₀ ^ 2 < (10 ^ 8 : ℝ) / (1 / 2 + 1) * b2 ^ ((1 / 2 : ℝ) + 1) := by
      have hpos_rhs : 0 < (10 ^ 8 : ℝ) / (1 / 2 + 1) * b2 ^ ((1 / 2 : ℝ) + 1) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hV_rat_pos _)
      have hsq_lt : (1 / 2 * 0.05 * v₀ ^ 2) ^ 2 <
          ((10 ^ 8 : ℝ) / (1 / 2 + 1) * b2 ^ ((1 / 2 : ℝ) + 1)) ^ 2 := hsq ▸ hU_hi_sq
      clear hU_lo_sq hU_hi_sq hsq
      nlinarith
    rw [table1Potential_apply, volumetricPotential_apply]
    exact h1.trans (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hV_rat_pos.le hV_gt (by norm_num))
      (by norm_num))
  have hspec := localTurningPoint_spec hloc hEk_pos ⟨δ_hi, hδ_hi_ioo, hU_hi_gt.le⟩
  refine ⟨?_, ?_, hspec.2⟩
  · by_contra hle
    push Not at hle
    have := hloc.strictMonoOn.monotoneOn (Ioo_subset_Ico_self hspec.1)
      (Ioo_subset_Ico_self hδ_lo_ioo) hle
    linarith [hspec.2, hU_lo_lt]
  · by_contra hle
    push Not at hle
    have := hloc.strictMonoOn.monotoneOn (Ioo_subset_Ico_self hδ_hi_ioo)
      (Ioo_subset_Ico_self hspec.1) hle
    linarith [hspec.2, hU_hi_gt]

private theorem table1_row_enclosure
    {v₀ δ_lo δ_hi f_lo' f_hi' δ_out_lo δ_out_hi f_out_lo f_out_hi dt_out_lo dt_out_hi : ℝ}
    (hv₀ : 0 < v₀)
    (hδ_lo_pos : 0 < δ_lo) (hδ_lohi : δ_lo < δ_hi) (hδ_hi_lt : δ_hi < 0.015)
    (hδ_lo_out : δ_out_lo < δ_lo) (hδ_hi_out : δ_hi < δ_out_hi)
    (hf_lo_pos : 0 < f_lo') (hf_hi_pos : 0 < f_hi')
    (hf_lo_out : f_out_lo < f_lo') (hf_hi_out : f_hi' < f_out_hi)
    (hdt_lo_pos : 0 < dt_out_lo) (hdt_hi_pos : 0 < dt_out_hi)
    (hU_lo_sq :
      (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 *
        (3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3)) ^ 3 <
        (1 / 2 * 0.05 * v₀ ^ 2) ^ 2)
    (hU_hi_sq :
      (1 / 2 * 0.05 * v₀ ^ 2) ^ 2 <
        (4 / 9 : ℝ) * (10 ^ 8 : ℝ) ^ 2 *
          (3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3)) ^ 3)
    (hF_lo_sq :
      f_lo' ^ 2 <
        (10 ^ 8 : ℝ) ^ 2 *
          (3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3)) *
          (3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ_lo - δ_lo ^ 2)) ^ 2)
    (hF_hi_sq :
      (10 ^ 8 : ℝ) ^ 2 *
        (3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3)) *
        (3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ_hi - δ_hi ^ 2)) ^ 2 <
        f_hi' ^ 2)
    (hdt_lo : dt_out_lo * f_hi' < 2 * 0.05 * v₀)
    (hdt_hi : 2 * 0.05 * v₀ < dt_out_hi * f_lo') :
    let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * v₀ ^ 2)
    δ_out_lo < δ_max ∧ δ_max < δ_out_hi ∧
      f_out_lo < deriv table1Potential δ_max ∧ deriv table1Potential δ_max < f_out_hi ∧
      dt_out_lo < safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) ∧
      safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) < dt_out_hi := by
  intro δ_max
  obtain ⟨hδ_gt_lo, hδ_lt_hi, hU_eq⟩ :=
    table1_delta_enclosure hv₀ hδ_lo_pos hδ_lohi hδ_hi_lt hU_lo_sq hU_hi_sq
  clear hU_lo_sq hU_hi_sq
  have hδ_hi_pos : 0 < δ_hi := hδ_lo_pos.trans hδ_lohi
  have hδ_max_pos : 0 < δ_max := hδ_lo_pos.trans hδ_gt_lo
  have hδ_lo_ioo : δ_lo ∈ Ioo 0 (2 * 0.015) := ⟨hδ_lo_pos, by linarith⟩
  have hδ_hi_ioo : δ_hi ∈ Ioo 0 (2 * 0.015) := ⟨hδ_hi_pos, by linarith⟩
  have hδ_max_lt : δ_max < δ_hi := hδ_lt_hi
  have hδ_max_ioo : δ_max ∈ Ioo 0 (2 * 0.015) := ⟨hδ_max_pos, by linarith [hδ_max_lt, hδ_hi_lt]⟩
  have hV_mono : ellipsoidOverlapVolume 0.015 0.008 0.008 δ_lo <
      ellipsoidOverlapVolume 0.015 0.008 0.008 δ_max ∧
      ellipsoidOverlapVolume 0.015 0.008 0.008 δ_max <
      ellipsoidOverlapVolume 0.015 0.008 0.008 δ_hi := by
    have hmono : StrictMonoOn (ellipsoidOverlapVolume 0.015 0.008 0.008) (Ioo 0 (2 * 0.015)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * 0.015))
        (fun x _ ↦ (hasDerivAt_ellipsoidOverlapVolume 0.015 0.008 0.008
          x).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioo] at hx
      rw [deriv_ellipsoidOverlapVolume]
      exact ellipsoidOverlapArea_pos_of_mem_Ioo (by norm_num) (by norm_num) (by norm_num) hx
    exact ⟨hmono hδ_lo_ioo hδ_max_ioo hδ_gt_lo, hmono hδ_max_ioo hδ_hi_ioo hδ_lt_hi⟩
  have hS_mono : ellipsoidOverlapArea 0.015 0.008 0.008 δ_lo <
      ellipsoidOverlapArea 0.015 0.008 0.008 δ_max ∧
      ellipsoidOverlapArea 0.015 0.008 0.008 δ_max <
      ellipsoidOverlapArea 0.015 0.008 0.008 δ_hi := by
    have hmono : StrictMonoOn (ellipsoidOverlapArea 0.015 0.008 0.008) (Ioo 0 0.015) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 0.015)
        (fun x _ ↦ (hasDerivAt_ellipsoidOverlapArea 0.015 0.008 0.008
          x).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_ellipsoidOverlapArea 0.015 0.008 0.008 x).deriv]
      exact mul_pos (div_pos (mul_pos (mul_pos Real.pi_pos (by norm_num)) (by norm_num))
        (by norm_num)) (by linarith [hx.2])
    have h1 : δ_lo ∈ Ioo 0 0.015 := ⟨hδ_lo_pos, hδ_lohi.trans hδ_hi_lt⟩
    have h2 : δ_max ∈ Ioo 0 0.015 := ⟨hδ_max_pos, hδ_lt_hi.trans hδ_hi_lt⟩
    have h3 : δ_hi ∈ Ioo 0 0.015 := ⟨hδ_hi_pos, hδ_hi_lt⟩
    exact ⟨hmono h1 h2 hδ_gt_lo, hmono h2 h3 hδ_lt_hi⟩
  have hd_max_eq : deriv table1Potential δ_max =
      (10 ^ 8 : ℝ) * Real.sqrt (ellipsoidOverlapVolume 0.015 0.008 0.008 δ_max) *
        ellipsoidOverlapArea 0.015 0.008 0.008 δ_max := by
    have hfun : table1Potential =
        volumetricPotential (10 ^ 8) (1 / 2) (ellipsoidOverlapVolume 0.015 0.008 0.008) := rfl
    rw [hfun, deriv_volumetricPotential (by norm_num)
      (ellipsoidOverlapVolume_pos_of_mem_Ioo (by norm_num) (by norm_num) (by norm_num) hδ_max_ioo)
      (hasDerivAt_ellipsoidOverlapVolume 0.015 0.008 0.008 δ_max), Real.sqrt_eq_rpow]
  have hf_gt_lo : f_lo' < deriv table1Potential δ_max := by
    have hVb := (table1_volume_bounds hδ_lo_pos (hδ_lohi.trans hδ_hi_lt)).1
    have hSb := (table1_area_bounds hδ_lo_pos (hδ_lohi.trans hδ_hi_lt)).1
    let v1 := 3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3)
    let s1 := 3.141592 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ_lo - δ_lo ^ 2)
    have h45 : 0 < 0.045 - δ_lo := by linarith
    have h30 : 0 < 0.03 - δ_lo := by linarith
    have hV_rat_pos : 0 < v1 := by
      dsimp only [v1]
      have : 0.015 * δ_lo ^ 2 - δ_lo ^ 3 / 3 = δ_lo ^ 2 * (0.045 - δ_lo) / 3 := by ring
      rw [this]; positivity
    have hS_rat_pos : 0 < s1 := by
      dsimp only [s1]
      have : 2 * 0.015 * δ_lo - δ_lo ^ 2 = δ_lo * (0.03 - δ_lo) := by ring
      rw [this]; positivity
    have hrat_gt : f_lo' < (10 ^ 8 : ℝ) * Real.sqrt v1 * s1 := by
      have hsq : ((10 ^ 8 : ℝ) * Real.sqrt v1 * s1) ^ 2 = (10 ^ 8 : ℝ) ^ 2 * v1 * s1 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hV_rat_pos.le]
      have hrhs_pos : 0 < (10 ^ 8 : ℝ) * Real.sqrt v1 * s1 := by positivity
      have hsq_lt : f_lo' ^ 2 < ((10 ^ 8 : ℝ) * Real.sqrt v1 * s1) ^ 2 := hsq ▸ hF_lo_sq
      clear hF_lo_sq hF_hi_sq hsq
      nlinarith
    rw [hd_max_eq]
    exact hrat_gt.trans (mul_lt_mul''
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hV_rat_pos.le (hVb.trans hV_mono.1)) (by norm_num))
      (hSb.trans hS_mono.1) (by positivity) hS_rat_pos.le)
  have hf_lt_hi : deriv table1Potential δ_max < f_hi' := by
    have hVb := (table1_volume_bounds hδ_hi_pos hδ_hi_lt).2
    have hSb := (table1_area_bounds hδ_hi_pos hδ_hi_lt).2
    have hV_max_pos := ellipsoidOverlapVolume_pos_of_mem_Ioo (a := 0.015) (b := 0.008) (c := 0.008)
      (by norm_num) (by norm_num) (by norm_num) hδ_max_ioo
    have hS_max_pos := ellipsoidOverlapArea_pos_of_mem_Ioo (a := 0.015) (b := 0.008) (c := 0.008)
      (by norm_num) (by norm_num) (by norm_num) hδ_max_ioo
    let v2 := 3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (0.015 * δ_hi ^ 2 - δ_hi ^ 3 / 3)
    let s2 := 3.141593 * 0.008 * 0.008 / 0.015 ^ 2 * (2 * 0.015 * δ_hi - δ_hi ^ 2)
    have hV_rat_nn : 0 ≤ v2 := (hV_max_pos.trans (hV_mono.2.trans hVb)).le
    have hprod_lt :
        (10 ^ 8 : ℝ) * Real.sqrt (ellipsoidOverlapVolume 0.015 0.008 0.008 δ_max) *
          ellipsoidOverlapArea 0.015 0.008 0.008 δ_max <
        (10 ^ 8 : ℝ) * Real.sqrt v2 * s2 :=
      mul_lt_mul''
        (mul_lt_mul_of_pos_left
          (Real.sqrt_lt_sqrt hV_max_pos.le (hV_mono.2.trans hVb)) (by norm_num))
        (hS_mono.2.trans hSb) (by positivity) hS_max_pos.le
    have hrat_lt : (10 ^ 8 : ℝ) * Real.sqrt v2 * s2 < f_hi' := by
      have hsq : ((10 ^ 8 : ℝ) * Real.sqrt v2 * s2) ^ 2 = (10 ^ 8 : ℝ) ^ 2 * v2 * s2 ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hV_rat_nn]
      have hsq_lt : ((10 ^ 8 : ℝ) * Real.sqrt v2 * s2) ^ 2 < f_hi' ^ 2 := hsq ▸ hF_hi_sq
      clear hF_lo_sq hF_hi_sq hsq hprod_lt
      nlinarith
    rw [hd_max_eq]
    exact hprod_lt.trans hrat_lt
  have hdt_eq :
      safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) =
        2 * 0.05 * v₀ / deriv table1Potential δ_max :=
    safeTimestep_eq_two_mul_mass_mul_vel_div_deriv (by norm_num) hv₀ hU_eq
      (hf_lo_pos.trans hf_gt_lo)
  refine ⟨hδ_lo_out.trans hδ_gt_lo, hδ_lt_hi.trans hδ_hi_out,
    hf_lo_out.trans hf_gt_lo, hf_lt_hi.trans hf_hi_out, ?_, ?_⟩
  · rw [hdt_eq, lt_div_iff₀ (hf_lo_pos.trans hf_gt_lo)]
    exact (mul_lt_mul_of_pos_left hf_lt_hi hdt_lo_pos).trans hdt_lo
  · rw [hdt_eq, div_lt_iff₀ (hf_lo_pos.trans hf_gt_lo)]
    exact hdt_hi.trans (mul_lt_mul_of_pos_left hf_gt_lo hdt_hi_pos)

/-- **Table 1 certified bounds for $v_0 = 0.50\text{ m/s}$ (row 1)**:
$\delta_{\max} \in (0.004116, 0.004117)\text{ m}$,
$U'(\delta_{\max}) \in (4.325, 4.326)\text{ N}$, and
$\Delta t_{\mathrm{safe}} \in (0.011559, 0.011560)\text{ s}$. -/
theorem table1_bounds_v0_50 :
    let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * 0.50 ^ 2)
    0.004116 < δ_max ∧ δ_max < 0.004117 ∧
      4.325 < deriv table1Potential δ_max ∧ deriv table1Potential δ_max < 4.326 ∧
      0.011559 < safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) ∧
      safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) < 0.011560 :=
  table1_row_enclosure
    (v₀ := 0.50) (δ_lo := 0.00411658) (δ_hi := 0.00411659)
    (f_lo' := 4.3254) (f_hi' := 4.3255)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1 certified bounds for $v_0 = 0.99\text{ m/s}$ (row 2)**:
$\delta_{\max} \in (0.006706, 0.006707)\text{ m}$,
$U'(\delta_{\max}) \in (10.000, 10.001)\text{ N}$, and
$\Delta t_{\mathrm{safe}} \in (0.009899, 0.009901)\text{ s}$. -/
theorem table1_bounds_v0_99 :
    let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * 0.99 ^ 2)
    0.006706 < δ_max ∧ δ_max < 0.006707 ∧
      10.000 < deriv table1Potential δ_max ∧ deriv table1Potential δ_max < 10.001 ∧
      0.009899 < safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) ∧
      safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) < 0.009901 :=
  table1_row_enclosure
    (v₀ := 0.99) (δ_lo := 0.006706988) (δ_hi := 0.006706995)
    (f_lo' := 10.00001) (f_hi' := 10.00004)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1 certified bounds for $v_0 = 1.50\text{ m/s}$ (row 3)**:
$\delta_{\max} \in (0.009143, 0.009144)\text{ m}$,
$U'(\delta_{\max}) \in (16.102, 16.103)\text{ N}$, and
$\Delta t_{\mathrm{safe}} \in (0.009315, 0.009316)\text{ s}$. -/
theorem table1_bounds_v1_50 :
    let δ_max := localTurningPoint table1Potential (2 * 0.015) (1 / 2 * 0.05 * 1.50 ^ 2)
    0.009143 < δ_max ∧ δ_max < 0.009144 ∧
      16.102 < deriv table1Potential δ_max ∧ deriv table1Potential δ_max < 16.103 ∧
      0.009315 < safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) ∧
      safeTimestep 0.05 (contactStiffnessRatio table1Potential δ_max) < 0.009316 :=
  table1_row_enclosure
    (v₀ := 1.50) (δ_lo := 0.00914338) (δ_hi := 0.00914339)
    (f_lo' := 16.1028) (f_hi' := 16.1029)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_2604_02533
