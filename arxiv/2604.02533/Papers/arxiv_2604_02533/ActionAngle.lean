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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_02533.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Canonical Action–Angle Structure and Point-Canonical Transformations (Sections 4 and 7)

This module formalizes Section 4 (Theorem 1: action variable $J(E)$, period relation
$T(E) = 2\pi\,dJ/dE$, quarter-period elapsed time, and canonical action–angle variables
$(\theta, J)$) and Section 7 (point-canonical lift $x = \sqrt{2U(q)/K}$, symplecticity,
position-dependent effective mass $M_{\mathrm{eff}}(q)$, and the quadratic characterization
$M_{\mathrm{eff}} = \mathrm{const} \iff U(q) = c q^2$) of
*Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*
(`arXiv:2604.02533v1`).
-/

public section

namespace Papers.arxiv_2604_02533

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Action Variable, Oscillation Period, and Action–Angle Coordinates (Section 4) -/

/-- Canonical action variable
$J(E) = \frac{\sqrt{2m}}{\pi}\int_0^{q_{\max}(E)} \sqrt{E - U(q)}\,dq$ for a global contact
potential (Section 4, Eq. 95). -/
@[expose] def actionVariable (sys : ContactSystem) (E : ℝ) : ℝ :=
  Real.sqrt (2 * sys.m) / Real.pi *
    ∫ q in (0 : ℝ)..turningPoint sys.U E, Real.sqrt (E - sys.U q)

@[simp] theorem actionVariable_apply (sys : ContactSystem) (E : ℝ) :
    actionVariable sys E = Real.sqrt (2 * sys.m) / Real.pi *
      ∫ q in (0 : ℝ)..turningPoint sys.U E, Real.sqrt (E - sys.U q) := rfl

/-- Local action variable on $[0, R)$ using `localTurningPoint sys.U R E`. -/
@[expose] def localActionVariable (sys : ContactSystem) (R E : ℝ) : ℝ :=
  Real.sqrt (2 * sys.m) / Real.pi *
    ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, Real.sqrt (E - sys.U q)

@[simp] theorem localActionVariable_apply (sys : ContactSystem) (R E : ℝ) :
    localActionVariable sys R E = Real.sqrt (2 * sys.m) / Real.pi *
      ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, Real.sqrt (E - sys.U q) := rfl

/-- Quarter-period integral
$\frac{T(E)}{4} = \sqrt{\frac{m}{2}} \int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}$
for a global contact potential (Section 4, Eq. 108). -/
@[expose] def quarterPeriodIntegral (sys : ContactSystem) (E : ℝ) : ℝ :=
  Real.sqrt (sys.m / 2) * ∫ q in (0 : ℝ)..turningPoint sys.U E, (Real.sqrt (E - sys.U q))⁻¹

@[simp] theorem quarterPeriodIntegral_apply (sys : ContactSystem) (E : ℝ) :
    quarterPeriodIntegral sys E = Real.sqrt (sys.m / 2) *
      ∫ q in (0 : ℝ)..turningPoint sys.U E, (Real.sqrt (E - sys.U q))⁻¹ := rfl

/-- Local quarter-period integral on $[0, R)$ using `localTurningPoint sys.U R E`. -/
@[expose] def localQuarterPeriodIntegral (sys : ContactSystem) (R E : ℝ) : ℝ :=
  Real.sqrt (sys.m / 2) *
    ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, (Real.sqrt (E - sys.U q))⁻¹

@[simp] theorem localQuarterPeriodIntegral_apply (sys : ContactSystem) (R E : ℝ) :
    localQuarterPeriodIntegral sys R E = Real.sqrt (sys.m / 2) *
      ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, (Real.sqrt (E - sys.U q))⁻¹ := rfl

/-- Full period $T(E) = 4 \cdot (T(E)/4)$ of conservative contact oscillation (Eqs. 99, 108). -/
@[expose] def oscillationPeriod (sys : ContactSystem) (E : ℝ) : ℝ := 4 * quarterPeriodIntegral sys E

@[simp] theorem oscillationPeriod_apply (sys : ContactSystem) (E : ℝ) :
    oscillationPeriod sys E = 4 * quarterPeriodIntegral sys E := rfl

/-- Local oscillation period $T_R(E) = 4 \cdot (T_R(E)/4)$ on $[0, R)$. -/
@[expose] def localOscillationPeriod (sys : ContactSystem) (R E : ℝ) : ℝ :=
  4 * localQuarterPeriodIntegral sys R E

@[simp] theorem localOscillationPeriod_apply (sys : ContactSystem) (R E : ℝ) :
    localOscillationPeriod sys R E = 4 * localQuarterPeriodIntegral sys R E := rfl

/-- Inverse action–energy function $H_{\mathrm{act}}(J)$ satisfying $H_{\mathrm{act}}(J(E)) = E$
for $E > 0$ (Section 4, line 116). -/
def actionHamiltonian (sys : ContactSystem) (J : ℝ) : ℝ :=
  @dite _ (∃ E ∈ Ioi (0 : ℝ), actionVariable sys E = J) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Angular frequency $\Omega(J) = \frac{dH_{\mathrm{act}}}{dJ}(J) =
\frac{2\pi}{2\,(T(E)/4)} = \frac{4\pi}{T(E)}$ in action–angle coordinates for the half-cycle
action $J(E)$ of Eq. 95 and full 4-quarter period $T(E)$ of Eq. 108 (Section 4, line 116). -/
@[expose] def actionFrequency (sys : ContactSystem) (J : ℝ) : ℝ :=
  4 * Real.pi / oscillationPeriod sys (actionHamiltonian sys J)

@[simp] theorem actionFrequency_apply (sys : ContactSystem) (J : ℝ) :
    actionFrequency sys J = 4 * Real.pi / oscillationPeriod sys (actionHamiltonian sys J) := rfl

/-- Canonical angle coordinate $\theta(t) = \theta_0 + \Omega(J(E))(t - t_0)$ evolving linearly at
the angular frequency $\Omega(J) = dH_{\mathrm{act}}/dJ = 4\pi / T(E)$ along an energy surface
$E > 0$ (Section 4, line 116). -/
@[expose] def canonicalAngle (sys : ContactSystem) (E θ₀ t₀ t : ℝ) : ℝ :=
  θ₀ + actionFrequency sys (actionVariable sys E) * (t - t₀)

@[simp] theorem canonicalAngle_apply (sys : ContactSystem) (E θ₀ t₀ t : ℝ) :
    canonicalAngle sys E θ₀ t₀ t =
      θ₀ + actionFrequency sys (actionVariable sys E) * (t - t₀) := rfl

/-! ### Point-Canonical Transformation and Effective Mass Definitions (Section 7) -/

/-- Spatial point-canonical coordinate $x = f(q) = \sqrt{2 U(q) / K}$ for stiffness $K > 0$
(Section 7, Eq. 207). -/
@[expose] def pointCanonicalCoord (K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ := Real.sqrt (2 * U q / K)

@[simp] theorem pointCanonicalCoord_apply (K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    pointCanonicalCoord K U q = Real.sqrt (2 * U q / K) := rfl

/-- Conjugate momentum $P = p / f'(q)$ under the point-canonical lift of $x = f(q)$
(Section 7, Eq. 211). -/
@[expose] def pointCanonicalMomentum (K : ℝ) (U : ℝ → ℝ) (q p : ℝ) : ℝ :=
  p / deriv (pointCanonicalCoord K U) q

@[simp] theorem pointCanonicalMomentum_apply (K : ℝ) (U : ℝ → ℝ) (q p : ℝ) :
    pointCanonicalMomentum K U q p = p / deriv (pointCanonicalCoord K U) q := rfl

/-- Point-canonical phase-space transformation $(q, p) \mapsto (f(q), p / f'(q))$
(Section 7, Eqs. 207, 211). -/
@[expose] def pointCanonicalTransform (K : ℝ) (U : ℝ → ℝ) (qp : ℝ × ℝ) : ℝ × ℝ :=
  (pointCanonicalCoord K U qp.1, pointCanonicalMomentum K U qp.1 qp.2)

@[simp] theorem pointCanonicalTransform_apply (K : ℝ) (U : ℝ → ℝ) (qp : ℝ × ℝ) :
    pointCanonicalTransform K U qp =
      (pointCanonicalCoord K U qp.1, pointCanonicalMomentum K U qp.1 qp.2) := rfl

/-- Jacobian matrix of the point-canonical transformation $(q, p) \mapsto (f(q), p / f'(q))$
at $(q, p)$ (Section 7). -/
@[expose] def pointCanonicalJacobian (K : ℝ) (U : ℝ → ℝ) (q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (pointCanonicalCoord K U) q, 0;
     -(p * deriv (deriv (pointCanonicalCoord K U)) q) / (deriv (pointCanonicalCoord K U) q) ^ 2,
     (deriv (pointCanonicalCoord K U) q)⁻¹]

@[simp] theorem pointCanonicalJacobian_apply (K : ℝ) (U : ℝ → ℝ) (q p : ℝ) :
    pointCanonicalJacobian K U q p =
      !![deriv (pointCanonicalCoord K U) q, 0;
         -(p * deriv (deriv (pointCanonicalCoord K U)) q) /
           (deriv (pointCanonicalCoord K U) q) ^ 2,
         (deriv (pointCanonicalCoord K U) q)⁻¹] := rfl

/-- Position-dependent effective mass
$M_{\mathrm{eff}}(q) = \frac{2 m K\,U(q)}{[U'(q)]^2}$ induced by the point-canonical lift
(Section 7, Eq. 219). -/
@[expose] def effectiveMass (m K : ℝ) (U : ℝ → ℝ) (q : ℝ) : ℝ := 2 * m * K * U q / (deriv U q) ^ 2

@[simp] theorem effectiveMass_apply (m K : ℝ) (U : ℝ → ℝ) (q : ℝ) :
    effectiveMass m K U q = 2 * m * K * U q / (deriv U q) ^ 2 := rfl

/-- Transformed Hamiltonian $H(x, P) = \frac{P^2}{2 M_{\mathrm{eff}}} + \frac{1}{2} K x^2$
in point-canonical coordinates (Section 7, Eq. 215). -/
@[expose] def pointCanonicalHamiltonian (M_eff K x P : ℝ) : ℝ := P ^ 2 / (2 * M_eff) + K * x ^ 2 / 2

@[simp] theorem pointCanonicalHamiltonian_apply (M_eff K x P : ℝ) :
    pointCanonicalHamiltonian M_eff K x P = P ^ 2 / (2 * M_eff) + K * x ^ 2 / 2 := rfl

/-! ### Global-to-Local Bridge for Turning Points and Integrals -/

private lemma turningPoint_lt_of_lt {U : ℝ → ℝ} (hU : ContactPotential U) {E₁ E₂ : ℝ}
    (hE₁ : 0 < E₁) (hE₁₂ : E₁ < E₂) : turningPoint U E₁ < turningPoint U E₂ := by
  have hE₂ : 0 < E₂ := hE₁.trans hE₁₂
  let R := max (turningPoint U E₁) (turningPoint U E₂) + 1
  have hloc := hU.toLocalContactPotential (R := R)
    (by linarith [turningPoint_pos hU hE₁, le_max_left (turningPoint U E₁) (turningPoint U E₂)])
  by_contra hle; push Not at hle
  have := hloc.strictMonoOn.monotoneOn
    ⟨(turningPoint_pos hU hE₂).le, (le_max_right _ _).trans_lt (lt_add_one _)⟩
    ⟨(turningPoint_pos hU hE₁).le, (le_max_left _ _).trans_lt (lt_add_one _)⟩ hle
  rw [apply_turningPoint hU hE₁, apply_turningPoint hU hE₂] at this; linarith

theorem localTurningPoint_eq_turningPoint {U : ℝ → ℝ} (hU : ContactPotential U) {R E : ℝ}
    (hE : 0 < E) (hR : turningPoint U E < R) :
    localTurningPoint U R E = turningPoint U E :=
  localTurningPoint_unique (hU.toLocalContactPotential (R := R) ((turningPoint_pos hU hE).trans hR))
    ⟨turningPoint_pos hU hE, hR⟩ (apply_turningPoint hU hE)

theorem localActionVariable_eq_actionVariable {sys : ContactSystem} (hU : ContactPotential sys.U)
    {R E : ℝ} (hE : 0 < E) (hR : turningPoint sys.U E < R) :
    localActionVariable sys R E = actionVariable sys E := by
  simp only [localActionVariable_apply, actionVariable_apply,
    localTurningPoint_eq_turningPoint hU hE hR]

theorem localQuarterPeriodIntegral_eq_quarterPeriodIntegral {sys : ContactSystem}
    (hU : ContactPotential sys.U) {R E : ℝ} (hE : 0 < E) (hR : turningPoint sys.U E < R) :
    localQuarterPeriodIntegral sys R E = quarterPeriodIntegral sys E := by
  simp only [localQuarterPeriodIntegral_apply, quarterPeriodIntegral_apply,
    localTurningPoint_eq_turningPoint hU hE hR]

theorem localOscillationPeriod_eq_oscillationPeriod {sys : ContactSystem}
    (hU : ContactPotential sys.U) {R E : ℝ} (hE : 0 < E) (hR : turningPoint sys.U E < R) :
    localOscillationPeriod sys R E = oscillationPeriod sys E := by
  simp only [localOscillationPeriod_apply, oscillationPeriod_apply,
    localQuarterPeriodIntegral_eq_quarterPeriodIntegral hU hE hR]

/-! ### Private Integrability, Substitution, and Integration-by-Parts Helpers -/

private lemma intervalIntegrable_inv_sqrt_one_sub :
    IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt (1 - u))⁻¹) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    convert ((intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm using 1 <;> norm_num
  refine hrpow.congr fun u hu ↦ ?_
  rw [uIoc_of_le zero_le_one] at hu
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hu.2])]

private lemma intervalIntegrable_inv_sqrt_sub {U : ℝ → ℝ} {R E : ℝ}
    (hU : LocalContactPotential U R) (hE₀ : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E ≤ U q) :
    IntervalIntegrable (fun q ↦ (Real.sqrt (E - U q))⁻¹) volume 0 (localTurningPoint U R E) := by
  have hspec := localTurningPoint_spec hU hE₀ hER
  set qmax := localTurningPoint U R E
  have hqmax : qmax ∈ Ioo 0 R := hspec.1
  have hUqmax : U qmax = E := hspec.2
  have hq0_lt : 0 < qmax / 2 := half_pos hqmax.1
  have hq0_mem : qmax / 2 ∈ Ioo 0 R := ⟨hq0_lt, (half_lt_self hqmax.1).trans hqmax.2⟩
  have hhead_cont : ContinuousOn (fun q ↦ (Real.sqrt (E - U q))⁻¹) (Icc 0 (qmax / 2)) := by
    refine ContinuousOn.inv₀
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (hU.continuousOn_Icc (Ioo_subset_Ico_self hq0_mem))))
      fun q hq ↦ ?_
    have hq_lt : q < qmax := hq.2.trans_lt (half_lt_self hqmax.1)
    have hUq_lt : U q < E := by
      rw [← hUqmax]
      exact hU.strictMonoOn ⟨hq.1, hq_lt.trans hqmax.2⟩ (Ioo_subset_Ico_self hqmax) hq_lt
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hUq_lt)).ne'
  have hint_head : IntervalIntegrable (fun q ↦ (Real.sqrt (E - U q))⁻¹) volume 0 (qmax / 2) :=
    hhead_cont.intervalIntegrable_of_Icc hq0_lt.le
  obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨qmax / 2, left_mem_Icc.mpr (half_le_self hqmax.1.le)⟩
    (hU.continuousOn_deriv_Ioo.mono (Icc_subset_Ioo hq0_lt hqmax.2))
  have hm₁ : 0 < deriv U q_min := hU.hDerivPos q_min (Icc_subset_Ioo hq0_lt hqmax.2 hq_min_mem)
  have hdom : IntervalIntegrable (fun q ↦ (Real.sqrt (deriv U q_min))⁻¹ *
      (qmax - q) ^ (-(1 / 2 : ℝ))) volume (qmax / 2) qmax := by
    have h0 := ((intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      (a := (0 : ℝ)) (b := qmax - qmax / 2)).comp_sub_left qmax).symm.const_mul
      (Real.sqrt (deriv U q_min))⁻¹
    convert h0 using 1 <;> ring
  have hmeas : AEStronglyMeasurable (fun q ↦ (Real.sqrt (E - U q))⁻¹)
      (volume.restrict (uIoc (qmax / 2) qmax)) := by
    rw [uIoc_of_le (half_le_self hqmax.1.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (hU.continuousOn.mono
        ((Ioo_subset_Ioo hq0_lt.le hqmax.2.le).trans Ioo_subset_Ico_self)))).inv₀
      fun q hq ↦ (Real.sqrt_pos.mpr (sub_pos.mpr
        (hUqmax ▸ hU.strictMonoOn (Ioo_subset_Ico_self ⟨hq0_lt.trans hq.1, hq.2.trans hqmax.2⟩)
          (Ioo_subset_Ico_self hqmax) hq.2))).ne').aestronglyMeasurable measurableSet_Ioo
  have hint_tail : IntervalIntegrable (fun q ↦ (Real.sqrt (E - U q))⁻¹) volume (qmax / 2) qmax := by
    refine hdom.mono_fun' hmeas ?_
    rw [Filter.EventuallyLE, uIoc_of_le (half_le_self hqmax.1.le),
      ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun q hq ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
    · simp [hUqmax]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope U hq_lt
        (hU.continuousOn.mono ((Icc_subset_Ico_right hqmax.2).trans'
          (Icc_subset_Icc_left (hq0_lt.trans hq.1).le)))
        (fun x hx ↦ (hU.differentiableAt_of_mem_Ioo
          ⟨hq0_lt.trans (hq.1.trans hx.1), hx.2.trans hqmax.2⟩).differentiableWithinAt)
      have hEU : deriv U q_min * (qmax - q) ≤ E - U q := by
        rw [← hUqmax, ← le_div_iff₀ (sub_pos.mpr hq_lt), ← hc_eq]
        exact hq_min_le ⟨hq.1.le.trans hc_mem.1.le, hc_mem.2.le⟩
      calc (Real.sqrt (E - U q))⁻¹ ≤ (Real.sqrt (deriv U q_min * (qmax - q)))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm₁ (sub_pos.mpr hq_lt))) (Real.sqrt_le_sqrt hEU)
        _ = (Real.sqrt (deriv U q_min))⁻¹ * (qmax - q) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_mul hm₁.le, mul_inv]
          simp only [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_nonneg.mpr hq_lt.le)]
  exact hint_head.trans hint_tail

/-- Shared derivative and range properties of the affine turning-point reparametrization
$u \mapsto q_{\max}(U(q_0) + (E - U(q_0))u)$ for $u \in [0, 1]$. -/
private lemma affine_localTurningPoint_props {U : ℝ → ℝ} {R q0 q1 E : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hq1 : q1 ∈ Ioo 0 R)
    (hE_lo : U q0 < E) (hE_hi : E < U q1) :
    let φ : ℝ → ℝ := fun u ↦ localTurningPoint U R (U q0 + (E - U q0) * u)
    (∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Ioo 0 R ∧ U (φ u) = U q0 + (E - U q0) * u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((E - U q0) * (deriv U (φ u))⁻¹) u) ∧
    ContinuousOn φ (Icc 0 1) ∧
    ContinuousOn (fun u ↦ (E - U q0) * (deriv U (φ u))⁻¹) (Icc 0 1) ∧
    φ 0 = q0 ∧ φ 1 = localTurningPoint U R E := by
  intro φ
  have hUq0_pos : 0 < U q0 := hU.pos_of_mem_Ioo hq0
  have hy : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < U q0 + (E - U q0) * u ∧ U q0 + (E - U q0) * u < U q1 := fun u hu ↦
    ⟨by nlinarith [hu.1, hE_lo, hUq0_pos], by nlinarith [hu.2, hE_lo, hE_hi]⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Ioo 0 R ∧ U (φ u) = U q0 + (E - U q0) * u := fun u hu ↦
    localTurningPoint_spec hU (hy u hu).1 ⟨q1, hq1, (hy u hu).2.le⟩
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((E - U q0) * (deriv U (φ u))⁻¹) u := by
    intro u hu
    obtain ⟨hy0, hy1⟩ := hy u hu
    have h1 : HasDerivAt (fun t ↦ U q0 + (E - U q0) * t) (E - U q0) u := by
      simpa using ((hasDerivAt_id u).const_mul (E - U q0)).const_add (U q0)
    dsimp [φ]
    exact ((hasDerivAt_localTurningPoint hU hy0 ⟨q1, hq1, hy1⟩).comp u h1).congr_deriv
      (mul_comm _ _)
  have hcont : ContinuousOn φ (Icc 0 1) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  have hd_cont : ContinuousOn (fun u ↦ (E - U q0) * (deriv U (φ u))⁻¹) (Icc 0 1) :=
    continuousOn_const.mul (ContinuousOn.inv₀
      (hU.continuousOn_deriv_Ioo.comp hcont fun u hu ↦ (hmem u hu).1)
      fun u hu ↦ (hU.hDerivPos _ (hmem u hu).1).ne')
  have h0 : φ 0 = q0 := by
    dsimp [φ]; simp only [mul_zero, add_zero]; exact localTurningPoint_unique hU hq0 rfl
  have h1 : φ 1 = localTurningPoint U R E := by dsimp [φ]; ring_nf
  exact ⟨hmem, hderiv, hcont, hd_cont, h0, h1⟩

/-- Substitution $q = q_{\max}(U(q_0) + (E - U(q_0)) u)$ transforming the tail integral
$\int_{q_0}^{q_{\max}(E)} \sqrt{E - U(q)}\,dq$ into an integral over fixed $[0, 1]$. -/
private lemma tail_sqrt_integral_eq {U : ℝ → ℝ} {R q0 q1 E : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hq1 : q1 ∈ Ioo 0 R)
    (hE_lo : U q0 < E) (hE_hi : E < U q1) :
    ∫ q in q0..localTurningPoint U R E, Real.sqrt (E - U q) =
      (E - U q0) ^ ((3 : ℝ) / 2) *
        ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
          (deriv U (localTurningPoint U R (U q0 + (E - U q0) * u)))⁻¹ := by
  obtain ⟨hmem, hderiv, _, hd_cont, h0, h1⟩ :=
    affine_localTurningPoint_props hU hq0 hq1 hE_lo hE_hi
  set φ : ℝ → ℝ := fun u ↦ localTurningPoint U R (U q0 + (E - U q0) * u)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
    (g := fun q ↦ Real.sqrt (E - U q))
    (fun u hu ↦ hderiv u (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu))
    (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hd_cont)
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
      (hU.continuousOn.mono (by
        rintro _ ⟨u, hu, rfl⟩
        exact Ioo_subset_Ico_self (hmem u (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu)).1))))
  rw [h0, h1] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (zero_le_one (α := ℝ))] at hu
  have hdiff : E - U (φ u) = (E - U q0) * (1 - u) := by linarith [(hmem u hu).2]
  simp only [Function.comp_apply, hdiff]
  rw [Real.sqrt_mul (sub_nonneg.mpr hE_lo.le)]
  have hrpow : (E - U q0) ^ ((3 : ℝ) / 2) = Real.sqrt (E - U q0) * (E - U q0) := by
    calc (E - U q0) ^ ((3 : ℝ) / 2) = (E - U q0) ^ ((1 : ℝ) / 2 + 1) := by norm_num
      _ = (E - U q0) ^ ((1 : ℝ) / 2) * (E - U q0) ^ (1 : ℝ) :=
        Real.rpow_add_of_nonneg (sub_nonneg.mpr hE_lo.le) (by norm_num) (by norm_num)
      _ = Real.sqrt (E - U q0) * (E - U q0) := by rw [← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hrpow]; ring

/-- Substitution $q = q_{\max}(U(q_0) + (E_0 - U(q_0)) u)$ for the tail of the inverse square-root
integral at $E_0$, obtained as the limit $b \to 1^-$ of the regular subintervals $[0, b]$. -/
private lemma tail_inv_sqrt_integral_eq {U : ℝ → ℝ} {R q0 q1 E₀ : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hq1 : q1 ∈ Ioo 0 R)
    (hE_lo : U q0 < E₀) (hE_hi : E₀ < U q1) :
    ∫ q in q0..localTurningPoint U R E₀, (Real.sqrt (E₀ - U q))⁻¹ =
      Real.sqrt (E₀ - U q0) *
        ∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ *
          (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹ := by
  have hE_pos : 0 < E₀ := (hU.pos_of_mem_Ioo hq0).trans hE_lo
  set qmax := localTurningPoint U R E₀
  have hqmax_spec := localTurningPoint_spec hU hE_pos ⟨q1, hq1, hE_hi.le⟩
  obtain ⟨hφ_mem, hφ_deriv, hφ_cont, hφ'_cont, hφ0, hφ1⟩ :=
    affine_localTurningPoint_props hU hq0 hq1 hE_lo hE_hi
  set φ : ℝ → ℝ := fun u ↦ localTurningPoint U R (U q0 + (E₀ - U q0) * u)
  have hφ1' : φ 1 = qmax := hφ1
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h_sub_b : ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫ q in q0..φ b, (Real.sqrt (E₀ - U q))⁻¹ =
        Real.sqrt (E₀ - U q0) * ∫ u in (0 : ℝ)..b, (Real.sqrt (1 - u))⁻¹ *
          (deriv U (φ u))⁻¹ := by
    intro b hb
    have hb_sub : Icc 0 b ⊆ Icc 0 1 := Icc_subset_Icc_right hb.2.le
    have hφb_lt : U (φ b) < E₀ := by
      rw [(hφ_mem b (hb_sub (right_mem_Icc.mpr hb.1.le))).2]; nlinarith [hb.2, hE_lo]
    have hφ_mono : MonotoneOn φ (Icc 0 b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hφ_cont.mono hb_sub)
        (fun x hx ↦ (hφ_deriv x (hb_sub (Ioo_subset_Icc_self
          (by simpa [interior_Icc] using hx)))).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hφ_deriv x (hb_sub (Ioo_subset_Icc_self hx))).deriv]
          exact mul_nonneg (sub_nonneg.mpr hE_lo.le)
            (inv_nonneg.mpr (hU.hDerivPos _ (hφ_mem x (hb_sub (Ioo_subset_Icc_self hx))).1).le)
    have himg : φ '' uIcc 0 b ⊆ Icc q0 (φ b) := by
      rw [uIcc_of_le hb.1.le]
      rintro y ⟨u, hu, rfl⟩
      exact ⟨hφ0 ▸ hφ_mono (left_mem_Icc.mpr hb.1.le) hu hu.1,
        hφ_mono hu (right_mem_Icc.mpr hb.1.le) hu.2⟩
    have hg_cont : ContinuousOn (fun q ↦ (Real.sqrt (E₀ - U q))⁻¹) (φ '' uIcc 0 b) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · refine Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub (hU.continuousOn.mono ?_))
        exact himg.trans fun y hy ↦
          ⟨hq0.1.le.trans hy.1, hy.2.trans_lt (hφ_mem b (hb_sub (right_mem_Icc.mpr hb.1.le))).1.2⟩
      · rintro y hy
        obtain ⟨hy0, hyb⟩ := himg hy
        have hy_ico : y ∈ Ico 0 R :=
          ⟨hq0.1.le.trans hy0, hyb.trans_lt (hφ_mem b (hb_sub (right_mem_Icc.mpr hb.1.le))).1.2⟩
        have hUy : U y ≤ U (φ b) := hU.strictMonoOn.monotoneOn hy_ico
          (Ioo_subset_Ico_self (hφ_mem b (hb_sub (right_mem_Icc.mpr hb.1.le))).1) hyb
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have hcov := intervalIntegral.integral_comp_mul_deriv' (g := fun q ↦ (Real.sqrt (E₀ - U q))⁻¹)
      (fun u hu ↦ hφ_deriv u (hb_sub (uIcc_of_le hb.1.le ▸ hu)))
      (hφ'_cont.mono (uIcc_of_le hb.1.le ▸ hb_sub)) hg_cont
    rw [hφ0] at hcov
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hb.1.le] at hu
    have hdiff : E₀ - U (φ u) = (E₀ - U q0) * (1 - u) := by linarith [(hφ_mem u (hb_sub hu)).2]
    simp only [Function.comp_apply, hdiff]
    rw [Real.sqrt_mul (sub_nonneg.mpr hE_lo.le), mul_inv]
    have hsq0 : Real.sqrt (E₀ - U q0) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hE_lo)).ne'
    have hsqE : E₀ - U q0 = Real.sqrt (E₀ - U q0) * Real.sqrt (E₀ - U q0) :=
      (Real.mul_self_sqrt (sub_nonneg.mpr hE_lo.le)).symm
    have hnum : (Real.sqrt (E₀ - U q0))⁻¹ * (E₀ - U q0) = Real.sqrt (E₀ - U q0) := by
      conv_lhs => rhs; rw [hsqE]
      rw [← mul_assoc, inv_mul_cancel₀ hsq0, one_mul]
    calc ((Real.sqrt (E₀ - U q0))⁻¹ * (Real.sqrt (1 - u))⁻¹) * ((E₀ - U q0) * (deriv U (φ u))⁻¹)
        = ((Real.sqrt (E₀ - U q0))⁻¹ * (E₀ - U q0)) *
            ((Real.sqrt (1 - u))⁻¹ * (deriv U (φ u))⁻¹) := by ring
      _ = Real.sqrt (E₀ - U q0) * ((Real.sqrt (1 - u))⁻¹ * (deriv U (φ u))⁻¹) := by rw [hnum]
  have hint_full := intervalIntegrable_inv_sqrt_sub hU hE_pos ⟨q1, hq1, hE_hi.le⟩
  have hq0_lt_qmax : q0 < qmax := by
    rw [← hφ0, ← hφ1']
    have hU01 : U (φ 0) < U (φ 1) := by
      rw [(hφ_mem 0 (left_mem_Icc.mpr h01)).2, (hφ_mem 1 (right_mem_Icc.mpr h01)).2]; linarith
    rcases lt_trichotomy (φ 0) (φ 1) with hlt | heq | hgt
    · exact hlt
    · linarith [congrArg U heq]
    · linarith [hU.strictMonoOn (Ioo_subset_Ico_self (hφ_mem 1 (right_mem_Icc.mpr h01)).1)
        (Ioo_subset_Ico_self (hφ_mem 0 (left_mem_Icc.mpr h01)).1) hgt]
  have hcont_lhs : ContinuousOn (fun y ↦ ∫ q in q0..y, (Real.sqrt (E₀ - U q))⁻¹) (uIcc q0 qmax) :=
    intervalIntegral.continuousOn_primitive_interval'
      (hint_full.mono_set (by
        rw [uIcc_of_le hqmax_spec.1.1.le, uIcc_of_le hq0_lt_qmax.le]
        exact Icc_subset_Icc_left hq0.1.le)) left_mem_uIcc
  have hIcc01_mem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun x hx ↦ ⟨le_of_lt hx.1, le_of_lt hx.2⟩⟩
  have hlim_lhs : Tendsto (fun b ↦ ∫ q in q0..φ b, (Real.sqrt (E₀ - U q))⁻¹) (𝓝[<] 1)
      (𝓝 (∫ q in q0..qmax, (Real.sqrt (E₀ - U q))⁻¹)) := by
    have hφ_tend : Tendsto φ (𝓝[<] 1) (𝓝[uIcc q0 qmax] qmax) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have ht : Tendsto φ (𝓝[<] 1) (𝓝 (φ 1)) :=
          (hφ_cont 1 (right_mem_Icc.mpr h01)).tendsto.mono_left (nhdsWithin_le_of_mem hIcc01_mem)
        rwa [hφ1'] at ht
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
        have hb_icc : b ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb
        have hUb : U q0 ≤ U (φ b) ∧ U (φ b) ≤ U qmax := by
          rw [(hφ_mem b hb_icc).2, hqmax_spec.2]
          exact ⟨by nlinarith [hb.1, hE_lo], by nlinarith [hb.2, hE_lo]⟩
        rw [uIcc_of_le hq0_lt_qmax.le]
        refine ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          linarith [hU.strictMonoOn (Ioo_subset_Ico_self (hφ_mem b hb_icc).1)
            (Ioo_subset_Ico_self hq0) hlt]
        · by_contra hgt; push Not at hgt
          linarith [hU.strictMonoOn (Ioo_subset_Ico_self hqmax_spec.1)
            (Ioo_subset_Ico_self (hφ_mem b hb_icc).1) hgt, hqmax_spec.2]
    exact (hcont_lhs qmax right_mem_uIcc).tendsto.comp hφ_tend
  have hφ_cont_u : ContinuousOn φ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le h01]
  have hφ_mem_u : ∀ u ∈ uIcc (0 : ℝ) 1, φ u ∈ Ioo 0 R := fun u hu ↦
    (hφ_mem u (uIcc_of_le h01 ▸ hu)).1
  have hint_rhs : IntervalIntegrable
      (fun u ↦ (Real.sqrt (1 - u))⁻¹ * (deriv U (φ u))⁻¹) volume 0 1 :=
    intervalIntegrable_inv_sqrt_one_sub.mul_continuousOn (ContinuousOn.inv₀
      (hU.continuousOn_deriv_Ioo.comp hφ_cont_u hφ_mem_u)
      fun u hu ↦ (hU.hDerivPos _ (hφ_mem_u u hu)).ne')
  have huIcc01_mem : uIcc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by rwa [uIcc_of_le h01]
  have hlim_rhs : Tendsto (fun b ↦ Real.sqrt (E₀ - U q0) *
      ∫ u in (0 : ℝ)..b, (Real.sqrt (1 - u))⁻¹ * (deriv U (φ u))⁻¹) (𝓝[<] 1)
      (𝓝 (Real.sqrt (E₀ - U q0) *
        ∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ * (deriv U (φ u))⁻¹)) :=
    tendsto_const_nhds.mul
      (((intervalIntegral.continuousOn_primitive_interval' hint_rhs left_mem_uIcc)
        1 right_mem_uIcc).tendsto.mono_left (nhdsWithin_le_of_mem huIcc01_mem))
  refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb; exact h_sub_b b hb

/-- Differentiation under the integral sign on `[0, 1]` for the regularized tail factor
$I_{\mathrm{tail}}(E) = \int_0^1 \sqrt{1 - u}\,[U'(q_{\max}(U(q_0) + (E - U(q_0))u))]^{-1}\,du$. -/
private lemma hasDerivAt_tail_weight_integral {U : ℝ → ℝ} {R q0 q1 E₀ : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hq1 : q1 ∈ Ioo 0 R)
    (hE_lo : U q0 < E₀) (hE_hi : E₀ < U q1) :
    HasDerivAt
      (fun E ↦ ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
        (deriv U (localTurningPoint U R (U q0 + (E - U q0) * u)))⁻¹)
      (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
        (-(deriv (deriv U) (localTurningPoint U R (U q0 + (E₀ - U q0) * u)) *
          (u * (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹)) /
          (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u))) ^ 2)) E₀ := by
  have hUq0_pos : 0 < U q0 := hU.pos_of_mem_Ioo hq0
  let Elo : ℝ := (U q0 + E₀) / 2
  let Ehi : ℝ := (E₀ + U q1) / 2
  have hElo_lt : Elo < E₀ := by dsimp [Elo]; linarith
  have hEhi_gt : E₀ < Ehi := by dsimp [Ehi]; linarith
  let φ : ℝ → ℝ → ℝ := fun E u ↦ localTurningPoint U R (U q0 + (E - U q0) * u)
  let F : ℝ → ℝ → ℝ := fun E u ↦ Real.sqrt (1 - u) * (deriv U (φ E u))⁻¹
  let F' : ℝ → ℝ → ℝ := fun E u ↦ Real.sqrt (1 - u) *
    (-(deriv (deriv U) (φ E u) * (u * (deriv U (φ E u))⁻¹)) / (deriv U (φ E u)) ^ 2)
  have hy_bounds : ∀ E ∈ Icc Elo Ehi, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < U q0 + (E - U q0) * u ∧ U q0 + (E - U q0) * u < U q1 := by
    intro E hE u hu
    have hE1 : U q0 < E := by dsimp [Elo] at hE; linarith [hE.1]
    have hE2 : E < U q1 := by dsimp [Ehi] at hE; linarith [hE.2]
    exact ⟨by nlinarith [hu.1, hE1, hUq0_pos], by nlinarith [hu.2, hE1, hE2]⟩
  have hφ_mem : ∀ E ∈ Icc Elo Ehi, ∀ u ∈ Icc (0 : ℝ) 1,
      φ E u ∈ Ioo 0 R ∧ U (φ E u) = U q0 + (E - U q0) * u := fun E hE u hu ↦
    localTurningPoint_spec hU (hy_bounds E hE u hu).1 ⟨q1, hq1, (hy_bounds E hE u hu).2.le⟩
  have hφ_derivE : ∀ E ∈ Icc Elo Ehi, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ φ x u) (u * (deriv U (φ E u))⁻¹) E := by
    intro E hE u hu
    obtain ⟨hy0, hy1⟩ := hy_bounds E hE u hu
    have h1 : HasDerivAt (fun x ↦ U q0 + (x - U q0) * u) u E := by
      simpa using (((hasDerivAt_id E).sub_const (U q0)).mul_const u).const_add (U q0)
    exact ((hasDerivAt_localTurningPoint hU hy0 ⟨q1, hq1, hy1⟩).comp E h1).congr_deriv
      (mul_comm _ _)
  have hF_derivE : ∀ E ∈ Icc Elo Ehi, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ F x u) (F' E u) E := by
    intro E hE u hu
    have hφu : φ E u ∈ Ioo 0 R := (hφ_mem E hE u hu).1
    have hne : (deriv U ∘ fun x ↦ φ x u) E ≠ 0 := (hU.hDerivPos _ hφu).ne'
    exact (((hU.hasDerivAt_deriv_of_mem_Ioo hφu).comp E
      (hφ_derivE E hE u hu)).inv hne).const_mul (Real.sqrt (1 - u))
  let q_hi : ℝ := localTurningPoint U R Ehi
  have hq_hi_spec : q_hi ∈ Ioo 0 R ∧ U q_hi = Ehi :=
    localTurningPoint_spec hU (hUq0_pos.trans (by dsimp [Elo, Ehi]; linarith))
      ⟨q1, hq1, by dsimp [Ehi]; linarith⟩
  have hq0_le_qhi : q0 ≤ q_hi := by
    by_contra hgt; push Not at hgt
    have := hU.strictMonoOn (Ioo_subset_Ico_self hq_hi_spec.1) (Ioo_subset_Ico_self hq0) hgt
    rw [hq_hi_spec.2] at this; dsimp [Ehi] at this; linarith
  have hφ_in_box : ∀ E ∈ Icc Elo Ehi, ∀ u ∈ Icc (0 : ℝ) 1, φ E u ∈ Icc q0 q_hi := by
    intro E hE u hu
    have hmem := hφ_mem E hE u hu
    have hE1 : U q0 < E := by dsimp [Elo] at hE; linarith [hE.1]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have := hU.strictMonoOn (Ioo_subset_Ico_self hmem.1) (Ioo_subset_Ico_self hq0) hlt
      rw [hmem.2] at this; nlinarith [hu.1, hE1]
    · by_contra hgt; push Not at hgt
      have := hU.strictMonoOn (Ioo_subset_Ico_self hq_hi_spec.1) (Ioo_subset_Ico_self hmem.1) hgt
      rw [hmem.2, hq_hi_spec.2] at this; nlinarith [hu.2, hE1, hE.2]
  have hbox_sub : Icc q0 q_hi ⊆ Ioo 0 R := Icc_subset_Ioo hq0.1 hq_hi_spec.1.2
  obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨q0, left_mem_Icc.mpr hq0_le_qhi⟩ (hU.continuousOn_deriv_Ioo.mono hbox_sub)
  have hm₁ : 0 < deriv U q_min := hU.hDerivPos q_min (hbox_sub hq_min_mem)
  obtain ⟨M₂, hM₂⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
    (hU.continuousOn_deriv_deriv_Ioo.mono hbox_sub)
  let B : ℝ := max 0 M₂ / deriv U q_min ^ 3
  have hφ_cont_E : ∀ E ∈ Icc Elo Ehi, ContinuousOn (φ E) (Icc 0 1) := fun E hE ↦
    (affine_localTurningPoint_props hU hq0 hq1 (by dsimp [Elo] at hE; linarith [hE.1])
      (by dsimp [Ehi] at hE; linarith [hE.2])).2.2.1
  have hF_cont : ∀ E ∈ Icc Elo Ehi, ContinuousOn (F E) (Icc 0 1) := fun E hE ↦
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
      (ContinuousOn.inv₀
        (hU.continuousOn_deriv_Ioo.comp (hφ_cont_E E hE) fun u hu ↦ (hφ_mem E hE u hu).1)
        fun u hu ↦ (hU.hDerivPos _ (hφ_mem E hE u hu).1).ne')
  have hF'_cont : ContinuousOn (F' E₀) (Icc 0 1) := by
    have hE₀_mem : E₀ ∈ Icc Elo Ehi := ⟨hElo_lt.le, hEhi_gt.le⟩
    have hφ_mem₀ : ∀ u ∈ Icc (0 : ℝ) 1, φ E₀ u ∈ Ioo 0 R := fun u hu ↦ (hφ_mem E₀ hE₀_mem u hu).1
    have hdU_cont := hU.continuousOn_deriv_Ioo.comp (hφ_cont_E E₀ hE₀_mem) hφ_mem₀
    refine (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)).mul (ContinuousOn.div ?_ (hdU_cont.pow 2)
      fun u hu ↦ pow_ne_zero 2 (hU.hDerivPos _ (hφ_mem₀ u hu)).ne')
    exact ContinuousOn.neg ((hU.continuousOn_deriv_deriv_Ioo.comp (hφ_cont_E E₀ hE₀_mem)
      hφ_mem₀).mul (continuousOn_id.mul (hdU_cont.inv₀
        fun u hu ↦ (hU.hDerivPos _ (hφ_mem₀ u hu)).ne')))
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Ioo_mem_nhds hElo_lt hEhi_gt)
    (by
      filter_upwards [Ioo_mem_nhds hElo_lt hEhi_gt] with E hE
      exact ((hF_cont E (Ioo_subset_Icc_self hE)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
    (((hF_cont E₀ ⟨hElo_lt.le, hEhi_gt.le⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu E hE ↦ ?_
      have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
      have hφ_box := hφ_in_box E (Ioo_subset_Icc_self hE) u hu_icc
      have hd1_ge : deriv U q_min ≤ deriv U (φ E u) := hq_min_le hφ_box
      have hd2_le : ‖deriv (deriv U) (φ E u)‖ ≤ max 0 M₂ :=
        (hM₂ _ hφ_box).trans (le_max_right 0 M₂)
      have hsq_le : Real.sqrt (1 - u) ≤ 1 := by
        calc Real.sqrt (1 - u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [hu_icc.1])
          _ = 1 := Real.sqrt_one
      have hu_abs : |u| ≤ 1 := by rw [abs_of_nonneg hu_icc.1]; exact hu_icc.2
      have hd1_pos : 0 < deriv U (φ E u) := hm₁.trans_le hd1_ge
      dsimp [F', B]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd1_pos.le),
        abs_of_nonneg (sq_nonneg (deriv U (φ E u)))]
      have hnum : Real.sqrt (1 - u) *
          (‖deriv (deriv U) (φ E u)‖ * (|u| * (deriv U (φ E u))⁻¹)) ≤
          1 * (max 0 M₂ * (1 * (deriv U q_min)⁻¹)) := by gcongr
      calc Real.sqrt (1 - u) *
            (|deriv (deriv U) (φ E u)| * (|u| * (deriv U (φ E u))⁻¹) / deriv U (φ E u) ^ 2)
          ≤ 1 * (max 0 M₂ * (1 * (deriv U q_min)⁻¹) / deriv U q_min ^ 2) := by
            rw [← Real.norm_eq_abs]; gcongr
        _ = max 0 M₂ / deriv U q_min ^ 3 := by
            have hne : deriv U q_min ≠ 0 := hm₁.ne'; field_simp)
    (integrable_const B)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu E hE ↦
        hF_derivE E (Ioo_subset_Icc_self hE) u (Ioc_subset_Icc_self hu))
  simpa only [intervalIntegral.integral_of_le zero_le_one] using h_dom.2

/-- Integration-by-parts identity cancelling the $(3/2)$ boundary term in the derivative of the
tail action integral at $E_0$. -/
private lemma tail_ibp_identity {U : ℝ → ℝ} {R q0 q1 E₀ : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hq1 : q1 ∈ Ioo 0 R)
    (hE_lo : U q0 < E₀) (hE_hi : E₀ < U q1) :
    (3 / 2 : ℝ) * (E₀ - U q0) ^ ((1 : ℝ) / 2) *
        (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
          (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹) +
      (E₀ - U q0) ^ ((3 : ℝ) / 2) *
        ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
          (-(deriv (deriv U) (localTurningPoint U R (U q0 + (E₀ - U q0) * u)) *
            (u * (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹)) /
            (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u))) ^ 2) =
      (1 / 2 : ℝ) * Real.sqrt (E₀ - U q0) *
        ∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ *
          (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹ := by
  have hEdiff : 0 < E₀ - U q0 := sub_pos.mpr hE_lo
  obtain ⟨hφ_mem_full, hφ_deriv, hφ_cont, _, _, _⟩ :=
    affine_localTurningPoint_props hU hq0 hq1 hE_lo hE_hi
  set φ : ℝ → ℝ := fun u ↦ localTurningPoint U R (U q0 + (E₀ - U q0) * u)
  let w : ℝ → ℝ := fun u ↦ (deriv U (φ u))⁻¹
  let w' : ℝ → ℝ := fun u ↦
    -(deriv (deriv U) (φ u) * ((E₀ - U q0) * (deriv U (φ u))⁻¹)) / (deriv U (φ u)) ^ 2
  have hφ_mem : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Ioo 0 R := fun u hu ↦ (hφ_mem_full u hu).1
  have hw_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt w (w' u) u := fun u hu ↦
    ((hU.hasDerivAt_deriv_of_mem_Ioo (hφ_mem u hu)).comp u (hφ_deriv u hu)).inv
      (hU.hDerivPos _ (hφ_mem u hu)).ne'
  let A : ℝ → ℝ := fun u ↦ u * Real.sqrt (1 - u)
  let A' : ℝ → ℝ := fun u ↦
    (3 / 2 : ℝ) * Real.sqrt (1 - u) - (1 / 2 : ℝ) * (Real.sqrt (1 - u))⁻¹
  have hA_cont : ContinuousOn A (uIcc (0 : ℝ) 1) :=
    continuousOn_id.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id))
  have hw_cont : ContinuousOn w (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun u hu ↦ (hw_deriv u hu).continuousAt.continuousWithinAt
  have hA_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt A (A' u) u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
    refine ((hasDerivAt_id u).mul (h1.sqrt h1u.ne')).congr_deriv ?_
    dsimp [A']
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u.le
    have hsq0 : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
    field_simp; rw [hsq]; ring
  have hint_sqrt : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (1 - u)) volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hint_w' : IntervalIntegrable w' volume 0 1 := by
    have hdU_cont := hU.continuousOn_deriv_Ioo.comp hφ_cont hφ_mem
    refine (ContinuousOn.div
      (ContinuousOn.neg ((hU.continuousOn_deriv_deriv_Ioo.comp hφ_cont hφ_mem).mul
        (continuousOn_const.mul (hdU_cont.inv₀ fun u hu ↦ (hU.hDerivPos _ (hφ_mem u hu)).ne'))))
      (hdU_cont.pow 2)
      fun u hu ↦ pow_ne_zero 2 (hU.hDerivPos _ (hφ_mem u hu)).ne').intervalIntegrable_of_Icc
      zero_le_one
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hA_cont hw_cont (fun u hu ↦ hA_deriv u (by simpa using hu))
    (fun u hu ↦ hw_deriv u (Ioo_subset_Icc_self (by simpa using hu)))
    ((hint_sqrt.const_mul (3 / 2 : ℝ)).sub
      (intervalIntegrable_inv_sqrt_one_sub.const_mul (1 / 2 : ℝ))) hint_w'
  have hA0 : A 0 = 0 := by simp [A]
  have hA1 : A 1 = 0 := by simp [A]
  rw [hA0, hA1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hrel : (E₀ - U q0) * ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
        (-(deriv (deriv U) (φ u) * (u * (deriv U (φ u))⁻¹)) / (deriv U (φ u)) ^ 2) =
      ∫ u in (0 : ℝ)..1, A u * w' u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp [A, w']; ring
  have hrpow12 : (E₀ - U q0) ^ ((1 : ℝ) / 2) = Real.sqrt (E₀ - U q0) :=
    (Real.sqrt_eq_rpow (E₀ - U q0)).symm
  have hrpow32 : (E₀ - U q0) ^ ((3 : ℝ) / 2) = Real.sqrt (E₀ - U q0) * (E₀ - U q0) := by
    calc (E₀ - U q0) ^ ((3 : ℝ) / 2) = (E₀ - U q0) ^ ((1 : ℝ) / 2 + 1) := by norm_num
      _ = (E₀ - U q0) ^ ((1 : ℝ) / 2) * (E₀ - U q0) ^ (1 : ℝ) :=
        Real.rpow_add_of_nonneg hEdiff.le (by norm_num) (by norm_num)
      _ = Real.sqrt (E₀ - U q0) * (E₀ - U q0) := by rw [← Real.sqrt_eq_rpow, Real.rpow_one]
  have hsplit : ∫ u in (0 : ℝ)..1, A' u * w u =
      (3 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) * w u) -
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ * w u) := by
    have heq : (fun u ↦ A' u * w u) = fun u ↦
        (3 / 2 : ℝ) * Real.sqrt (1 - u) * w u - (1 / 2 : ℝ) * (Real.sqrt (1 - u))⁻¹ * w u := by
      ext u; dsimp [A']; ring
    rw [heq, intervalIntegral.integral_sub
      ((hint_sqrt.const_mul (3 / 2 : ℝ)).mul_continuousOn hw_cont)
      ((intervalIntegrable_inv_sqrt_one_sub.const_mul (1 / 2 : ℝ)).mul_continuousOn hw_cont)]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  have hterm2 : (E₀ - U q0) ^ ((3 : ℝ) / 2) *
      ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
        (-(deriv (deriv U) (φ u) * (u * (deriv U (φ u))⁻¹)) / (deriv U (φ u)) ^ 2) =
      Real.sqrt (E₀ - U q0) *
        ((1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ * w u) -
          (3 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) * w u)) := by
    rw [hrpow32, mul_assoc, hrel, hibp, hsplit]; ring
  rw [hrpow12, hterm2]; dsimp [w, φ]
  set I1 := ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
    (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹
  set I2 := ∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u))⁻¹ *
    (deriv U (localTurningPoint U R (U q0 + (E₀ - U q0) * u)))⁻¹
  change (3 / 2 : ℝ) * Real.sqrt (E₀ - U q0) * I1 +
    Real.sqrt (E₀ - U q0) * ((1 / 2 : ℝ) * I2 - (3 / 2 : ℝ) * I1) =
    (1 / 2 : ℝ) * Real.sqrt (E₀ - U q0) * I2
  ring

/-- Differentiation under the integral sign on the regular head interval $[0, q_0]$ where
$E - U(q) \ge E - U(q_0) > 0$. -/
private lemma hasDerivAt_head_sqrt_integral {U : ℝ → ℝ} {R q0 E₀ : ℝ}
    (hU : LocalContactPotential U R) (hq0 : q0 ∈ Ioo 0 R) (hE_lo : U q0 < E₀) :
    HasDerivAt
      (fun E ↦ ∫ q in (0 : ℝ)..q0, Real.sqrt (E - U q))
      ((1 / 2 : ℝ) * ∫ q in (0 : ℝ)..q0, (Real.sqrt (E₀ - U q))⁻¹) E₀ := by
  let Elo : ℝ := (U q0 + E₀) / 2
  have hElo_lt : Elo < E₀ := by dsimp [Elo]; linarith
  have hUq0_lt : U q0 < Elo := by dsimp [Elo]; linarith
  let F : ℝ → ℝ → ℝ := fun E q ↦ Real.sqrt (E - U q)
  let F' : ℝ → ℝ → ℝ := fun E q ↦ (1 / 2 : ℝ) * (Real.sqrt (E - U q))⁻¹
  have hdiff_lb : ∀ E ∈ Ioi Elo, ∀ q ∈ Icc (0 : ℝ) q0, Elo - U q0 ≤ E - U q := by
    intro E hE q hq
    have hUq_le : U q ≤ U q0 :=
      hU.strictMonoOn.monotoneOn ⟨hq.1, hq.2.trans_lt hq0.2⟩ (Ioo_subset_Ico_self hq0) hq.2
    linarith [hE.out]
  have hpos_lb : 0 < Elo - U q0 := sub_pos.mpr hUq0_lt
  have hF_cont : ∀ E ∈ Ioi Elo, ContinuousOn (F E) (Icc 0 q0) := fun E _ ↦
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (hU.continuousOn_Icc (Ioo_subset_Ico_self hq0)))
  have hF'_cont : ContinuousOn (F' E₀) (Icc 0 q0) :=
    continuousOn_const.mul (ContinuousOn.inv₀
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (hU.continuousOn_Icc (Ioo_subset_Ico_self hq0))))
      fun q hq ↦ (Real.sqrt_pos.mpr (hpos_lb.trans_le (hdiff_lb E₀ hElo_lt q hq))).ne')
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) q0)
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Ioi_mem_nhds hElo_lt)
    (by
      filter_upwards [Ioi_mem_nhds hElo_lt] with E hE
      exact ((hF_cont E hE).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (((hF_cont E₀ hElo_lt).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((hF'_cont).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun q hq E hE ↦ ?_
      have hge := hdiff_lb E hE q (Ioc_subset_Icc_self hq)
      dsimp [F']
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
      have hinv := inv_anti₀ (Real.sqrt_pos.mpr hpos_lb) (Real.sqrt_le_sqrt hge)
      linarith)
    (integrable_const ((1 / 2 : ℝ) * (Real.sqrt (Elo - U q0))⁻¹))
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun q hq E hE ↦ ?_
      have hpos : 0 < E - U q := hpos_lb.trans_le (hdiff_lb E hE q (Ioc_subset_Icc_self hq))
      refine (((hasDerivAt_id E).sub_const (U q)).sqrt hpos.ne').congr_deriv ?_
      dsimp [F']; ring)
  simp only [intervalIntegral.integral_of_le hq0.1.le]
  refine h_dom.2.congr_deriv ?_
  dsimp [F']; rw [← MeasureTheory.integral_const_mul]

/-! ### Theorem 1: Derivative of Action, Strict Monotonicity, and Period Identity (Section 4) -/

/-- **Theorem 1 (Differentiability of local action, Eq. 104)**: For a local contact potential $U$
on $[0, R)$ and energy $E_0 > 0$ below the barrier $\sup_{[0, R)} U$, $J_R(E)$ is differentiable at
$E_0$ with $\frac{dJ_R}{dE}(E_0) = \frac{\sqrt{2m}}{2\pi}\int_0^{q_{\max}(E_0)}
\frac{dq}{\sqrt{E_0 - U(q)}}$. -/
theorem hasDerivAt_localActionVariable {sys : ContactSystem} {R E₀ : ℝ}
    (hU : LocalContactPotential sys.U R) (hE₀ : 0 < E₀) (hER : ∃ q ∈ Ioo 0 R, E₀ < sys.U q) :
    HasDerivAt (localActionVariable sys R)
      (Real.sqrt (2 * sys.m) / (2 * Real.pi) *
        ∫ q in (0 : ℝ)..localTurningPoint sys.U R E₀, (Real.sqrt (E₀ - sys.U q))⁻¹) E₀ := by
  rcases hER with ⟨q1, hq1, hEq1⟩
  set qmax₀ := localTurningPoint sys.U R E₀
  have hspec₀ := localTurningPoint_spec hU hE₀ ⟨q1, hq1, hEq1.le⟩
  set q0 := qmax₀ / 2
  have hq0_pos : 0 < q0 := half_pos hspec₀.1.1
  have hq0_lt_qmax₀ : q0 < qmax₀ := half_lt_self hspec₀.1.1
  have hq0 : q0 ∈ Ioo 0 R := ⟨hq0_pos, hq0_lt_qmax₀.trans hspec₀.1.2⟩
  have hUq0_lt_E₀ : sys.U q0 < E₀ := by
    rw [← hspec₀.2]
    exact hU.strictMonoOn (Ioo_subset_Ico_self hq0) (Ioo_subset_Ico_self hspec₀.1) hq0_lt_qmax₀
  have hd_head := hasDerivAt_head_sqrt_integral hU hq0 hUq0_lt_E₀
  have hd_pow : HasDerivAt (fun E ↦ (E - sys.U q0) ^ ((3 : ℝ) / 2))
      ((3 / 2 : ℝ) * (E₀ - sys.U q0) ^ ((3 : ℝ) / 2 - 1) * 1) E₀ :=
    (((hasDerivAt_id E₀).sub_const (sys.U q0)).rpow_const
      (Or.inl (sub_pos.mpr hUq0_lt_E₀).ne')).congr_deriv (by simp)
  have hd_sum := hd_head.add
    (hd_pow.mul (hasDerivAt_tail_weight_integral hU hq0 hq1 hUq0_lt_E₀ hEq1))
  have hpow_simp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have hint_all := intervalIntegrable_inv_sqrt_sub hU hE₀ ⟨q1, hq1, hEq1.le⟩
  have hint_h : IntervalIntegrable (fun q ↦ (Real.sqrt (E₀ - sys.U q))⁻¹) volume 0 q0 :=
    hint_all.mono_set (by
      rw [uIcc_of_le hspec₀.1.1.le, uIcc_of_le hq0_pos.le]
      exact Icc_subset_Icc_right hq0_lt_qmax₀.le)
  have hint_t : IntervalIntegrable (fun q ↦ (Real.sqrt (E₀ - sys.U q))⁻¹) volume q0 qmax₀ :=
    hint_all.mono_set (by
      rw [uIcc_of_le hspec₀.1.1.le, uIcc_of_le hq0_lt_qmax₀.le]
      exact Icc_subset_Icc_left hq0_pos.le)
  have hd_sum' : HasDerivAt
      ((fun E ↦ ∫ q in (0 : ℝ)..q0, Real.sqrt (E - sys.U q)) +
        (fun E ↦ (E - sys.U q0) ^ ((3 : ℝ) / 2)) * fun E ↦
          ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
            (deriv sys.U (localTurningPoint sys.U R (sys.U q0 + (E - sys.U q0) * u)))⁻¹)
      ((1 / 2 : ℝ) * ∫ q in (0 : ℝ)..qmax₀, (Real.sqrt (E₀ - sys.U q))⁻¹) E₀ := by
    refine hd_sum.congr_deriv ?_
    have hibp := tail_ibp_identity hU hq0 hq1 hUq0_lt_E₀ hEq1
    have htail := tail_inv_sqrt_integral_eq hU hq0 hq1 hUq0_lt_E₀ hEq1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_h hint_t
    rw [hpow_simp, mul_one]
    have h_lin (a b c d e : ℝ) (hbc : b + c = d) (hade : a + d = e) : a + (b + c) = e := by
      rw [hbc]; exact hade
    refine h_lin _ _ _ _ _ ?_ (by rw [← mul_add, hadd])
    convert hibp.trans (by rw [mul_assoc, ← htail])
  have hev_eq :
      (fun E ↦ ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, Real.sqrt (E - sys.U q)) =ᶠ[𝓝 E₀]
      (fun E ↦ (∫ q in (0 : ℝ)..q0, Real.sqrt (E - sys.U q)) +
        (E - sys.U q0) ^ ((3 : ℝ) / 2) *
          ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u) *
            (deriv sys.U (localTurningPoint sys.U R (sys.U q0 + (E - sys.U q0) * u)))⁻¹) := by
    filter_upwards [Ioo_mem_nhds hUq0_lt_E₀ hEq1] with E hE
    have hE_pos : 0 < E := (hU.pos_of_mem_Ioo hq0).trans hE.1
    have hspecE := localTurningPoint_spec hU hE_pos ⟨q1, hq1, hE.2.le⟩
    have hcontE : ContinuousOn (fun q ↦ Real.sqrt (E - sys.U q))
        (Icc 0 (localTurningPoint sys.U R E)) :=
      Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (hU.continuousOn_Icc (Ioo_subset_Ico_self hspecE.1)))
    have hq0_lt_E : q0 < localTurningPoint sys.U R E := by
      by_contra hle; push Not at hle
      have := hU.strictMonoOn.monotoneOn
        (Ioo_subset_Ico_self hspecE.1) (Ioo_subset_Ico_self hq0) hle
      linarith [hspecE.2, hE.1]
    have hintE : IntervalIntegrable (fun q ↦ Real.sqrt (E - sys.U q))
        volume 0 (localTurningPoint sys.U R E) :=
      hcontE.intervalIntegrable_of_Icc hspecE.1.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := q0)
      (hintE.mono_set (by
        rw [uIcc_of_le hspecE.1.1.le, uIcc_of_le hq0_pos.le]
        exact Icc_subset_Icc_right hq0_lt_E.le))
      (hintE.mono_set (by
        rw [uIcc_of_le hspecE.1.1.le, uIcc_of_le hq0_lt_E.le]
        exact Icc_subset_Icc_left hq0_pos.le)),
      tail_sqrt_integral_eq hU hq0 hq1 hE.1 hE.2]
  have hd_scaled :=
    (hd_sum'.congr_of_eventuallyEq hev_eq).const_mul (Real.sqrt (2 * sys.m) / Real.pi)
  rw [(funext fun E ↦ (localActionVariable_apply sys R E).symm :
    (fun E ↦ Real.sqrt (2 * sys.m) / Real.pi *
      ∫ q in (0 : ℝ)..localTurningPoint sys.U R E, Real.sqrt (E - sys.U q)) =
      localActionVariable sys R)] at hd_scaled
  refine hd_scaled.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- **Theorem 1 (Differentiability of global action, Eq. 104)**: For a global contact potential
$U$ and energy $E_0 > 0$,
$\frac{dJ}{dE}(E_0) = \frac{\sqrt{2m}}{2\pi}\int_0^{q_{\max}(E_0)} \frac{dq}{\sqrt{E_0 - U(q)}}$. -/
theorem hasDerivAt_actionVariable {sys : ContactSystem} {E₀ : ℝ}
    (hU : ContactPotential sys.U) (hE₀ : 0 < E₀) :
    HasDerivAt (actionVariable sys)
      (Real.sqrt (2 * sys.m) / (2 * Real.pi) *
        ∫ q in (0 : ℝ)..turningPoint sys.U E₀, (Real.sqrt (E₀ - sys.U q))⁻¹) E₀ := by
  let q1 := turningPoint sys.U (E₀ + 1)
  let R := q1 + 1
  have hloc := hU.toLocalContactPotential (R := R)
    (by linarith [turningPoint_pos hU (by linarith : 0 < E₀ + 1)])
  have hER : ∃ q ∈ Ioo 0 R, E₀ < sys.U q :=
    ⟨q1, ⟨turningPoint_pos hU (by linarith), lt_add_one q1⟩,
      by simp [q1, apply_turningPoint hU (by linarith : 0 < E₀ + 1)]⟩
  have hqmax₀_lt : turningPoint sys.U E₀ < R :=
    (turningPoint_lt_of_lt hU hE₀ (lt_add_one E₀)).trans (lt_add_one q1)
  have hd_loc := hasDerivAt_localActionVariable hloc hE₀ hER
  rw [localTurningPoint_eq_turningPoint hU hE₀ hqmax₀_lt] at hd_loc
  have hev : actionVariable sys =ᶠ[𝓝 E₀] localActionVariable sys R := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hE₀) (lt_add_one E₀)] with E hE
    have hE_pos : 0 < E := (half_pos hE₀).trans hE.1
    exact (localActionVariable_eq_actionVariable hU hE_pos
      ((turningPoint_lt_of_lt hU hE_pos hE.2).trans (lt_add_one q1))).symm
  exact hd_loc.congr_of_eventuallyEq hev

/-- Positivity of the derivative of `localActionVariable` on $0 < E < \sup_{(0, R)} U$. -/
theorem deriv_localActionVariable_pos {sys : ContactSystem} {R E : ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E < sys.U q) :
    0 < deriv (localActionVariable sys R) E := by
  rw [(hasDerivAt_localActionVariable hU hE hER).deriv]
  refine mul_pos (div_pos (Real.sqrt_pos.mpr (mul_pos two_pos sys.hm))
    (mul_pos two_pos Real.pi_pos)) ?_
  rcases hER with ⟨q1, hq1, hEq1⟩
  set qmax := localTurningPoint sys.U R E
  have hspec := localTurningPoint_spec hU hE ⟨q1, hq1, hEq1.le⟩
  have hqmax_pos : 0 < qmax := hspec.1.1
  have hint_all := intervalIntegrable_inv_sqrt_sub hU hE ⟨q1, hq1, hEq1.le⟩
  have hint1 : IntervalIntegrable (fun q ↦ (Real.sqrt (E - sys.U q))⁻¹) volume 0 (qmax / 2) :=
    hint_all.mono_set (by
      rw [uIcc_of_le hqmax_pos.le, uIcc_of_le (half_pos hqmax_pos).le]
      exact Icc_subset_Icc_right (half_le_self hqmax_pos.le))
  have hint2 : IntervalIntegrable (fun q ↦ (Real.sqrt (E - sys.U q))⁻¹) volume (qmax / 2) qmax :=
    hint_all.mono_set (by
      rw [uIcc_of_le hqmax_pos.le, uIcc_of_le (by linarith : qmax / 2 ≤ qmax)]
      exact Icc_subset_Icc_left (half_pos hqmax_pos).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpos1 : 0 < ∫ q in (0 : ℝ)..(qmax / 2), (Real.sqrt (E - sys.U q))⁻¹ := by
    refine intervalIntegral.integral_pos (half_pos hqmax_pos) ?_
      (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
      ⟨0, left_mem_Icc.mpr (half_pos hqmax_pos).le, by simp [hU.hZero, Real.sqrt_pos.mpr hE]⟩
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (hU.continuousOn_Icc
        ⟨(half_pos hqmax_pos).le, (half_lt_self hqmax_pos).trans hspec.1.2⟩))) fun q hq ↦ ?_
    have hq_lt : q < qmax := hq.2.trans_lt (half_lt_self hqmax_pos)
    have hUq_lt : sys.U q < E := by
      rw [← hspec.2]
      exact hU.strictMonoOn ⟨hq.1, hq_lt.trans hspec.1.2⟩ (Ioo_subset_Ico_self hspec.1) hq_lt
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hUq_lt)).ne'
  have hnonneg2 : 0 ≤ ∫ q in (qmax / 2)..qmax, (Real.sqrt (E - sys.U q))⁻¹ :=
    intervalIntegral.integral_nonneg (half_le_self hqmax_pos.le)
      fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

/-- Positivity of the derivative of `actionVariable` on $E > 0$. -/
theorem deriv_actionVariable_pos {sys : ContactSystem} {E : ℝ}
    (hU : ContactPotential sys.U) (hE : 0 < E) :
    0 < deriv (actionVariable sys) E := by
  let q1 := turningPoint sys.U (E + 1)
  have hq1_pos : 0 < q1 := turningPoint_pos hU (by linarith)
  have hloc := hU.toLocalContactPotential (R := q1 + 1) (by linarith)
  have hER : ∃ q ∈ Ioo 0 (q1 + 1), E < sys.U q :=
    ⟨q1, ⟨hq1_pos, lt_add_one q1⟩, by simp [q1, apply_turningPoint hU (by linarith : 0 < E + 1)]⟩
  have hpos := deriv_localActionVariable_pos hloc hE hER
  rw [(hasDerivAt_actionVariable hU hE).deriv]
  rw [(hasDerivAt_localActionVariable hloc hE hER).deriv,
    localTurningPoint_eq_turningPoint hU hE
      ((turningPoint_lt_of_lt hU hE (lt_add_one E)).trans (lt_add_one q1))] at hpos
  exact hpos

/-- **Theorem 1, Part 1 (Strict monotonicity of local action)**: $J_R(E)$ is strictly increasing
on any energy interval $(0, E_{\max}]$ below $\sup_{[0, R)} U$. -/
theorem strictMonoOn_localActionVariable {sys : ContactSystem} {R Eₘ : ℝ}
    (hU : LocalContactPotential sys.U R) (hER : ∃ q ∈ Ioo 0 R, Eₘ < sys.U q) :
    StrictMonoOn (localActionVariable sys R) (Ioc 0 Eₘ) :=
  strictMonoOn_of_deriv_pos (convex_Ioc 0 Eₘ)
    (fun _ hE ↦ (hasDerivAt_localActionVariable hU hE.1
      (let ⟨q, hq, hEq⟩ := hER; ⟨q, hq, hE.2.trans_lt hEq⟩)).continuousAt.continuousWithinAt)
    fun E hE ↦ by
      rw [interior_Ioc] at hE
      exact deriv_localActionVariable_pos hU hE.1
        (let ⟨q, hq, hEq⟩ := hER; ⟨q, hq, lt_trans hE.2 hEq⟩)

/-- **Theorem 1, Part 1 (Strict monotonicity of global action)**: The action variable $J(E)$ is
strictly increasing on $(0, \infty)$ (Section 4, Theorem 1). -/
theorem strictMonoOn_actionVariable {sys : ContactSystem} (hU : ContactPotential sys.U) :
    StrictMonoOn (actionVariable sys) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hE ↦ (hasDerivAt_actionVariable hU hE).continuousAt.continuousWithinAt)
    fun E hE ↦ by rw [interior_Ioi] at hE; exact deriv_actionVariable_pos hU hE

private lemma sqrt_two_mul_eq (m : ℝ) : Real.sqrt (2 * m) = 2 * Real.sqrt (m / 2) := by
  have : 2 * m = 2 ^ 2 * (m / 2) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

private lemma four_mul_sqrt_half_eq (m : ℝ) :
    4 * Real.sqrt (m / 2) = 4 * Real.pi * (Real.sqrt (2 * m) / (2 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [sqrt_two_mul_eq]; field_simp [hpi]

private lemma two_mul_sqrt_half_eq (m : ℝ) :
    2 * Real.sqrt (m / 2) = 2 * Real.pi * (Real.sqrt (2 * m) / (2 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [sqrt_two_mul_eq]; field_simp [hpi]

/-- **Theorem 1, Part 2 (Half-cycle contact duration identity, Eq. 99)**:
For the half-cycle action $J_R(E)$ of Eq. 95, the two-way contact duration satisfies
$2 \cdot (T_R(E)/4) = 2\pi\,\frac{dJ_R}{dE}(E)$. -/
theorem two_mul_localQuarterPeriodIntegral_eq_two_pi_mul_deriv {sys : ContactSystem} {R E : ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E < sys.U q) :
    2 * localQuarterPeriodIntegral sys R E = 2 * Real.pi * deriv (localActionVariable sys R) E := by
  rw [(hasDerivAt_localActionVariable hU hE hER).deriv, localQuarterPeriodIntegral_apply,
    ← mul_assoc, two_mul_sqrt_half_eq, mul_assoc]

/-- **Theorem 1, Part 2 (Global half-cycle contact duration identity, Eq. 99)**:
$2 \cdot (T(E)/4) = 2\pi\,\frac{dJ}{dE}(E)$ (Section 4, Theorem 1). -/
theorem two_mul_quarterPeriodIntegral_eq_two_pi_mul_deriv {sys : ContactSystem} {E : ℝ}
    (hU : ContactPotential sys.U) (hE : 0 < E) :
    2 * quarterPeriodIntegral sys E = 2 * Real.pi * deriv (actionVariable sys) E := by
  rw [(hasDerivAt_actionVariable hU hE).deriv, quarterPeriodIntegral_apply,
    ← mul_assoc, two_mul_sqrt_half_eq, mul_assoc]

/-- **Theorem 1, Part 2 (Full 4-quarter period identity, Eqs. 99 & 108)**:
For the full 4-quarter symmetric period $T_R(E) = 4 \cdot (T_R(E)/4)$ and half-cycle action
$J_R(E)$ of Eq. 95, $T_R(E) = 4\pi\,\frac{dJ_R}{dE}(E)$. -/
theorem localOscillationPeriod_eq_four_pi_mul_deriv {sys : ContactSystem} {R E : ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E < sys.U q) :
    localOscillationPeriod sys R E = 4 * Real.pi * deriv (localActionVariable sys R) E := by
  rw [(hasDerivAt_localActionVariable hU hE hER).deriv, localOscillationPeriod_apply,
    localQuarterPeriodIntegral_apply, ← mul_assoc, four_mul_sqrt_half_eq, mul_assoc]

/-- **Theorem 1, Part 2 (Global full 4-quarter period identity, Eqs. 99 & 108)**:
$T(E) = 4\pi\,\frac{dJ}{dE}(E)$ (Section 4, Theorem 1). -/
theorem oscillationPeriod_eq_four_pi_mul_deriv {sys : ContactSystem} {E : ℝ}
    (hU : ContactPotential sys.U) (hE : 0 < E) :
    oscillationPeriod sys E = 4 * Real.pi * deriv (actionVariable sys) E := by
  rw [(hasDerivAt_actionVariable hU hE).deriv, oscillationPeriod_apply,
    quarterPeriodIntegral_apply, ← mul_assoc, four_mul_sqrt_half_eq, mul_assoc]

theorem oscillationPeriod_pos {sys : ContactSystem} {E : ℝ}
    (hU : ContactPotential sys.U) (hE : 0 < E) :
    0 < oscillationPeriod sys E := by
  rw [oscillationPeriod_eq_four_pi_mul_deriv hU hE]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (deriv_actionVariable_pos hU hE)

/-! ### Quarter-Period Elapsed Time Along Conservative Trajectories (Section 4, Eq. 108) -/

/-- Shared interior time-integral identity $b - a = \sqrt{\frac{m}{2}}\int_{q(a)}^{q(b)}
\frac{dq}{\sqrt{E - U(q)}}$ on any subinterval $[a, b] \subset (t_a, t_b)$ with $\dot{q} > 0$. -/
private lemma interior_time_integral_eq {sys : ContactSystem} {R E t_a t_b a b : ℝ} {q : ℝ → ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ x ∈ Ioo 0 R, E ≤ sys.U x)
    (hmot : IsConservativeMotionOn sys R q (Ioo t_a t_b))
    (ha : a ∈ Ioo t_a t_b) (hb : b ∈ Ioo t_a t_b) (hab : a < b)
    (hv_pos : ∀ t ∈ Ioo t_a t_b, 0 < deriv q t)
    (hE_at : ∃ t ∈ Ioo t_a t_b, contactHamiltonian sys (q t) (sys.m * deriv q t) = E) :
    b - a = Real.sqrt (sys.m / 2) * ∫ y in q a..q b, (Real.sqrt (E - sys.U y))⁻¹ := by
  rcases hE_at with ⟨t_ref, ht_ref, hH_ref⟩
  have hH_all : ∀ t ∈ Ioo t_a t_b, contactHamiltonian sys (q t) (sys.m * deriv q t) = E :=
    fun t ht ↦ (hmot.energy_const hU ht ht_ref).trans hH_ref
  have hsub_ioo : Icc a b ⊆ Ioo t_a t_b := Icc_subset_Ioo ha.1 hb.2
  have hq_mono : StrictMonoOn q (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht ↦ (hmot.hDeriv1 t (hsub_ioo ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hv_pos t (hsub_ioo (Ioo_subset_Icc_self ht))
  set qmax := localTurningPoint sys.U R E
  have hspec := localTurningPoint_spec hU hE hER
  have hqb_lt : q b < qmax := by
    by_contra hle; push Not at hle
    have hU_ge : E ≤ sys.U (q b) := by
      rw [← hspec.2]
      exact hU.strictMonoOn.monotoneOn (Ioo_subset_Ico_self hspec.1) (hmot.hRange b hb) hle
    have hv2 := sq_deriv_eq_of_contactHamiltonian_eq (hH_all b hb) rfl
    have hv_pos_b : 0 < deriv q b ^ 2 := sq_pos_of_pos (hv_pos b hb)
    rw [hv2, div_pos_iff] at hv_pos_b
    rcases hv_pos_b with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [sys.hm]
  have himg : q '' uIcc a b ⊆ Icc (q a) (q b) := by
    rw [uIcc_of_le hab.le]
    rintro y ⟨t, ht, rfl⟩
    exact ⟨hq_mono.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
      hq_mono.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
  have hg_cont : ContinuousOn (fun y ↦ (Real.sqrt (E - sys.U y))⁻¹) (q '' uIcc a b) := by
    refine ContinuousOn.inv₀ ?_ ?_
    · refine Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (hU.continuousOn.mono ?_))
      exact himg.trans fun y hy ↦
        ⟨(hmot.hRange a ha).1.trans hy.1, hy.2.trans_lt (hqb_lt.trans hspec.1.2)⟩
    · intro y hy
      obtain ⟨hya, hyb⟩ := himg hy
      have hy_lt : y < qmax := hyb.trans_lt hqb_lt
      have hUy_lt : sys.U y < E := by
        rw [← hspec.2]
        exact hU.strictMonoOn ⟨(hmot.hRange a ha).1.trans hya, hy_lt.trans hspec.1.2⟩
          (Ioo_subset_Ico_self hspec.1) hy_lt
      exact (Real.sqrt_pos.mpr (sub_pos.mpr hUy_lt)).ne'
  have hdq_cont : ContinuousOn (deriv q) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ (hmot.hDeriv2 t (hsub_ioo ht)).continuousAt.continuousWithinAt
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (g := fun y ↦ (Real.sqrt (E - sys.U y))⁻¹)
    (fun t ht ↦ hmot.hDeriv1 t (hsub_ioo (uIcc_of_le hab.le ▸ ht))) hdq_cont hg_cont
  have h1 : ∫ _t in a..b, (1 : ℝ) = b - a := by simp
  rw [← hcov, ← intervalIntegral.integral_const_mul, ← h1]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab.le] at ht
  have ht_ioo := hsub_ioo ht
  have hv2 := sq_deriv_eq_of_contactHamiltonian_eq (hH_all t ht_ioo) rfl
  have hdiff_pos : 0 < E - sys.U (q t) := by
    have hv_sq_pos : 0 < deriv q t ^ 2 := sq_pos_of_pos (hv_pos t ht_ioo)
    rw [hv2, div_pos_iff] at hv_sq_pos
    rcases hv_sq_pos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [sys.hm]
  have hv_eq : deriv q t = Real.sqrt (2 / sys.m) * Real.sqrt (E - sys.U (q t)) := by
    calc
      deriv q t = Real.sqrt (deriv q t ^ 2) := (Real.sqrt_sq (hv_pos t ht_ioo).le).symm
      _ = Real.sqrt ((2 / sys.m) * (E - sys.U (q t))) := by rw [hv2]; ring_nf
      _ = Real.sqrt (2 / sys.m) * Real.sqrt (E - sys.U (q t)) :=
        Real.sqrt_mul (div_pos two_pos sys.hm).le _
  have hsq_inv : Real.sqrt (sys.m / 2) * Real.sqrt (2 / sys.m) = 1 := by
    rw [← Real.sqrt_mul (div_pos sys.hm two_pos).le]
    have : sys.m / 2 * (2 / sys.m) = 1 := by field_simp [sys.hm.ne']
    rw [this, Real.sqrt_one]
  have hsqE0 : Real.sqrt (E - sys.U (q t)) ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
  calc
    (1 : ℝ) = (Real.sqrt (sys.m / 2) * Real.sqrt (2 / sys.m)) *
        ((Real.sqrt (E - sys.U (q t)))⁻¹ * Real.sqrt (E - sys.U (q t))) := by
      rw [hsq_inv, inv_mul_cancel₀ hsqE0, mul_one]
    _ = Real.sqrt (sys.m / 2) *
          (((fun y ↦ (Real.sqrt (E - sys.U y))⁻¹) ∘ q) t * deriv q t) := by
      simp only [Function.comp_apply]; rw [hv_eq]; ring

/-- **Quarter-period elapsed time (local, Eq. 108)**: Along a conservative contact trajectory
$q(t)$ on $(t_0, t_1)$ with total energy $E > 0$, $q(t_0) = 0$, $q(t_1) = q_{\max}(E)$, and
$\dot{q}(t) > 0$ on $(t_0, t_1)$, the elapsed time from initial contact to maximum penetration is
$t_1 - t_0 = \sqrt{\frac{m}{2}} \int_0^{q_{\max}(E)} \frac{dq}{\sqrt{E - U(q)}}$. -/
theorem quarterPeriod_elapsed_time_local {sys : ContactSystem} {R E t₀ t₁ : ℝ} {q : ℝ → ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ x ∈ Ioo 0 R, E ≤ sys.U x)
    (ht₀₁ : t₀ < t₁) (hmot : IsConservativeMotionOn sys R q (Ioo t₀ t₁))
    (hcont : ContinuousOn q (Icc t₀ t₁))
    (hq₀ : q t₀ = 0) (hq₁ : q t₁ = localTurningPoint sys.U R E)
    (hv_pos : ∀ t ∈ Ioo t₀ t₁, 0 < deriv q t)
    (hE_at : ∃ t ∈ Ioo t₀ t₁, contactHamiltonian sys (q t) (sys.m * deriv q t) = E) :
    t₁ - t₀ = localQuarterPeriodIntegral sys R E := by
  have hq_mono : StrictMonoOn q (Icc t₀ t₁) := strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcont
    fun t ht ↦ hv_pos t (interior_Icc (a := t₀) (b := t₁) ▸ ht)
  set qmax := localTurningPoint sys.U R E
  have hspec := localTurningPoint_spec hU hE hER
  let tm := (t₀ + t₁) / 2
  have htm_gt : t₀ < tm := by dsimp [tm]; linarith
  have htm_lt : tm < t₁ := by dsimp [tm]; linarith
  have htm_ioo : tm ∈ Ioo t₀ t₁ := ⟨htm_gt, htm_lt⟩
  have htm_icc : tm ∈ Icc t₀ t₁ := ⟨htm_gt.le, htm_lt.le⟩
  have hint_full := intervalIntegrable_inv_sqrt_sub hU hE hER
  have hq_in_Icc : ∀ t ∈ Icc t₀ t₁, q t ∈ Icc (0 : ℝ) qmax := fun t ht ↦
    ⟨hq₀ ▸ hq_mono.monotoneOn (left_mem_Icc.mpr ht₀₁.le) ht ht.1,
      hq₁ ▸ hq_mono.monotoneOn ht (right_mem_Icc.mpr ht₀₁.le) ht.2⟩
  have hint_sub : ∀ x y, x ∈ Icc (0 : ℝ) qmax → y ∈ Icc (0 : ℝ) qmax →
      IntervalIntegrable (fun z ↦ (Real.sqrt (E - sys.U z))⁻¹) volume x y := fun x y hx hy ↦
    hint_full.mono_set (uIcc_of_le hspec.1.1.le ▸ uIcc_subset_Icc hx hy)
  have hprim_cont_t : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..q t, (Real.sqrt (E - sys.U x))⁻¹)
      (Icc t₀ t₁) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_full left_mem_uIcc).comp hcont
      fun t ht ↦ uIcc_of_le hspec.1.1.le ▸ hq_in_Icc t ht
  have hprim_qa : Tendsto (fun a ↦ ∫ x in (0 : ℝ)..q a, (Real.sqrt (E - sys.U x))⁻¹)
      (𝓝[>] t₀) (𝓝 0) := by
    have h0 : ∫ x in (0 : ℝ)..q t₀, (Real.sqrt (E - sys.U x))⁻¹ = 0 := by simp [hq₀]
    conv_rhs => rw [← h0]
    exact (hprim_cont_t t₀ (left_mem_Icc.mpr ht₀₁.le)).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, ht₀₁, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩))
  have hev_a : (fun a ↦ Real.sqrt (sys.m / 2) * ∫ y in q a..q tm, (Real.sqrt (E - sys.U y))⁻¹)
      =ᶠ[𝓝[>] t₀] fun a ↦ Real.sqrt (sys.m / 2) *
        ((∫ x in (0 : ℝ)..q tm, (Real.sqrt (E - sys.U x))⁻¹) -
          (∫ x in (0 : ℝ)..q a, (Real.sqrt (E - sys.U x))⁻¹)) := by
    filter_upwards [Ioo_mem_nhdsGT htm_gt] with a ha
    have ha_icc : a ∈ Icc t₀ t₁ := ⟨ha.1.le, ha.2.le.trans htm_lt.le⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (q a) (left_mem_Icc.mpr hspec.1.1.le) (hq_in_Icc a ha_icc))
      (hint_sub (q a) (q tm) (hq_in_Icc a ha_icc) (hq_in_Icc tm htm_icc))
    congr 1; linarith
  have hpart1 : tm - t₀ =
      Real.sqrt (sys.m / 2) * ∫ y in (0 : ℝ)..q tm, (Real.sqrt (E - sys.U y))⁻¹ :=
    tendsto_nhds_unique
      (((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (by
          filter_upwards [Ioo_mem_nhdsGT htm_gt] with a ha
          exact interior_time_integral_eq hU hE hER hmot ⟨ha.1, ha.2.trans htm_lt⟩ htm_ioo ha.2
            hv_pos hE_at))
      (Tendsto.congr' hev_a.symm
        (by simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hprim_qa)))
  have hprim_qb : Tendsto (fun b ↦ ∫ x in (0 : ℝ)..q b, (Real.sqrt (E - sys.U x))⁻¹)
      (𝓝[<] t₁) (𝓝 (∫ x in (0 : ℝ)..qmax, (Real.sqrt (E - sys.U x))⁻¹)) := by
    rw [← hq₁]
    exact (hprim_cont_t t₁ (right_mem_Icc.mpr ht₀₁.le)).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, ht₀₁, fun x hx ↦ ⟨hx.1.le, hx.2.le⟩⟩))
  have hev_b : (fun b ↦ Real.sqrt (sys.m / 2) * ∫ y in q tm..q b, (Real.sqrt (E - sys.U y))⁻¹)
      =ᶠ[𝓝[<] t₁] fun b ↦ Real.sqrt (sys.m / 2) *
        ((∫ x in (0 : ℝ)..q b, (Real.sqrt (E - sys.U x))⁻¹) -
          (∫ x in (0 : ℝ)..q tm, (Real.sqrt (E - sys.U x))⁻¹)) := by
    filter_upwards [Ioo_mem_nhdsLT htm_lt] with b hb
    have hb_icc : b ∈ Icc t₀ t₁ := ⟨htm_gt.le.trans hb.1.le, hb.2.le⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (q tm) (left_mem_Icc.mpr hspec.1.1.le) (hq_in_Icc tm htm_icc))
      (hint_sub (q tm) (q b) (hq_in_Icc tm htm_icc) (hq_in_Icc b hb_icc))
    congr 1; linarith
  have hpart2 : t₁ - tm =
      Real.sqrt (sys.m / 2) *
        ((∫ x in (0 : ℝ)..qmax, (Real.sqrt (E - sys.U x))⁻¹) -
          (∫ x in (0 : ℝ)..q tm, (Real.sqrt (E - sys.U x))⁻¹)) :=
    tendsto_nhds_unique
      (((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (by
          filter_upwards [Ioo_mem_nhdsLT htm_lt] with b hb
          exact interior_time_integral_eq hU hE hER hmot htm_ioo ⟨htm_gt.trans hb.1, hb.2⟩ hb.1
            hv_pos hE_at))
      (Tendsto.congr' hev_b.symm (tendsto_const_nhds.mul (hprim_qb.sub tendsto_const_nhds)))
  rw [localQuarterPeriodIntegral_apply]; linarith

/-- **Quarter-period elapsed time (global, Eq. 108)**: For a global contact potential $U$,
along a conservative motion $q(t)$ on $(t_0, t_1)$ with energy $E > 0$, $q(t_0) = 0$,
$q(t_1) = q_{\max}(E)$, and $\dot{q}(t) > 0$ on $(t_0, t_1)$,
$t_1 - t_0 = \text{quarterPeriodIntegral sys } E$. -/
theorem quarterPeriod_elapsed_time {sys : ContactSystem} {R E t₀ t₁ : ℝ} {q : ℝ → ℝ}
    (hU : ContactPotential sys.U) (hE : 0 < E) (hR : turningPoint sys.U E < R)
    (ht₀₁ : t₀ < t₁) (hmot : IsConservativeMotionOn sys R q (Ioo t₀ t₁))
    (hcont : ContinuousOn q (Icc t₀ t₁))
    (hq₀ : q t₀ = 0) (hq₁ : q t₁ = turningPoint sys.U E)
    (hv_pos : ∀ t ∈ Ioo t₀ t₁, 0 < deriv q t)
    (hE_at : ∃ t ∈ Ioo t₀ t₁, contactHamiltonian sys (q t) (sys.m * deriv q t) = E) :
    t₁ - t₀ = quarterPeriodIntegral sys E := by
  rw [← localQuarterPeriodIntegral_eq_quarterPeriodIntegral hU hE hR]
  exact quarterPeriod_elapsed_time_local
    (hU.toLocalContactPotential (R := R) ((turningPoint_pos hU hE).trans hR)) hE
    ⟨turningPoint sys.U E, ⟨turningPoint_pos hU hE, hR⟩, (apply_turningPoint hU hE).ge⟩
    ht₀₁ hmot hcont hq₀ (hq₁.trans (localTurningPoint_eq_turningPoint hU hE hR).symm)
    hv_pos hE_at

/-! ### Action–Angle Variables $(\theta, J)$ and Arnold–Liouville Equations (Section 4, line 116) -/

/-- Left inverse identity $H_{\mathrm{act}}(J(E)) = E$ for every energy $E > 0$
(Section 4, line 116). -/
theorem actionHamiltonian_actionVariable {sys : ContactSystem} (hU : ContactPotential sys.U)
    {E : ℝ} (hE : 0 < E) :
    actionHamiltonian sys (actionVariable sys E) = E := by
  have hex : ∃ E' ∈ Ioi (0 : ℝ), actionVariable sys E' = actionVariable sys E := ⟨E, hE, rfl⟩
  rw [actionHamiltonian, dite_eq_left_of_eq_true (eq_true hex)]
  exact (strictMonoOn_actionVariable hU).injOn (Classical.choose_spec hex).1 hE
    (Classical.choose_spec hex).2

/-- Right inverse identity $J(H_{\mathrm{act}}(J)) = J$ for every $J \in J((0, \infty))$. -/
theorem actionVariable_actionHamiltonian {sys : ContactSystem} {J : ℝ}
    (hJ : ∃ E ∈ Ioi (0 : ℝ), actionVariable sys E = J) :
    actionVariable sys (actionHamiltonian sys J) = J := by
  rw [actionHamiltonian, dite_eq_left_of_eq_true (eq_true hJ)]
  exact (Classical.choose_spec hJ).2

theorem actionHamiltonian_pos {sys : ContactSystem} {J : ℝ}
    (hJ : ∃ E ∈ Ioi (0 : ℝ), actionVariable sys E = J) :
    0 < actionHamiltonian sys J := by
  rw [actionHamiltonian, dite_eq_left_of_eq_true (eq_true hJ)]
  exact (Classical.choose_spec hJ).1

/-- Derivative of the action–energy Hamiltonian $H_{\mathrm{act}}(J)$ at $J_0 = J(E_0)$:
$\frac{dH_{\mathrm{act}}}{dJ}(J(E_0)) = \left(\frac{dJ}{dE}(E_0)\right)^{-1}$
(Section 4, line 116). -/
theorem hasDerivAt_actionHamiltonian {sys : ContactSystem} (hU : ContactPotential sys.U)
    {E₀ : ℝ} (hE₀ : 0 < E₀) :
    HasDerivAt (actionHamiltonian sys)
      (deriv (actionVariable sys) E₀)⁻¹ (actionVariable sys E₀) := by
  have hdJ := hasDerivAt_actionVariable hU hE₀
  have hdJ_ne : deriv (actionVariable sys) E₀ ≠ 0 := (deriv_actionVariable_pos hU hE₀).ne'
  have hmono := strictMonoOn_actionVariable hU
  have hcont_at : ContinuousAt (actionHamiltonian sys) (actionVariable sys E₀) := by
    rw [ContinuousAt, actionHamiltonian_actionVariable hU hE₀, Metric.tendsto_nhds]
    intro ε hε
    let Elo := max (E₀ / 2) (E₀ - ε / 2)
    let Ehi := min (E₀ + 1) (E₀ + ε / 2)
    have hElo_pos : 0 < Elo := lt_max_of_lt_left (half_pos hE₀)
    have hElo_lt : Elo < E₀ := max_lt (half_lt_self hE₀) (by linarith)
    have hEhi_gt : E₀ < Ehi := lt_min (by linarith) (by linarith)
    have hδ : 0 < min (actionVariable sys E₀ - actionVariable sys Elo)
        (actionVariable sys Ehi - actionVariable sys E₀) :=
      lt_min (sub_pos.mpr (hmono hElo_pos hE₀ hElo_lt))
        (sub_pos.mpr (hmono hE₀ (hE₀.trans hEhi_gt) hEhi_gt))
    filter_upwards [Metric.ball_mem_nhds _ hδ] with J hJ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, lt_min_iff] at hJ
    have hmin1 := min_le_left (actionVariable sys E₀ - actionVariable sys Elo)
      (actionVariable sys Ehi - actionVariable sys E₀)
    rcases intermediate_value_Icc (hElo_lt.trans hEhi_gt).le
        (fun E hE ↦ (hasDerivAt_actionVariable hU
          (hElo_pos.trans_le hE.1)).continuousAt.continuousWithinAt)
        (⟨by linarith, by linarith⟩ : J ∈ Icc _ _) with ⟨E', hE'_icc, hJE'⟩
    rw [← hJE', actionHamiltonian_actionVariable hU (hElo_pos.trans_le hE'_icc.1),
      Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (E₀ / 2) (E₀ - ε / 2), hE'_icc.1],
      by linarith [min_le_right (E₀ + 1) (E₀ + ε / 2), hE'_icc.2]⟩
  have hdJ' : HasDerivAt (actionVariable sys) (deriv (actionVariable sys) E₀)
      (actionHamiltonian sys (actionVariable sys E₀)) := by
    rw [actionHamiltonian_actionVariable hU hE₀]; exact hdJ.congr_deriv hdJ.deriv.symm
  refine HasDerivAt.of_local_left_inverse hcont_at hdJ' hdJ_ne ?_
  filter_upwards [Ioo_mem_nhds (hmono (half_pos hE₀) hE₀ (half_lt_self hE₀))
    (hmono hE₀ (by linarith : 0 < E₀ + 1) (lt_add_one E₀))] with J hJ
  rcases intermediate_value_Icc (by linarith : E₀ / 2 ≤ E₀ + 1)
      (fun E hE ↦ (hasDerivAt_actionVariable hU
        ((half_pos hE₀).trans_le hE.1)).continuousAt.continuousWithinAt)
      ⟨hJ.1.le, hJ.2.le⟩ with ⟨E', hE'_icc, hJE'⟩
  rw [← hJE', actionHamiltonian_actionVariable hU ((half_pos hE₀).trans_le hE'_icc.1)]

/-- **Frequency identity $\Omega(J) = \frac{dH_{\mathrm{act}}}{dJ} = \frac{4\pi}{T(E)}$**
(Section 4, line 116). -/
theorem deriv_actionHamiltonian_eq_actionFrequency {sys : ContactSystem}
    (hU : ContactPotential sys.U) {E : ℝ} (hE : 0 < E) :
    deriv (actionHamiltonian sys) (actionVariable sys E) =
      actionFrequency sys (actionVariable sys E) := by
  rw [(hasDerivAt_actionHamiltonian hU hE).deriv, actionFrequency_apply,
    actionHamiltonian_actionVariable hU hE, oscillationPeriod_eq_four_pi_mul_deriv hU hE]
  field_simp [Real.pi_pos.ne', (deriv_actionVariable_pos hU hE).ne']

/-- **Action conservation ($\dot{J} = 0$)**: Along any conservative contact motion $q(t)$ on an
open interval $I$, the action $J(t) = J(H(q(t), m\dot{q}(t)))$ is constant on $I$ and satisfies
$\frac{d}{dt} J(t) = 0$ (Section 4, line 116). -/
theorem actionVariable_const_along_motion {sys : ContactSystem} {R : ℝ}
    (hU : LocalContactPotential sys.U R) {q : ℝ → ℝ} {I : Set ℝ}
    (hmot : IsConservativeMotionOn sys R q I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    actionVariable sys (contactHamiltonian sys (q t₁) (sys.m * deriv q t₁)) =
      actionVariable sys (contactHamiltonian sys (q t₂) (sys.m * deriv q t₂)) :=
  congrArg (actionVariable sys) (hmot.energy_const hU ht₁ ht₂)

theorem hasDerivAt_actionVariable_along_motion {sys : ContactSystem} {R : ℝ}
    (hU : LocalContactPotential sys.U R) {q : ℝ → ℝ} {I : Set ℝ}
    (hmot : IsConservativeMotionOn sys R q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ actionVariable sys (contactHamiltonian sys (q s) (sys.m * deriv q s)))
      0 t :=
  (hasDerivAt_const t _).congr_of_eventuallyEq (by
    filter_upwards [hmot.hOpen.mem_nhds ht] with s hs
    exact actionVariable_const_along_motion hU hmot hs ht)

/-- **Angle evolution ($\dot{\theta} = \Omega(J) = dH_{\mathrm{act}}/dJ$)**: The canonical angle
coordinate $\theta(t)$ evolves with constant angular velocity
$\dot{\theta}(t) = \Omega(J(E)) = \frac{dH_{\mathrm{act}}}{dJ}(J(E))$ (Section 4, line 116). -/
theorem hasDerivAt_canonicalAngle (sys : ContactSystem) (E θ₀ t₀ t : ℝ) :
    HasDerivAt (canonicalAngle sys E θ₀ t₀)
      (actionFrequency sys (actionVariable sys E)) t :=
  (((hasDerivAt_id t).sub_const t₀).const_mul
    (actionFrequency sys (actionVariable sys E))).const_add θ₀ |>.congr_deriv (by simp)

theorem deriv_canonicalAngle_eq_deriv_actionHamiltonian {sys : ContactSystem}
    (hU : ContactPotential sys.U) {E : ℝ} (hE : 0 < E) (θ₀ t₀ t : ℝ) :
    deriv (canonicalAngle sys E θ₀ t₀) t =
      deriv (actionHamiltonian sys) (actionVariable sys E) := by
  rw [(hasDerivAt_canonicalAngle sys E θ₀ t₀ t).deriv,
    deriv_actionHamiltonian_eq_actionFrequency hU hE]

/-- Phase-integral representation of the canonical angle along an increasing conservative
trajectory segment: $\theta(t) - \theta_0 = \Omega(J)\sqrt{\frac{m}{2}}
\int_{q(t_0)}^{q(t)} \frac{dq}{\sqrt{E - U(q)}}$. -/
theorem canonicalAngle_eq_phaseIntegral {sys : ContactSystem} {R E t_a t_b t₀ t : ℝ} {q : ℝ → ℝ}
    (hU : LocalContactPotential sys.U R) (hE : 0 < E) (hER : ∃ x ∈ Ioo 0 R, E ≤ sys.U x)
    (hmot : IsConservativeMotionOn sys R q (Ioo t_a t_b))
    (ht₀ : t₀ ∈ Ioo t_a t_b) (ht : t ∈ Ioo t_a t_b) (ht₀t : t₀ < t)
    (hv_pos : ∀ s ∈ Ioo t_a t_b, 0 < deriv q s)
    (hE_at : ∃ s ∈ Ioo t_a t_b, contactHamiltonian sys (q s) (sys.m * deriv q s) = E)
    (θ₀ : ℝ) :
    canonicalAngle sys E θ₀ t₀ t - θ₀ =
      actionFrequency sys (actionVariable sys E) *
        (Real.sqrt (sys.m / 2) * ∫ y in q t₀..q t, (Real.sqrt (E - sys.U y))⁻¹) := by
  rw [canonicalAngle_apply, add_sub_cancel_left,
    ← interior_time_integral_eq hU hE hER hmot ht₀ ht ht₀t hv_pos hE_at]

/-! ### Point-Canonical Transformation and Quadratic Characterization (Section 7) -/

/-- Derivative of the spatial transformation $f(q) = \sqrt{2U(q)/K}$ on $(0, R)$. -/
theorem hasDerivAt_pointCanonicalCoord {U : ℝ → ℝ} {R K q : ℝ} (hU : LocalContactPotential U R)
    (hK : 0 < K) (hq : q ∈ Ioo 0 R) :
    HasDerivAt (pointCanonicalCoord K U) (deriv U q / (K * Real.sqrt (2 * U q / K))) q := by
  have hpos : 0 < 2 * U q / K := div_pos (mul_pos two_pos (hU.pos_of_mem_Ioo hq)) hK
  refine ((((hU.hasDerivAt_of_mem_Ioo hq).const_mul 2).div_const K).sqrt hpos.ne').congr_deriv ?_
  have hK0 : K ≠ 0 := hK.ne'
  have hsq0 : Real.sqrt (2 * U q / K) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

theorem deriv_pointCanonicalCoord {U : ℝ → ℝ} {R K q : ℝ} (hU : LocalContactPotential U R)
    (hK : 0 < K) (hq : q ∈ Ioo 0 R) :
    deriv (pointCanonicalCoord K U) q = deriv U q / (K * Real.sqrt (2 * U q / K)) :=
  (hasDerivAt_pointCanonicalCoord hU hK hq).deriv

theorem deriv_pointCanonicalCoord_pos {U : ℝ → ℝ} {R K q : ℝ} (hU : LocalContactPotential U R)
    (hK : 0 < K) (hq : q ∈ Ioo 0 R) : 0 < deriv (pointCanonicalCoord K U) q := by
  rw [deriv_pointCanonicalCoord hU hK hq]
  exact div_pos (hU.hDerivPos q hq)
    (mul_pos hK (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (hU.pos_of_mem_Ioo hq)) hK)))

theorem deriv_pointCanonicalCoord_ne_zero {U : ℝ → ℝ} {R K q : ℝ} (hU : LocalContactPotential U R)
    (hK : 0 < K) (hq : q ∈ Ioo 0 R) : deriv (pointCanonicalCoord K U) q ≠ 0 :=
  (deriv_pointCanonicalCoord_pos hU hK hq).ne'

/-- The derivative $f'(q)$ of $f(q) = \sqrt{2U(q)/K}$ is differentiable on $(0, R)$. -/
theorem differentiableAt_deriv_pointCanonicalCoord {U : ℝ → ℝ} {R K q : ℝ}
    (hU : LocalContactPotential U R) (hK : 0 < K) (hq : q ∈ Ioo 0 R) :
    DifferentiableAt ℝ (deriv (pointCanonicalCoord K U)) q := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx; exact deriv_pointCanonicalCoord hU hK hx)
  have hpos : 0 < 2 * U q / K := div_pos (mul_pos two_pos (hU.pos_of_mem_Ioo hq)) hK
  exact (hU.differentiableAt_deriv_of_mem_Ioo hq).div
    (((((hU.differentiableAt_of_mem_Ioo hq).const_mul 2).div_const K).sqrt hpos.ne').const_mul K)
    (mul_ne_zero hK.ne' (Real.sqrt_pos.mpr hpos).ne')

/-- Partial derivatives of the conjugate momentum $P(q, p) = p / f'(q)$ with respect to $q$ and
$p$, matching the second row of `pointCanonicalJacobian`. -/
theorem hasDerivAt_pointCanonicalMomentum_fst {U : ℝ → ℝ} {R K q p : ℝ}
    (hU : LocalContactPotential U R) (hK : 0 < K) (hq : q ∈ Ioo 0 R) :
    HasDerivAt (fun x ↦ pointCanonicalMomentum K U x p)
      (-(p * deriv (deriv (pointCanonicalCoord K U)) q) /
        (deriv (pointCanonicalCoord K U) q) ^ 2) q := by
  convert ((differentiableAt_deriv_pointCanonicalCoord hU hK hq).hasDerivAt.inv
    (deriv_pointCanonicalCoord_ne_zero hU hK hq)).const_mul p using 1
  · ext x; simp [pointCanonicalMomentum_apply, div_eq_mul_inv]
  · ring

theorem hasDerivAt_pointCanonicalMomentum_snd (U : ℝ → ℝ) (K q p : ℝ) :
    HasDerivAt (fun y ↦ pointCanonicalMomentum K U q y) (deriv (pointCanonicalCoord K U) q)⁻¹ p :=
  ((hasDerivAt_id p).div_const (deriv (pointCanonicalCoord K U) q)).congr_deriv (by simp)

/-- Symplecticity of the point-canonical transformation: its Jacobian matrix has determinant $1$
($dq \wedge dp = dx \wedge dP$) at every $(q, p)$ with $q \in (0, R)$ (Section 7). -/
theorem pointCanonicalJacobian_det {U : ℝ → ℝ} {R K q p : ℝ} (hU : LocalContactPotential U R)
    (hK : 0 < K) (hq : q ∈ Ioo 0 R) : Matrix.det (pointCanonicalJacobian K U q p) = 1 := by
  simp [pointCanonicalJacobian_apply, Matrix.det_fin_two,
    mul_inv_cancel₀ (deriv_pointCanonicalCoord_ne_zero hU hK hq)]

/-- Exact Hamiltonian identity in point-canonical coordinates:
$H(q, p) = \frac{P^2}{2 M_{\mathrm{eff}}(q)} + \frac{1}{2} K x^2$ (Section 7, Eq. 215). -/
theorem contactHamiltonian_eq_pointCanonicalHamiltonian {sys : ContactSystem} {R K q p : ℝ}
    (hU : LocalContactPotential sys.U R) (hK : 0 < K) (hq : q ∈ Ioo 0 R) :
    contactHamiltonian sys q p =
      pointCanonicalHamiltonian (effectiveMass sys.m K sys.U q) K
        (pointCanonicalCoord K sys.U q) (pointCanonicalMomentum K sys.U q p) := by
  have hm0 : sys.m ≠ 0 := sys.hm.ne'; have hK0 : K ≠ 0 := hK.ne'
  have hUq : 0 < sys.U q := hU.pos_of_mem_Ioo hq; have hUq0 : sys.U q ≠ 0 := hUq.ne'
  have hdU0 : deriv sys.U q ≠ 0 := (hU.hDerivPos q hq).ne'
  have hpos : 0 < 2 * sys.U q / K := div_pos (mul_pos two_pos hUq) hK
  have hsq : Real.sqrt (2 * sys.U q / K) ^ 2 = 2 * sys.U q / K := Real.sq_sqrt hpos.le
  have hsq0 : Real.sqrt (2 * sys.U q / K) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [contactHamiltonian_apply, pointCanonicalHamiltonian_apply, effectiveMass_apply,
    pointCanonicalCoord_apply, pointCanonicalMomentum_apply, deriv_pointCanonicalCoord hU hK hq]
  have h1 : (p / (deriv sys.U q / (K * Real.sqrt (2 * sys.U q / K)))) ^ 2 =
      p ^ 2 * K ^ 2 * Real.sqrt (2 * sys.U q / K) ^ 2 / deriv sys.U q ^ 2 := by field_simp
  rw [h1, hsq]; field_simp

/-- **Quadratic Characterization Theorem (Section 7, Eq. 224)**: For a local contact potential
$U$ on $[0, R)$, the effective mass $M_{\mathrm{eff}}(q) = \frac{2mK\,U(q)}{[U'(q)]^2}$ is
constant on $(0, R)$ if and only if $U(q) = c q^2$ on $[0, R)$ for some $c > 0$. -/
theorem effectiveMass_const_iff_quadratic {m K R : ℝ} {U : ℝ → ℝ} (hm : 0 < m) (hK : 0 < K)
    (hU : LocalContactPotential U R) :
    (∃ M₀ > 0, ∀ q ∈ Ioo 0 R, effectiveMass m K U q = M₀) ↔
      ∃ c > 0, ∀ q ∈ Ico 0 R, U q = c * q ^ 2 := by
  constructor
  · rintro ⟨M₀, hM₀, hconst⟩
    let c : ℝ := m * K / (2 * M₀)
    have hc : 0 < c := div_pos (mul_pos hm hK) (mul_pos two_pos hM₀)
    have h4c : 2 * m * K / M₀ = 4 * c := by dsimp [c]; field_simp; ring
    have hderiv_sqrt : ∀ q ∈ Ioo 0 R,
        HasDerivAt (fun x ↦ Real.sqrt (U x) - Real.sqrt c * x) 0 q := by
      intro q hq
      have hUq : 0 < U q := hU.pos_of_mem_Ioo hq; have hdUq : 0 < deriv U q := hU.hDerivPos q hq
      have hMeq := hconst q hq; rw [effectiveMass_apply] at hMeq
      have hsq_deriv : deriv U q ^ 2 = (2 * Real.sqrt c * Real.sqrt (U q)) ^ 2 := by
        have h1 : deriv U q ^ 2 = (2 * m * K / M₀) * U q := by
          rw [← hMeq]; have := hdUq.ne'; have := hUq.ne'; field_simp
        rw [h1, h4c, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hUq.le]; ring
      have hd_eq : deriv U q = 2 * Real.sqrt c * Real.sqrt (U q) := by
        have hpos_rhs : 0 ≤ 2 * Real.sqrt c * Real.sqrt (U q) := by positivity
        nlinarith [sq_nonneg (deriv U q - 2 * Real.sqrt c * Real.sqrt (U q))]
      convert ((hU.hasDerivAt_of_mem_Ioo hq).sqrt hUq.ne').sub
        (by simpa using (hasDerivAt_id q).const_mul (Real.sqrt c)) using 1
      rw [hd_eq]; have hsqU0 : Real.sqrt (U q) ≠ 0 := (Real.sqrt_pos.mpr hUq).ne'; field_simp; ring
    have hconst_diff : ∀ q₁ ∈ Ioo 0 R, ∀ q₂ ∈ Ioo 0 R,
        Real.sqrt (U q₁) - Real.sqrt c * q₁ = Real.sqrt (U q₂) - Real.sqrt c * q₂ :=
      fun q₁ hq₁ q₂ hq₂ ↦ isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 R).isPreconnected
        (fun q hq ↦ (hderiv_sqrt q hq).differentiableAt.differentiableWithinAt)
        (fun q hq ↦ (hderiv_sqrt q hq).deriv) hq₁ hq₂
    let d : ℝ := Real.sqrt (U (R / 2)) - Real.sqrt c * (R / 2)
    have hlin_Ioo : ∀ q ∈ Ioo 0 R, Real.sqrt (U q) = Real.sqrt c * q + d := fun q hq ↦ by
      dsimp [d]; linarith [hconst_diff q hq (R / 2) ⟨half_pos hU.hR, half_lt_self hU.hR⟩]
    have hd_zero : d = 0 := by
      have hU0 : Tendsto U (𝓝[Ico 0 R] 0) (𝓝 0) := by
        simpa [hU.hZero] using (hU.continuousOn 0 (left_mem_Ico.mpr hU.hR)).tendsto
      have ht1 : Tendsto (fun q ↦ Real.sqrt (U q)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp (hU0.mono_left (nhdsWithin_le_of_mem
            (mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hU.hR, fun x hx ↦ ⟨le_of_lt hx.2, hx.1⟩⟩)))
      have ht2 : Tendsto (fun q ↦ Real.sqrt c * q + d) (𝓝[>] 0) (𝓝 d) :=
        (by simpa using (by fun_prop : Continuous (fun q ↦ Real.sqrt c * q + d)).tendsto (0 : ℝ) :
          Tendsto (fun q ↦ Real.sqrt c * q + d) (𝓝 0) (𝓝 d)).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht2 (ht1.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hU.hR] with q hq; exact hlin_Ioo q hq))
    refine ⟨c, hc, fun q hq ↦ ?_⟩
    rcases eq_or_lt_of_le hq.1 with rfl | hpos
    · simp [hU.hZero]
    · have hq_ioo : q ∈ Ioo 0 R := ⟨hpos, hq.2⟩
      have hsqU : Real.sqrt (U q) = Real.sqrt c * q := by linarith [hlin_Ioo q hq_ioo]
      rw [← Real.sq_sqrt (hU.pos_of_mem_Ioo hq_ioo).le, hsqU, mul_pow, Real.sq_sqrt hc.le]
  · rintro ⟨c, hc, hquad⟩
    refine ⟨m * K / (2 * c), div_pos (mul_pos hm hK) (mul_pos two_pos hc), fun q hq ↦ ?_⟩
    have hderiv_eq : deriv U q = 2 * c * q :=
      ((hasDerivAt_pow 2 q).const_mul c |>.congr_deriv (by ring) |>.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx
        exact hquad x (Ioo_subset_Ico_self hx))).deriv
    rw [effectiveMass_apply, hquad q (Ioo_subset_Ico_self hq), hderiv_eq]
    have hq0 : q ≠ 0 := hq.1.ne'; have hc0 : c ≠ 0 := hc.ne'; field_simp

end

end Papers.arxiv_2604_02533
