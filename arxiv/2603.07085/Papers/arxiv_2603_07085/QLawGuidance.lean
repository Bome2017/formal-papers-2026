module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Q-Law Inter-Moon Guidance, Circular Angle Distance, and Optimal Low-Thrust Control

This module formalizes Section 4.2 of arXiv:2603.07085 (*Low-Energy and Low-Thrust Exploration
Tour of Saturnian Moons with Full Lunar Surface Coverage*, C. Pozzi, M. Pontani, A. Beolchi,
H. Susanto, and E. Fantino), covering the scaled Laplace sphere of influence, osculating orbital
elements, the shortest circular angular distance for argument of periapsis, the Q-Law Lyapunov
error function and its Fréchet differential, Gauss' planetary equations in matrix form, the
Cauchy–Schwarz optimal thrust law with strict uniqueness, and a non-vacuity witness using the
Table 9 Rhea–Dione weights and propulsion parameters.

## Main declarations

- Laplace sphere of influence: `laplaceSOI`, `laplaceSOI_def`, `laplaceSOI_pos`,
  `laplaceSOI_strictMono_factor`, `laplaceSOI_strictMono_dist`, `laplaceSOI_strictMono_mass₂`,
  `laplaceSOI_strictAnti_mass₁`
- Osculating orbital elements & circular distance: `OrbitalElements`, `OrbitalElements.toVec`,
  `OrbitalElements.ofVec`, `circAngleDist`, `circAngleDist_nonneg`, `circAngleDist_le_pi`,
  `circAngleDist_comm`, `circAngleDist_self`, `circAngleDist_add_two_pi_left`,
  `circAngleDist_eq_zero_iff`, `circAngleDist_eq_abs_of_abs_le_pi`,
  `circAngleDist_sq_eq_sq_of_abs_lt_pi`, `contDiffAt_circAngleDist_sq_of_abs_lt_pi`,
  `hasDerivAt_circAngleDist_sq_of_abs_lt_pi`, `hasDerivAt_circAngleDist_sq_self`,
  `hasDerivAt_circAngleDist_sq_of_sin_ne_zero`, `hasDerivAt_circAngleDist_sq_of_cos_ne_neg_one`,
  `not_differentiableAt_circAngleDist_sq_pi`, `not_differentiableAt_circAngleDist_sq_add_pi`
- Q-Law Lyapunov function & gradient: `qLawError`, `qLawError_nonneg`, `qLawError_self`,
  `qLawError_eq_zero_iff`, `qLawGrad`, `dotProductCLM`, `hasFDerivAt_qLawError_of_cos_ne_neg_one`
- Gauss' planetary equations & optimal thrust law: `thrustAccel`, `qDot`,
  `hasDerivAt_qLawError_comp`, `optimalThrustDir`, `optimalThrustAccel`,
  `dotProduct_optimalThrustDir_self`, `qDot_optimalThrustDir_eq`, `qDot_optimalThrustDir_neg`,
  `qDot_optimalThrustDir_le`, `qDot_optimalThrustDir_lt`
- Rhea–Dione non-vacuity witness: `rheaDioneWeights`, `rheaDioneDeparture`, `rheaDioneTarget`,
  `rheaDioneSensitivity`, `rheaDioneWeights_pos`, `rheaDione_qLawError_pos`,
  `rheaDione_cos_ne_neg_one`, `rheaDione_sensitivity_grad_ne_zero`, `rheaDione_qDot_optimal_neg`,
  `rheaDione_qDot_optimal_le`, `rheaDione_qDot_optimal_lt`, `rheaDione_hasDerivAt_qLawError`,
  `rhea_laplaceSOI_pos`

## Source correspondence

- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 4.2, Eq. (20),
  lines 633–639: `laplaceSOI`, `laplaceSOI_pos`, `laplaceSOI_strictMono_factor`,
  `laplaceSOI_strictMono_dist`, `laplaceSOI_strictMono_mass₂`, `laplaceSOI_strictAnti_mass₁`
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 4.2, Eq. (21), lines 673–684:
  `OrbitalElements`, `circAngleDist`, `qLawError`, `qLawError_nonneg`, `qLawError_self`,
  `qLawError_eq_zero_iff`, `qLawGrad`, `hasFDerivAt_qLawError_of_cos_ne_neg_one`
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 4.2, Eqs. (22)–(26), lines 686–727:
  `thrustAccel`, `qDot`, `hasDerivAt_qLawError_comp`,
  `optimalThrustDir`, `optimalThrustAccel`, `dotProduct_optimalThrustDir_self`,
  `qDot_optimalThrustDir_eq`, `qDot_optimalThrustDir_neg`, `qDot_optimalThrustDir_le`,
  `qDot_optimalThrustDir_lt`
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 4.2 Table 4 (`\label{tab:propulsion}`,
  lines 660–669) and Section 5.2 Table 9 (`\label{tab:Qlawweights}`, lines 1106–1127):
  `rheaDioneWeights`, `rheaDioneDeparture`, `rheaDioneTarget`, `rheaDioneSensitivity`,
  `rheaDioneWeights_pos`, `rheaDione_qLawError_pos`, `rheaDione_cos_ne_neg_one`,
  `rheaDione_sensitivity_grad_ne_zero`, `rheaDione_qDot_optimal_neg`, `rheaDione_qDot_optimal_le`,
  `rheaDione_qDot_optimal_lt`, `rheaDione_hasDerivAt_qLawError`
-/

public section

namespace Papers.arxiv_2603_07085

open scoped Topology Matrix

section LaplaceSOI

/-- Scaled Laplace sphere-of-influence radius $R_{\mathrm{SOI}} = f \, d \, (m_2 / m_1)^{2/5}$
for secondary mass $m_2$, primary mass $m_1$, primary-secondary separation $d$, and scaling factor
$f$. -/
@[expose]
noncomputable def laplaceSOI (f d m₁ m₂ : ℝ) : ℝ :=
  f * d * (m₂ / m₁) ^ ((2 : ℝ) / 5)

lemma laplaceSOI_def (f d m₁ m₂ : ℝ) :
    laplaceSOI f d m₁ m₂ = f * d * (m₂ / m₁) ^ ((2 : ℝ) / 5) := rfl

@[simp, grind =]
lemma laplaceSOI_zero_factor (d m₁ m₂ : ℝ) : laplaceSOI 0 d m₁ m₂ = 0 := by
  rw [laplaceSOI_def, zero_mul, zero_mul]

@[simp, grind =]
lemma laplaceSOI_zero_dist (f m₁ m₂ : ℝ) : laplaceSOI f 0 m₁ m₂ = 0 := by
  rw [laplaceSOI_def, mul_zero, zero_mul]

@[simp, grind =]
lemma laplaceSOI_zero_mass₂ (f d m₁ : ℝ) : laplaceSOI f d m₁ 0 = 0 := by
  rw [laplaceSOI_def, zero_div, Real.zero_rpow (by norm_num), mul_zero]

/-- Positivity of the scaled Laplace sphere of influence for positive parameters. -/
theorem laplaceSOI_pos {f d m₁ m₂ : ℝ} (hf : 0 < f) (hd : 0 < d) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) : 0 < laplaceSOI f d m₁ m₂ := by
  rw [laplaceSOI_def]
  exact mul_pos (mul_pos hf hd) (Real.rpow_pos_of_pos (div_pos hm₂ hm₁) _)

/-- The scaled Laplace SOI radius is strictly increasing in the scaling factor $f$. -/
theorem laplaceSOI_strictMono_factor {d m₁ m₂ : ℝ} (hd : 0 < d) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    StrictMono (fun f ↦ laplaceSOI f d m₁ m₂) := by
  intro f₁ f₂ hf
  have hc : 0 < d * (m₂ / m₁) ^ ((2 : ℝ) / 5) :=
    mul_pos hd (Real.rpow_pos_of_pos (div_pos hm₂ hm₁) _)
  simpa only [laplaceSOI_def, mul_assoc] using mul_lt_mul_of_pos_right hf hc

/-- The scaled Laplace SOI radius is strictly increasing in the primary-secondary distance $d$. -/
theorem laplaceSOI_strictMono_dist {f m₁ m₂ : ℝ} (hf : 0 < f) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    StrictMono (fun d ↦ laplaceSOI f d m₁ m₂) := by
  intro d₁ d₂ hd
  have hp : 0 < (m₂ / m₁) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos (div_pos hm₂ hm₁) _
  simpa only [laplaceSOI_def] using
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd hf) hp

/-- The scaled Laplace SOI radius is strictly increasing in the secondary mass $m_2 \ge 0$. -/
theorem laplaceSOI_strictMono_mass₂ {f d m₁ : ℝ} (hf : 0 < f) (hd : 0 < d) (hm₁ : 0 < m₁) :
    StrictMonoOn (fun m₂ ↦ laplaceSOI f d m₁ m₂) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hxdiv : 0 ≤ x / m₁ := div_nonneg hx hm₁.le
  have hlt : x / m₁ < y / m₁ := div_lt_div_of_pos_right hxy hm₁
  have hrpow : (x / m₁) ^ ((2 : ℝ) / 5) < (y / m₁) ^ ((2 : ℝ) / 5) :=
    Real.rpow_lt_rpow hxdiv hlt (by norm_num)
  simpa only [laplaceSOI_def] using mul_lt_mul_of_pos_left hrpow (mul_pos hf hd)

/-- The scaled Laplace SOI radius is strictly decreasing in the primary mass $m_1 > 0$. -/
theorem laplaceSOI_strictAnti_mass₁ {f d m₂ : ℝ} (hf : 0 < f) (hd : 0 < d) (hm₂ : 0 < m₂) :
    StrictAntiOn (fun m₁ ↦ laplaceSOI f d m₁ m₂) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < m₂ / y := div_pos hm₂ hy
  have hlt : m₂ / y < m₂ / x := div_lt_div_of_pos_left hm₂ hx hxy
  have hrpow : (m₂ / y) ^ ((2 : ℝ) / 5) < (m₂ / x) ^ ((2 : ℝ) / 5) :=
    Real.rpow_lt_rpow hxpos.le hlt (by norm_num)
  simpa only [laplaceSOI_def] using mul_lt_mul_of_pos_left hrpow (mul_pos hf hd)

end LaplaceSOI

section OrbitalElementsAndAngle

/-- Four osculating two-body orbital elements $\mathbf{o} = [a, e, i, \omega]^T$ targeted by the
Q-Law inter-moon guidance scheme: semi-major axis $a$, eccentricity $e$, inclination $i$, and
argument of periapsis $\omega$. -/
@[ext]
structure OrbitalElements where
  /-- Semi-major axis $a$. -/
  a : ℝ
  /-- Eccentricity $e$. -/
  e : ℝ
  /-- Inclination $i$. -/
  inc : ℝ
  /-- Argument of periapsis $\omega$. -/
  ω : ℝ

/-- Coordinate representation $\mathbf{o} \in \mathbb{R}^4$ of osculating orbital elements. -/
@[expose]
def OrbitalElements.toVec (o : OrbitalElements) : Fin 4 → ℝ := ![o.a, o.e, o.inc, o.ω]

/-- Reconstructs osculating orbital elements from a coordinate vector in $\mathbb{R}^4$. -/
@[expose]
def OrbitalElements.ofVec (v : Fin 4 → ℝ) : OrbitalElements := ⟨v 0, v 1, v 2, v 3⟩

lemma OrbitalElements.toVec_def (o : OrbitalElements) :
    o.toVec = ![o.a, o.e, o.inc, o.ω] := rfl

lemma OrbitalElements.ofVec_def (v : Fin 4 → ℝ) :
    OrbitalElements.ofVec v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

@[simp, grind =] lemma OrbitalElements.toVec_zero (o : OrbitalElements) : o.toVec 0 = o.a := rfl
@[simp, grind =] lemma OrbitalElements.toVec_one (o : OrbitalElements) : o.toVec 1 = o.e := rfl
@[simp, grind =] lemma OrbitalElements.toVec_two (o : OrbitalElements) : o.toVec 2 = o.inc := rfl
@[simp, grind =] lemma OrbitalElements.toVec_three (o : OrbitalElements) : o.toVec 3 = o.ω := rfl
@[simp, grind =] lemma OrbitalElements.ofVec_a (v : Fin 4 → ℝ) :
    (OrbitalElements.ofVec v).a = v 0 := rfl
@[simp, grind =] lemma OrbitalElements.ofVec_e (v : Fin 4 → ℝ) :
    (OrbitalElements.ofVec v).e = v 1 := rfl
@[simp, grind =] lemma OrbitalElements.ofVec_inc (v : Fin 4 → ℝ) :
    (OrbitalElements.ofVec v).inc = v 2 := rfl
@[simp, grind =] lemma OrbitalElements.ofVec_ω (v : Fin 4 → ℝ) :
    (OrbitalElements.ofVec v).ω = v 3 := rfl

@[simp, grind =]
lemma OrbitalElements.ofVec_toVec (o : OrbitalElements) :
    OrbitalElements.ofVec o.toVec = o := by
  ext <;> rfl

@[simp, grind =]
lemma OrbitalElements.toVec_ofVec (v : Fin 4 → ℝ) :
    (OrbitalElements.ofVec v).toVec = v := by
  funext i
  fin_cases i <;> rfl

/-- Shortest circular angular distance $\arccos(\cos(\omega - \omega^*)) \in [0, \pi]$ between two
arguments of periapsis. -/
@[expose]
noncomputable def circAngleDist (ω ωStar : ℝ) : ℝ :=
  Real.arccos (Real.cos (ω - ωStar))

lemma circAngleDist_def (ω ωStar : ℝ) :
    circAngleDist ω ωStar = Real.arccos (Real.cos (ω - ωStar)) := rfl

/-- Non-negativity of the circular angular distance. -/
theorem circAngleDist_nonneg (ω ωStar : ℝ) : 0 ≤ circAngleDist ω ωStar :=
  Real.arccos_nonneg _

/-- Upper bound $\pi$ on the circular angular distance. -/
theorem circAngleDist_le_pi (ω ωStar : ℝ) : circAngleDist ω ωStar ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Symmetry of the circular angular distance. -/
theorem circAngleDist_comm (ω₁ ω₂ : ℝ) : circAngleDist ω₁ ω₂ = circAngleDist ω₂ ω₁ := by
  rw [circAngleDist_def, circAngleDist_def, ← Real.cos_neg (ω₁ - ω₂), neg_sub]

/-- Zero distance when both arguments of periapsis coincide. -/
@[simp, grind =]
lemma circAngleDist_self (ω : ℝ) : circAngleDist ω ω = 0 := by
  rw [circAngleDist_def, sub_self, Real.cos_zero, Real.arccos_one]

/-- $2\pi$-periodicity of `circAngleDist` in its first argument. -/
@[simp, grind =]
lemma circAngleDist_add_two_pi_left (ω ωStar : ℝ) :
    circAngleDist (ω + 2 * Real.pi) ωStar = circAngleDist ω ωStar := by
  rw [circAngleDist_def, circAngleDist_def, add_sub_right_comm, Real.cos_add_two_pi]

@[simp, grind =]
lemma circAngleDist_add_two_pi_right (ω ωStar : ℝ) :
    circAngleDist ω (ωStar + 2 * Real.pi) = circAngleDist ω ωStar := by
  rw [circAngleDist_comm, circAngleDist_add_two_pi_left, circAngleDist_comm]

private lemma circAngleDist_sub_int_two_pi (ω ωStar : ℝ) (k : ℤ) :
    circAngleDist (ω - (k : ℝ) * (2 * Real.pi)) ωStar = circAngleDist ω ωStar := by
  rw [circAngleDist_def, circAngleDist_def, sub_right_comm,
    ← Real.cos_sub_int_mul_two_pi (ω - ωStar) k]

/-- The circular angular distance vanishes if and only if $\cos(\omega - \omega^*) = 1$. -/
theorem circAngleDist_eq_zero_iff (ω ωStar : ℝ) :
    circAngleDist ω ωStar = 0 ↔ Real.cos (ω - ωStar) = 1 := by
  rw [circAngleDist_def, Real.arccos_eq_zero]
  exact ⟨fun h ↦ le_antisymm (Real.cos_le_one _) h, fun h ↦ h.ge⟩

/-- Within $[-\pi, \pi]$ of $\omega^*$, the circular angular distance equals $|\omega - \omega^*|$.
-/
theorem circAngleDist_eq_abs_of_abs_le_pi {ω ωStar : ℝ} (h : |ω - ωStar| ≤ Real.pi) :
    circAngleDist ω ωStar = |ω - ωStar| := by
  rw [circAngleDist_def]
  rcases le_total 0 (ω - ωStar) with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at h ⊢
    exact Real.arccos_cos hnonneg h
  · rw [abs_of_nonpos hnonpos] at h ⊢
    rw [← Real.cos_neg]
    exact Real.arccos_cos (neg_nonneg.mpr hnonpos) h

/-- On the open neighborhood $|\omega - \omega^*| < \pi$, the squared circular distance equals
$(\omega - \omega^*)^2$. -/
theorem circAngleDist_sq_eq_sq_of_abs_lt_pi {ω ωStar : ℝ} (h : |ω - ωStar| < Real.pi) :
    circAngleDist ω ωStar ^ 2 = (ω - ωStar) ^ 2 := by
  rw [circAngleDist_eq_abs_of_abs_le_pi h.le, sq_abs]

private lemma eventuallyEq_circAngleDist_sq_of_abs_lt_pi {ω ωStar : ℝ}
    (h : |ω - ωStar| < Real.pi) :
    (fun x ↦ circAngleDist x ωStar ^ 2) =ᶠ[𝓝 ω] fun x ↦ (x - ωStar) ^ 2 := by
  have hopen : IsOpen {x : ℝ | |x - ωStar| < Real.pi} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds h] with x hx
  exact circAngleDist_sq_eq_sq_of_abs_lt_pi hx

/-- Smoothness ($C^n$ for every $n \in \mathbb{N} \cup \{\infty, \omega\}$) of
$\omega \mapsto d_{\mathrm{circ}}(\omega, \omega^*)^2$ whenever $|\omega - \omega^*| < \pi$. -/
theorem contDiffAt_circAngleDist_sq_of_abs_lt_pi {ω ωStar : ℝ} (h : |ω - ωStar| < Real.pi)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun x ↦ circAngleDist x ωStar ^ 2) ω := by
  have hcd : ContDiff ℝ n (fun x ↦ (x - ωStar) ^ 2) :=
    (contDiff_id.sub contDiff_const).pow 2
  exact hcd.contDiffAt.congr_of_eventuallyEq (eventuallyEq_circAngleDist_sq_of_abs_lt_pi h)

/-- Derivative of $\omega \mapsto d_{\mathrm{circ}}(\omega, \omega^*)^2$ when
$|\omega - \omega^*| < \pi$, covering $\omega = \omega^*$ with derivative $0$. -/
theorem hasDerivAt_circAngleDist_sq_of_abs_lt_pi {ω ωStar : ℝ} (h : |ω - ωStar| < Real.pi) :
    HasDerivAt (fun x ↦ circAngleDist x ωStar ^ 2) (2 * (ω - ωStar)) ω := by
  have hsq : HasDerivAt (fun x ↦ (x - ωStar) ^ 2) (2 * (ω - ωStar)) ω := by
    have hsub : HasDerivAt (fun x ↦ x - ωStar) 1 ω := (hasDerivAt_id ω).sub_const ωStar
    simpa [mul_one] using hsub.fun_pow 2
  exact hsq.congr_of_eventuallyEq (eventuallyEq_circAngleDist_sq_of_abs_lt_pi h)

/-- At $\omega = \omega^*$, the squared circular angular distance has derivative $0$. -/
theorem hasDerivAt_circAngleDist_sq_self (ωStar : ℝ) :
    HasDerivAt (fun x ↦ circAngleDist x ωStar ^ 2) 0 ωStar := by
  have h := hasDerivAt_circAngleDist_sq_of_abs_lt_pi
    (ω := ωStar) (ωStar := ωStar) (by simpa using Real.pi_pos)
  simpa using h

/-- Away from the critical multiples $\omega - \omega^* \in \pi \mathbb{Z}$ (where
$\sin(\omega - \omega^*) \ne 0$), the squared circular distance has derivative
$2 \, d_{\mathrm{circ}}(\omega, \omega^*) \sin(\omega - \omega^*) /
\sin d_{\mathrm{circ}}(\omega, \omega^*)$. -/
theorem hasDerivAt_circAngleDist_sq_of_sin_ne_zero {ω ωStar : ℝ}
    (hsin : Real.sin (ω - ωStar) ≠ 0) :
    HasDerivAt (fun x ↦ circAngleDist x ωStar ^ 2)
      (2 * circAngleDist ω ωStar *
        (Real.sin (ω - ωStar) / Real.sin (circAngleDist ω ωStar))) ω := by
  have hcos_sq : Real.cos (ω - ωStar) ^ 2 < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (ω - ωStar)
    linarith [sq_pos_of_ne_zero hsin]
  have hcos_ne_neg_one : Real.cos (ω - ωStar) ≠ -1 := fun h ↦ by
    rw [h] at hcos_sq; norm_num at hcos_sq
  have hcos_ne_one : Real.cos (ω - ωStar) ≠ 1 := fun h ↦ by rw [h] at hcos_sq; norm_num at hcos_sq
  have harccos := Real.hasDerivAt_arccos hcos_ne_neg_one hcos_ne_one
  have hcos : HasDerivAt (fun x ↦ Real.cos (x - ωStar)) (-Real.sin (ω - ωStar)) ω := by
    have hsub : HasDerivAt (fun x ↦ x - ωStar) 1 ω := (hasDerivAt_id ω).sub_const ωStar
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_cos (ω - ωStar)).comp ω hsub
  have hdist : HasDerivAt (fun x ↦ circAngleDist x ωStar)
      (-(1 / √(1 - Real.cos (ω - ωStar) ^ 2)) * (-Real.sin (ω - ωStar))) ω :=
    harccos.comp ω hcos
  have hdist' : HasDerivAt (fun x ↦ circAngleDist x ωStar)
      (Real.sin (ω - ωStar) / Real.sin (circAngleDist ω ωStar)) ω := by
    convert hdist using 1
    rw [circAngleDist_def, Real.sin_arccos]
    ring
  simpa [mul_assoc] using hdist'.fun_pow 2

/-- Whenever $\cos(\omega - \omega^*) \ne -1$ (i.e., away from the antipodal cut
$\omega - \omega^* \in \pi + 2\pi \mathbb{Z}$, including $\omega = \omega^*$), the squared circular
angular distance is differentiable at $\omega$ with derivative
$2 \, d_{\mathrm{circ}}(\omega, \omega^*) \sin(\omega - \omega^*) /
\sin d_{\mathrm{circ}}(\omega, \omega^*)$. -/
theorem hasDerivAt_circAngleDist_sq_of_cos_ne_neg_one {ω ωStar : ℝ}
    (hcos : Real.cos (ω - ωStar) ≠ -1) :
    HasDerivAt (fun x ↦ circAngleDist x ωStar ^ 2)
      (2 * circAngleDist ω ωStar *
        (Real.sin (ω - ωStar) / Real.sin (circAngleDist ω ωStar))) ω := by
  by_cases hsin : Real.sin (ω - ωStar) = 0
  · have hcos_one : Real.cos (ω - ωStar) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with h1 | hneg1
      · exact h1
      · exact absurd hneg1 hcos
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ω - ωStar)).mp hcos_one
    have hshift : |ω - (k : ℝ) * (2 * Real.pi) - ωStar| < Real.pi := by
      have hzero : ω - (k : ℝ) * (2 * Real.pi) - ωStar = 0 := by linarith
      rw [hzero, abs_zero]
      exact Real.pi_pos
    have hderiv_shift := hasDerivAt_circAngleDist_sq_of_abs_lt_pi hshift
    have hcomp := hderiv_shift.comp ω ((hasDerivAt_id ω).sub_const ((k : ℝ) * (2 * Real.pi)))
    have hcongr : ((fun x ↦ circAngleDist x ωStar ^ 2) ∘
        fun x ↦ id x - (k : ℝ) * (2 * Real.pi)) =
        fun x ↦ circAngleDist x ωStar ^ 2 := by
      funext x
      simp only [Function.comp_apply, id_eq, circAngleDist_sub_int_two_pi]
    rw [hcongr] at hcomp
    have hdist0 : circAngleDist ω ωStar = 0 := (circAngleDist_eq_zero_iff ω ωStar).mpr hcos_one
    have hval0 : 2 * (ω - (k : ℝ) * (2 * Real.pi) - ωStar) * 1 =
        2 * circAngleDist ω ωStar *
          (Real.sin (ω - ωStar) / Real.sin (circAngleDist ω ωStar)) := by
      rw [hdist0]
      linarith
    rwa [hval0] at hcomp
  · exact hasDerivAt_circAngleDist_sq_of_sin_ne_zero hsin

/-- Non-differentiability of $\theta \mapsto \arccos(\cos \theta)^2$ at the antipodal cut
$\theta = \pi$, where the left derivative is $2\pi$ and the right derivative is $-2\pi$. -/
theorem not_differentiableAt_circAngleDist_sq_pi :
    ¬ DifferentiableAt ℝ (fun x ↦ Real.arccos (Real.cos x) ^ 2) Real.pi := by
  intro hdiff
  let f : ℝ → ℝ := fun x ↦ Real.arccos (Real.cos x) ^ 2
  have hleft_eq : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, f x = x ^ 2 := by
    intro x hx
    simp only [f, Real.arccos_cos hx.1 hx.2]
  have hright_eq : ∀ x ∈ Set.Icc Real.pi (2 * Real.pi), f x = (2 * Real.pi - x) ^ 2 := by
    intro x hx
    have hcos_eq : Real.cos x = Real.cos (2 * Real.pi - x) := by
      rw [← Real.cos_neg (2 * Real.pi - x), neg_sub, Real.cos_sub_two_pi]
    have h0 : 0 ≤ 2 * Real.pi - x := by linarith [hx.2]
    have hpi : 2 * Real.pi - x ≤ Real.pi := by linarith [hx.1]
    simp only [f, hcos_eq, Real.arccos_cos h0 hpi]
  have hleft_deriv : HasDerivWithinAt f (2 * Real.pi) (Set.Icc (0 : ℝ) Real.pi) Real.pi := by
    have hsq : HasDerivAt (fun x ↦ x ^ 2) (2 * Real.pi) Real.pi := by
      simpa using (hasDerivAt_id Real.pi).fun_pow 2
    exact hsq.hasDerivWithinAt.congr hleft_eq (hleft_eq Real.pi ⟨Real.pi_pos.le, le_rfl⟩)
  have hright_deriv :
      HasDerivWithinAt f (-2 * Real.pi) (Set.Icc Real.pi (2 * Real.pi)) Real.pi := by
    have hlin : HasDerivAt (fun x ↦ 2 * Real.pi - x) (-1) Real.pi := by
      simpa using (hasDerivAt_const Real.pi (2 * Real.pi)).fun_sub (hasDerivAt_id Real.pi)
    have hsq : HasDerivAt (fun x ↦ (2 * Real.pi - x) ^ 2) (-2 * Real.pi) Real.pi := by
      convert hlin.fun_pow 2 using 1
      ring
    exact hsq.hasDerivWithinAt.congr hright_eq
      (hright_eq Real.pi ⟨le_rfl, (lt_two_mul_self Real.pi_pos).le⟩)
  have h1 : deriv f Real.pi = 2 * Real.pi :=
    (uniqueDiffOn_Icc Real.pi_pos Real.pi ⟨Real.pi_pos.le, le_rfl⟩).eq_deriv _
      hdiff.hasDerivAt.hasDerivWithinAt hleft_deriv
  have h2 : deriv f Real.pi = -2 * Real.pi :=
    (uniqueDiffOn_Icc (lt_two_mul_self Real.pi_pos) Real.pi
      ⟨le_rfl, (lt_two_mul_self Real.pi_pos).le⟩).eq_deriv _
      hdiff.hasDerivAt.hasDerivWithinAt hright_deriv
  linarith [Real.pi_pos]

/-- For every target argument of periapsis $\omega^*$, the squared circular angular distance
$\omega \mapsto d_{\mathrm{circ}}(\omega, \omega^*)^2$ fails to be differentiable at the antipodal
angle $\omega^* + \pi$. -/
theorem not_differentiableAt_circAngleDist_sq_add_pi (ωStar : ℝ) :
    ¬ DifferentiableAt ℝ (fun x ↦ circAngleDist x ωStar ^ 2) (ωStar + Real.pi) := by
  intro hdiff
  apply not_differentiableAt_circAngleDist_sq_pi
  have hshift : DifferentiableAt ℝ (fun y ↦ y + ωStar) Real.pi :=
    differentiableAt_id.add_const ωStar
  have hcomp := hdiff.comp Real.pi (by simpa [add_comm] using hshift)
  convert hcomp using 1
  funext y
  simp [circAngleDist_def]

end OrbitalElementsAndAngle

section QLawErrorAndGradient

/-- Q-Law Lyapunov error function
$Q = w_1 (a - a^*)^2 + w_2 (e a - e^* a^*)^2 + w_3 (i - i^*)^2 +
w_4 (e \arccos(\cos(\omega - \omega^*)))^2$. -/
@[expose]
noncomputable def qLawError (w : Fin 4 → ℝ) (target o : OrbitalElements) : ℝ :=
  w 0 * (o.a - target.a) ^ 2 +
    w 1 * (o.e * o.a - target.e * target.a) ^ 2 +
    w 2 * (o.inc - target.inc) ^ 2 +
    w 3 * (o.e * circAngleDist o.ω target.ω) ^ 2

lemma qLawError_def (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawError w target o =
      w 0 * (o.a - target.a) ^ 2 +
        w 1 * (o.e * o.a - target.e * target.a) ^ 2 +
        w 2 * (o.inc - target.inc) ^ 2 +
        w 3 * (o.e * circAngleDist o.ω target.ω) ^ 2 := rfl

/-- Vanishing of the Q-Law error function when the current elements match the target. -/
@[simp, grind =]
lemma qLawError_self (w : Fin 4 → ℝ) (o : OrbitalElements) : qLawError w o o = 0 := by
  simp [qLawError_def]

@[simp, grind =]
lemma qLawError_zero_weights (target o : OrbitalElements) :
    qLawError 0 target o = 0 := by
  simp [qLawError_def]

/-- Non-negativity of the Q-Law error function for non-negative weights. -/
theorem qLawError_nonneg {w : Fin 4 → ℝ} (hw : ∀ j, 0 ≤ w j) (target o : OrbitalElements) :
    0 ≤ qLawError w target o := by
  rw [qLawError_def]
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  have hw3 := hw 3
  positivity

/-- For strictly positive weights $w_j > 0$, `qLawError w target o = 0` holds if and only if
$a = a^*$, $e a = e^* a^*$, $i = i^*$, and either $e = 0$ or $\cos(\omega - \omega^*) = 1$. -/
theorem qLawError_eq_zero_iff {w : Fin 4 → ℝ} (hw : ∀ j, 0 < w j) (target o : OrbitalElements) :
    qLawError w target o = 0 ↔
      o.a = target.a ∧ o.e * o.a = target.e * target.a ∧ o.inc = target.inc ∧
        (o.e = 0 ∨ Real.cos (o.ω - target.ω) = 1) := by
  rw [qLawError_def]
  have h0 : 0 ≤ w 0 * (o.a - target.a) ^ 2 := mul_nonneg (hw 0).le (sq_nonneg _)
  have h1 : 0 ≤ w 1 * (o.e * o.a - target.e * target.a) ^ 2 := mul_nonneg (hw 1).le (sq_nonneg _)
  have h2 : 0 ≤ w 2 * (o.inc - target.inc) ^ 2 := mul_nonneg (hw 2).le (sq_nonneg _)
  have h3 : 0 ≤ w 3 * (o.e * circAngleDist o.ω target.ω) ^ 2 := mul_nonneg (hw 3).le (sq_nonneg _)
  constructor
  · intro hsum
    have ht0 : w 0 * (o.a - target.a) ^ 2 = 0 := by linarith
    have ht1 : w 1 * (o.e * o.a - target.e * target.a) ^ 2 = 0 := by linarith
    have ht2 : w 2 * (o.inc - target.inc) ^ 2 = 0 := by linarith
    have ht3 : w 3 * (o.e * circAngleDist o.ω target.ω) ^ 2 = 0 := by linarith
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht0).resolve_left (hw 0).ne')),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left (hw 1).ne')),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left (hw 2).ne')), ?_⟩
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left (hw 3).ne')) with
      he | hd
    · exact Or.inl he
    · exact Or.inr ((circAngleDist_eq_zero_iff o.ω target.ω).mp hd)
  · rintro ⟨ha, hea, hinc, hω⟩
    have hd : o.e * circAngleDist o.ω target.ω = 0 := by
      rcases hω with he | hcos
      · simp [he]
      · simp [(circAngleDist_eq_zero_iff o.ω target.ω).mpr hcos]
    rw [sub_eq_zero.mpr ha, sub_eq_zero.mpr hea, sub_eq_zero.mpr hinc, hd]
    ring

/-- Explicit gradient $\nabla Q \in \mathbb{R}^4$ of the Q-Law error function with respect to the
orbital element vector $[a, e, i, \omega]^T$. -/
@[expose]
noncomputable def qLawGrad (w : Fin 4 → ℝ) (target o : OrbitalElements) : Fin 4 → ℝ :=
  ![2 * w 0 * (o.a - target.a) + 2 * w 1 * (o.e * o.a - target.e * target.a) * o.e,
    2 * w 1 * (o.e * o.a - target.e * target.a) * o.a +
      2 * w 3 * o.e * circAngleDist o.ω target.ω ^ 2,
    2 * w 2 * (o.inc - target.inc),
    2 * w 3 * o.e ^ 2 * circAngleDist o.ω target.ω *
      (Real.sin (o.ω - target.ω) / Real.sin (circAngleDist o.ω target.ω))]

lemma qLawGrad_def (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawGrad w target o =
      ![2 * w 0 * (o.a - target.a) + 2 * w 1 * (o.e * o.a - target.e * target.a) * o.e,
        2 * w 1 * (o.e * o.a - target.e * target.a) * o.a +
          2 * w 3 * o.e * circAngleDist o.ω target.ω ^ 2,
        2 * w 2 * (o.inc - target.inc),
        2 * w 3 * o.e ^ 2 * circAngleDist o.ω target.ω *
          (Real.sin (o.ω - target.ω) / Real.sin (circAngleDist o.ω target.ω))] := rfl

@[simp, grind =]
lemma qLawGrad_zero (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawGrad w target o 0 =
      2 * w 0 * (o.a - target.a) + 2 * w 1 * (o.e * o.a - target.e * target.a) * o.e := rfl

@[simp, grind =]
lemma qLawGrad_one (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawGrad w target o 1 =
      2 * w 1 * (o.e * o.a - target.e * target.a) * o.a +
        2 * w 3 * o.e * circAngleDist o.ω target.ω ^ 2 := rfl

@[simp, grind =]
lemma qLawGrad_two (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawGrad w target o 2 = 2 * w 2 * (o.inc - target.inc) := rfl

@[simp, grind =]
lemma qLawGrad_three (w : Fin 4 → ℝ) (target o : OrbitalElements) :
    qLawGrad w target o 3 =
      2 * w 3 * o.e ^ 2 * circAngleDist o.ω target.ω *
        (Real.sin (o.ω - target.ω) / Real.sin (circAngleDist o.ω target.ω)) := rfl

@[simp, grind =]
lemma qLawGrad_self (w : Fin 4 → ℝ) (o : OrbitalElements) : qLawGrad w o o = 0 := by
  funext i
  fin_cases i <;> simp

/-- Continuous linear functional $h \mapsto g \cdot h$ on $\mathbb{R}^n$. -/
@[expose]
noncomputable def dotProductCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

lemma dotProductCLM_def {n : ℕ} (g : Fin n → ℝ) :
    dotProductCLM g =
      ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

@[simp, grind =]
lemma dotProductCLM_apply {n : ℕ} (g h : Fin n → ℝ) :
    dotProductCLM g h = dotProduct g h := by
  simp [dotProductCLM_def, dotProduct]

/-- Away from the antipodal periapsis cut $\cos(\omega - \omega^*) = -1$ (in particular, at
$\omega = \omega^*$), the Q-Law error function is Fréchet differentiable on $\mathbb{R}^4$ at
$\mathbf{o}$ with differential $h \mapsto \nabla Q(\mathbf{o}) \cdot h$. -/
theorem hasFDerivAt_qLawError_of_cos_ne_neg_one (w : Fin 4 → ℝ) (target o : OrbitalElements)
    (hcos : Real.cos (o.ω - target.ω) ≠ -1) :
    HasFDerivAt (fun v : Fin 4 → ℝ ↦ qLawError w target (OrbitalElements.ofVec v))
      (dotProductCLM (qLawGrad w target o)) o.toVec := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hp : ∀ i, HasFDerivAt (fun v : Fin 4 → ℝ ↦ v i) (p i) o.toVec :=
    fun i ↦ hasFDerivAt_apply i o.toVec
  have hf0 : HasFDerivAt (fun v : Fin 4 → ℝ ↦ w 0 * (v 0 - target.a) ^ 2)
      ((2 * w 0 * (o.a - target.a)) • p 0) o.toVec := by
    have hsub : HasFDerivAt (fun v : Fin 4 → ℝ ↦ v 0 - target.a) (p 0) o.toVec :=
      (hp 0).sub_const target.a
    have hsq : HasFDerivAt (fun v : Fin 4 → ℝ ↦ (v 0 - target.a) ^ 2)
        ((2 * (o.a - target.a)) • p 0) o.toVec := by
      simpa [smul_smul] using hsub.pow 2
    simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul (w 0)
  have hf1 : HasFDerivAt (fun v : Fin 4 → ℝ ↦ w 1 * (v 1 * v 0 - target.e * target.a) ^ 2)
      ((2 * w 1 * (o.e * o.a - target.e * target.a) * o.e) • p 0 +
        (2 * w 1 * (o.e * o.a - target.e * target.a) * o.a) • p 1) o.toVec := by
    have hprod : HasFDerivAt (fun v : Fin 4 → ℝ ↦ v 1 * v 0)
        (o.e • p 0 + o.a • p 1) o.toVec := by
      simpa [add_comm] using (hp 1).fun_mul (hp 0)
    have hsub : HasFDerivAt (fun v : Fin 4 → ℝ ↦ v 1 * v 0 - target.e * target.a)
        (o.e • p 0 + o.a • p 1) o.toVec := hprod.sub_const (target.e * target.a)
    have hsq := (hsub.pow 2).const_mul (w 1)
    convert hsq using 1
    ext h
    simp only [OrbitalElements.toVec_zero, OrbitalElements.toVec_one, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hf2 : HasFDerivAt (fun v : Fin 4 → ℝ ↦ w 2 * (v 2 - target.inc) ^ 2)
      ((2 * w 2 * (o.inc - target.inc)) • p 2) o.toVec := by
    have hsub : HasFDerivAt (fun v : Fin 4 → ℝ ↦ v 2 - target.inc) (p 2) o.toVec :=
      (hp 2).sub_const target.inc
    have hsq := (hsub.pow 2).const_mul (w 2)
    convert hsq using 1
    ext h
    simp only [OrbitalElements.toVec_two, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hf3 : HasFDerivAt
      (fun v : Fin 4 → ℝ ↦ w 3 * (v 1 * circAngleDist (v 3) target.ω) ^ 2)
      ((2 * w 3 * o.e * circAngleDist o.ω target.ω ^ 2) • p 1 +
        (2 * w 3 * o.e ^ 2 * circAngleDist o.ω target.ω *
          (Real.sin (o.ω - target.ω) / Real.sin (circAngleDist o.ω target.ω))) • p 3)
      o.toVec := by
    have he_sq : HasFDerivAt (fun v : Fin 4 → ℝ ↦ v 1 ^ 2) ((2 * o.e) • p 1) o.toVec := by
      simpa using (hp 1).pow 2
    have hdist_sq : HasFDerivAt (fun v : Fin 4 → ℝ ↦ circAngleDist (v 3) target.ω ^ 2)
        ((2 * circAngleDist o.ω target.ω *
          (Real.sin (o.ω - target.ω) / Real.sin (circAngleDist o.ω target.ω))) • p 3)
        o.toVec :=
      (hasDerivAt_circAngleDist_sq_of_cos_ne_neg_one hcos).comp_hasFDerivAt_of_eq
        o.toVec (hp 3) rfl
    have hprod := (he_sq.fun_mul hdist_sq).const_mul (w 3)
    have hcongr : (fun v : Fin 4 → ℝ ↦ w 3 * (v 1 ^ 2 * circAngleDist (v 3) target.ω ^ 2)) =
        fun v : Fin 4 → ℝ ↦ w 3 * (v 1 * circAngleDist (v 3) target.ω) ^ 2 := by
      funext v
      ring
    rw [hcongr] at hprod
    convert hprod using 1
    ext h
    simp only [OrbitalElements.toVec_one, OrbitalElements.toVec_three,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum := ((hf0.fun_add hf1).fun_add hf2).fun_add hf3
  have hfun : (fun v : Fin 4 → ℝ ↦
      w 0 * (v 0 - target.a) ^ 2 + w 1 * (v 1 * v 0 - target.e * target.a) ^ 2 +
        w 2 * (v 2 - target.inc) ^ 2 + w 3 * (v 1 * circAngleDist (v 3) target.ω) ^ 2) =
      fun v : Fin 4 → ℝ ↦ qLawError w target (OrbitalElements.ofVec v) := by
    funext v
    simp [qLawError_def]
  rw [hfun] at hsum
  convert hsum using 1
  ext h
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_four, qLawGrad_zero, qLawGrad_one,
    qLawGrad_two, qLawGrad_three, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, p, ContinuousLinearMap.proj_apply]
  ring

end QLawErrorAndGradient

section GaussAndOptimalControl

/-- Thrust acceleration vector $\mathbf{f} = \frac{T_{\max}}{m}\mathbf{u}$ in the RSW frame for
thrust direction $\mathbf{u} \in \mathbb{R}^3$. -/
@[expose]
noncomputable def thrustAccel (Tmax m : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Tmax / m) • u

lemma thrustAccel_def (Tmax m : ℝ) (u : Fin 3 → ℝ) :
    thrustAccel Tmax m u = (Tmax / m) • u := rfl

@[simp, grind =]
lemma thrustAccel_apply (Tmax m : ℝ) (u : Fin 3 → ℝ) (j : Fin 3) :
    thrustAccel Tmax m u j = (Tmax / m) * u j := rfl

@[simp, grind =]
lemma thrustAccel_zero_dir (Tmax m : ℝ) : thrustAccel Tmax m 0 = 0 := by
  rw [thrustAccel_def, smul_zero]

/-- Instantaneous time rate of change of the Q-Law Lyapunov error function,
$\dot{Q} = \frac{T_{\max}}{m} (\mathbf{R}^T \nabla Q)^T \mathbf{u}$. -/
@[expose]
noncomputable def qDot (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ)
    (u : Fin 3 → ℝ) : ℝ :=
  (Tmax / m) * dotProduct (Rᵀ *ᵥ gradQ) u

lemma qDot_def (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    qDot Tmax m R gradQ u = (Tmax / m) * dotProduct (Rᵀ *ᵥ gradQ) u := rfl

@[simp, grind =]
lemma qDot_zero_dir (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ) :
    qDot Tmax m R gradQ 0 = 0 := by
  rw [qDot_def, dotProduct_zero, mul_zero]

/-- Equivalence between the Gauss planetary form $\nabla Q^T \mathbf{R} \mathbf{f}$ and the
factored thrust-direction form $\frac{T_{\max}}{m} (\mathbf{R}^T \nabla Q)^T \mathbf{u}$. -/
lemma qDot_eq_dotProduct_mulVec (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ)
    (u : Fin 3 → ℝ) :
    qDot Tmax m R gradQ u = dotProduct gradQ (R *ᵥ thrustAccel Tmax m u) := by
  rw [qDot_def, thrustAccel_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (Rᵀ *ᵥ gradQ) u, Matrix.dotProduct_transpose_mulVec]

/-- Chain rule for $Q(\mathbf{o}(t))$ along a differentiable orbital-element trajectory satisfying
$\frac{\mathrm{d}\mathbf{o}}{\mathrm{d}t} = \mathbf{R}\mathbf{f}$ with
$\cos(\omega(t) - \omega^*) \ne -1$. -/
theorem hasDerivAt_qLawError_comp {w : Fin 4 → ℝ} {target : OrbitalElements}
    {o : ℝ → OrbitalElements} {Tmax m : ℝ} {R : Matrix (Fin 4) (Fin 3) ℝ} {u : Fin 3 → ℝ}
    {t : ℝ} (ho : HasDerivAt (fun s ↦ (o s).toVec) (R *ᵥ thrustAccel Tmax m u) t)
    (hcos : Real.cos ((o t).ω - target.ω) ≠ -1) :
    HasDerivAt (fun s ↦ qLawError w target (o s))
      (qDot Tmax m R (qLawGrad w target (o t)) u) t := by
  have hf := hasFDerivAt_qLawError_of_cos_ne_neg_one w target (o t) hcos
  have hcomp := hf.comp_hasDerivAt t ho
  dsimp only [Function.comp_def] at hcomp
  have hfun : (fun s ↦ qLawError w target (OrbitalElements.ofVec (o s).toVec)) =
      fun s ↦ qLawError w target (o s) := by
    funext s
    rw [OrbitalElements.ofVec_toVec]
  rw [hfun, dotProductCLM_apply, ← qDot_eq_dotProduct_mulVec] at hcomp
  exact hcomp

/-- Optimal unit thrust direction $\mathbf{u}^* = -\mathbf{v} / \|\mathbf{v}\|$ opposite to
$\mathbf{v} = \mathbf{R}^T \nabla Q$. -/
@[expose]
noncomputable def optimalThrustDir (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -((Real.sqrt (dotProduct v v))⁻¹ • v)

lemma optimalThrustDir_def (v : Fin 3 → ℝ) :
    optimalThrustDir v = -((Real.sqrt (dotProduct v v))⁻¹ • v) := rfl

@[simp, grind =]
lemma optimalThrustDir_zero : optimalThrustDir 0 = 0 := by
  rw [optimalThrustDir_def, smul_zero, neg_zero]

/-- Instantaneous Q-Law optimal thrust acceleration vector
$\mathbf{f}^* = -\frac{T_{\max}}{m} \frac{\mathbf{R}^T \nabla Q}{\|\mathbf{R}^T \nabla Q\|}$. -/
@[expose]
noncomputable def optimalThrustAccel (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ)
    (gradQ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  thrustAccel Tmax m (optimalThrustDir (Rᵀ *ᵥ gradQ))

lemma optimalThrustAccel_def (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ) :
    optimalThrustAccel Tmax m R gradQ = thrustAccel Tmax m (optimalThrustDir (Rᵀ *ᵥ gradQ)) := rfl

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg v) (fun h ↦ hv ?_)
  have hsum : ∑ i : Fin n, v i * v i = 0 := h.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)] at hsum
  ext i
  exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

private lemma dotProduct_add_smul_self {n : ℕ} (u v : Fin n → ℝ) (α : ℝ) :
    dotProduct (u + α • v) (u + α • v) =
      dotProduct u u + 2 * α * dotProduct v u + α ^ 2 * dotProduct v v := by
  rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_comm u v]
  simp only [smul_eq_mul]
  ring

/-- Unit-norm property $\|\mathbf{u}^*\|^2 = 1$ whenever $\mathbf{v} \ne \mathbf{0}$. -/
theorem dotProduct_optimalThrustDir_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    dotProduct (optimalThrustDir v) (optimalThrustDir v) = 1 := by
  have hvv : 0 < dotProduct v v := dotProduct_self_pos hv
  have hr : 0 < Real.sqrt (dotProduct v v) := Real.sqrt_pos.mpr hvv
  have hsq : Real.sqrt (dotProduct v v) ^ 2 = dotProduct v v := Real.sq_sqrt hvv.le
  rw [optimalThrustDir_def, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  field_simp [hr.ne']
  rw [hsq]

/-- Exact descent rate achieved by the optimal thrust direction:
$\dot{Q}(\mathbf{u}^*) = -\frac{T_{\max}}{m} \|\mathbf{R}^T \nabla Q\|$. -/
theorem qDot_optimalThrustDir_eq (Tmax m : ℝ) (R : Matrix (Fin 4) (Fin 3) ℝ) (gradQ : Fin 4 → ℝ) :
    qDot Tmax m R gradQ (optimalThrustDir (Rᵀ *ᵥ gradQ)) =
      -(Tmax / m) * Real.sqrt (dotProduct (Rᵀ *ᵥ gradQ) (Rᵀ *ᵥ gradQ)) := by
  set v := Rᵀ *ᵥ gradQ
  rcases eq_or_ne v 0 with hv | hv
  · simp [qDot_def, hv]
  · have hvv : 0 < dotProduct v v := dotProduct_self_pos hv
    have hr : 0 < Real.sqrt (dotProduct v v) := Real.sqrt_pos.mpr hvv
    rw [qDot_def, optimalThrustDir_def, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    calc
      (Tmax / m) * -((Real.sqrt (dotProduct v v))⁻¹ * dotProduct v v)
          = -(Tmax / m) * ((Real.sqrt (dotProduct v v))⁻¹ * Real.sqrt (dotProduct v v) ^ 2) := by
            rw [Real.sq_sqrt hvv.le]
            ring
      _ = -(Tmax / m) * Real.sqrt (dotProduct v v) := by
            field_simp [hr.ne']

/-- Strict descent $\dot{Q}(\mathbf{u}^*) < 0$ whenever $\mathbf{R}^T \nabla Q \ne \mathbf{0}$,
$T_{\max} > 0$, and $m > 0$. -/
theorem qDot_optimalThrustDir_neg {Tmax m : ℝ} {R : Matrix (Fin 4) (Fin 3) ℝ}
    {gradQ : Fin 4 → ℝ} (hv : Rᵀ *ᵥ gradQ ≠ 0) (hT : 0 < Tmax) (hm : 0 < m) :
    qDot Tmax m R gradQ (optimalThrustDir (Rᵀ *ᵥ gradQ)) < 0 := by
  rw [qDot_optimalThrustDir_eq]
  have hsqrt : 0 < Real.sqrt (dotProduct (Rᵀ *ᵥ gradQ) (Rᵀ *ᵥ gradQ)) :=
    Real.sqrt_pos.mpr (dotProduct_self_pos hv)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hT hm)) hsqrt

private lemma neg_sqrt_dotProduct_lt_dotProduct {v u : Fin 3 → ℝ} (hv : v ≠ 0)
    (hu : dotProduct u u ≤ 1) (hne : u ≠ optimalThrustDir v) :
    -Real.sqrt (dotProduct v v) < dotProduct v u := by
  have hvv : 0 < dotProduct v v := dotProduct_self_pos hv
  set r := Real.sqrt (dotProduct v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hvv
  have hw_ne : u + r⁻¹ • v ≠ 0 := by
    intro hzero
    apply hne
    rw [optimalThrustDir_def]
    exact eq_neg_of_add_eq_zero_left hzero
  have hpos : 0 < dotProduct (u + r⁻¹ • v) (u + r⁻¹ • v) := dotProduct_self_pos hw_ne
  have hexp := dotProduct_add_smul_self u v r⁻¹
  have hsq : r ^ 2 = dotProduct v v := Real.sq_sqrt hvv.le
  have hr_sq : r⁻¹ ^ 2 * dotProduct v v = 1 := by
    rw [← hsq]
    field_simp [hr.ne']
  have h1 : 0 < 1 + 2 * r⁻¹ * dotProduct v u + 1 := by linarith
  have h2 : 0 < r * (1 + 2 * r⁻¹ * dotProduct v u + 1) := mul_pos hr h1
  have h3 : r * (1 + 2 * r⁻¹ * dotProduct v u + 1) = 2 * (r + dotProduct v u) := by
    field_simp [hr.ne']
    ring
  linarith

/-- Strict uniqueness of the optimal thrust direction on the unit ball $\|\mathbf{u}\|^2 \le 1$:
any direction $\mathbf{u} \ne \mathbf{u}^*$ gives strictly larger $\dot{Q}(\mathbf{u})$. -/
theorem qDot_optimalThrustDir_lt {Tmax m : ℝ} {R : Matrix (Fin 4) (Fin 3) ℝ}
    {gradQ : Fin 4 → ℝ} (hv : Rᵀ *ᵥ gradQ ≠ 0) (hT : 0 < Tmax) (hm : 0 < m)
    {u : Fin 3 → ℝ} (hu : dotProduct u u ≤ 1) (hne : u ≠ optimalThrustDir (Rᵀ *ᵥ gradQ)) :
    qDot Tmax m R gradQ (optimalThrustDir (Rᵀ *ᵥ gradQ)) < qDot Tmax m R gradQ u := by
  have hcs := neg_sqrt_dotProduct_lt_dotProduct hv hu hne
  rw [qDot_optimalThrustDir_eq, qDot_def, neg_mul, ← mul_neg]
  exact mul_lt_mul_of_pos_left hcs (div_pos hT hm)

/-- Global Cauchy–Schwarz optimality over the closed unit ball $\|\mathbf{u}\|^2 \le 1$:
$\dot{Q}(\mathbf{u}^*) \le \dot{Q}(\mathbf{u})$. -/
theorem qDot_optimalThrustDir_le {Tmax m : ℝ} {R : Matrix (Fin 4) (Fin 3) ℝ}
    {gradQ : Fin 4 → ℝ} (hT : 0 ≤ Tmax) (hm : 0 < m) {u : Fin 3 → ℝ}
    (hu : dotProduct u u ≤ 1) :
    qDot Tmax m R gradQ (optimalThrustDir (Rᵀ *ᵥ gradQ)) ≤ qDot Tmax m R gradQ u := by
  set v := Rᵀ *ᵥ gradQ
  rcases eq_or_ne v 0 with hv | hv
  · have hv' : Rᵀ *ᵥ gradQ = 0 := hv
    simp [qDot_def, hv']
  · rcases eq_or_ne u (optimalThrustDir v) with rfl | hne
    · exact le_rfl
    · have hcs := (neg_sqrt_dotProduct_lt_dotProduct hv hu hne).le
      rw [qDot_optimalThrustDir_eq, qDot_def, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hcs (div_nonneg hT hm.le)

end GaussAndOptimalControl

section RheaDioneWitness

/-- Table 9 Q-Law weights $\boldsymbol{w} = [2.651, 0.442, 0.045, 0.356]$ for the Rhea–Dione
transfer arc. -/
@[expose]
noncomputable def rheaDioneWeights : Fin 4 → ℝ := ![2.651, 0.442, 0.045, 0.356]

/-- Representative departure orbital elements on the Rhea–Dione arc with $\omega = \pi / 2$. -/
@[expose]
noncomputable def rheaDioneDeparture : OrbitalElements := ⟨527, 1 / 10, 1 / 10, Real.pi / 2⟩

/-- Representative target orbital elements on the Rhea–Dione arc with $\omega^* = 0$. -/
@[expose]
noncomputable def rheaDioneTarget : OrbitalElements := ⟨377, 1 / 50, 1 / 200, 0⟩

/-- Non-degenerate $4 \times 3$ Gauss sensitivity matrix $\mathbf{R}$ modeling
radial-transverse-normal couplings across $(a, e, i, \omega)$. -/
@[expose]
noncomputable def rheaDioneSensitivity : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | _, _ => 0

/-- Strict positivity of every Table 9 Q-Law weight on the Rhea–Dione leg. -/
lemma rheaDioneWeights_pos : ∀ j, 0 < rheaDioneWeights j := by
  intro j
  fin_cases j <;> norm_num [rheaDioneWeights]

/-- Strict positivity of the Q-Law error function at the Rhea–Dione departure state. -/
theorem rheaDione_qLawError_pos :
    0 < qLawError rheaDioneWeights rheaDioneTarget rheaDioneDeparture := by
  have hnn := qLawError_nonneg (fun j ↦ (rheaDioneWeights_pos j).le)
    rheaDioneTarget rheaDioneDeparture
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have ha := ((qLawError_eq_zero_iff rheaDioneWeights_pos _ _).mp hzero.symm).1
  norm_num [rheaDioneDeparture, rheaDioneTarget] at ha

/-- The Rhea–Dione benchmark state avoids the antipodal cut $\cos(\omega - \omega^*) = -1$. -/
lemma rheaDione_cos_ne_neg_one :
    Real.cos (rheaDioneDeparture.ω - rheaDioneTarget.ω) ≠ -1 := by
  simp [rheaDioneDeparture, rheaDioneTarget]

/-- Non-degeneracy of the projected gradient $\mathbf{R}^T \nabla Q \ne \mathbf{0}$ at the
Rhea–Dione benchmark state. -/
lemma rheaDione_sensitivity_grad_ne_zero :
    rheaDioneSensitivityᵀ *ᵥ qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture ≠ 0 := by
  intro hzero
  have hcomp := congrFun hzero 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, rheaDioneSensitivity, Matrix.of_apply,
    dotProduct, Fin.sum_univ_four, qLawGrad_zero, qLawGrad_one, qLawGrad_two, qLawGrad_three,
    rheaDioneWeights, rheaDioneDeparture, rheaDioneTarget, Pi.zero_apply] at hcomp
  norm_num at hcomp

/-- Non-vacuity witness: the optimal thrust law achieves strictly negative rate $\dot{Q} < 0$ for
the Table 9 Rhea–Dione weights, Table 4 thruster $T_{\max} = 36\,\mathrm{mN}$, spacecraft mass
$m = 1000\,\mathrm{kg}$, and `rheaDioneSensitivity`. -/
theorem rheaDione_qDot_optimal_neg :
    qDot (36 / 1000) 1000 rheaDioneSensitivity
      (qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)
      (optimalThrustDir (rheaDioneSensitivityᵀ *ᵥ
        qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)) < 0 :=
  qDot_optimalThrustDir_neg rheaDione_sensitivity_grad_ne_zero (by norm_num) (by norm_num)

/-- Non-vacuity optimality witness: on the Rhea–Dione benchmark state, `optimalThrustDir` minimizes
$\dot{Q}$ over all admissible directions $\|\mathbf{u}\|^2 \le 1$. -/
theorem rheaDione_qDot_optimal_le {u : Fin 3 → ℝ} (hu : dotProduct u u ≤ 1) :
    qDot (36 / 1000) 1000 rheaDioneSensitivity
      (qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)
      (optimalThrustDir (rheaDioneSensitivityᵀ *ᵥ
        qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)) ≤
    qDot (36 / 1000) 1000 rheaDioneSensitivity
      (qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture) u :=
  qDot_optimalThrustDir_le (by norm_num) (by norm_num) hu

/-- Non-vacuity strict uniqueness witness: on the Rhea–Dione benchmark state, every direction
$\mathbf{u} \ne \mathbf{u}^*$ with $\|\mathbf{u}\|^2 \le 1$ yields strictly larger $\dot{Q}$. -/
theorem rheaDione_qDot_optimal_lt {u : Fin 3 → ℝ} (hu : dotProduct u u ≤ 1)
    (hne : u ≠ optimalThrustDir (rheaDioneSensitivityᵀ *ᵥ
      qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)) :
    qDot (36 / 1000) 1000 rheaDioneSensitivity
      (qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)
      (optimalThrustDir (rheaDioneSensitivityᵀ *ᵥ
        qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture)) <
    qDot (36 / 1000) 1000 rheaDioneSensitivity
      (qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture) u :=
  qDot_optimalThrustDir_lt rheaDione_sensitivity_grad_ne_zero (by norm_num) (by norm_num) hu hne

/-- Non-vacuity trajectory witness: along the first-order Gauss trajectory starting at
`rheaDioneDeparture` under the optimal thrust acceleration, the time derivative of `qLawError` at
$t = 0$ exists and equals the strictly negative optimal rate $\dot{Q}(\mathbf{u}^*)$. -/
theorem rheaDione_hasDerivAt_qLawError :
    let gradQ := qLawGrad rheaDioneWeights rheaDioneTarget rheaDioneDeparture
    let uStar := optimalThrustDir (rheaDioneSensitivityᵀ *ᵥ gradQ)
    let fStar := optimalThrustAccel (36 / 1000) 1000 rheaDioneSensitivity gradQ
    let traj : ℝ → OrbitalElements := fun s ↦
      OrbitalElements.ofVec (rheaDioneDeparture.toVec + s • (rheaDioneSensitivity *ᵥ fStar))
    HasDerivAt (fun s ↦ qLawError rheaDioneWeights rheaDioneTarget (traj s))
      (qDot (36 / 1000) 1000 rheaDioneSensitivity gradQ uStar) 0 ∧
      qDot (36 / 1000) 1000 rheaDioneSensitivity gradQ uStar < 0 := by
  intro gradQ uStar fStar traj
  have hlin : HasDerivAt (fun s : ℝ ↦ (traj s).toVec) (rheaDioneSensitivity *ᵥ fStar) 0 := by
    have hfun : (fun s : ℝ ↦ (traj s).toVec) =
        fun s ↦ rheaDioneDeparture.toVec + s • (rheaDioneSensitivity *ᵥ fStar) := by
      funext s; simp [traj]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (rheaDioneSensitivity *ᵥ fStar)).const_add rheaDioneDeparture.toVec
  have htraj0 : traj 0 = rheaDioneDeparture := by simp [traj]
  have hcos : Real.cos ((traj 0).ω - rheaDioneTarget.ω) ≠ -1 := by
    simpa [htraj0] using rheaDione_cos_ne_neg_one
  have hcomp := hasDerivAt_qLawError_comp (w := rheaDioneWeights) (target := rheaDioneTarget)
    (Tmax := 36 / 1000) (m := 1000) (R := rheaDioneSensitivity) (u := uStar) hlin hcos
  rw [htraj0] at hcomp
  exact ⟨hcomp, rheaDione_qDot_optimal_neg⟩

/-- Non-vacuity witness for the scaled Laplace sphere of influence using the Rhea–Saturn system
parameters ($f = 4.5$, $d = 527.04 \times 10^3\,\mathrm{km}$,
$m_1 = 5.6832 \times 10^{26}\,\mathrm{kg}$, $m_2 = 23.066 \times 10^{20}\,\mathrm{kg}$). -/
theorem rhea_laplaceSOI_pos :
    0 < laplaceSOI 4.5 527040 (568.32 * 10 ^ 24) (23.066 * 10 ^ 20) :=
  laplaceSOI_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RheaDioneWitness

end Papers.arxiv_2603_07085
