module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Leading-Order Local Dissipative Vortex Binary Dynamics

This module formalizes the leading-order planar dynamics of dissipative point-vortex binaries in a
doubly periodic fluid domain (`arXiv:2604.23857v2`).

## Main declarations

- **Planar singular kernel and relative velocity rule**: `planarKernelF`,
  `conservativeBinaryRelVel`, and `dissipativeBinaryRelVel`, together with specializations for
  equal same-sign, equal dipole, and unequal opposite-sign binaries.
- **Equal same-sign conservative rotation and dissipative spiral**: `sameSignConsAngle`,
  `sameSignRadiusSq`, `sameSignRadius`, `sameSignAngle`, conservative and dissipative ODEs,
  `γ → 0⁺` limit `tendsto_sameSignAngle_zero_diss`, and late-time scalings
  `tendsto_sameSignRadius_div_sqrt` and `tendsto_mul_sameSignAngularVel`.
- **Equal opposite-sign dipole**: `conservativeBinaryRelVel_dipole`, `dipoleRadiusSq`,
  `dipoleRadius`, `dipoleAngle`, finite-time collapse `dipoleRadius_at_collapse`, and complex ODE.
- **Unequal opposite-sign binary and nonlinear chirp**: `unequalConsAngle`, `unequalCollapseTime`,
  `unequalInitFreq`, `unequalRadiusSq`, `unequalRadius`, `unequalAngle`, `unequalFreq`,
  equal-dipole and `γ → 0⁺` limits, blow-up formula `unequalFreq_eq_blowup`, and quadratic chirp
  ODE `hasDerivAt_unequalFreq_chirp`.

## Source correspondence

Formalizes Section 4 of `final_paper3.tex`:
`\label{eq:binary_diss_rule}` (`dissipativeBinaryRelVel`, `dissipativeBinaryRelVel_eq_sub`),
`\label{eq:samesign_spiral}` (`sameSignRadiusSq`, `sameSignAngle`, `hasDerivAt_sameSignComplex`),
`\label{eq:dipole_collapse}` (`dipoleRadiusSq`, `dipoleAngle`, `hasDerivAt_dipoleComplex`),
`\label{eq:unequal_pair_local}` (`dissipativeBinaryRelVel_unequal`, `hasDerivAt_unequalRadius`,
`hasDerivAt_unequalAngle`), `\label{eq:unequal_pair_theta}` (`unequalAngle`),
`\label{eq:chirp_explicit}` (`unequalFreq_eq_blowup`), and `\label{eq:chirp_law}`
(`hasDerivAt_unequalFreq_chirp`), together with the conservative specializations and asymptotic
scalings in that section.

## Formalization notes

None in this module; all statements match arXiv:2604.23857v2 under standard Lean axioms.
-/

namespace Papers.arxiv_2604_23857

public section

/-! ### Planar Singular Interaction Kernel and Relative Velocity Rule -/

/-- Leading-order singular planar vortex interaction kernel `F(w) = -i / (2π w)`. -/
noncomputable def planarKernelF (w : ℂ) : ℂ := -Complex.I / (2 * Real.pi * w)

/-- Definitional identity for `planarKernelF`. -/
theorem planarKernelF_def : planarKernelF = fun w ↦ -Complex.I / (2 * Real.pi * w) := by rfl
@[simp] theorem planarKernelF_apply (w : ℂ) :
    planarKernelF w = -Complex.I / (2 * Real.pi * w) := by rfl

/-- Oddness `F(-w) = -F(w)` of the planar singular interaction kernel. -/
theorem planarKernelF_neg (w : ℂ) : planarKernelF (-w) = -planarKernelF w := by
  simp only [planarKernelF_apply]; ring

/-- Conservative relative conjugate velocity `(Γ₁ + Γ₂) F(w)` for relative coordinate
`w = w₁ - w₂`. -/
noncomputable def conservativeBinaryRelVel (Γ₁ Γ₂ : ℝ) (w : ℂ) : ℂ :=
  ((Γ₁ + Γ₂ : ℝ) : ℂ) * planarKernelF w

/-- Definitional identity for `conservativeBinaryRelVel`. -/
theorem conservativeBinaryRelVel_def :
    conservativeBinaryRelVel = fun Γ₁ Γ₂ w ↦ ((Γ₁ + Γ₂ : ℝ) : ℂ) * planarKernelF w := by rfl
@[simp] theorem conservativeBinaryRelVel_apply (Γ₁ Γ₂ : ℝ) (w : ℂ) :
    conservativeBinaryRelVel Γ₁ Γ₂ w = ((Γ₁ + Γ₂ : ℝ) : ℂ) * planarKernelF w := by rfl

/-- Derivation of `conservativeBinaryRelVel` from individual vortex velocities
`Γ₂ F(w₁ - w₂)` and `Γ₁ F(w₂ - w₁)`. -/
theorem conservativeBinaryRelVel_eq_sub (Γ₁ Γ₂ : ℝ) (w : ℂ) :
    (Γ₂ : ℂ) * planarKernelF w - (Γ₁ : ℂ) * planarKernelF (-w) =
      conservativeBinaryRelVel Γ₁ Γ₂ w := by
  rw [planarKernelF_neg]; simp only [conservativeBinaryRelVel_apply, Complex.ofReal_add]; ring

/-- Dissipative relative conjugate velocity
`((Γ₁ + Γ₂) + i γ (κ₁ Γ₂ + κ₂ Γ₁)) F(w)` under the rotated-velocity rule
`d\overline{w}_j^{\mathrm{diss}}/dt = (1 + i γ κ_j) d\overline{w}_j/dt`. -/
noncomputable def dissipativeBinaryRelVel (Γ₁ Γ₂ κ₁ κ₂ γ : ℝ) (w : ℂ) : ℂ :=
  (((Γ₁ + Γ₂ : ℝ) : ℂ) + Complex.I * (γ : ℂ) * ((κ₁ * Γ₂ + κ₂ * Γ₁ : ℝ) : ℂ)) *
    planarKernelF w

/-- Definitional identity for `dissipativeBinaryRelVel`. -/
theorem dissipativeBinaryRelVel_def :
    dissipativeBinaryRelVel = fun Γ₁ Γ₂ κ₁ κ₂ γ w ↦
      (((Γ₁ + Γ₂ : ℝ) : ℂ) + Complex.I * ((γ : ℝ) : ℂ) * ((κ₁ * Γ₂ + κ₂ * Γ₁ : ℝ) : ℂ)) *
        planarKernelF w := by rfl
@[simp] theorem dissipativeBinaryRelVel_apply (Γ₁ Γ₂ κ₁ κ₂ γ : ℝ) (w : ℂ) :
    dissipativeBinaryRelVel Γ₁ Γ₂ κ₁ κ₂ γ w =
      (((Γ₁ + Γ₂ : ℝ) : ℂ) + Complex.I * (γ : ℂ) * ((κ₁ * Γ₂ + κ₂ * Γ₁ : ℝ) : ℂ)) *
        planarKernelF w := by rfl

/-- Derivation of `dissipativeBinaryRelVel` from the rotated individual conjugate velocities
`(1 + i γ κ₁) Γ₂ F(w)` and `(1 + i γ κ₂) Γ₁ F(-w)`. -/
theorem dissipativeBinaryRelVel_eq_sub (Γ₁ Γ₂ κ₁ κ₂ γ : ℝ) (w : ℂ) :
    (1 + Complex.I * (γ : ℂ) * (κ₁ : ℂ)) * ((Γ₂ : ℂ) * planarKernelF w) -
      (1 + Complex.I * (γ : ℂ) * (κ₂ : ℂ)) * ((Γ₁ : ℂ) * planarKernelF (-w)) =
      dissipativeBinaryRelVel Γ₁ Γ₂ κ₁ κ₂ γ w := by
  rw [planarKernelF_neg]
  simp only [dissipativeBinaryRelVel_apply, Complex.ofReal_add, Complex.ofReal_mul]; ring

/-- Setting `γ = 0` in `dissipativeBinaryRelVel` recovers `conservativeBinaryRelVel`. -/
theorem dissipativeBinaryRelVel_zero_diss (Γ₁ Γ₂ κ₁ κ₂ : ℝ) (w : ℂ) :
    dissipativeBinaryRelVel Γ₁ Γ₂ κ₁ κ₂ 0 w = conservativeBinaryRelVel Γ₁ Γ₂ w := by
  simp [dissipativeBinaryRelVel_apply, conservativeBinaryRelVel_apply]

/-- Specialization of `conservativeBinaryRelVel` to an equal same-sign pair `Γ₁ = Γ₂ = Γ`. -/
theorem conservativeBinaryRelVel_sameSign (Γ : ℝ) (w : ℂ) :
    conservativeBinaryRelVel Γ Γ w = -Complex.I * (Γ : ℂ) / (Real.pi * w) := by
  simp only [conservativeBinaryRelVel_apply, planarKernelF_apply, Complex.ofReal_add]; ring

/-- Specialization of `dissipativeBinaryRelVel` to an equal same-sign pair
`Γ₁ = Γ₂ = Γ`, `κ₁ = κ₂ = 1`. -/
theorem dissipativeBinaryRelVel_sameSign (Γ γ : ℝ) (w : ℂ) :
    dissipativeBinaryRelVel Γ Γ 1 1 γ w =
      (1 + Complex.I * (γ : ℂ)) * (-Complex.I * (Γ : ℂ) / (Real.pi * w)) := by
  simp only [dissipativeBinaryRelVel_apply, planarKernelF_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one]; ring

/-- Vanishing of `conservativeBinaryRelVel` for an equal opposite-sign dipole (`Γ₁ = Γ`,
`Γ₂ = -Γ`). -/
theorem conservativeBinaryRelVel_dipole (Γ : ℝ) (w : ℂ) :
    conservativeBinaryRelVel Γ (-Γ) w = 0 := by simp [conservativeBinaryRelVel_apply]

/-- Specialization of `dissipativeBinaryRelVel` to an equal opposite-sign dipole
`Γ₁ = Γ`, `Γ₂ = -Γ`, `κ₁ = 1`, `κ₂ = -1`. -/
theorem dissipativeBinaryRelVel_dipole (Γ γ : ℝ) (w : ℂ) :
    dissipativeBinaryRelVel Γ (-Γ) 1 (-1) γ w = -(Γ : ℂ) * (γ : ℂ) / (Real.pi * w) := by
  simp only [dissipativeBinaryRelVel_apply, planarKernelF_apply, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  rw [show (((Γ : ℂ) + -(Γ : ℂ)) + Complex.I * (γ : ℂ) * (1 * -(Γ : ℂ) + -1 * (Γ : ℂ))) *
      (-Complex.I / (2 * (Real.pi : ℂ) * w)) =
      Complex.I ^ 2 * ((Γ : ℂ) * (γ : ℂ) / ((Real.pi : ℂ) * w)) by ring, Complex.I_sq]; ring

/-- Specialization of `conservativeBinaryRelVel` to an unequal opposite-sign pair
`Γ₁ = Γa`, `Γ₂ = -Γb`. -/
theorem conservativeBinaryRelVel_unequal (Γa Γb : ℝ) (w : ℂ) :
    conservativeBinaryRelVel Γa (-Γb) w =
      -Complex.I * ((Γa : ℂ) - (Γb : ℂ)) / (2 * Real.pi * w) := by
  simp only [conservativeBinaryRelVel_apply, planarKernelF_apply, Complex.ofReal_add,
    Complex.ofReal_neg]; ring

/-- Specialization of `dissipativeBinaryRelVel` to an unequal opposite-sign pair
`Γ₁ = Γa`, `Γ₂ = -Γb`, `κ₁ = 1`, `κ₂ = -1`. -/
theorem dissipativeBinaryRelVel_unequal (Γa Γb γ : ℝ) (w : ℂ) :
    dissipativeBinaryRelVel Γa (-Γb) 1 (-1) γ w =
      (-(γ : ℂ) * ((Γa : ℂ) + (Γb : ℂ)) - Complex.I * ((Γa : ℂ) - (Γb : ℂ))) /
        (2 * Real.pi * w) := by
  simp only [dissipativeBinaryRelVel_apply, planarKernelF_apply, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  rw [show (((Γa : ℂ) + -(Γb : ℂ)) +
        Complex.I * (γ : ℂ) * (1 * -(Γb : ℂ) + -1 * (Γa : ℂ))) *
      (-Complex.I / (2 * (Real.pi : ℂ) * w)) =
      (Complex.I ^ 2 * (γ : ℂ) * ((Γa : ℂ) + (Γb : ℂ)) - Complex.I * ((Γa : ℂ) - (Γb : ℂ))) /
        (2 * (Real.pi : ℂ) * w) by ring, Complex.I_sq]; ring

/-! ### Private Calculus Helpers -/

private theorem hasDerivAt_linear (a c t : ℝ) : HasDerivAt (fun s ↦ a + c * s) c t := by
  simpa using ((hasDerivAt_id t).const_mul c).const_add a

private theorem hasDerivAt_sub_linear (a c t : ℝ) : HasDerivAt (fun s ↦ a - c * s) (-c) t := by
  simpa [sub_eq_add_neg] using (((hasDerivAt_id t).const_mul c).neg).const_add a

private theorem tendsto_inv_mul_log_one_add (c : ℝ) :
    Filter.Tendsto (fun γ : ℝ ↦ γ⁻¹ * Real.log (1 + c * γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hlog : HasDerivAt (fun γ : ℝ ↦ Real.log (1 + c * γ)) ((1 + c * 0)⁻¹ * c) 0 :=
    (Real.hasDerivAt_log (by simp)).comp 0 (hasDerivAt_linear 1 c 0)
  simpa using hlog.tendsto_slope_zero_right

private theorem hasDerivAt_star_polar {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ star ((r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))))
      (((r t : ℂ) * (r' : ℂ) - Complex.I * ((r t : ℂ) ^ 2) * (θ' : ℂ)) /
        ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) t := by
  have hrC : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t := hr.ofReal_comp
  have hθC : HasDerivAt (fun s ↦ Complex.I * (θ s : ℂ)) (Complex.I * (θ' : ℂ)) t :=
    hθ.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ))) t :=
    (Complex.hasDerivAt_exp (Complex.I * (θ t : ℂ))).comp t hθC
  have hw : HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      ((r' : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) +
        (r t : ℂ) * (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ)))) t :=
    hrC.mul hexp
  have hexp_mul : Complex.exp (Complex.I * (θ t : ℂ)) *
      Complex.exp (-Complex.I * (θ t : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  have hw_ne : (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hrt) (Complex.exp_ne_zero _)
  convert hw.star using 1
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj]
  rw [div_eq_iff hw_ne, show (r t : ℂ) * (r' : ℂ) - Complex.I * ((r t : ℂ) ^ 2) * (θ' : ℂ) =
    ((r t : ℂ) * (r' : ℂ) - Complex.I * ((r t : ℂ) ^ 2) * (θ' : ℂ)) *
      (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) by
    rw [hexp_mul, mul_one]]; ring

private theorem hasDerivAt_star_constRadius {θ : ℝ → ℝ} {θ' t r₀ : ℝ}
    (hθ : HasDerivAt θ θ' t) (hr₀ : r₀ ≠ 0) :
    HasDerivAt (fun s ↦ star ((r₀ : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))))
      (-Complex.I * ((r₀ : ℂ) ^ 2) * (θ' : ℂ) /
        ((r₀ : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) t := by
  convert hasDerivAt_star_polar (hasDerivAt_const t r₀) hθ hr₀ using 1; simp

/-! ### Equal Same-Sign Conservative Rotation and Logarithmic Spiral -/

/-- Conservative rigid-rotation angle `θ(t) = θ₀ + (Γ / (π r₀²)) t` for an equal same-sign
pair. -/
noncomputable def sameSignConsAngle (Γ r₀ θ₀ t : ℝ) : ℝ := θ₀ + Γ / (Real.pi * r₀ ^ 2) * t

/-- Definitional identity for `sameSignConsAngle`. -/
theorem sameSignConsAngle_def :
    sameSignConsAngle = fun Γ r₀ θ₀ t ↦ θ₀ + Γ / (Real.pi * r₀ ^ 2) * t := by rfl
@[simp] theorem sameSignConsAngle_apply (Γ r₀ θ₀ t : ℝ) :
    sameSignConsAngle Γ r₀ θ₀ t = θ₀ + Γ / (Real.pi * r₀ ^ 2) * t := by rfl

/-- Angular derivative `dθ/dt = Γ / (π r₀²)` for conservative equal same-sign rotation. -/
theorem hasDerivAt_sameSignConsAngle (Γ r₀ θ₀ t : ℝ) :
    HasDerivAt (sameSignConsAngle Γ r₀ θ₀) (Γ / (Real.pi * r₀ ^ 2)) t :=
  hasDerivAt_linear θ₀ (Γ / (Real.pi * r₀ ^ 2)) t

/-- Conservative complex ODE `d\overline{w}/dt = -i Γ / (π w(t))` for equal same-sign rigid
rotation `w(t) = r₀ e^{i θ(t)}`. -/
theorem hasDerivAt_sameSignConsComplex (Γ θ₀ t : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasDerivAt
      (fun s ↦ star ((r₀ : ℂ) * Complex.exp (Complex.I * sameSignConsAngle Γ r₀ θ₀ s)))
      (conservativeBinaryRelVel Γ Γ
        ((r₀ : ℂ) * Complex.exp (Complex.I * sameSignConsAngle Γ r₀ θ₀ t))) t := by
  convert hasDerivAt_star_constRadius (hasDerivAt_sameSignConsAngle Γ r₀ θ₀ t) hr₀ using 1
  rw [conservativeBinaryRelVel_sameSign]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hr₀, Complex.exp_ne_zero _,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Squared separation `r²(t) = r₀² + (2 Γ γ / π) t` for an equal same-sign pair. -/
noncomputable def sameSignRadiusSq (Γ γ r₀ t : ℝ) : ℝ := r₀ ^ 2 + 2 * Γ * γ / Real.pi * t

/-- Definitional identity for `sameSignRadiusSq`. -/
theorem sameSignRadiusSq_def :
    sameSignRadiusSq = fun Γ γ r₀ t ↦ r₀ ^ 2 + 2 * Γ * γ / Real.pi * t := by rfl
@[simp] theorem sameSignRadiusSq_apply (Γ γ r₀ t : ℝ) :
    sameSignRadiusSq Γ γ r₀ t = r₀ ^ 2 + 2 * Γ * γ / Real.pi * t := by rfl

/-- Separation `r(t) = √(r₀² + (2 Γ γ / π) t)` for an equal same-sign pair. -/
noncomputable def sameSignRadius (Γ γ r₀ t : ℝ) : ℝ := Real.sqrt (sameSignRadiusSq Γ γ r₀ t)

/-- Definitional identity for `sameSignRadius`. -/
theorem sameSignRadius_def :
    sameSignRadius = fun Γ γ r₀ t ↦ Real.sqrt (sameSignRadiusSq Γ γ r₀ t) := by rfl
@[simp] theorem sameSignRadius_apply (Γ γ r₀ t : ℝ) :
    sameSignRadius Γ γ r₀ t = Real.sqrt (sameSignRadiusSq Γ γ r₀ t) := by rfl

/-- Polar angle `θ(t) = θ₀ + (1 / (2γ)) log(1 + (2 Γ γ / (π r₀²)) t)` for an equal same-sign
pair. -/
noncomputable def sameSignAngle (Γ γ r₀ θ₀ t : ℝ) : ℝ :=
  θ₀ + (1 / (2 * γ)) * Real.log (1 + 2 * Γ * γ / (Real.pi * r₀ ^ 2) * t)

/-- Definitional identity for `sameSignAngle`. -/
theorem sameSignAngle_def :
    sameSignAngle = fun Γ γ r₀ θ₀ t ↦
      θ₀ + (1 / (2 * γ)) * Real.log (1 + 2 * Γ * γ / (Real.pi * r₀ ^ 2) * t) := by rfl
@[simp] theorem sameSignAngle_apply (Γ γ r₀ θ₀ t : ℝ) :
    sameSignAngle Γ γ r₀ θ₀ t =
      θ₀ + (1 / (2 * γ)) * Real.log (1 + 2 * Γ * γ / (Real.pi * r₀ ^ 2) * t) := by rfl

/-- Conservative zero-dissipation limit `γ → 0⁺` of `sameSignAngle`. -/
theorem tendsto_sameSignAngle_zero_diss (Γ θ₀ t : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    Filter.Tendsto (fun γ ↦ sameSignAngle Γ γ r₀ θ₀ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sameSignConsAngle Γ r₀ θ₀ t)) := by
  have h := ((tendsto_inv_mul_log_one_add (2 * Γ * t / (Real.pi * r₀ ^ 2))).const_mul
    (1 / 2)).const_add θ₀
  have hden : Real.pi * r₀ ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr₀)
  have hlim : θ₀ + 1 / 2 * (2 * Γ * t / (Real.pi * r₀ ^ 2)) = sameSignConsAngle Γ r₀ θ₀ t := by
    rw [sameSignConsAngle_apply,
      show 1 / 2 * (2 * Γ * t / (Real.pi * r₀ ^ 2)) = (2 * Γ * t) / (2 * (Real.pi * r₀ ^ 2)) by
        ring,
      show Γ / (Real.pi * r₀ ^ 2) * t = (Γ * t) / (Real.pi * r₀ ^ 2) by ring]
    congr 1; rw [div_eq_div_iff (mul_ne_zero two_ne_zero hden) hden]; ring
  rw [hlim] at h
  refine h.congr fun γ ↦ ?_
  rw [sameSignAngle_apply, show 1 + 2 * Γ * t / (Real.pi * r₀ ^ 2) * γ =
    1 + 2 * Γ * γ / (Real.pi * r₀ ^ 2) * t by ring]
  simp only [one_div, mul_inv_rev]; ring

/-- Positivity of `sameSignRadiusSq` for `0 ≤ t` when `0 < Γ`, `0 < γ`, and `0 < r₀`. -/
theorem sameSignRadiusSq_pos {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    0 < sameSignRadiusSq Γ γ r₀ t := by
  rw [sameSignRadiusSq_apply]; positivity

/-- Positivity of `sameSignRadius` for `0 ≤ t` when `0 < Γ`, `0 < γ`, and `0 < r₀`. -/
theorem sameSignRadius_pos {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    0 < sameSignRadius Γ γ r₀ t :=
  Real.sqrt_pos.mpr (sameSignRadiusSq_pos hΓ hγ hr₀ ht)

/-- Identity `(sameSignRadius Γ γ r₀ t) ^ 2 = sameSignRadiusSq Γ γ r₀ t` for `0 ≤ t`. -/
theorem sameSignRadius_sq {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    (sameSignRadius Γ γ r₀ t) ^ 2 = sameSignRadiusSq Γ γ r₀ t :=
  Real.sq_sqrt (sameSignRadiusSq_pos hΓ hγ hr₀ ht).le

/-- Late-time asymptotic scaling `r(t) / √(2 Γ γ t / π) → 1` as `t → ∞`. -/
theorem tendsto_sameSignRadius_div_sqrt {Γ γ : ℝ} (r₀ : ℝ) (hΓ : 0 < Γ) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ sameSignRadius Γ γ r₀ t / Real.sqrt (2 * Γ * γ / Real.pi * t))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ Real.sqrt (r₀ ^ 2 / (2 * Γ * γ / Real.pi) / t + 1)) Filter.atTop (nhds 1) := by
    have h0 := (Filter.Tendsto.const_div_atTop Filter.tendsto_id
      (r₀ ^ 2 / (2 * Γ * γ / Real.pi))).add_const (1 : ℝ)
    simpa using h0.sqrt
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  have hnonneg : 0 ≤ sameSignRadiusSq Γ γ r₀ t := by rw [sameSignRadiusSq_apply]; positivity
  rw [sameSignRadius_apply, ← Real.sqrt_div hnonneg, sameSignRadiusSq_apply]
  congr 1; field_simp [hΓ.ne', hγ.ne', Real.pi_ne_zero, ht.ne']

/-- Late-time inverse-time scaling `t (Γ / (π r(t)²)) → 1 / (2 γ)` as `t → ∞`. -/
theorem tendsto_mul_sameSignAngularVel {Γ γ r₀ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    Filter.Tendsto (fun t ↦ t * (Γ / (Real.pi * (sameSignRadius Γ γ r₀ t) ^ 2)))
      Filter.atTop (nhds (1 / (2 * γ))) := by
  have hden : Filter.Tendsto (fun t : ℝ ↦ Real.pi * (r₀ ^ 2 / t + 2 * Γ * γ / Real.pi))
      Filter.atTop (nhds (Real.pi * (0 + 2 * Γ * γ / Real.pi))) :=
    ((Filter.Tendsto.const_div_atTop Filter.tendsto_id (r₀ ^ 2)).add_const _).const_mul Real.pi
  have hne : Real.pi * (0 + 2 * Γ * γ / Real.pi) ≠ 0 := by
    rw [zero_add, mul_div_cancel₀ _ Real.pi_ne_zero]; positivity
  have hlim : Filter.Tendsto (fun t : ℝ ↦ Γ / (Real.pi * (r₀ ^ 2 / t + 2 * Γ * γ / Real.pi)))
      Filter.atTop (nhds (1 / (2 * γ))) := by
    convert tendsto_const_nhds.div hden hne using 2; field_simp [hΓ.ne', Real.pi_ne_zero]; ring
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  have hnonneg : 0 ≤ sameSignRadiusSq Γ γ r₀ t := by rw [sameSignRadiusSq_apply]; positivity
  rw [sameSignRadius_apply, Real.sq_sqrt hnonneg, sameSignRadiusSq_apply]
  field_simp [ht.ne', Real.pi_ne_zero]

/-- Radial derivative `dr/dt = Γ γ / (π r(t))` for the equal same-sign spiral. -/
theorem hasDerivAt_sameSignRadius {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (sameSignRadius Γ γ r₀)
      (Γ * γ / (Real.pi * sameSignRadius Γ γ r₀ t)) t := by
  have hsq : HasDerivAt (sameSignRadiusSq Γ γ r₀) (2 * Γ * γ / Real.pi) t :=
    hasDerivAt_linear (r₀ ^ 2) (2 * Γ * γ / Real.pi) t
  have hsqrt := (Real.hasDerivAt_sqrt (sameSignRadiusSq_pos hΓ hγ hr₀ ht).ne').comp t hsq
  have hr_ne : √(sameSignRadiusSq Γ γ r₀ t) ≠ 0 := (sameSignRadius_pos hΓ hγ hr₀ ht).ne'
  convert hsqrt using 1
  · ext s; simp [sameSignRadius_apply]
  · rw [sameSignRadius_apply]; field_simp [hr_ne, Real.pi_ne_zero]

/-- Angular derivative `dθ/dt = Γ / (π r(t)²)` for the equal same-sign spiral. -/
theorem hasDerivAt_sameSignAngle (θ₀ : ℝ) {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (sameSignAngle Γ γ r₀ θ₀)
      (Γ / (Real.pi * (sameSignRadius Γ γ r₀ t) ^ 2)) t := by
  let arg : ℝ → ℝ := fun s ↦ 1 + 2 * Γ * γ / (Real.pi * r₀ ^ 2) * s
  have harg_pos : 0 < arg t := by dsimp [arg]; positivity
  have hlog : HasDerivAt (fun s ↦ Real.log (arg s))
      ((arg t)⁻¹ * (2 * Γ * γ / (Real.pi * r₀ ^ 2))) t :=
    (Real.hasDerivAt_log harg_pos.ne').comp t
      (hasDerivAt_linear 1 (2 * Γ * γ / (Real.pi * r₀ ^ 2)) t)
  have hθ : HasDerivAt (sameSignAngle Γ γ r₀ θ₀)
      ((1 / (2 * γ)) * ((arg t)⁻¹ * (2 * Γ * γ / (Real.pi * r₀ ^ 2)))) t := by
    convert (hlog.const_mul (1 / (2 * γ))).const_add θ₀ using 1
    ext s; simp [sameSignAngle_apply, arg]
  rw [sameSignRadius_sq hΓ hγ hr₀ ht, sameSignRadiusSq_apply]
  have hsq_pos : 0 < r₀ ^ 2 + 2 * Γ * γ / Real.pi * t := by positivity
  convert hθ using 1; dsimp [arg]
  field_simp [hr₀.ne', hγ.ne', Real.pi_ne_zero, harg_pos.ne', hsq_pos.ne']

/-- Complex ODE `d\overline{w}/dt = (1 + i γ) (-i Γ / (π w(t)))` for the equal same-sign
logarithmic spiral `w(t) = r(t) e^{i θ(t)}`. -/
theorem hasDerivAt_sameSignComplex (θ₀ : ℝ) {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ star ((sameSignRadius Γ γ r₀ s : ℂ) *
        Complex.exp (Complex.I * sameSignAngle Γ γ r₀ θ₀ s)))
      ((1 + Complex.I * γ) *
        (-Complex.I * Γ / (Real.pi *
          ((sameSignRadius Γ γ r₀ t : ℂ) *
            Complex.exp (Complex.I * sameSignAngle Γ γ r₀ θ₀ t))))) t := by
  have hr_pos : 0 < sameSignRadius Γ γ r₀ t := sameSignRadius_pos hΓ hγ hr₀ ht
  have hrC_ne : (sameSignRadius Γ γ r₀ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hw_ne : (sameSignRadius Γ γ r₀ t : ℂ) *
      Complex.exp (Complex.I * sameSignAngle Γ γ r₀ θ₀ t) ≠ 0 :=
    mul_ne_zero hrC_ne (Complex.exp_ne_zero _)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  convert hasDerivAt_star_polar (hasDerivAt_sameSignRadius hΓ hγ hr₀ ht)
    (hasDerivAt_sameSignAngle θ₀ hΓ hγ hr₀ ht) hr_pos.ne' using 1
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp
  rw [show -(Complex.I * (1 + Complex.I * (γ : ℂ)) * (Γ : ℂ)) =
      -(Complex.I ^ 2) * (Γ : ℂ) * (γ : ℂ) - Complex.I * (Γ : ℂ) by ring, Complex.I_sq]; ring

/-! ### Equal Opposite-Sign Dipole Finite-Time Collapse -/

/-- Squared separation `r²(t) = r₀² - (2 Γ γ / π) t` for an equal opposite-sign dipole. -/
noncomputable def dipoleRadiusSq (Γ γ r₀ t : ℝ) : ℝ := r₀ ^ 2 - 2 * Γ * γ / Real.pi * t

/-- Definitional identity for `dipoleRadiusSq`. -/
theorem dipoleRadiusSq_def :
    dipoleRadiusSq = fun Γ γ r₀ t ↦ r₀ ^ 2 - 2 * Γ * γ / Real.pi * t := by rfl
@[simp] theorem dipoleRadiusSq_apply (Γ γ r₀ t : ℝ) :
    dipoleRadiusSq Γ γ r₀ t = r₀ ^ 2 - 2 * Γ * γ / Real.pi * t := by rfl

/-- Separation `r(t) = √(r₀² - (2 Γ γ / π) t)` for an equal opposite-sign dipole. -/
noncomputable def dipoleRadius (Γ γ r₀ t : ℝ) : ℝ := Real.sqrt (dipoleRadiusSq Γ γ r₀ t)

/-- Definitional identity for `dipoleRadius`. -/
theorem dipoleRadius_def :
    dipoleRadius = fun Γ γ r₀ t ↦ Real.sqrt (dipoleRadiusSq Γ γ r₀ t) := by rfl
@[simp] theorem dipoleRadius_apply (Γ γ r₀ t : ℝ) :
    dipoleRadius Γ γ r₀ t = Real.sqrt (dipoleRadiusSq Γ γ r₀ t) := by rfl

/-- Constant polar orientation `θ(t) = θ₀` for a dissipative equal dipole. -/
def dipoleAngle (θ₀ _t : ℝ) : ℝ := θ₀

/-- Definitional identity for `dipoleAngle`. -/
theorem dipoleAngle_def : dipoleAngle = fun θ₀ _t ↦ θ₀ := by rfl
@[simp] theorem dipoleAngle_apply (θ₀ t : ℝ) : dipoleAngle θ₀ t = θ₀ := by rfl

/-- Positivity of `dipoleRadiusSq` strictly prior to the collapse time `π r₀² / (2 Γ γ)`. -/
theorem dipoleRadiusSq_pos {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : t < Real.pi * r₀ ^ 2 / (2 * Γ * γ)) :
    0 < dipoleRadiusSq Γ γ r₀ t := by
  rw [dipoleRadiusSq_apply]
  have h1 : 2 * Γ * γ * t < Real.pi * r₀ ^ 2 := (lt_div_iff₀' (by positivity)).mp ht
  have h2 : 2 * Γ * γ / Real.pi * t < r₀ ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
  linarith

/-- Positivity of `dipoleRadius` strictly prior to the collapse time `π r₀² / (2 Γ γ)`. -/
theorem dipoleRadius_pos {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : t < Real.pi * r₀ ^ 2 / (2 * Γ * γ)) :
    0 < dipoleRadius Γ γ r₀ t :=
  Real.sqrt_pos.mpr (dipoleRadiusSq_pos hΓ hγ ht)

/-- Vanishing of `dipoleRadius` at the finite collapse time `t = π r₀² / (2 Γ γ)`. -/
theorem dipoleRadius_at_collapse {Γ γ r₀ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    dipoleRadius Γ γ r₀ (Real.pi * r₀ ^ 2 / (2 * Γ * γ)) = 0 := by
  rw [dipoleRadius_apply, dipoleRadiusSq_apply,
    show r₀ ^ 2 - 2 * Γ * γ / Real.pi * (Real.pi * r₀ ^ 2 / (2 * Γ * γ)) = 0 by
      field_simp [hΓ.ne', hγ.ne', Real.pi_ne_zero]; ring,
    Real.sqrt_zero]

/-- Radial derivative `dr/dt = -Γ γ / (π r(t))` for the collapsing equal dipole. -/
theorem hasDerivAt_dipoleRadius {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : t < Real.pi * r₀ ^ 2 / (2 * Γ * γ)) :
    HasDerivAt (dipoleRadius Γ γ r₀) (-Γ * γ / (Real.pi * dipoleRadius Γ γ r₀ t)) t := by
  have hsq := hasDerivAt_sub_linear (r₀ ^ 2) (2 * Γ * γ / Real.pi) t
  have hsqrt := (Real.hasDerivAt_sqrt (dipoleRadiusSq_pos hΓ hγ ht).ne').comp t hsq
  have hr_ne : √(dipoleRadiusSq Γ γ r₀ t) ≠ 0 := (dipoleRadius_pos hΓ hγ ht).ne'
  convert hsqrt using 1
  · ext s; simp [dipoleRadius_apply]
  · rw [dipoleRadius_apply]; field_simp [hr_ne, Real.pi_ne_zero]

/-- Zero angular derivative `dθ/dt = 0` for the dissipative equal dipole. -/
theorem hasDerivAt_dipoleAngle (θ₀ t : ℝ) : HasDerivAt (dipoleAngle θ₀) 0 t :=
  hasDerivAt_const t θ₀

/-- Complex ODE `d\overline{w}/dt = -Γ γ / (π w(t))` for the collapsing equal dipole
`w(t) = r(t) e^{i θ₀}`. -/
theorem hasDerivAt_dipoleComplex (θ₀ : ℝ) {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : t < Real.pi * r₀ ^ 2 / (2 * Γ * γ)) :
    HasDerivAt
      (fun s ↦ star ((dipoleRadius Γ γ r₀ s : ℂ) *
        Complex.exp (Complex.I * dipoleAngle θ₀ s)))
      (-Γ * γ / (Real.pi *
        ((dipoleRadius Γ γ r₀ t : ℂ) *
          Complex.exp (Complex.I * dipoleAngle θ₀ t)))) t := by
  have hr_pos : 0 < dipoleRadius Γ γ r₀ t := dipoleRadius_pos hΓ hγ ht
  convert hasDerivAt_star_polar (hasDerivAt_dipoleRadius hΓ hγ ht)
    (hasDerivAt_dipoleAngle θ₀ t) hr_pos.ne' using 1
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
  field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.exp_ne_zero _,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-! ### Unequal Opposite-Sign Binary and Finite-Time Nonlinear Chirp -/

/-- Conservative rigid-rotation angle `θ(t) = θ₀ + ((Γa - Γb) / (2π r₀²)) t` for an unequal
opposite-sign pair. -/
noncomputable def unequalConsAngle (Γa Γb r₀ θ₀ t : ℝ) : ℝ :=
  θ₀ + (Γa - Γb) / (2 * Real.pi * r₀ ^ 2) * t

/-- Definitional identity for `unequalConsAngle`. -/
theorem unequalConsAngle_def :
    unequalConsAngle = fun Γa Γb r₀ θ₀ t ↦ θ₀ + (Γa - Γb) / (2 * Real.pi * r₀ ^ 2) * t := by
  rfl
@[simp] theorem unequalConsAngle_apply (Γa Γb r₀ θ₀ t : ℝ) :
    unequalConsAngle Γa Γb r₀ θ₀ t = θ₀ + (Γa - Γb) / (2 * Real.pi * r₀ ^ 2) * t := by rfl

/-- Angular derivative `dθ/dt = (Γa - Γb) / (2π r₀²)` for conservative unequal-pair
rotation. -/
theorem hasDerivAt_unequalConsAngle (Γa Γb r₀ θ₀ t : ℝ) :
    HasDerivAt (unequalConsAngle Γa Γb r₀ θ₀) ((Γa - Γb) / (2 * Real.pi * r₀ ^ 2)) t :=
  hasDerivAt_linear θ₀ ((Γa - Γb) / (2 * Real.pi * r₀ ^ 2)) t

/-- Conservative complex ODE `d\overline{w}/dt = -i (Γa - Γb) / (2π w(t))` for unequal
opposite-sign rigid rotation `w(t) = r₀ e^{i θ(t)}`. -/
theorem hasDerivAt_unequalConsComplex (Γa Γb θ₀ t : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasDerivAt
      (fun s ↦ star ((r₀ : ℂ) * Complex.exp (Complex.I * unequalConsAngle Γa Γb r₀ θ₀ s)))
      (conservativeBinaryRelVel Γa (-Γb)
        ((r₀ : ℂ) * Complex.exp (Complex.I * unequalConsAngle Γa Γb r₀ θ₀ t))) t := by
  convert hasDerivAt_star_constRadius (hasDerivAt_unequalConsAngle Γa Γb r₀ θ₀ t) hr₀ using 1
  rw [conservativeBinaryRelVel_unequal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hr₀, Complex.exp_ne_zero _,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Collapse time `t_* = π r₀² / (γ (Γa + Γb))` for an unequal opposite-sign binary. -/
noncomputable def unequalCollapseTime (Γa Γb γ r₀ : ℝ) : ℝ :=
  Real.pi * r₀ ^ 2 / (γ * (Γa + Γb))

/-- Definitional identity for `unequalCollapseTime`. -/
theorem unequalCollapseTime_def :
    unequalCollapseTime = fun Γa Γb γ r₀ ↦ Real.pi * r₀ ^ 2 / (γ * (Γa + Γb)) := by rfl
@[simp] theorem unequalCollapseTime_apply (Γa Γb γ r₀ : ℝ) :
    unequalCollapseTime Γa Γb γ r₀ = Real.pi * r₀ ^ 2 / (γ * (Γa + Γb)) := by rfl

/-- Initial angular velocity `ω₀ = (Γa - Γb) / (2π r₀²)` for an unequal opposite-sign
binary. -/
noncomputable def unequalInitFreq (Γa Γb r₀ : ℝ) : ℝ := (Γa - Γb) / (2 * Real.pi * r₀ ^ 2)

/-- Definitional identity for `unequalInitFreq`. -/
theorem unequalInitFreq_def :
    unequalInitFreq = fun Γa Γb r₀ ↦ (Γa - Γb) / (2 * Real.pi * r₀ ^ 2) := by rfl
@[simp] theorem unequalInitFreq_apply (Γa Γb r₀ : ℝ) :
    unequalInitFreq Γa Γb r₀ = (Γa - Γb) / (2 * Real.pi * r₀ ^ 2) := by rfl

/-- Squared separation `r²(t) = r₀² - (γ (Γa + Γb) / π) t` for an unequal opposite-sign
binary. -/
noncomputable def unequalRadiusSq (Γa Γb γ r₀ t : ℝ) : ℝ :=
  r₀ ^ 2 - γ * (Γa + Γb) / Real.pi * t

/-- Definitional identity for `unequalRadiusSq`. -/
theorem unequalRadiusSq_def :
    unequalRadiusSq = fun Γa Γb γ r₀ t ↦ r₀ ^ 2 - γ * (Γa + Γb) / Real.pi * t := by rfl
@[simp] theorem unequalRadiusSq_apply (Γa Γb γ r₀ t : ℝ) :
    unequalRadiusSq Γa Γb γ r₀ t = r₀ ^ 2 - γ * (Γa + Γb) / Real.pi * t := by rfl

/-- Separation `r(t) = √(r₀² - (γ (Γa + Γb) / π) t)` for an unequal opposite-sign binary. -/
noncomputable def unequalRadius (Γa Γb γ r₀ t : ℝ) : ℝ :=
  Real.sqrt (unequalRadiusSq Γa Γb γ r₀ t)

/-- Definitional identity for `unequalRadius`. -/
theorem unequalRadius_def :
    unequalRadius = fun Γa Γb γ r₀ t ↦ Real.sqrt (unequalRadiusSq Γa Γb γ r₀ t) := by rfl
@[simp] theorem unequalRadius_apply (Γa Γb γ r₀ t : ℝ) :
    unequalRadius Γa Γb γ r₀ t = Real.sqrt (unequalRadiusSq Γa Γb γ r₀ t) := by rfl

/-- Polar angle
`θ(t) = θ₀ - ((Γa - Γb) / (2 γ (Γa + Γb))) log(1 - (γ (Γa + Γb) / (π r₀²)) t)`
for an unequal opposite-sign binary. -/
noncomputable def unequalAngle (Γa Γb γ r₀ θ₀ t : ℝ) : ℝ :=
  θ₀ - (Γa - Γb) / (2 * γ * (Γa + Γb)) *
    Real.log (1 - γ * (Γa + Γb) / (Real.pi * r₀ ^ 2) * t)

/-- Definitional identity for `unequalAngle`. -/
theorem unequalAngle_def :
    unequalAngle = fun Γa Γb γ r₀ θ₀ t ↦
      θ₀ - (Γa - Γb) / (2 * γ * (Γa + Γb)) *
        Real.log (1 - γ * (Γa + Γb) / (Real.pi * r₀ ^ 2) * t) := by rfl
@[simp] theorem unequalAngle_apply (Γa Γb γ r₀ θ₀ t : ℝ) :
    unequalAngle Γa Γb γ r₀ θ₀ t =
      θ₀ - (Γa - Γb) / (2 * γ * (Γa + Γb)) *
        Real.log (1 - γ * (Γa + Γb) / (Real.pi * r₀ ^ 2) * t) := by rfl

/-- Instantaneous orbital angular velocity `ω(t) = (Γa - Γb) / (2π r²(t))` for an unequal
opposite-sign binary. -/
noncomputable def unequalFreq (Γa Γb γ r₀ t : ℝ) : ℝ :=
  (Γa - Γb) / (2 * Real.pi * unequalRadiusSq Γa Γb γ r₀ t)

/-- Definitional identity for `unequalFreq`. -/
theorem unequalFreq_def :
    unequalFreq = fun Γa Γb γ r₀ t ↦
      (Γa - Γb) / (2 * Real.pi * unequalRadiusSq Γa Γb γ r₀ t) := by rfl
@[simp] theorem unequalFreq_apply (Γa Γb γ r₀ t : ℝ) :
    unequalFreq Γa Γb γ r₀ t =
      (Γa - Γb) / (2 * Real.pi * unequalRadiusSq Γa Γb γ r₀ t) := by rfl

/-- Positivity of `unequalRadiusSq` strictly prior to `t_* = π r₀² / (γ (Γa + Γb))`. -/
theorem unequalRadiusSq_pos {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    0 < unequalRadiusSq Γa Γb γ r₀ t := by
  rw [unequalRadiusSq_apply]; rw [unequalCollapseTime_apply] at ht
  have h1 : γ * (Γa + Γb) * t < Real.pi * r₀ ^ 2 := (lt_div_iff₀' (by positivity)).mp ht
  have h2 : γ * (Γa + Γb) / Real.pi * t < r₀ ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
  linarith

/-- Positivity of `unequalRadius` strictly prior to `t_* = π r₀² / (γ (Γa + Γb))`. -/
theorem unequalRadius_pos {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    0 < unequalRadius Γa Γb γ r₀ t :=
  Real.sqrt_pos.mpr (unequalRadiusSq_pos hΓa hΓb hγ ht)

/-- Identity `(unequalRadius Γa Γb γ r₀ t) ^ 2 = unequalRadiusSq Γa Γb γ r₀ t` prior to `t_*`. -/
theorem unequalRadius_sq {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    (unequalRadius Γa Γb γ r₀ t) ^ 2 = unequalRadiusSq Γa Γb γ r₀ t :=
  Real.sq_sqrt (unequalRadiusSq_pos hΓa hΓb hγ ht).le

/-- Vanishing of `unequalRadius` at the finite collapse time `t_* = π r₀² / (γ (Γa + Γb))`. -/
theorem unequalRadius_at_collapse {Γa Γb γ r₀ : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ) :
    unequalRadius Γa Γb γ r₀ (unequalCollapseTime Γa Γb γ r₀) = 0 := by
  rw [unequalRadius_apply, unequalRadiusSq_apply, unequalCollapseTime_apply,
    show r₀ ^ 2 - γ * (Γa + Γb) / Real.pi * (Real.pi * r₀ ^ 2 / (γ * (Γa + Γb))) = 0 by
      field_simp [hγ.ne', (add_pos hΓa hΓb).ne', Real.pi_ne_zero]; ring,
    Real.sqrt_zero]

/-- Equal-dipole limit `Γa = Γb = Γ` of `unequalRadiusSq`. -/
theorem unequalRadiusSq_eq_dipole (Γ γ r₀ t : ℝ) :
    unequalRadiusSq Γ Γ γ r₀ t = dipoleRadiusSq Γ γ r₀ t := by
  simp only [unequalRadiusSq_apply, dipoleRadiusSq_apply]; ring

/-- Equal-dipole limit `Γa = Γb = Γ` of `unequalAngle`. -/
theorem unequalAngle_eq_dipole (Γ γ r₀ θ₀ t : ℝ) :
    unequalAngle Γ Γ γ r₀ θ₀ t = dipoleAngle θ₀ t := by
  simp [unequalAngle_apply, dipoleAngle_apply]

/-- Conservative rigid-rotation limit `γ = 0` of `unequalRadiusSq`. -/
theorem unequalRadiusSq_zero_diss (Γa Γb r₀ t : ℝ) :
    unequalRadiusSq Γa Γb 0 r₀ t = r₀ ^ 2 := by
  simp [unequalRadiusSq_apply]

/-- Conservative zero-dissipation limit `γ → 0⁺` of `unequalAngle`. -/
theorem tendsto_unequalAngle_zero_diss (θ₀ t : ℝ) {Γa Γb r₀ : ℝ}
    (hSum : Γa + Γb ≠ 0) (hr₀ : r₀ ≠ 0) :
    Filter.Tendsto (fun γ ↦ unequalAngle Γa Γb γ r₀ θ₀ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (unequalConsAngle Γa Γb r₀ θ₀ t)) := by
  have h := ((tendsto_inv_mul_log_one_add (-((Γa + Γb) / (Real.pi * r₀ ^ 2) * t))).const_mul
    (-(Γa - Γb) / (2 * (Γa + Γb)))).const_add θ₀
  have hr₀_sq : Real.pi * r₀ ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr₀)
  have hden₁ : 2 * (Γa + Γb) * (Real.pi * r₀ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hSum) hr₀_sq
  have hden₂ : 2 * Real.pi * r₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 hr₀)
  have hlim : θ₀ + -(Γa - Γb) / (2 * (Γa + Γb)) * (-((Γa + Γb) / (Real.pi * r₀ ^ 2) * t)) =
      unequalConsAngle Γa Γb r₀ θ₀ t := by
    rw [unequalConsAngle_apply,
      show -((Γa + Γb) / (Real.pi * r₀ ^ 2) * t) = (-((Γa + Γb) * t)) / (Real.pi * r₀ ^ 2) by
        ring,
      div_mul_div_comm, div_mul_eq_mul_div]
    congr 1; rw [div_eq_div_iff hden₁ hden₂]; ring
  rw [hlim] at h
  refine h.congr fun γ ↦ ?_
  rw [unequalAngle_apply, show 1 + -((Γa + Γb) / (Real.pi * r₀ ^ 2) * t) * γ =
    1 - γ * (Γa + Γb) / (Real.pi * r₀ ^ 2) * t by ring]
  simp only [sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev]; ring

/-- Radial derivative `dr/dt = -γ (Γa + Γb) / (2π r(t))` for an unequal opposite-sign
binary. -/
theorem hasDerivAt_unequalRadius {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    HasDerivAt (unequalRadius Γa Γb γ r₀)
      (-γ * (Γa + Γb) / (2 * Real.pi * unequalRadius Γa Γb γ r₀ t)) t := by
  have hsq := hasDerivAt_sub_linear (r₀ ^ 2) (γ * (Γa + Γb) / Real.pi) t
  have hsqrt := (Real.hasDerivAt_sqrt (unequalRadiusSq_pos hΓa hΓb hγ ht).ne').comp t hsq
  have hr_ne : √(unequalRadiusSq Γa Γb γ r₀ t) ≠ 0 :=
    (unequalRadius_pos hΓa hΓb hγ ht).ne'
  convert hsqrt using 1
  · ext s; simp [unequalRadius_apply]
  · rw [unequalRadius_apply]; field_simp [hr_ne, Real.pi_ne_zero]

/-- Angular derivative `dθ/dt = ω(t) = (Γa - Γb) / (2π r²(t))` for an unequal opposite-sign
binary. -/
theorem hasDerivAt_unequalAngle (θ₀ : ℝ) {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    HasDerivAt (unequalAngle Γa Γb γ r₀ θ₀) (unequalFreq Γa Γb γ r₀ t) t := by
  let arg : ℝ → ℝ := fun s ↦ 1 - γ * (Γa + Γb) / (Real.pi * r₀ ^ 2) * s
  have hsq_pos : 0 < unequalRadiusSq Γa Γb γ r₀ t := unequalRadiusSq_pos hΓa hΓb hγ ht
  have harg_pos : 0 < arg t := by
    rw [show arg t = (Real.pi * unequalRadiusSq Γa Γb γ r₀ t) / (Real.pi * r₀ ^ 2) by
      dsimp [arg]; rw [unequalRadiusSq_apply]; field_simp [hr₀.ne', Real.pi_ne_zero]]
    exact div_pos (mul_pos Real.pi_pos hsq_pos) (by positivity)
  have hlog : HasDerivAt (fun s ↦ Real.log (arg s))
      ((arg t)⁻¹ * (-(γ * (Γa + Γb) / (Real.pi * r₀ ^ 2)))) t :=
    (Real.hasDerivAt_log harg_pos.ne').comp t
      (hasDerivAt_sub_linear 1 (γ * (Γa + Γb) / (Real.pi * r₀ ^ 2)) t)
  have hθ : HasDerivAt (unequalAngle Γa Γb γ r₀ θ₀)
      (-((Γa - Γb) / (2 * γ * (Γa + Γb)) *
        ((arg t)⁻¹ * (-(γ * (Γa + Γb) / (Real.pi * r₀ ^ 2)))))) t := by
    convert ((hlog.const_mul ((Γa - Γb) / (2 * γ * (Γa + Γb)))).neg).const_add θ₀ using 1
    ext s; simp [unequalAngle_apply, arg, sub_eq_add_neg]
  convert hθ using 1
  rw [unequalFreq_apply, unequalRadiusSq_apply] at *; dsimp [arg]
  field_simp [hr₀.ne', hγ.ne', (add_pos hΓa hΓb).ne', Real.pi_ne_zero, hsq_pos.ne', harg_pos.ne']

/-- Complex ODE `d\overline{w}/dt = (-γ (Γa + Γb) - i (Γa - Γb)) / (2π w(t))` for an unequal
opposite-sign binary `w(t) = r(t) e^{i θ(t)}`. -/
theorem hasDerivAt_unequalComplex (θ₀ : ℝ) {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    HasDerivAt
      (fun s ↦ star ((unequalRadius Γa Γb γ r₀ s : ℂ) *
        Complex.exp (Complex.I * unequalAngle Γa Γb γ r₀ θ₀ s)))
      ((-(γ : ℂ) * ((Γa : ℂ) + (Γb : ℂ)) - Complex.I * ((Γa : ℂ) - (Γb : ℂ))) /
        (2 * Real.pi *
          ((unequalRadius Γa Γb γ r₀ t : ℂ) *
            Complex.exp (Complex.I * unequalAngle Γa Γb γ r₀ θ₀ t)))) t := by
  have hr_pos : 0 < unequalRadius Γa Γb γ r₀ t := unequalRadius_pos hΓa hΓb hγ ht
  have hrC_ne : (unequalRadius Γa Γb γ r₀ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hw_ne : (unequalRadius Γa Γb γ r₀ t : ℂ) *
      Complex.exp (Complex.I * unequalAngle Γa Γb γ r₀ θ₀ t) ≠ 0 :=
    mul_ne_zero hrC_ne (Complex.exp_ne_zero _)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqC_ne : (unequalRadiusSq Γa Γb γ r₀ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (unequalRadiusSq_pos hΓa hΓb hγ ht).ne'
  convert hasDerivAt_star_polar (hasDerivAt_unequalRadius hΓa hΓb hγ ht)
    (hasDerivAt_unequalAngle θ₀ hΓa hΓb hγ hr₀ ht) hr_pos.ne' using 1
  rw [unequalFreq_apply]
  have hsqC : (unequalRadius Γa Γb γ r₀ t : ℂ) ^ 2 = (unequalRadiusSq Γa Γb γ r₀ t : ℂ) := by
    exact_mod_cast unequalRadius_sq hΓa hΓb hγ ht
  rw [hsqC]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  field_simp

/-- Explicit finite-time frequency blow-up formula `ω(t) = ω₀ / (1 - t / t_*)`. -/
theorem unequalFreq_eq_blowup {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    unequalFreq Γa Γb γ r₀ t =
      unequalInitFreq Γa Γb r₀ / (1 - t / unequalCollapseTime Γa Γb γ r₀) := by
  have hsq_ne := (unequalRadiusSq_pos hΓa hΓb hγ ht).ne'
  have htStar_pos : 0 < unequalCollapseTime Γa Γb γ r₀ := by
    rw [unequalCollapseTime_apply]; positivity
  have hden_ne : 1 - t / unequalCollapseTime Γa Γb γ r₀ ≠ 0 := by
    have hlt : t / unequalCollapseTime Γa Γb γ r₀ < 1 := (div_lt_one htStar_pos).mpr ht; linarith
  rw [unequalFreq_apply, unequalInitFreq_apply, unequalRadiusSq_apply,
    unequalCollapseTime_apply] at *
  field_simp [hsq_ne, hden_ne, hr₀.ne', hγ.ne', (add_pos hΓa hΓb).ne', Real.pi_ne_zero]

/-- Closed quadratic chirp differential equation `dω/dt = (2 γ (Γa + Γb) / (Γa - Γb)) ω(t)²`
for an unequal opposite-sign binary (`Γa ≠ Γb`) prior to collapse. -/
theorem hasDerivAt_unequalFreq_chirp {Γa Γb γ r₀ t : ℝ}
    (hΓa : 0 < Γa) (hΓb : 0 < Γb) (hγ : 0 < γ) (hΔ : Γa ≠ Γb)
    (ht : t < unequalCollapseTime Γa Γb γ r₀) :
    HasDerivAt (unequalFreq Γa Γb γ r₀)
      ((2 * γ * (Γa + Γb) / (Γa - Γb)) * (unequalFreq Γa Γb γ r₀ t) ^ 2) t := by
  have hsq_deriv : HasDerivAt (unequalRadiusSq Γa Γb γ r₀) (-(γ * (Γa + Γb) / Real.pi)) t :=
    hasDerivAt_sub_linear (r₀ ^ 2) (γ * (Γa + Γb) / Real.pi) t
  have hsq_ne := (unequalRadiusSq_pos hΓa hΓb hγ ht).ne'
  have hden_ne : 2 * Real.pi * unequalRadiusSq Γa Γb γ r₀ t ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hsq_ne
  have hinv_deriv := (hsq_deriv.const_mul (2 * Real.pi)).inv hden_ne
  have hω_deriv : HasDerivAt (unequalFreq Γa Γb γ r₀)
      ((Γa - Γb) * (-(2 * Real.pi * (-(γ * (Γa + Γb) / Real.pi))) /
        (2 * Real.pi * unequalRadiusSq Γa Γb γ r₀ t) ^ 2)) t := by
    convert hinv_deriv.const_mul (Γa - Γb) using 1
    ext s; dsimp; rw [unequalFreq_apply, div_eq_mul_inv]
  convert hω_deriv using 1
  rw [unequalFreq_apply]
  field_simp [sub_ne_zero.mpr hΔ, Real.pi_ne_zero, hsq_ne]

end

end Papers.arxiv_2604_23857
