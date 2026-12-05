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

public import Papers.arxiv_2604_23857.TorusKernelExpansion
public import Papers.arxiv_2604_23857.LocalDissipativeBinary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Torus Geometric Corrections to Dissipative Binary Dynamics

This module formalizes Section 5 of Aswathy K. R. and Rickmoy Samanta,
*Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections*
(`arXiv:2604.23857v2`).

## Main declarations

- **Torus-corrected dissipative relative velocity**: `torusDissipativeRelVel`,
  `torusDissipativeRelVel_eq_combined`, `torusDissipativeRelVel_zero_geom`,
  `torusDissipativeRelVel_zero_diss`, `torusDissipativeRelVel_sameSign`, and
  `torusDissipativeRelVel_dipole`.
- **Polar kernel decomposition**: `torusPolarX`, `torusPolarY`, and `exp_I_mul_torusLocalF`
  establishing $e^{i\theta} F_{\mathrm{loc}}(r e^{i\theta}) = i X - Y$.
- **Equal same-sign torus-corrected polar ODEs**: `sameSignTorusRDot`, `sameSignTorusThetaDot`,
  `sameSignTorusSqRDot`, `hasDerivAt_sameSignTorus_iff_polar`, `hasDerivAt_sameSignTorus_sq`,
  and planar recovery at $a = b = 0$.
- **Equal dipole torus-corrected polar ODEs**: `dipoleTorusRDot`, `dipoleTorusThetaDot`,
  `dipoleTorusSqRDot`, `hasDerivAt_dipoleTorus_iff_polar`, `hasDerivAt_dipoleTorus_sq`,
  symmetry-direction invariance `dipoleTorusThetaDot_eq_zero_of_sin_two_eq_zero`, and planar
  recovery at $a = b = 0$.
- **Intended-domain witness**: `dipoleTorusThetaDot_pos_of_exp_neg_six_lt` and
  `exp_neg_pi_torus_witness` instantiating $a(e^{-\pi}) < 0$, $b(e^{-\pi}) > 0$, and nontrivial
  dipole angular drift at $\theta = \pi / 4$.

## Source correspondence

- Section 5: polar decomposition `\label{newv}`, `\label{eq:XYdef}`
  (`torusPolarX`, `torusPolarY`, `exp_I_mul_torusLocalF`), equal same-sign polar ODEs
  `\label{eq:samesign_rdot}`, `\label{eq:samesign_Rdot}`
  (`sameSignTorusRDot`, `sameSignTorusThetaDot`, `sameSignTorusSqRDot`,
  `hasDerivAt_sameSignTorus_iff_polar`, `hasDerivAt_sameSignTorus_sq`), and equal dipole polar
  ODEs `\label{eq:dipole_rdot}`, `\label{eq:dipole_Rdot}`
  (`dipoleTorusRDot`, `dipoleTorusThetaDot`, `dipoleTorusSqRDot`,
  `hasDerivAt_dipoleTorus_iff_polar`, `hasDerivAt_dipoleTorus_sq`).

## Formalization notes

None in this module; all statements match `arXiv:2604.23857v2` under standard Lean axioms.
-/

namespace Papers.arxiv_2604_23857

public section

/-! ### Torus-Corrected Dissipative Relative Velocity -/

/-- Dissipative relative conjugate velocity
`(1 + i γ κ₁) Γ₂ F_loc(w) - (1 + i γ κ₂) Γ₁ F_loc(-w)` for the leading torus-corrected local
kernel `F_loc(w) = -i / (2π w) + i a w + i b \overline{w}`. -/
noncomputable def torusDissipativeRelVel (Γ₁ Γ₂ κ₁ κ₂ γ a b : ℝ) (w : ℂ) : ℂ :=
  (1 + Complex.I * (γ : ℂ) * (κ₁ : ℂ)) * (Γ₂ : ℂ) * torusLocalF a b w -
    (1 + Complex.I * (γ : ℂ) * (κ₂ : ℂ)) * (Γ₁ : ℂ) * torusLocalF a b (-w)

/-- Definitional identity for `torusDissipativeRelVel`. -/
theorem torusDissipativeRelVel_def :
    torusDissipativeRelVel = fun (Γ₁ Γ₂ κ₁ κ₂ γ a b : ℝ) (w : ℂ) ↦
      (1 + Complex.I * (γ : ℂ) * (κ₁ : ℂ)) * (Γ₂ : ℂ) * torusLocalF a b w -
        (1 + Complex.I * (γ : ℂ) * (κ₂ : ℂ)) * (Γ₁ : ℂ) * torusLocalF a b (-w) := by rfl

/-- Evaluation lemma for `torusDissipativeRelVel`. -/
@[simp]
theorem torusDissipativeRelVel_apply (Γ₁ Γ₂ κ₁ κ₂ γ a b : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ₁ Γ₂ κ₁ κ₂ γ a b w =
      (1 + Complex.I * (γ : ℂ) * (κ₁ : ℂ)) * (Γ₂ : ℂ) * torusLocalF a b w -
        (1 + Complex.I * (γ : ℂ) * (κ₂ : ℂ)) * (Γ₁ : ℂ) * torusLocalF a b (-w) := by rfl

/-- Combined form `((Γ₁ + Γ₂) + i γ (κ₁ Γ₂ + κ₂ Γ₁)) F_loc(w)` via oddness of `F_loc`. -/
theorem torusDissipativeRelVel_eq_combined (Γ₁ Γ₂ κ₁ κ₂ γ a b : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ₁ Γ₂ κ₁ κ₂ γ a b w =
      (((Γ₁ + Γ₂ : ℝ) : ℂ) + Complex.I * (γ : ℂ) * ((κ₁ * Γ₂ + κ₂ * Γ₁ : ℝ) : ℂ)) *
        torusLocalF a b w := by
  rw [torusDissipativeRelVel_apply, torusLocalF_neg]
  push_cast
  ring

/-- Vanishing of the geometric corrections `a = 0, b = 0` recovers `dissipativeBinaryRelVel`. -/
theorem torusDissipativeRelVel_zero_geom (Γ₁ Γ₂ κ₁ κ₂ γ : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ₁ Γ₂ κ₁ κ₂ γ 0 0 w = dissipativeBinaryRelVel Γ₁ Γ₂ κ₁ κ₂ γ w := by
  rw [torusDissipativeRelVel_eq_combined, dissipativeBinaryRelVel_apply, torusLocalF_apply,
    planarKernelF_apply]
  simp

/-- Setting `γ = 0` in `torusDissipativeRelVel` gives the conservative torus-corrected
velocity. -/
theorem torusDissipativeRelVel_zero_diss (Γ₁ Γ₂ κ₁ κ₂ a b : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ₁ Γ₂ κ₁ κ₂ 0 a b w = ((Γ₁ + Γ₂ : ℝ) : ℂ) * torusLocalF a b w := by
  rw [torusDissipativeRelVel_eq_combined]
  simp

/-- Specialization of `torusDissipativeRelVel` to an equal same-sign pair
`Γ₁ = Γ₂ = Γ`, `κ₁ = κ₂ = 1`: `d\overline{w}/dt = 2 Γ (1 + i γ) F_loc(w)`. -/
theorem torusDissipativeRelVel_sameSign (Γ γ a b : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ Γ 1 1 γ a b w =
      2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) * torusLocalF a b w := by
  rw [torusDissipativeRelVel_eq_combined]
  push_cast
  ring

/-- Specialization of `torusDissipativeRelVel` to an equal opposite-sign dipole
`Γ₁ = Γ`, `Γ₂ = -Γ`, `κ₁ = 1`, `κ₂ = -1`: `d\overline{w}/dt = -2 i γ Γ F_loc(w)`. -/
theorem torusDissipativeRelVel_dipole (Γ γ a b : ℝ) (w : ℂ) :
    torusDissipativeRelVel Γ (-Γ) 1 (-1) γ a b w =
      -2 * Complex.I * (γ : ℂ) * (Γ : ℂ) * torusLocalF a b w := by
  rw [torusDissipativeRelVel_eq_combined]
  push_cast
  ring

/-! ### Polar Decomposition of the Local Torus Kernel -/

/-- Real polar quadrature `X = -1 / (2π r) + b r + a r cos(2θ)` in
`e^{iθ} F_loc(r e^{iθ}) = i X - Y`. -/
noncomputable def torusPolarX (a b r θ : ℝ) : ℝ :=
  -1 / (2 * Real.pi * r) + b * r + a * r * Real.cos (2 * θ)

/-- Definitional identity for `torusPolarX`. -/
theorem torusPolarX_def :
    torusPolarX = fun a b r θ ↦ -1 / (2 * Real.pi * r) + b * r + a * r * Real.cos (2 * θ) := by
  rfl

/-- Evaluation lemma for `torusPolarX`. -/
@[simp]
theorem torusPolarX_apply (a b r θ : ℝ) :
    torusPolarX a b r θ = -1 / (2 * Real.pi * r) + b * r + a * r * Real.cos (2 * θ) := by rfl

/-- Real polar quadrature `Y = a r sin(2θ)` in `e^{iθ} F_loc(r e^{iθ}) = i X - Y`. -/
noncomputable def torusPolarY (a r θ : ℝ) : ℝ :=
  a * r * Real.sin (2 * θ)

/-- Definitional identity for `torusPolarY`. -/
theorem torusPolarY_def : torusPolarY = fun a r θ ↦ a * r * Real.sin (2 * θ) := by rfl

/-- Evaluation lemma for `torusPolarY`. -/
@[simp]
theorem torusPolarY_apply (a r θ : ℝ) : torusPolarY a r θ = a * r * Real.sin (2 * θ) := by rfl

/-- Planar value `X = -1 / (2π r)` when `a = 0, b = 0`. -/
theorem torusPolarX_zero_geom (r θ : ℝ) : torusPolarX 0 0 r θ = -1 / (2 * Real.pi * r) := by
  simp [torusPolarX_apply]

/-- Planar vanishing `Y = 0` when `a = 0`. -/
theorem torusPolarY_zero_geom (r θ : ℝ) : torusPolarY 0 r θ = 0 := by
  simp [torusPolarY_apply]

/-- Polar identity `e^{iθ} F_loc(r e^{iθ}) = i X - Y` for `r ≠ 0`. -/
theorem exp_I_mul_torusLocalF (a b θ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Complex.exp (Complex.I * (θ : ℂ)) *
        torusLocalF a b ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.I * (torusPolarX a b r θ : ℂ) - (torusPolarY a r θ : ℂ) := by
  have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hstar : star ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp [← Complex.exp_conj]
  have hexp_sq : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) =
      ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  have hexp_inv : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [torusLocalF_apply, torusPolarX_apply, torusPolarY_apply, hstar]
  calc
    Complex.exp (Complex.I * (θ : ℂ)) *
        (-Complex.I / (2 * (Real.pi : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) +
          Complex.I * (a : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          Complex.I * (b : ℂ) * ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))))
      = -Complex.I / (2 * (Real.pi : ℂ) * (r : ℂ)) +
          Complex.I * (a : ℂ) * (r : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) +
          Complex.I * (b : ℂ) * (r : ℂ) *
            (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) := by
        field_simp [hexp_ne, hrC, hpiC]
    _ = Complex.I * (torusPolarX a b r θ : ℂ) - (torusPolarY a r θ : ℂ) := by
        rw [torusPolarX_apply, torusPolarY_apply, hexp_sq, hexp_inv]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        linear_combination (a : ℂ) * (r : ℂ) * (Real.sin (2 * θ) : ℂ) * hI2

/-! ### Private Polar Complex-Derivative Equivalence -/

private theorem hasDerivAt_star_polar_iff {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) (V : ℂ) :
    HasDerivAt (fun s ↦ star ((r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))) V t ↔
      r' = (Complex.exp (Complex.I * (θ t : ℂ)) * V).re ∧
        θ' = -(Complex.exp (Complex.I * (θ t : ℂ)) * V).im / r t := by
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
  have hw_star : HasDerivAt
      (fun s ↦ star ((r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))))
      (((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)) *
        Complex.exp (-Complex.I * (θ t : ℂ))) t := by
    convert hw.star using 1
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_conj]
    ring
  have hexp_mul : Complex.exp (Complex.I * (θ t : ℂ)) *
      Complex.exp (-Complex.I * (θ t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · intro hV
    have heq := hw_star.unique hV
    have hmul : (r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ) =
        Complex.exp (Complex.I * (θ t : ℂ)) * V := by
      calc
        (r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)
          = ((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)) *
              (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) := by
            rw [hexp_mul, mul_one]
        _ = (((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)) *
              Complex.exp (-Complex.I * (θ t : ℂ))) *
              Complex.exp (Complex.I * (θ t : ℂ)) := by ring
        _ = V * Complex.exp (Complex.I * (θ t : ℂ)) := by rw [heq]
        _ = Complex.exp (Complex.I * (θ t : ℂ)) * V := mul_comm _ _
    have hre_lhs : ((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)).re = r' := by simp
    have him_lhs : ((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)).im = -(r t * θ') := by simp
    have hre := hre_lhs.symm.trans (congrArg Complex.re hmul)
    have him := him_lhs.symm.trans (congrArg Complex.im hmul)
    refine ⟨hre, ?_⟩
    rw [← him]
    field_simp [hrt]
  · rintro ⟨hr'_eq, hθ'_eq⟩
    have hmul : (r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ) =
        Complex.exp (Complex.I * (θ t : ℂ)) * V := by
      apply Complex.ext
      · simpa using hr'_eq
      · have him_lhs : ((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)).im = -(r t * θ') := by simp
        rw [him_lhs, hθ'_eq]
        field_simp [hrt]
    have heq : (((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)) *
        Complex.exp (-Complex.I * (θ t : ℂ))) = V := by
      calc
        ((r' : ℂ) - Complex.I * (r t : ℂ) * (θ' : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))
          = (Complex.exp (Complex.I * (θ t : ℂ)) * V) * Complex.exp (-Complex.I * (θ t : ℂ)) := by
            rw [hmul]
        _ = V * (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) := by
            ring
        _ = V := by rw [hexp_mul, mul_one]
    rwa [heq] at hw_star

/-! ### Equal Like-Signed Pair with Torus Geometric Corrections -/

/-- Radial right-hand side
`\dot r = \frac{\Gamma\gamma}{\pi r} - 2\Gamma a r\sin(2\theta)`
`- 2\Gamma\gamma b r - 2\Gamma\gamma a r\cos(2\theta)`
for an equal like-signed vortex pair with torus corrections. -/
noncomputable def sameSignTorusRDot (Γ γ a b r θ : ℝ) : ℝ :=
  Γ * γ / (Real.pi * r) - 2 * Γ * a * r * Real.sin (2 * θ) -
    2 * Γ * γ * b * r - 2 * Γ * γ * a * r * Real.cos (2 * θ)

/-- Definitional identity for `sameSignTorusRDot`. -/
theorem sameSignTorusRDot_def :
    sameSignTorusRDot = fun Γ γ a b r θ ↦
      Γ * γ / (Real.pi * r) - 2 * Γ * a * r * Real.sin (2 * θ) -
        2 * Γ * γ * b * r - 2 * Γ * γ * a * r * Real.cos (2 * θ) := by rfl

/-- Evaluation lemma for `sameSignTorusRDot`. -/
@[simp]
theorem sameSignTorusRDot_apply (Γ γ a b r θ : ℝ) :
    sameSignTorusRDot Γ γ a b r θ =
      Γ * γ / (Real.pi * r) - 2 * Γ * a * r * Real.sin (2 * θ) -
        2 * Γ * γ * b * r - 2 * Γ * γ * a * r * Real.cos (2 * θ) := by rfl

/-- Angular right-hand side
`\dot\theta = \frac{\Gamma}{\pi r^2} - 2\Gamma b - 2\Gamma a\cos(2\theta)`
`+ 2\Gamma\gamma a\sin(2\theta)`
for an equal like-signed vortex pair with torus corrections. -/
noncomputable def sameSignTorusThetaDot (Γ γ a b r θ : ℝ) : ℝ :=
  Γ / (Real.pi * r ^ 2) - 2 * Γ * b - 2 * Γ * a * Real.cos (2 * θ) +
    2 * Γ * γ * a * Real.sin (2 * θ)

/-- Definitional identity for `sameSignTorusThetaDot`. -/
theorem sameSignTorusThetaDot_def :
    sameSignTorusThetaDot = fun Γ γ a b r θ ↦
      Γ / (Real.pi * r ^ 2) - 2 * Γ * b - 2 * Γ * a * Real.cos (2 * θ) +
        2 * Γ * γ * a * Real.sin (2 * θ) := by rfl

/-- Evaluation lemma for `sameSignTorusThetaDot`. -/
@[simp]
theorem sameSignTorusThetaDot_apply (Γ γ a b r θ : ℝ) :
    sameSignTorusThetaDot Γ γ a b r θ =
      Γ / (Real.pi * r ^ 2) - 2 * Γ * b - 2 * Γ * a * Real.cos (2 * θ) +
        2 * Γ * γ * a * Real.sin (2 * θ) := by rfl

/-- Squared-radius right-hand side
`\dot R = \frac{2\Gamma\gamma}{\pi} - 4\Gamma a R\sin(2\theta)`
`- 4\Gamma\gamma b R - 4\Gamma\gamma a R\cos(2\theta)`
for an equal like-signed vortex pair with torus corrections. -/
noncomputable def sameSignTorusSqRDot (Γ γ a b R θ : ℝ) : ℝ :=
  2 * Γ * γ / Real.pi - 4 * Γ * a * R * Real.sin (2 * θ) -
    4 * Γ * γ * b * R - 4 * Γ * γ * a * R * Real.cos (2 * θ)

/-- Definitional identity for `sameSignTorusSqRDot`. -/
theorem sameSignTorusSqRDot_def :
    sameSignTorusSqRDot = fun Γ γ a b R θ ↦
      2 * Γ * γ / Real.pi - 4 * Γ * a * R * Real.sin (2 * θ) -
        4 * Γ * γ * b * R - 4 * Γ * γ * a * R * Real.cos (2 * θ) := by rfl

/-- Evaluation lemma for `sameSignTorusSqRDot`. -/
@[simp]
theorem sameSignTorusSqRDot_apply (Γ γ a b R θ : ℝ) :
    sameSignTorusSqRDot Γ γ a b R θ =
      2 * Γ * γ / Real.pi - 4 * Γ * a * R * Real.sin (2 * θ) -
        4 * Γ * γ * b * R - 4 * Γ * γ * a * R * Real.cos (2 * θ) := by rfl

/-- Algebraic relation `\dot R = 2 r \dot r` at `R = r²` for `r ≠ 0`. -/
theorem sameSignTorusSqRDot_eq_two_mul (Γ γ a b θ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    sameSignTorusSqRDot Γ γ a b (r ^ 2) θ = 2 * r * sameSignTorusRDot Γ γ a b r θ := by
  simp only [sameSignTorusSqRDot_apply, sameSignTorusRDot_apply]
  field_simp [hr, Real.pi_ne_zero]
  ring

/-- Equivalence between the complex ODE `d\overline{w}/dt = 2 Γ (1 + i γ) F_loc(w)` and the
reduced polar system `(r', θ') = (sameSignTorusRDot, sameSignTorusThetaDot)` for `r(t) ≠ 0`. -/
theorem hasDerivAt_sameSignTorus_iff_polar {r θ : ℝ → ℝ} {r' θ' t Γ γ a b : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ star ((r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))))
        (2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) *
          torusLocalF a b ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) t ↔
      r' = sameSignTorusRDot Γ γ a b (r t) (θ t) ∧
        θ' = sameSignTorusThetaDot Γ γ a b (r t) (θ t) := by
  rw [hasDerivAt_star_polar_iff hr hθ hrt]
  have hrot : Complex.exp (Complex.I * (θ t : ℂ)) *
      (2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) *
        torusLocalF a b ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) =
      2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) *
        (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
          (torusPolarY a (r t) (θ t) : ℂ)) := by
    rw [← exp_I_mul_torusLocalF a b (θ t) hrt]
    ring
  rw [hrot]
  have hre : (2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) *
      (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
        (torusPolarY a (r t) (θ t) : ℂ))).re =
      sameSignTorusRDot Γ γ a b (r t) (θ t) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, torusPolarX_apply,
      torusPolarY_apply, sameSignTorusRDot_apply]
    ring
  have him : -(2 * (Γ : ℂ) * (1 + Complex.I * (γ : ℂ)) *
      (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
        (torusPolarY a (r t) (θ t) : ℂ))).im / r t =
      sameSignTorusThetaDot Γ γ a b (r t) (θ t) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, torusPolarX_apply,
      torusPolarY_apply, sameSignTorusThetaDot_apply]
    field_simp [hrt, Real.pi_ne_zero]
    ring
  rw [hre, him]

/-- Squared-separation ODE `d(r²)/dt = sameSignTorusSqRDot` along solutions of the equal
same-sign radial ODE when `r(t) ≠ 0`. -/
theorem hasDerivAt_sameSignTorus_sq {r : ℝ → ℝ} {θ : ℝ → ℝ} {t Γ γ a b : ℝ}
    (hr : HasDerivAt r (sameSignTorusRDot Γ γ a b (r t) (θ t)) t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ (r s) ^ 2) (sameSignTorusSqRDot Γ γ a b ((r t) ^ 2) (θ t)) t := by
  have hsq : HasDerivAt (fun s ↦ r s * r s)
      (sameSignTorusRDot Γ γ a b (r t) (θ t) * r t +
        r t * sameSignTorusRDot Γ γ a b (r t) (θ t)) t := hr.mul hr
  convert hsq using 1
  · ext s; ring
  · rw [sameSignTorusSqRDot_eq_two_mul Γ γ a b (θ t) hrt]; ring

/-- Planar recovery `sameSignTorusRDot Γ γ 0 0 r θ = Γ γ / (π r)` when `a = 0, b = 0`. -/
theorem sameSignTorusRDot_zero_geom (Γ γ r θ : ℝ) :
    sameSignTorusRDot Γ γ 0 0 r θ = Γ * γ / (Real.pi * r) := by
  simp [sameSignTorusRDot_apply]

/-- Planar recovery `sameSignTorusThetaDot Γ γ 0 0 r θ = Γ / (π r²)` when `a = 0, b = 0`. -/
theorem sameSignTorusThetaDot_zero_geom (Γ γ r θ : ℝ) :
    sameSignTorusThetaDot Γ γ 0 0 r θ = Γ / (Real.pi * r ^ 2) := by
  simp [sameSignTorusThetaDot_apply]

/-- Planar recovery `sameSignTorusSqRDot Γ γ 0 0 R θ = 2 Γ γ / π` when `a = 0, b = 0`. -/
theorem sameSignTorusSqRDot_zero_geom (Γ γ R θ : ℝ) :
    sameSignTorusSqRDot Γ γ 0 0 R θ = 2 * Γ * γ / Real.pi := by
  simp [sameSignTorusSqRDot_apply]

/-- At `a = 0, b = 0`, the explicit planar spiral radius `sameSignRadius` satisfies the
`sameSignTorusRDot` ODE. -/
theorem hasDerivAt_sameSignRadius_eq_torus {Γ γ r₀ θ₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (sameSignRadius Γ γ r₀)
      (sameSignTorusRDot Γ γ 0 0 (sameSignRadius Γ γ r₀ t) (sameSignAngle Γ γ r₀ θ₀ t)) t := by
  rw [sameSignTorusRDot_zero_geom]
  exact hasDerivAt_sameSignRadius hΓ hγ hr₀ ht

/-- At `a = 0, b = 0`, the explicit planar spiral angle `sameSignAngle` satisfies the
`sameSignTorusThetaDot` ODE. -/
theorem hasDerivAt_sameSignAngle_eq_torus (θ₀ : ℝ) {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (sameSignAngle Γ γ r₀ θ₀)
      (sameSignTorusThetaDot Γ γ 0 0
        (sameSignRadius Γ γ r₀ t) (sameSignAngle Γ γ r₀ θ₀ t)) t := by
  rw [sameSignTorusThetaDot_zero_geom]
  exact hasDerivAt_sameSignAngle θ₀ hΓ hγ hr₀ ht

/-! ### Equal Opposite-Sign Dipole with Torus Geometric Corrections -/

/-- Radial right-hand side
`\dot r = -\frac{\Gamma\gamma}{\pi r} + 2\Gamma\gamma b r + 2\Gamma\gamma a r\cos(2\theta)`
for an equal opposite-sign vortex dipole with torus corrections. -/
noncomputable def dipoleTorusRDot (Γ γ a b r θ : ℝ) : ℝ :=
  -Γ * γ / (Real.pi * r) + 2 * Γ * γ * b * r + 2 * Γ * γ * a * r * Real.cos (2 * θ)

/-- Definitional identity for `dipoleTorusRDot`. -/
theorem dipoleTorusRDot_def :
    dipoleTorusRDot = fun Γ γ a b r θ ↦
      -Γ * γ / (Real.pi * r) + 2 * Γ * γ * b * r + 2 * Γ * γ * a * r * Real.cos (2 * θ) := by rfl

/-- Evaluation lemma for `dipoleTorusRDot`. -/
@[simp]
theorem dipoleTorusRDot_apply (Γ γ a b r θ : ℝ) :
    dipoleTorusRDot Γ γ a b r θ =
      -Γ * γ / (Real.pi * r) + 2 * Γ * γ * b * r + 2 * Γ * γ * a * r * Real.cos (2 * θ) := by rfl

/-- Angular drift right-hand side `\dot\theta = -2\Gamma\gamma a\sin(2\theta)` for an equal
opposite-sign vortex dipole with torus corrections. -/
noncomputable def dipoleTorusThetaDot (Γ γ a θ : ℝ) : ℝ :=
  -2 * Γ * γ * a * Real.sin (2 * θ)

/-- Definitional identity for `dipoleTorusThetaDot`. -/
theorem dipoleTorusThetaDot_def :
    dipoleTorusThetaDot = fun Γ γ a θ ↦ -2 * Γ * γ * a * Real.sin (2 * θ) := by rfl

/-- Evaluation lemma for `dipoleTorusThetaDot`. -/
@[simp]
theorem dipoleTorusThetaDot_apply (Γ γ a θ : ℝ) :
    dipoleTorusThetaDot Γ γ a θ = -2 * Γ * γ * a * Real.sin (2 * θ) := by rfl

/-- Squared-radius right-hand side
`\dot R = -\frac{2\Gamma\gamma}{\pi} + 4\Gamma\gamma b R + 4\Gamma\gamma a R\cos(2\theta)`
for an equal opposite-sign vortex dipole with torus corrections. -/
noncomputable def dipoleTorusSqRDot (Γ γ a b R θ : ℝ) : ℝ :=
  -2 * Γ * γ / Real.pi + 4 * Γ * γ * b * R + 4 * Γ * γ * a * R * Real.cos (2 * θ)

/-- Definitional identity for `dipoleTorusSqRDot`. -/
theorem dipoleTorusSqRDot_def :
    dipoleTorusSqRDot = fun Γ γ a b R θ ↦
      -2 * Γ * γ / Real.pi + 4 * Γ * γ * b * R + 4 * Γ * γ * a * R * Real.cos (2 * θ) := by rfl

/-- Evaluation lemma for `dipoleTorusSqRDot`. -/
@[simp]
theorem dipoleTorusSqRDot_apply (Γ γ a b R θ : ℝ) :
    dipoleTorusSqRDot Γ γ a b R θ =
      -2 * Γ * γ / Real.pi + 4 * Γ * γ * b * R + 4 * Γ * γ * a * R * Real.cos (2 * θ) := by rfl

/-- Algebraic relation `\dot R = 2 r \dot r` at `R = r²` for `r ≠ 0`. -/
theorem dipoleTorusSqRDot_eq_two_mul (Γ γ a b θ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    dipoleTorusSqRDot Γ γ a b (r ^ 2) θ = 2 * r * dipoleTorusRDot Γ γ a b r θ := by
  simp only [dipoleTorusSqRDot_apply, dipoleTorusRDot_apply]
  field_simp [hr, Real.pi_ne_zero]
  ring

/-- Equivalence between the complex ODE `d\overline{w}/dt = -2 i γ Γ F_loc(w)` and the reduced
polar system `(r', θ') = (dipoleTorusRDot, dipoleTorusThetaDot)` for `r(t) ≠ 0`. -/
theorem hasDerivAt_dipoleTorus_iff_polar {r θ : ℝ → ℝ} {r' θ' t Γ γ a b : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ star ((r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))))
        (-2 * Complex.I * (γ : ℂ) * (Γ : ℂ) *
          torusLocalF a b ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) t ↔
      r' = dipoleTorusRDot Γ γ a b (r t) (θ t) ∧
        θ' = dipoleTorusThetaDot Γ γ a (θ t) := by
  rw [hasDerivAt_star_polar_iff hr hθ hrt]
  have hrot : Complex.exp (Complex.I * (θ t : ℂ)) *
      (-2 * Complex.I * (γ : ℂ) * (Γ : ℂ) *
        torusLocalF a b ((r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) =
      -2 * Complex.I * (γ : ℂ) * (Γ : ℂ) *
        (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
          (torusPolarY a (r t) (θ t) : ℂ)) := by
    rw [← exp_I_mul_torusLocalF a b (θ t) hrt]
    ring
  rw [hrot]
  have hre : (-2 * Complex.I * (γ : ℂ) * (Γ : ℂ) *
      (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
        (torusPolarY a (r t) (θ t) : ℂ))).re =
      dipoleTorusRDot Γ γ a b (r t) (θ t) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, torusPolarX_apply, torusPolarY_apply,
      dipoleTorusRDot_apply]
    ring
  have him : -(-2 * Complex.I * (γ : ℂ) * (Γ : ℂ) *
      (Complex.I * (torusPolarX a b (r t) (θ t) : ℂ) -
        (torusPolarY a (r t) (θ t) : ℂ))).im / r t =
      dipoleTorusThetaDot Γ γ a (θ t) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, torusPolarX_apply, torusPolarY_apply,
      dipoleTorusThetaDot_apply]
    field_simp [hrt]
    ring
  rw [hre, him]

/-- Squared-separation ODE `d(r²)/dt = dipoleTorusSqRDot` along solutions of the equal dipole
radial ODE when `r(t) ≠ 0`. -/
theorem hasDerivAt_dipoleTorus_sq {r : ℝ → ℝ} {θ : ℝ → ℝ} {t Γ γ a b : ℝ}
    (hr : HasDerivAt r (dipoleTorusRDot Γ γ a b (r t) (θ t)) t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ (r s) ^ 2) (dipoleTorusSqRDot Γ γ a b ((r t) ^ 2) (θ t)) t := by
  have hsq : HasDerivAt (fun s ↦ r s * r s)
      (dipoleTorusRDot Γ γ a b (r t) (θ t) * r t +
        r t * dipoleTorusRDot Γ γ a b (r t) (θ t)) t := hr.mul hr
  convert hsq using 1
  · ext s; ring
  · rw [dipoleTorusSqRDot_eq_two_mul Γ γ a b (θ t) hrt]; ring

/-- Symmetry-direction invariance: along `sin(2θ) = 0`, the dipole angular velocity vanishes. -/
theorem dipoleTorusThetaDot_eq_zero_of_sin_two_eq_zero {Γ γ a θ : ℝ}
    (hsin : Real.sin (2 * θ) = 0) :
    dipoleTorusThetaDot Γ γ a θ = 0 := by
  simp [dipoleTorusThetaDot_apply, hsin]

/-- Nonzero dipole angular drift whenever `Γ ≠ 0`, `γ ≠ 0`, `a ≠ 0`, and `sin(2θ) ≠ 0`. -/
theorem dipoleTorusThetaDot_ne_zero {Γ γ a θ : ℝ}
    (hΓ : Γ ≠ 0) (hγ : γ ≠ 0) (ha : a ≠ 0) (hsin : Real.sin (2 * θ) ≠ 0) :
    dipoleTorusThetaDot Γ γ a θ ≠ 0 := by
  rw [dipoleTorusThetaDot_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hΓ) hγ) ha) hsin

/-- Planar recovery `dipoleTorusRDot Γ γ 0 0 r θ = -Γ γ / (π r)` when `a = 0, b = 0`. -/
theorem dipoleTorusRDot_zero_geom (Γ γ r θ : ℝ) :
    dipoleTorusRDot Γ γ 0 0 r θ = -Γ * γ / (Real.pi * r) := by
  simp [dipoleTorusRDot_apply]

/-- Planar recovery `dipoleTorusThetaDot Γ γ 0 θ = 0` when `a = 0`. -/
theorem dipoleTorusThetaDot_zero_geom (Γ γ θ : ℝ) :
    dipoleTorusThetaDot Γ γ 0 θ = 0 := by
  simp [dipoleTorusThetaDot_apply]

/-- Planar recovery `dipoleTorusSqRDot Γ γ 0 0 R θ = -2 Γ γ / π` when `a = 0, b = 0`. -/
theorem dipoleTorusSqRDot_zero_geom (Γ γ R θ : ℝ) :
    dipoleTorusSqRDot Γ γ 0 0 R θ = -2 * Γ * γ / Real.pi := by
  simp [dipoleTorusSqRDot_apply]

/-- At `a = 0, b = 0`, the explicit planar dipole radius `dipoleRadius` satisfies the
`dipoleTorusRDot` ODE prior to collapse. -/
theorem hasDerivAt_dipoleRadius_eq_torus (θ₀ : ℝ) {Γ γ r₀ t : ℝ}
    (hΓ : 0 < Γ) (hγ : 0 < γ) (ht : t < Real.pi * r₀ ^ 2 / (2 * Γ * γ)) :
    HasDerivAt (dipoleRadius Γ γ r₀)
      (dipoleTorusRDot Γ γ 0 0 (dipoleRadius Γ γ r₀ t) (dipoleAngle θ₀ t)) t := by
  rw [dipoleTorusRDot_zero_geom]
  exact hasDerivAt_dipoleRadius hΓ hγ ht

/-- At `a = 0`, the constant planar dipole angle `dipoleAngle` satisfies the
`dipoleTorusThetaDot` ODE. -/
theorem hasDerivAt_dipoleAngle_eq_torus (Γ γ θ₀ t : ℝ) :
    HasDerivAt (dipoleAngle θ₀) (dipoleTorusThetaDot Γ γ 0 (dipoleAngle θ₀ t)) t := by
  rw [dipoleTorusThetaDot_zero_geom]
  exact hasDerivAt_dipoleAngle θ₀ t

/-! ### Intended-Domain Instantiation and Benchmark Torus Witness -/

/-- For `ρ ∈ (e^{-6}, 1)`, `Γ > 0`, `γ > 0`, and `sin(2θ) > 0`, the anisotropic coefficient
`a(ρ) < 0` induces strictly positive counterclockwise dipole angular drift. -/
theorem dipoleTorusThetaDot_pos_of_exp_neg_six_lt {ρ Γ γ θ : ℝ}
    (hρ6 : Real.exp (-6) < ρ) (hρ1 : ρ < 1) (hΓ : 0 < Γ) (hγ : 0 < γ)
    (hsin : 0 < Real.sin (2 * θ)) :
    0 < dipoleTorusThetaDot Γ γ (torusCoeffA ρ) θ := by
  have ha : 0 < -torusCoeffA ρ := neg_pos.mpr (torusCoeffA_neg_of_exp_neg_six_lt hρ6 hρ1)
  rw [dipoleTorusThetaDot_apply,
    show -2 * Γ * γ * torusCoeffA ρ * Real.sin (2 * θ) =
      2 * Γ * γ * (-torusCoeffA ρ) * Real.sin (2 * θ) by ring]
  positivity

/-- Concrete intended-domain witness at the benchmark square-torus modulus `ρ = e^{-π}`:
`a(e^{-π}) < 0`, `b(e^{-π}) > 0`, and at `θ = π / 4` the dipole angular velocity is strictly
positive (`2 Γ γ |a(e^{-π})| > 0`) for any `Γ > 0`, `γ > 0`. -/
theorem exp_neg_pi_torus_witness {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    torusCoeffA (Real.exp (-Real.pi)) < 0 ∧
      0 < torusCoeffB (Real.exp (-Real.pi)) ∧
      0 < dipoleTorusThetaDot Γ γ (torusCoeffA (Real.exp (-Real.pi))) (Real.pi / 4) := by
  refine ⟨torusCoeffA_exp_neg_pi_neg, torusCoeffB_exp_neg_pi_pos, ?_⟩
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have ha : 0 < -torusCoeffA (Real.exp (-Real.pi)) := neg_pos.mpr torusCoeffA_exp_neg_pi_neg
  rw [dipoleTorusThetaDot_apply, hsin, mul_one,
    show -2 * Γ * γ * torusCoeffA (Real.exp (-Real.pi)) =
      2 * Γ * γ * (-torusCoeffA (Real.exp (-Real.pi))) by ring]
  positivity

end

end Papers.arxiv_2604_23857
