module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atushi Tanaka, Taksu Cheon, "Which
   Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671 (v1),
   https://arxiv.org/abs/2610.40671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_40671.ActionHolonomy
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Physical Realization via a Kicked Spin and Adiabatic Cycles `C₁`, `C₂`

Formalization of Section V and Appendices A, B, and C of Atushi Tanaka and Taksu Cheon,
"Which Adiabatic Cycles Alter an Action Variable?", arXiv:2610.40671v1.

We formalize the classical kicked spin in a static magnetic field plus periodic magnetic pulses,
its Floquet Poincaré map, its exact rotation angle and axis via symmetrization and spherical
trigonometry, and the contractible (`C₁`) and noncontractible (`C₂`) adiabatic cycles under
standard Lean axioms.

## Main declarations

* **Kicked spin Hamiltonian and Floquet matrix**: `kickedSpinHamiltonian`, `spinPrecessionField`,
  `hasDerivAt_rodrigues_spinPrecession`, `staticAngle`, `pulseAngle`, `floquetMatrix`,
  `floquetMatrix_mem_specialOrthogonalGroup`.
* **Polar parameterization and Appendix A conjugation**: `pulseAxis`, `pulseAxis_dot_self`,
  `pulseAxis_eq_rotZ_rotY`, `floquetF3`, `floquetMatrix_eq_conj_floquetF3`.
* **Appendix B symmetrization, axis, angle, and non-degeneracy**: `floquetF3Symm`,
  `symmAxisUnnorm`, `floquetF3Symm_mulVec_symmAxisUnnorm`, `symmAxisUnnorm_dot_self`,
  `floquetAxis`, `floquetAxis_eq`, `floquetMatrix_eq_rodrigues`, `cos_half_theta_sq_lt_one`,
  `floquetMatrix_ne_one`.
* **Appendix C branches and `λ ± 2π` shifts**: `thetaPlus`, `alphaPlus`, `thetaMinus`,
  `alphaMinus`, `thetaBranch`, `alphaBranch`, `thetaBranch_add_two_pi`, `alphaBranch_add_two_pi`.
* **Cycles `C₁` and `C₂`**: `floquetMatrix_periodic_phi`, `floquetAxis_add_two_pi_phi`,
  `cycleC1_openBall`, `cycleC1_su2_lift`, `floquetMatrix_shift_lam`, `cycleC2_holonomy`,
  `exists_cycleC2_theta_eq_pi_of_lt_pi`, `cycleC2_antipodal_of_theta_eq_pi`,
  `pulseField_threshold_pos`, `pulseField_threshold_neg`.

## Source correspondence

* `tc260.tex` (`arXiv:2610.40671v1`):
  - `\label{sec:implementation}`, `\label{eq:Hkickedtop}`–`\label{eq:Floquet_def}`:
    `kickedSpinHamiltonian`, `spinPrecessionField`, `staticAngle`, `pulseAngle`, `floquetMatrix`.
  - `\label{eq:bp_parametrized}`–`\label{eq:F3_def}`, `\label{sec:eq:F_into_F3}` (Appendix A):
    `pulseAxis`, `floquetF3`, `floquetMatrix_eq_conj_floquetF3`.
  - `\label{eq:theta_eq}`–`\label{eq:alpha_def}`, `\label{sec:Floquet_rotation_axis_and_angle}`
    (Appendix B): `floquetF3Symm`, `symmAxisUnnorm`, `floquetAxis`, `floquetMatrix_eq_rodrigues`.
  - `\label{eq:theta_holonomy}`–`\label{eq:alpha_holonomy}`, `\label{sec:theta_alpha_vs_lambda}`
    (Appendix C, Figure 3): `thetaPlus`, `alphaPlus`, `thetaMinus`, `alphaMinus`, `thetaBranch`,
    `alphaBranch`.
  - Secs. 5.1–5.2: Cycle `C₁` and Cycle `C₂` theorems and pulse-field strength threshold.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_40671

/-! ### 1. Kicked Spin Hamiltonian, Precession Dynamics, and Floquet Matrix -/

/-- Nonautonomous kicked-spin Hamiltonian `H = -γ_S (B · S)` for classical angular momentum `S`
with gyromagnetic ratio `γ_S` in a magnetic field `B`. -/
def kickedSpinHamiltonian (γ_S : ℝ) (B S : Fin 3 → ℝ) : ℝ :=
  -γ_S * (B ⬝ᵥ S)

/-- Unfolding lemma for `kickedSpinHamiltonian`. -/
theorem kickedSpinHamiltonian_def (γ_S : ℝ) (B S : Fin 3 → ℝ) :
    kickedSpinHamiltonian γ_S B S = -γ_S * (B ⬝ᵥ S) := by rfl

/-- Classical spin precession vector field `dS/dt = γ_S (S × B)`. -/
def spinPrecessionField (γ_S : ℝ) (B S : Fin 3 → ℝ) : Fin 3 → ℝ :=
  γ_S • (S ⨯₃ B)

/-- Unfolding lemma for `spinPrecessionField`. -/
theorem spinPrecessionField_def (γ_S : ℝ) (B S : Fin 3 → ℝ) :
    spinPrecessionField γ_S B S = γ_S • (S ⨯₃ B) := by rfl

/-- Static magnetic field rotation angle `μ = -γ_S |B_s| T` over one period `T`. -/
def staticAngle (γ_S B_s_mag T : ℝ) : ℝ :=
  -γ_S * B_s_mag * T

/-- Unfolding lemma for `staticAngle`. -/
theorem staticAngle_def (γ_S B_s_mag T : ℝ) :
    staticAngle γ_S B_s_mag T = -γ_S * B_s_mag * T := by rfl

/-- Pulsed magnetic field rotation angle `λ = -γ_S |B_p| T` over one pulse period `T`. -/
def pulseAngle (γ_S B_p_mag T : ℝ) : ℝ :=
  -γ_S * B_p_mag * T

/-- Unfolding lemma for `pulseAngle`. -/
theorem pulseAngle_def (γ_S B_p_mag T : ℝ) :
    pulseAngle γ_S B_p_mag T = -γ_S * B_p_mag * T := by rfl

/-- Rotation by angle `-γ_S * B_mag * t` about a unit field axis `b` satisfies the spin
precession ODE `dS/dt = γ_S (S × (B_mag • b))`. -/
theorem hasDerivAt_rodrigues_spinPrecession {b : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1)
    (γ_S B_mag : ℝ) (S₀ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ Matrix.rodrigues b (-γ_S * B_mag * τ) *ᵥ S₀)
      (spinPrecessionField γ_S (B_mag • b) (Matrix.rodrigues b (-γ_S * B_mag * t) *ᵥ S₀)) t := by
  set ω : ℝ := -γ_S * B_mag
  have hfun : (fun τ ↦ Matrix.rodrigues b (ω * τ) *ᵥ S₀) =
      fun τ ↦ Real.cos (ω * τ) • S₀ + Real.sin (ω * τ) • (b ⨯₃ S₀) +
        ((1 - Real.cos (ω * τ)) * (b ⬝ᵥ S₀)) • b :=
    funext fun τ ↦ Matrix.rodrigues_mulVec_of_unit hb (ω * τ) S₀
  have hlin : HasDerivAt (fun τ ↦ ω * τ) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsin : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hS : Matrix.rodrigues b (ω * t) *ᵥ S₀ =
      Real.cos (ω * t) • S₀ + Real.sin (ω * t) • (b ⨯₃ S₀) +
        ((1 - Real.cos (ω * t)) * (b ⬝ᵥ S₀)) • b :=
    Matrix.rodrigues_mulVec_of_unit hb (ω * t) S₀
  have hcross : b ⨯₃ (Matrix.rodrigues b (ω * t) *ᵥ S₀) =
      Real.cos (ω * t) • (b ⨯₃ S₀) + Real.sin (ω * t) • ((b ⬝ᵥ S₀) • b - S₀) := by
    rw [hS, map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero, add_zero,
      cross_cross_eq_smul_sub_smul', hb, one_smul]
  have hrhs : spinPrecessionField γ_S (B_mag • b) (Matrix.rodrigues b (ω * t) *ᵥ S₀) =
      ω • (b ⨯₃ (Matrix.rodrigues b (ω * t) *ᵥ S₀)) := by
    rw [spinPrecessionField, map_smul, ← cross_anticomm]
    ext k; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ω]; ring
  rw [hfun, hasDerivAt_pi]
  intro i
  have hsum := ((hcos.mul_const (S₀ i)).add (hsin.mul_const ((b ⨯₃ S₀) i))).add
    ((((hasDerivAt_const t (1 : ℝ)).sub hcos).mul_const (b ⬝ᵥ S₀)).mul_const (b i))
  have hval : (-Real.sin (ω * t) * ω * S₀ i + Real.cos (ω * t) * ω * (b ⨯₃ S₀) i) +
      (0 - -Real.sin (ω * t) * ω) * (b ⬝ᵥ S₀) * b i =
      spinPrecessionField γ_S (B_mag • b) (Matrix.rodrigues b (ω * t) *ᵥ S₀) i := by
    rw [hrhs, hcross]; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hfun_i : (fun τ ↦ (Real.cos (ω * τ) • S₀ + Real.sin (ω * τ) • (b ⨯₃ S₀) +
      ((1 - Real.cos (ω * τ)) * (b ⬝ᵥ S₀)) • b) i) =
      fun τ ↦ (Real.cos (ω * τ) * S₀ i + Real.sin (ω * τ) * (b ⨯₃ S₀) i) +
        (1 - Real.cos (ω * τ)) * (b ⬝ᵥ S₀) * b i := by
    funext τ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun_i, ← hval]
  exact hsum

/-- Floquet Poincaré map `F = R(b_s, μ) R(b_p, λ)` from immediately before one magnetic pulse
to immediately before the next. -/
noncomputable def floquetMatrix (b_s b_p : Fin 3 → ℝ) (μ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.rodrigues b_s μ * Matrix.rodrigues b_p lam

/-- Unfolding lemma for `floquetMatrix`. -/
theorem floquetMatrix_def (b_s b_p : Fin 3 → ℝ) (μ lam : ℝ) :
    floquetMatrix b_s b_p μ lam = Matrix.rodrigues b_s μ * Matrix.rodrigues b_p lam := by rfl

/-- For unit field directions `b_s, b_p`, the Floquet matrix belongs to `SO(3)`. -/
theorem floquetMatrix_mem_specialOrthogonalGroup {b_s b_p : Fin 3 → ℝ}
    (hbs : b_s ⬝ᵥ b_s = 1) (hbp : b_p ⬝ᵥ b_p = 1) (μ lam : ℝ) :
    floquetMatrix b_s b_p μ lam ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (Matrix.rodrigues_mem_specialOrthogonalGroup hbs μ)
    (Matrix.rodrigues_mem_specialOrthogonalGroup hbp lam)

/-! ### 2. Polar Parameterization and Appendix A Conjugation -/

/-- Polar parameterization `b_p(β, φ) = sin β (cos φ e₁ + sin φ e₂) + cos β e₃` of the pulsed
magnetic field direction. -/
noncomputable def pulseAxis (β φ : ℝ) : Fin 3 → ℝ :=
  Real.sin β • (Real.cos φ • ![1, 0, 0] + Real.sin φ • ![0, 1, 0]) + Real.cos β • ![0, 0, 1]

/-- Unfolding lemma for `pulseAxis`. -/
theorem pulseAxis_def (β φ : ℝ) :
    pulseAxis β φ =
      Real.sin β • (Real.cos φ • ![1, 0, 0] + Real.sin φ • ![0, 1, 0]) +
        Real.cos β • ![0, 0, 1] := by rfl

/-- Coordinate form of `pulseAxis β φ`. -/
theorem pulseAxis_eq (β φ : ℝ) :
    pulseAxis β φ = ![Real.sin β * Real.cos φ, Real.sin β * Real.sin φ, Real.cos β] := by
  ext i; fin_cases i <;> simp [pulseAxis]

/-- `pulseAxis β φ` is a unit vector for all polar angles `β, φ`. -/
theorem pulseAxis_dot_self (β φ : ℝ) : pulseAxis β φ ⬝ᵥ pulseAxis β φ = 1 := by
  rw [pulseAxis_eq]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  linear_combination (Real.sin β ^ 2) * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq β

/-- Appendix A identity `b_p(β, φ) = (R₃(φ) R₂(β)) *ᵥ e₃`. -/
theorem pulseAxis_eq_rotZ_rotY (β φ : ℝ) :
    pulseAxis β φ = (Matrix.rotZ φ * Matrix.rotY β) *ᵥ ![0, 0, 1] := by
  rw [pulseAxis_eq, Matrix.rotZ_eq, Matrix.rotY_eq]
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ] <;> ring

/-- The `φ`-independent core Floquet matrix `F₃(μ, β, λ) = R₃(μ) R₁(β) R₃(λ) R₁(β)ᵀ`. -/
noncomputable def floquetF3 (μ β lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.rotZ μ * Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ

/-- Unfolding lemma for `floquetF3`. -/
theorem floquetF3_def (μ β lam : ℝ) :
    floquetF3 μ β lam =
      Matrix.rotZ μ * Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ := by rfl

private lemma e3_dot_self : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma rodrigues_e3_eq_rotZ (θ : ℝ) : Matrix.rodrigues ![0, 0, 1] θ = Matrix.rotZ θ := by
  rw [Matrix.rodrigues_def, Matrix.rotZ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [TauCeti.crossProductMatrix_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, reduceIte, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, neg_zero] <;> ring

private lemma rotZ_add (θ₁ θ₂ : ℝ) : Matrix.rotZ (θ₁ + θ₂) = Matrix.rotZ θ₁ * Matrix.rotZ θ₂ := by
  simpa only [rodrigues_e3_eq_rotZ] using Matrix.rodrigues_add e3_dot_self θ₁ θ₂

private lemma rotZ_transpose (θ : ℝ) : (Matrix.rotZ θ)ᵀ = Matrix.rotZ (-θ) := by
  simpa only [rodrigues_e3_eq_rotZ] using Matrix.rodrigues_transpose ![0, 0, 1] θ

private lemma rotZ_zero : Matrix.rotZ 0 = 1 := by
  rw [← rodrigues_e3_eq_rotZ]; exact Matrix.rodrigues_zero _

private lemma rotZ_mul_transpose (θ : ℝ) : Matrix.rotZ θ * (Matrix.rotZ θ)ᵀ = 1 := by
  rw [rotZ_transpose, ← rotZ_add, add_neg_cancel, rotZ_zero]

private lemma rotZ_transpose_mul (θ : ℝ) : (Matrix.rotZ θ)ᵀ * Matrix.rotZ θ = 1 := by
  rw [rotZ_transpose, ← rotZ_add, neg_add_cancel, rotZ_zero]

/-- Appendix A conjugation identity:
`F = R₃(φ + π/2) F₃(μ, β, λ) R₃(φ + π/2)ᵀ`. -/
theorem floquetMatrix_eq_conj_floquetF3 (μ β φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam =
      Matrix.rotZ (φ + Real.pi / 2) * floquetF3 μ β lam * (Matrix.rotZ (φ + Real.pi / 2))ᵀ := by
  have hQ : Matrix.rotZ φ * Matrix.rotY β ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Matrix.rotZ_mem_specialOrthogonalGroup φ)
      (Matrix.rotY_mem_specialOrthogonalGroup β)
  have hRp : Matrix.rodrigues (pulseAxis β φ) lam =
      Matrix.rotZ φ * Matrix.rotY β * Matrix.rotZ lam * (Matrix.rotY β)ᵀ * (Matrix.rotZ φ)ᵀ := by
    rw [pulseAxis_eq_rotZ_rotY, ← Matrix.rodrigues_conj hQ ![0, 0, 1] lam, rodrigues_e3_eq_rotZ,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hconj_X := Matrix.rotZ_conj_rotY β
  have hconj_XT : (Matrix.rotZ (Real.pi / 2))ᵀ * (Matrix.rotY β)ᵀ * Matrix.rotZ (Real.pi / 2) =
      (Matrix.rotX β)ᵀ := by
    rw [← hconj_X, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hR_comm : Matrix.rotZ (φ + Real.pi / 2) * Matrix.rotZ μ =
      Matrix.rotZ μ * Matrix.rotZ (φ + Real.pi / 2) := by
    rw [← rotZ_add, ← rotZ_add, add_comm]
  have hmid : (Matrix.rotZ (φ + Real.pi / 2))ᵀ * Matrix.rodrigues (pulseAxis β φ) lam *
      Matrix.rotZ (φ + Real.pi / 2) = Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ := by
    have hZ1 : (Matrix.rotZ (φ + Real.pi / 2))ᵀ * Matrix.rotZ φ =
        (Matrix.rotZ (Real.pi / 2))ᵀ := by
      rw [rotZ_transpose, rotZ_transpose, ← rotZ_add]; congr 1; ring
    have hZ2 : (Matrix.rotZ φ)ᵀ * Matrix.rotZ (φ + Real.pi / 2) = Matrix.rotZ (Real.pi / 2) := by
      rw [rotZ_transpose, ← rotZ_add]; congr 1; ring
    have hcomm : (Matrix.rotZ (Real.pi / 2))ᵀ * Matrix.rotZ lam * Matrix.rotZ (Real.pi / 2) =
        Matrix.rotZ lam := by
      rw [rotZ_transpose, ← rotZ_add, ← rotZ_add]; congr 1; ring
    calc (Matrix.rotZ (φ + Real.pi / 2))ᵀ * Matrix.rodrigues (pulseAxis β φ) lam *
            Matrix.rotZ (φ + Real.pi / 2)
        = ((Matrix.rotZ (φ + Real.pi / 2))ᵀ * Matrix.rotZ φ) * Matrix.rotY β * Matrix.rotZ lam *
            (Matrix.rotY β)ᵀ * ((Matrix.rotZ φ)ᵀ * Matrix.rotZ (φ + Real.pi / 2)) := by
            rw [hRp]; simp only [Matrix.mul_assoc]
      _ = (Matrix.rotZ (Real.pi / 2))ᵀ * Matrix.rotY β * 1 * Matrix.rotZ lam * 1 *
            (Matrix.rotY β)ᵀ * Matrix.rotZ (Real.pi / 2) := by
            rw [hZ1, hZ2]; simp only [Matrix.mul_one]
      _ = (Matrix.rotZ (Real.pi / 2))ᵀ * Matrix.rotY β *
            (Matrix.rotZ (Real.pi / 2) * (Matrix.rotZ (Real.pi / 2))ᵀ) * Matrix.rotZ lam *
            (Matrix.rotZ (Real.pi / 2) * (Matrix.rotZ (Real.pi / 2))ᵀ) *
            (Matrix.rotY β)ᵀ * Matrix.rotZ (Real.pi / 2) := by
            rw [rotZ_mul_transpose]
      _ = ((Matrix.rotZ (Real.pi / 2))ᵀ * Matrix.rotY β * Matrix.rotZ (Real.pi / 2)) *
            ((Matrix.rotZ (Real.pi / 2))ᵀ * Matrix.rotZ lam * Matrix.rotZ (Real.pi / 2)) *
            ((Matrix.rotZ (Real.pi / 2))ᵀ * (Matrix.rotY β)ᵀ * Matrix.rotZ (Real.pi / 2)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ := by
            rw [hcomm, hconj_X, hconj_XT]
  have h1 := rotZ_mul_transpose (φ + Real.pi / 2)
  calc floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam
      = Matrix.rotZ μ * (1 * Matrix.rodrigues (pulseAxis β φ) lam * 1) := by
          rw [floquetMatrix_def, rodrigues_e3_eq_rotZ, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.rotZ μ * (Matrix.rotZ (φ + Real.pi / 2) *
          ((Matrix.rotZ (φ + Real.pi / 2))ᵀ * Matrix.rodrigues (pulseAxis β φ) lam *
            Matrix.rotZ (φ + Real.pi / 2)) * (Matrix.rotZ (φ + Real.pi / 2))ᵀ) := by
          rw [← h1]; simp only [Matrix.mul_assoc]
    _ = Matrix.rotZ (φ + Real.pi / 2) *
          (Matrix.rotZ μ * (Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ)) *
          (Matrix.rotZ (φ + Real.pi / 2))ᵀ := by
          rw [hmid]; simp only [← Matrix.mul_assoc]; rw [hR_comm]
    _ = Matrix.rotZ (φ + Real.pi / 2) * floquetF3 μ β lam *
          (Matrix.rotZ (φ + Real.pi / 2))ᵀ := by
          simp only [floquetF3, Matrix.mul_assoc]

/-! ### 3. Appendix B: Symmetrized Matrix `F₃^(s)`, Axis, Angle, and Non-Degeneracy -/

/-- Symmetrized core Floquet matrix `F₃^(s)(μ, β, λ) = R₃(μ/2)ᵀ F₃(μ, β, λ) R₃(μ/2)`. -/
noncomputable def floquetF3Symm (μ β lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.rotZ (μ / 2))ᵀ * floquetF3 μ β lam * Matrix.rotZ (μ / 2)

/-- Unfolding lemma for `floquetF3Symm`. -/
theorem floquetF3Symm_def (μ β lam : ℝ) :
    floquetF3Symm μ β lam =
      (Matrix.rotZ (μ / 2))ᵀ * floquetF3 μ β lam * Matrix.rotZ (μ / 2) := by rfl

/-- Symmetric factorization `F₃^(s) = R₃(μ/2) R₁(β) R₃(λ) R₁(β)ᵀ R₃(μ/2)`. -/
theorem floquetF3Symm_eq (μ β lam : ℝ) :
    floquetF3Symm μ β lam =
      Matrix.rotZ (μ / 2) * Matrix.rotX β * Matrix.rotZ lam *
        (Matrix.rotX β)ᵀ * Matrix.rotZ (μ / 2) := by
  have hμ : (Matrix.rotZ (μ / 2))ᵀ * Matrix.rotZ μ = Matrix.rotZ (μ / 2) := by
    rw [rotZ_transpose, ← rotZ_add]; congr 1; ring
  simp only [floquetF3Symm, floquetF3, ← Matrix.mul_assoc]
  rw [hμ]

/-- Unnormalized `1`-eigenvector `ñ''` of the symmetrized matrix `F₃^(s)(μ, β, λ)`. -/
noncomputable def symmAxisUnnorm (μ β lam : ℝ) : Fin 3 → ℝ :=
  ![0, -Real.sin β * Real.sin (lam / 2),
    Real.cos (lam / 2) * Real.sin (μ / 2) +
      Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2)]

/-- Unfolding lemma for `symmAxisUnnorm`. -/
theorem symmAxisUnnorm_def (μ β lam : ℝ) :
    symmAxisUnnorm μ β lam =
      ![0, -Real.sin β * Real.sin (lam / 2),
        Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2)] := by rfl

/-- Half-angle cosine expression
`cos(λ/2) cos(μ/2) - cos β sin(λ/2) sin(μ/2)` governing `cos(θ/2)`. -/
noncomputable def cosHalfTheta (μ β lam : ℝ) : ℝ :=
  Real.cos (lam / 2) * Real.cos (μ / 2) - Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2)

/-- Unfolding lemma for `cosHalfTheta`. -/
theorem cosHalfTheta_def (μ β lam : ℝ) :
    cosHalfTheta μ β lam =
      Real.cos (lam / 2) * Real.cos (μ / 2) -
        Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2) := by rfl

/-- Squared Euclidean norm of `ñ''` equals `1 - cosHalfTheta(μ, β, λ)²`. -/
theorem symmAxisUnnorm_dot_self (μ β lam : ℝ) :
    symmAxisUnnorm μ β lam ⬝ᵥ symmAxisUnnorm μ β lam =
      1 - (Real.cos (lam / 2) * Real.cos (μ / 2) -
        Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2)) ^ 2 := by
  simp only [symmAxisUnnorm, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ]
  set cβ := Real.cos β; set sβ := Real.sin β
  set cl := Real.cos (lam / 2); set sl := Real.sin (lam / 2)
  set cμ := Real.cos (μ / 2); set sμ := Real.sin (μ / 2)
  have hβ : cβ ^ 2 = 1 - sβ ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
  have hlam : cl ^ 2 = 1 - sl ^ 2 := by linarith [Real.sin_sq_add_cos_sq (lam / 2)]
  have hμ : cμ ^ 2 = 1 - sμ ^ 2 := by linarith [Real.sin_sq_add_cos_sq (μ / 2)]
  calc 0 * 0 + -sβ * sl * (-sβ * sl) + (cl * sμ + cβ * sl * cμ) * (cl * sμ + cβ * sl * cμ)
      = sβ ^ 2 * sl ^ 2 + cl ^ 2 * sμ ^ 2 + 2 * cβ * sl * cl * sμ * cμ +
          cβ ^ 2 * sl ^ 2 * cμ ^ 2 := by ring
    _ = sβ ^ 2 * sl ^ 2 + (1 - sl ^ 2) * sμ ^ 2 + 2 * cβ * sl * cl * sμ * cμ +
          (1 - sβ ^ 2) * sl ^ 2 * (1 - sμ ^ 2) := by rw [hβ, hlam, hμ]
    _ = 1 - ((1 - sl ^ 2) * (1 - sμ ^ 2) - 2 * cβ * sl * cl * sμ * cμ +
          (1 - sβ ^ 2) * sl ^ 2 * sμ ^ 2) := by ring
    _ = 1 - (cl ^ 2 * cμ ^ 2 - 2 * cβ * sl * cl * sμ * cμ + cβ ^ 2 * sl ^ 2 * sμ ^ 2) := by
          rw [← hβ, ← hlam, ← hμ]
    _ = 1 - (cl * cμ - cβ * sl * sμ) ^ 2 := by ring

/-- Rotation axis `n = R₃(φ + (μ + π)/2) [0, -sin α, cos α]ᵀ` of the Floquet matrix. -/
noncomputable def floquetAxis (φ μ α : ℝ) : Fin 3 → ℝ :=
  Matrix.rotZ (φ + (μ + Real.pi) / 2) *ᵥ ![0, -Real.sin α, Real.cos α]

/-- Unfolding lemma for `floquetAxis`. -/
theorem floquetAxis_def (φ μ α : ℝ) :
    floquetAxis φ μ α =
      Matrix.rotZ (φ + (μ + Real.pi) / 2) *ᵥ ![0, -Real.sin α, Real.cos α] := by rfl

/-- Explicit Cartesian coordinates of `floquetAxis φ μ α`. -/
theorem floquetAxis_eq (φ μ α : ℝ) :
    floquetAxis φ μ α =
      ![Real.cos (φ + μ / 2) * Real.sin α, Real.sin (φ + μ / 2) * Real.sin α, Real.cos α] := by
  have hangle : φ + (μ + Real.pi) / 2 = (φ + μ / 2) + Real.pi / 2 := by ring
  rw [floquetAxis, hangle, Matrix.rotZ_eq]
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] <;> ring

/-- `floquetAxis φ μ α` is a unit vector for all `φ, μ, α`. -/
theorem floquetAxis_dot_self (φ μ α : ℝ) : floquetAxis φ μ α ⬝ᵥ floquetAxis φ μ α = 1 := by
  rw [floquetAxis_eq]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  linear_combination (Real.sin α ^ 2) * Real.sin_sq_add_cos_sq (φ + μ / 2) +
    Real.sin_sq_add_cos_sq α

private lemma rotX_conj_rotZ_eq (β lam : ℝ) :
    Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ =
      Matrix.of
        ![![Real.cos (lam / 2) ^ 2 - Real.sin (lam / 2) ^ 2,
            -2 * Real.cos β * Real.sin (lam / 2) * Real.cos (lam / 2),
            -2 * Real.sin β * Real.sin (lam / 2) * Real.cos (lam / 2)],
          ![2 * Real.cos β * Real.sin (lam / 2) * Real.cos (lam / 2),
            1 - 2 * Real.cos β ^ 2 * Real.sin (lam / 2) ^ 2,
            -2 * Real.sin β * Real.cos β * Real.sin (lam / 2) ^ 2],
          ![2 * Real.sin β * Real.sin (lam / 2) * Real.cos (lam / 2),
            -2 * Real.sin β * Real.cos β * Real.sin (lam / 2) ^ 2,
            1 - 2 * Real.sin β ^ 2 * Real.sin (lam / 2) ^ 2]] := by
  have hcoslam : Real.cos lam = Real.cos (lam / 2) ^ 2 - Real.sin (lam / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (lam / 2)
  have hsinlam : Real.sin lam = 2 * Real.sin (lam / 2) * Real.cos (lam / 2) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (lam / 2)
  have hβ : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
  have hlam : Real.cos (lam / 2) ^ 2 + Real.sin (lam / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (lam / 2)]
  rw [Matrix.rotX_eq, Matrix.rotZ_eq, hcoslam, hsinlam]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  · ring
  · ring
  · ring
  · ring
  · linear_combination Real.cos β ^ 2 * hlam + hβ
  · linear_combination Real.sin β * Real.cos β * hlam
  · ring
  · linear_combination Real.sin β * Real.cos β * hlam
  · linear_combination Real.sin β ^ 2 * hlam + hβ

private lemma floquetF3Symm_eq_rodrigues_of_half_angles (μ β lam θ α : ℝ)
    (hθ : Real.cos (θ / 2) =
      Real.cos (lam / 2) * Real.cos (μ / 2) - Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2))
    (hcosα : Real.sin (θ / 2) * Real.cos α =
      Real.cos (lam / 2) * Real.sin (μ / 2) + Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2))
    (hsinα : Real.sin (θ / 2) * Real.sin α = Real.sin β * Real.sin (lam / 2)) :
    floquetF3Symm μ β lam = Matrix.rodrigues ![0, -Real.sin α, Real.cos α] θ := by
  have hcosθ : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsinθ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  set c := Real.cos (θ / 2); set s := Real.sin (θ / 2)
  set cα := Real.cos α; set sα := Real.sin α
  have hβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
  have hlam : Real.cos (lam / 2) ^ 2 = 1 - Real.sin (lam / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (lam / 2)]
  have hμ : Real.cos (μ / 2) ^ 2 = 1 - Real.sin (μ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (μ / 2)]
  have hrod : Matrix.rodrigues ![0, -sα, cα] θ =
      Matrix.of
        ![![1 - 2 * (s * sα) ^ 2 - 2 * (s * cα) ^ 2, -2 * c * (s * cα), -2 * c * (s * sα)],
          ![2 * c * (s * cα), 1 - 2 * (s * cα) ^ 2, -2 * (s * sα) * (s * cα)],
          ![2 * c * (s * sα), -2 * (s * sα) * (s * cα), 1 - 2 * (s * sα) ^ 2]] := by
    rw [Matrix.rodrigues_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [TauCeti.crossProductMatrix_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, reduceIte, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, neg_zero, neg_neg,
        hcosθ, hsinθ] <;> ring
  have hmid : floquetF3Symm μ β lam =
      Matrix.rotZ (μ / 2) * (Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ) *
        Matrix.rotZ (μ / 2) := by
    rw [floquetF3Symm_eq]; simp only [Matrix.mul_assoc]
  rw [hmid, rotX_conj_rotZ_eq, Matrix.rotZ_eq, hrod]
  ring_nf at hβ hlam hμ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
      c, s, hθ, hcosα, hsinα] <;>
    ring_nf <;> simp only [hβ, hlam, hμ] <;> ring

/-- `symmAxisUnnorm μ β lam` is a `1`-eigenvector of `floquetF3Symm μ β lam`. -/
theorem floquetF3Symm_mulVec_symmAxisUnnorm (μ β lam : ℝ) :
    floquetF3Symm μ β lam *ᵥ symmAxisUnnorm μ β lam = symmAxisUnnorm μ β lam := by
  have hmid : floquetF3Symm μ β lam =
      Matrix.rotZ (μ / 2) * (Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ) *
        Matrix.rotZ (μ / 2) := by
    rw [floquetF3Symm_eq]; simp only [Matrix.mul_assoc]
  rw [hmid, rotX_conj_rotZ_eq, Matrix.rotZ_eq]
  have hlam : Real.cos (lam / 2) ^ 2 = 1 - Real.sin (lam / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (lam / 2)]
  have hμ : Real.cos (μ / 2) ^ 2 = 1 - Real.sin (μ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (μ / 2)]
  ring_nf at hlam hμ
  ext i
  fin_cases i <;>
    simp only [symmAxisUnnorm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  · ring_nf; rw [hlam]; ring
  · ring_nf; rw [hlam, hμ]; ring
  · ring

private lemma floquetMatrix_eq_conj_floquetF3Symm (μ β φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam =
      Matrix.rotZ (φ + (μ + Real.pi) / 2) * floquetF3Symm μ β lam *
        (Matrix.rotZ (φ + (μ + Real.pi) / 2))ᵀ := by
  have hF3 : floquetF3 μ β lam =
      Matrix.rotZ (μ / 2) * floquetF3Symm μ β lam * (Matrix.rotZ (μ / 2))ᵀ := by
    simp only [floquetF3Symm, ← Matrix.mul_assoc]
    rw [rotZ_mul_transpose, Matrix.one_mul, Matrix.mul_assoc, rotZ_mul_transpose, Matrix.mul_one]
  have hangle : (φ + Real.pi / 2) + μ / 2 = φ + (μ + Real.pi) / 2 := by ring
  rw [floquetMatrix_eq_conj_floquetF3, hF3]
  simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, ← rotZ_add, hangle]
  simp only [← Matrix.mul_assoc, ← rotZ_add, hangle]

/-- Main Appendix B Rodrigues representation theorem: whenever `(θ, α)` satisfies the half-angle
and axis-angle equations, `floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam` equals the Rodrigues
rotation `Matrix.rodrigues (floquetAxis φ μ α) θ`. -/
theorem floquetMatrix_eq_rodrigues (μ β φ lam θ α : ℝ)
    (hθ : Real.cos (θ / 2) =
      Real.cos (lam / 2) * Real.cos (μ / 2) - Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2))
    (hcosα : Real.sin (θ / 2) * Real.cos α =
      Real.cos (lam / 2) * Real.sin (μ / 2) + Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2))
    (hsinα : Real.sin (θ / 2) * Real.sin α = Real.sin β * Real.sin (lam / 2)) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam =
      Matrix.rodrigues (floquetAxis φ μ α) θ := by
  have hQ : Matrix.rotZ (φ + (μ + Real.pi) / 2) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.rotZ_mem_specialOrthogonalGroup _
  rw [floquetMatrix_eq_conj_floquetF3Symm,
    floquetF3Symm_eq_rodrigues_of_half_angles μ β lam θ α hθ hcosα hsinα,
    Matrix.rodrigues_conj hQ, floquetAxis]

/-- Appendix B non-degeneracy: when `0 < β < π` and `μ` is not an integer multiple of `2π`,
`cosHalfTheta(μ, β, λ)² < 1` for every `λ ∈ ℝ`. -/
theorem cos_half_theta_sq_lt_one {μ β : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m) (lam : ℝ) :
    cosHalfTheta μ β lam ^ 2 < 1 := by
  classical
  have hnorm := symmAxisUnnorm_dot_self μ β lam
  have hsum : 1 - cosHalfTheta μ β lam ^ 2 =
      (-Real.sin β * Real.sin (lam / 2)) ^ 2 +
        (Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2)) ^ 2 := by
    simp only [cosHalfTheta, ← hnorm, symmAxisUnnorm, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    ring
  have hpos : 0 < (-Real.sin β * Real.sin (lam / 2)) ^ 2 +
      (Real.cos (lam / 2) * Real.sin (μ / 2) +
        Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2)) ^ 2 := by
    by_cases hsl : Real.sin (lam / 2) = 0
    · have hcl : Real.cos (lam / 2) ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq (lam / 2); rw [hsl] at hsc; linarith
      have hsm : Real.sin (μ / 2) ≠ 0 := fun h0 ↦ by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0; exact hμ ⟨m, by linarith⟩
      rw [hsl]
      have heq : (-Real.sin β * 0) ^ 2 +
          (Real.cos (lam / 2) * Real.sin (μ / 2) + Real.cos β * 0 * Real.cos (μ / 2)) ^ 2 =
          Real.cos (lam / 2) ^ 2 * Real.sin (μ / 2) ^ 2 := by ring
      rw [heq, hcl, one_mul]
      exact sq_pos_of_ne_zero hsm
    · have hne : -Real.sin β * Real.sin (lam / 2) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ).ne') hsl
      nlinarith [sq_pos_of_ne_zero hne,
        sq_nonneg (Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2))]
  linarith

/-- Non-degeneracy of the rotation angle: if `cos(θ/2) = cosHalfTheta μ β lam` with `0 < β < π`
and `μ ∉ 2πℤ`, then `sin(θ/2) ≠ 0`. -/
theorem sin_half_theta_ne_zero {μ β lam θ : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m) (hθ : Real.cos (θ / 2) = cosHalfTheta μ β lam) :
    Real.sin (θ / 2) ≠ 0 := by
  have hlt := cos_half_theta_sq_lt_one hβ0 hβπ hμ lam
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [hθ] at hsc
  intro h0; rw [h0] at hsc; nlinarith

private lemma floquetF3Symm_diag_sum (μ β lam : ℝ) :
    floquetF3Symm μ β lam 0 0 + floquetF3Symm μ β lam 1 1 + floquetF3Symm μ β lam 2 2 =
      4 * cosHalfTheta μ β lam ^ 2 - 1 := by
  have hmid : floquetF3Symm μ β lam =
      Matrix.rotZ (μ / 2) * (Matrix.rotX β * Matrix.rotZ lam * (Matrix.rotX β)ᵀ) *
        Matrix.rotZ (μ / 2) := by
    rw [floquetF3Symm_eq]; simp only [Matrix.mul_assoc]
  rw [hmid, rotX_conj_rotZ_eq, Matrix.rotZ_eq, cosHalfTheta_def]
  have hβ : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
  have hlam : Real.cos (lam / 2) ^ 2 = 1 - Real.sin (lam / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (lam / 2)]
  have hμ : Real.cos (μ / 2) ^ 2 = 1 - Real.sin (μ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (μ / 2)]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  ring_nf at hβ hlam hμ ⊢
  simp only [hβ, hlam, hμ]
  ring

/-- Non-degeneracy of the Floquet matrix: for `0 < β < π` and `μ ∉ 2πℤ`, the Floquet matrix is
never the identity matrix `1`. -/
theorem floquetMatrix_ne_one {μ β : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hμ : ¬ ∃ m : ℤ, μ = 2 * Real.pi * m) (φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam ≠ 1 := by
  intro heq
  have hconj := floquetMatrix_eq_conj_floquetF3Symm μ β φ lam
  rw [heq] at hconj
  set Q := Matrix.rotZ (φ + (μ + Real.pi) / 2)
  have hF : floquetF3Symm μ β lam = 1 := by
    calc floquetF3Symm μ β lam
        = (Qᵀ * Q) * floquetF3Symm μ β lam * (Qᵀ * Q) := by
            rw [rotZ_transpose_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Q * floquetF3Symm μ β lam * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * 1 * Q := by rw [← hconj]
      _ = 1 := by rw [Matrix.mul_one, rotZ_transpose_mul]
  have hsum := floquetF3Symm_diag_sum μ β lam
  rw [hF] at hsum
  simp only [Matrix.one_apply_eq] at hsum
  linarith [cos_half_theta_sq_lt_one hβ0 hβπ hμ lam]

/-! ### 4. Appendix C: `±` Branches and `λ ↦ λ ± 2π` Holonomy Shifts -/

/-- The `+` branch rotation angle `θ_+(μ, β, λ)` on `λ ∈ (0, 2π)` via the spherical triangle
`P₁ P₂ P₃` with sides `λ/2`, `μ/2` and included angle `π - β`. -/
noncomputable def thetaPlus (μ β lam : ℝ) : ℝ :=
  2 * EuclideanGeometry.sphericalSASThirdSide (lam / 2) (μ / 2) (Real.pi - β)

/-- Unfolding lemma for `thetaPlus`. -/
theorem thetaPlus_def (μ β lam : ℝ) :
    thetaPlus μ β lam =
      2 * EuclideanGeometry.sphericalSASThirdSide (lam / 2) (μ / 2) (Real.pi - β) := by rfl

/-- The `+` branch polar axis angle `α_+(μ, β, λ)` on `λ ∈ (0, 2π)` via spherical SAS
trigonometry. -/
noncomputable def alphaPlus (μ β lam : ℝ) : ℝ :=
  EuclideanGeometry.sphericalSASAngle (lam / 2) (μ / 2) (Real.pi - β)

/-- Unfolding lemma for `alphaPlus`. -/
theorem alphaPlus_def (μ β lam : ℝ) :
    alphaPlus μ β lam =
      EuclideanGeometry.sphericalSASAngle (lam / 2) (μ / 2) (Real.pi - β) := by rfl

/-- The `-` branch rotation angle `θ_-(μ, β, λ) = 4π - θ_+(μ, β, λ)`. -/
noncomputable def thetaMinus (μ β lam : ℝ) : ℝ :=
  4 * Real.pi - thetaPlus μ β lam

/-- Unfolding lemma for `thetaMinus`. -/
theorem thetaMinus_def (μ β lam : ℝ) :
    thetaMinus μ β lam = 4 * Real.pi - thetaPlus μ β lam := by rfl

/-- The `-` branch polar axis angle `α_-(μ, β, λ) = α_+(μ, β, λ) + π`. -/
noncomputable def alphaMinus (μ β lam : ℝ) : ℝ :=
  alphaPlus μ β lam + Real.pi

/-- Unfolding lemma for `alphaMinus`. -/
theorem alphaMinus_def (μ β lam : ℝ) :
    alphaMinus μ β lam = alphaPlus μ β lam + Real.pi := by rfl

/-- Range `0 < θ_+(μ, β, λ) < 2π` for `μ, λ ∈ (0, 2π)` and `β ∈ (0, π)`. -/
theorem thetaPlus_mem_Ioo {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    thetaPlus μ β lam ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hc := EuclideanGeometry.sphericalSASThirdSide_mem_Ioo
    (by linarith : 0 < lam / 2) (by linarith : lam / 2 < Real.pi)
    (by linarith : 0 < μ / 2) (by linarith : μ / 2 < Real.pi)
    (by linarith : 0 < Real.pi - β) (by linarith : Real.pi - β < Real.pi)
  rw [thetaPlus_def]
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- Range `0 < α_+(μ, β, λ) < π` for `μ, λ ∈ (0, 2π)` and `β ∈ (0, π)`. -/
theorem alphaPlus_mem_Ioo {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    alphaPlus μ β lam ∈ Set.Ioo 0 Real.pi :=
  EuclideanGeometry.sphericalSASAngle_mem_Ioo
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- `(thetaPlus, alphaPlus)` satisfies the Floquet half-angle and axis-angle equations on
`(0, 2π) × (0, π) × (0, 2π)`. -/
theorem thetaPlus_alphaPlus_equations {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    Real.cos (thetaPlus μ β lam / 2) =
        Real.cos (lam / 2) * Real.cos (μ / 2) -
          Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2) ∧
      Real.sin (thetaPlus μ β lam / 2) * Real.cos (alphaPlus μ β lam) =
        Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2) ∧
      Real.sin (thetaPlus μ β lam / 2) * Real.sin (alphaPlus μ β lam) =
        Real.sin β * Real.sin (lam / 2) := by
  have ha : 0 < lam / 2 := by linarith
  have ha' : lam / 2 < Real.pi := by linarith
  have hb : 0 < μ / 2 := by linarith
  have hb' : μ / 2 < Real.pi := by linarith
  have hC : 0 < Real.pi - β := by linarith
  have hC' : Real.pi - β < Real.pi := by linarith
  have hc_mem := EuclideanGeometry.sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_pos : 0 < Real.sin (EuclideanGeometry.sphericalSASThirdSide (lam / 2) (μ / 2)
      (Real.pi - β)) := Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hhalf : thetaPlus μ β lam / 2 =
      EuclideanGeometry.sphericalSASThirdSide (lam / 2) (μ / 2) (Real.pi - β) := by
    rw [thetaPlus_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hhalf, EuclideanGeometry.cos_sphericalSASThirdSide ha ha' hb hb' hC hC',
      EuclideanGeometry.sphericalCosRule_def, Real.cos_pi_sub]; ring
  · rw [hhalf, alphaPlus_def, EuclideanGeometry.cos_sphericalSASAngle ha ha' hb hb' hC hC',
      mul_div_cancel₀ _ hsin_pos.ne', Real.cos_pi_sub]; ring
  · rw [hhalf, alphaPlus_def, EuclideanGeometry.sin_sphericalSASAngle ha ha' hb hb' hC hC',
      mul_div_cancel₀ _ hsin_pos.ne', Real.sin_pi_sub]; ring

/-- Spherical law of sines for the `+` branch:
`sin(π - β) / sin(θ_+/2) = sin(α_+) / sin(λ/2)`. -/
theorem alphaPlus_spherical_law_of_sines {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    Real.sin (Real.pi - β) / Real.sin (thetaPlus μ β lam / 2) =
      Real.sin (alphaPlus μ β lam) / Real.sin (lam / 2) := by
  have hhalf : thetaPlus μ β lam / 2 =
      EuclideanGeometry.sphericalSASThirdSide (lam / 2) (μ / 2) (Real.pi - β) := by
    rw [thetaPlus_def]; ring
  rw [hhalf, alphaPlus_def]
  exact (EuclideanGeometry.spherical_law_of_sines
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).symm

/-- Strict monotonicity of `λ ↦ α_+(μ, β, λ)` on `(0, 2π)` for fixed `μ ∈ (0, 2π)` and
`β ∈ (0, π)`. -/
theorem strictMonoOn_alphaPlus {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) :
    StrictMonoOn (fun lam ↦ alphaPlus μ β lam) (Set.Ioo 0 (2 * Real.pi)) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have hmono := EuclideanGeometry.strictMonoOn_sphericalSASAngle
    (by linarith : 0 < μ / 2) (by linarith : μ / 2 < Real.pi)
    (by linarith : 0 < Real.pi - β) (by linarith : Real.pi - β < Real.pi)
  exact hmono ⟨by linarith [hl₁.1], by linarith [hl₁.2]⟩
    ⟨by linarith [hl₂.1], by linarith [hl₂.2]⟩ (by linarith)

/-- Range `2π < θ_-(μ, β, λ) < 4π` and `π < α_-(μ, β, λ) < 2π` on the `-` branch. -/
theorem thetaMinus_alphaMinus_mem_Ioo {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    thetaMinus μ β lam ∈ Set.Ioo (2 * Real.pi) (4 * Real.pi) ∧
      alphaMinus μ β lam ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  have hθ := thetaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  have hα := alphaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  rw [thetaMinus_def, alphaMinus_def]
  exact ⟨⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ⟨by linarith [hα.1], by linarith [hα.2]⟩⟩

/-- `(thetaMinus, alphaMinus)` also satisfies the Floquet half-angle and axis-angle equations. -/
theorem thetaMinus_alphaMinus_equations {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    Real.cos (thetaMinus μ β lam / 2) =
        Real.cos (lam / 2) * Real.cos (μ / 2) -
          Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2) ∧
      Real.sin (thetaMinus μ β lam / 2) * Real.cos (alphaMinus μ β lam) =
        Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2) ∧
      Real.sin (thetaMinus μ β lam / 2) * Real.sin (alphaMinus μ β lam) =
        Real.sin β * Real.sin (lam / 2) := by
  obtain ⟨h1, h2, h3⟩ := thetaPlus_alphaPlus_equations hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  have hhalf : thetaMinus μ β lam / 2 = (-thetaPlus μ β lam / 2) + 2 * Real.pi := by
    rw [thetaMinus_def]; ring
  have hcos_m : Real.cos (thetaMinus μ β lam / 2) = Real.cos (thetaPlus μ β lam / 2) := by
    rw [hhalf, Real.cos_add_two_pi, neg_div, Real.cos_neg]
  have hsin_m : Real.sin (thetaMinus μ β lam / 2) = -Real.sin (thetaPlus μ β lam / 2) := by
    rw [hhalf, Real.sin_add_two_pi, neg_div, Real.sin_neg]
  refine ⟨by rw [hcos_m, h1], ?_, ?_⟩
  · rw [hsin_m, alphaMinus_def, Real.cos_add_pi, neg_mul_neg, h2]
  · rw [hsin_m, alphaMinus_def, Real.sin_add_pi, neg_mul_neg, h3]

/-- Shifting `α` by `+π` reverses `floquetAxis`. -/
theorem floquetAxis_add_pi (φ μ α : ℝ) :
    floquetAxis φ μ (α + Real.pi) = -floquetAxis φ μ α := by
  rw [floquetAxis_eq, floquetAxis_eq]
  ext i
  fin_cases i <;> simp [Real.sin_add_pi, Real.cos_add_pi]

/-- Shifting `α` by `-π` reverses `floquetAxis`. -/
theorem floquetAxis_sub_pi (φ μ α : ℝ) :
    floquetAxis φ μ (α - Real.pi) = -floquetAxis φ μ α := by
  have h := floquetAxis_add_pi φ μ (α - Real.pi)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- The rotation axes corresponding to the `±` branches point in opposite directions. -/
theorem floquetAxis_alphaMinus (φ μ β lam : ℝ) :
    floquetAxis φ μ (alphaMinus μ β lam) = -floquetAxis φ μ (alphaPlus μ β lam) := by
  rw [alphaMinus_def, floquetAxis_add_pi]

/-- Continuous global rotation-angle branch `θ(μ, β, λ)` extended across all `λ ∈ ℝ`:
`θ(μ, β, λ) = 2 arccos(cosHalfTheta μ β λ)`, agreeing with `thetaPlus` on `(0, 2π)` and with
`thetaMinus(μ, β, λ - 2π) - 2π` on `(2π, 4π)`. -/
noncomputable def thetaBranch (μ β lam : ℝ) : ℝ :=
  2 * Real.arccos (cosHalfTheta μ β lam)

/-- Unfolding lemma for `thetaBranch`. -/
theorem thetaBranch_def (μ β lam : ℝ) :
    thetaBranch μ β lam = 2 * Real.arccos (cosHalfTheta μ β lam) := by rfl

/-- Global polar-angle branch `α(μ, β, λ)` extended across all `λ ∈ ℝ` by matching
`alphaPlus` on `(0, 2π)` with `k * π` shifts across `λ ∈ [2πk, 2π(k + 1))`. -/
noncomputable def alphaBranch (μ β lam : ℝ) : ℝ :=
  let k : ℤ := ⌊lam / (2 * Real.pi)⌋
  let lam0 : ℝ := lam - 2 * Real.pi * (k : ℝ)
  (k : ℝ) * Real.pi +
    Real.arccos
      ((Real.cos (lam0 / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam0 / 2) * Real.cos (μ / 2)) /
        Real.sin (Real.arccos (cosHalfTheta μ β lam0)))

/-- Unfolding lemma for `alphaBranch`. -/
theorem alphaBranch_def (μ β lam : ℝ) :
    alphaBranch μ β lam =
      (⌊lam / (2 * Real.pi)⌋ : ℝ) * Real.pi +
        Real.arccos
          ((Real.cos ((lam - 2 * Real.pi * (⌊lam / (2 * Real.pi)⌋ : ℝ)) / 2) * Real.sin (μ / 2) +
              Real.cos β * Real.sin ((lam - 2 * Real.pi * (⌊lam / (2 * Real.pi)⌋ : ℝ)) / 2) *
                Real.cos (μ / 2)) /
            Real.sin (Real.arccos
              (cosHalfTheta μ β (lam - 2 * Real.pi * (⌊lam / (2 * Real.pi)⌋ : ℝ))))) := by rfl

/-- Boundary values of `thetaBranch` and `alphaBranch` at `λ = 0` and `λ = 2π`. -/
theorem thetaBranch_alphaBranch_endpoints {μ β : ℝ} (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) :
    thetaBranch μ β 0 = μ ∧ alphaBranch μ β 0 = 0 ∧
      thetaBranch μ β (2 * Real.pi) = 2 * Real.pi - μ ∧
      alphaBranch μ β (2 * Real.pi) = Real.pi := by
  have hμ_le : μ / 2 ≤ Real.pi := by linarith
  have hμ_nn : 0 ≤ μ / 2 := by linarith
  have hsin_μ : 0 < Real.sin (μ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc0 : cosHalfTheta μ β 0 = Real.cos (μ / 2) := by simp [cosHalfTheta_def]
  have hc2π : cosHalfTheta μ β (2 * Real.pi) = -Real.cos (μ / 2) := by
    rw [cosHalfTheta_def, show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
  have hθ0 : thetaBranch μ β 0 = μ := by
    rw [thetaBranch_def, hc0, Real.arccos_cos hμ_nn hμ_le]; ring
  have hθ2π : thetaBranch μ β (2 * Real.pi) = 2 * Real.pi - μ := by
    rw [thetaBranch_def, hc2π, Real.arccos_neg, Real.arccos_cos hμ_nn hμ_le]; ring
  have hk0 : ⌊(0 : ℝ) / (2 * Real.pi)⌋ = 0 := by simp
  have hk2π : ⌊(2 * Real.pi) / (2 * Real.pi)⌋ = 1 := by
    rw [div_self (by positivity)]; exact Int.floor_one
  have hα0 : alphaBranch μ β 0 = 0 := by
    rw [alphaBranch_def, hk0]
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_div, Real.cos_zero, Real.sin_zero,
      one_mul, mul_zero, zero_mul, add_zero, hc0, Real.arccos_cos hμ_nn hμ_le,
      div_self hsin_μ.ne', Real.arccos_one]
  have hα2π : alphaBranch μ β (2 * Real.pi) = Real.pi := by
    rw [alphaBranch_def, hk2π]
    simp only [Int.cast_one, mul_one, sub_self, one_mul, zero_div, Real.cos_zero,
      Real.sin_zero, one_mul, mul_zero, zero_mul, add_zero, hc0, Real.arccos_cos hμ_nn hμ_le,
      div_self hsin_μ.ne', Real.arccos_one]
  exact ⟨hθ0, hα0, hθ2π, hα2π⟩

/-- Holonomy shift `θ(μ, β, λ + 2π) = 2π - θ(μ, β, λ)`. -/
theorem thetaBranch_add_two_pi (μ β lam : ℝ) :
    thetaBranch μ β (lam + 2 * Real.pi) = 2 * Real.pi - thetaBranch μ β lam := by
  have hc : cosHalfTheta μ β (lam + 2 * Real.pi) = -cosHalfTheta μ β lam := by
    have hhalf : (lam + 2 * Real.pi) / 2 = lam / 2 + Real.pi := by ring
    rw [cosHalfTheta_def, cosHalfTheta_def, hhalf, Real.cos_add_pi, Real.sin_add_pi]; ring
  rw [thetaBranch_def, thetaBranch_def, hc, Real.arccos_neg]; ring

/-- Holonomy shift `θ(μ, β, λ - 2π) = 2π - θ(μ, β, λ)`. -/
theorem thetaBranch_sub_two_pi (μ β lam : ℝ) :
    thetaBranch μ β (lam - 2 * Real.pi) = 2 * Real.pi - thetaBranch μ β lam := by
  have h := thetaBranch_add_two_pi μ β (lam - 2 * Real.pi)
  rw [sub_add_cancel] at h; linarith

/-- Holonomy shift `α(μ, β, λ + 2π) = α(μ, β, λ) + π`. -/
theorem alphaBranch_add_two_pi (μ β lam : ℝ) :
    alphaBranch μ β (lam + 2 * Real.pi) = alphaBranch μ β lam + Real.pi := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (lam + 2 * Real.pi) / (2 * Real.pi) = lam / (2 * Real.pi) + 1 := by field_simp
  have hk : ⌊(lam + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊lam / (2 * Real.pi)⌋ + 1 := by
    rw [hdiv, Int.floor_add_one]
  have hrem : (lam + 2 * Real.pi) - 2 * Real.pi * ((⌊lam / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) =
      lam - 2 * Real.pi * (⌊lam / (2 * Real.pi)⌋ : ℝ) := by push_cast; ring
  dsimp only [alphaBranch]
  rw [hk, hrem]; push_cast; ring

/-- Holonomy shift `α(μ, β, λ - 2π) = α(μ, β, λ) - π`. -/
theorem alphaBranch_sub_two_pi (μ β lam : ℝ) :
    alphaBranch μ β (lam - 2 * Real.pi) = alphaBranch μ β lam - Real.pi := by
  have h := alphaBranch_add_two_pi μ β (lam - 2 * Real.pi)
  rw [sub_add_cancel] at h; linarith

private lemma neg_one_zpow_two_mul (m : ℤ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [zpow_mul]; norm_num

private lemma not_exists_two_pi_mul_of_Ioo {μ : ℝ} (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) :
    ¬ ∃ m : ℤ, μ = 2 * Real.pi * m := by
  rintro ⟨m, rfl⟩
  have hm0 : (0 : ℤ) < m := by
    by_contra hle
    have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast Int.not_lt.mp hle
    nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) hm_le]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm0
  nlinarith [Real.pi_pos]

/-- Global Floquet half-angle and axis-angle equations for `(thetaBranch, alphaBranch)` across
all `λ ∈ ℝ` when `μ ∈ (0, 2π)` and `β ∈ (0, π)`. -/
theorem thetaBranch_alphaBranch_equations {μ β : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi) (lam : ℝ) :
    Real.cos (thetaBranch μ β lam / 2) =
        Real.cos (lam / 2) * Real.cos (μ / 2) -
          Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2) ∧
      Real.sin (thetaBranch μ β lam / 2) * Real.cos (alphaBranch μ β lam) =
        Real.cos (lam / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam / 2) * Real.cos (μ / 2) ∧
      Real.sin (thetaBranch μ β lam / 2) * Real.sin (alphaBranch μ β lam) =
        Real.sin β * Real.sin (lam / 2) := by
  have hμ_not_2π := not_exists_two_pi_mul_of_Ioo hμ0 hμ2π
  have hlt := cos_half_theta_sq_lt_one hβ0 hβπ hμ_not_2π lam
  have hc_bounds : cosHalfTheta μ β lam ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hhalf : thetaBranch μ β lam / 2 = Real.arccos (cosHalfTheta μ β lam) := by
    rw [thetaBranch_def]; ring
  have hcos_θ : Real.cos (thetaBranch μ β lam / 2) = cosHalfTheta μ β lam := by
    rw [hhalf, Real.cos_arccos hc_bounds.1 hc_bounds.2]
  set k : ℤ := ⌊lam / (2 * Real.pi)⌋
  set lam0 : ℝ := lam - 2 * Real.pi * (k : ℝ)
  have h2π_pos : 0 < 2 * Real.pi := by positivity
  have hlam0_nonneg : 0 ≤ lam0 := by
    have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (lam / (2 * Real.pi))) h2π_pos.le
    rw [mul_div_cancel₀ _ h2π_pos.ne'] at hmul; dsimp [lam0, k]; linarith
  have hlam0_lt : lam0 < 2 * Real.pi := by
    have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (lam / (2 * Real.pi))) h2π_pos
    rw [mul_div_cancel₀ _ h2π_pos.ne'] at hmul; dsimp [lam0, k]; linarith
  have hlam_decomp : lam / 2 = lam0 / 2 + (k : ℝ) * Real.pi := by dsimp [lam0]; ring
  have hpm : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [show k = 2 * m by omega, neg_one_zpow_two_mul]
    · right; rw [hm, zpow_add₀ (by norm_num), zpow_one, neg_one_zpow_two_mul]; norm_num
  have hc_lam0 : cosHalfTheta μ β lam0 = (-1 : ℝ) ^ k * cosHalfTheta μ β lam := by
    rw [cosHalfTheta_def, cosHalfTheta_def, hlam_decomp, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi]
    rcases hpm with h | h <;> rw [h] <;> ring
  have hsin_eq : Real.sin (Real.arccos (cosHalfTheta μ β lam0)) =
      Real.sin (thetaBranch μ β lam / 2) := by
    rw [hhalf, hc_lam0]
    rcases hpm with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, Real.arccos_neg, Real.sin_pi_sub]
  have hlt0 := cos_half_theta_sq_lt_one hβ0 hβπ hμ_not_2π lam0
  have hsin0_pos : 0 < Real.sin (Real.arccos (cosHalfTheta μ β lam0)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by nlinarith))
      (Real.arccos_lt_pi.mpr (by nlinarith))
  have hpyth0 : Real.sin (Real.arccos (cosHalfTheta μ β lam0)) ^ 2 =
      (-Real.sin β * Real.sin (lam0 / 2)) ^ 2 +
        (Real.cos (lam0 / 2) * Real.sin (μ / 2) +
          Real.cos β * Real.sin (lam0 / 2) * Real.cos (μ / 2)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.arccos (cosHalfTheta μ β lam0))
    rw [Real.cos_arccos (by nlinarith) (by nlinarith)] at hsc
    have hnorm := symmAxisUnnorm_dot_self μ β lam0
    rw [← cosHalfTheta_def] at hnorm
    simp only [symmAxisUnnorm, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at hnorm
    linarith
  set num := Real.cos (lam0 / 2) * Real.sin (μ / 2) +
    Real.cos β * Real.sin (lam0 / 2) * Real.cos (μ / 2)
  set den := Real.sin (Real.arccos (cosHalfTheta μ β lam0))
  have hquot_sq : (num / den) ^ 2 + (Real.sin β * Real.sin (lam0 / 2) / den) ^ 2 = 1 := by
    have hne : den ≠ 0 := hsin0_pos.ne'
    field_simp; nlinarith [hpyth0]
  have hquot_bounds : num / den ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (Real.sin β * Real.sin (lam0 / 2) / den)],
     by nlinarith [sq_nonneg (Real.sin β * Real.sin (lam0 / 2) / den)]⟩
  have hα_eq : alphaBranch μ β lam = Real.arccos (num / den) + (k : ℝ) * Real.pi := by
    dsimp [alphaBranch, k, lam0, num, den]; ring
  refine ⟨by rw [hcos_θ, cosHalfTheta_def], ?_, ?_⟩
  · rw [← hsin_eq, hα_eq, Real.cos_add_int_mul_pi]
    rw [Real.cos_arccos hquot_bounds.1 hquot_bounds.2, hlam_decomp, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi]
    have hcancel : den * ((-1 : ℝ) ^ k * (num / den)) = (-1 : ℝ) ^ k * num := by
      field_simp [hsin0_pos.ne']
    rw [hcancel]; dsimp [num]; ring
  · rw [← hsin_eq, hα_eq, Real.sin_add_int_mul_pi]
    have hsβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
    have hsl0_nn : 0 ≤ Real.sin (lam0 / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hy0_nn : 0 ≤ Real.sin β * Real.sin (lam0 / 2) / den := by positivity
    have hsin_arccos_nn : 0 ≤ Real.sin (Real.arccos (num / den)) :=
      Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hsin_arccos_sq : Real.sin (Real.arccos (num / den)) ^ 2 =
        (Real.sin β * Real.sin (lam0 / 2) / den) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.arccos (num / den))
      rw [Real.cos_arccos hquot_bounds.1 hquot_bounds.2] at hsc; linarith
    have hsin_arccos : Real.sin (Real.arccos (num / den)) =
        Real.sin β * Real.sin (lam0 / 2) / den := by nlinarith
    rw [hsin_arccos, hlam_decomp, Real.sin_add_int_mul_pi]
    field_simp [hsin0_pos.ne']

/-- `thetaBranch` agrees with `thetaPlus` on `(0, 2π) × (0, π) × (0, 2π)`. -/
theorem thetaBranch_eq_thetaPlus {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    thetaBranch μ β lam = thetaPlus μ β lam := by
  have hθ_mem := thetaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  have hhalf_mem : thetaPlus μ β lam / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  have htb_mem : thetaBranch μ β lam / 2 ∈ Set.Icc 0 Real.pi := by
    rw [thetaBranch_def, mul_div_cancel_left₀ _ (by norm_num)]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_eq : Real.cos (thetaBranch μ β lam / 2) = Real.cos (thetaPlus μ β lam / 2) := by
    rw [(thetaBranch_alphaBranch_equations hμ0 hμ2π hβ0 hβπ lam).1,
      (thetaPlus_alphaPlus_equations hμ0 hμ2π hβ0 hβπ hlam0 hlam2π).1]
  linarith [Real.injOn_cos htb_mem hhalf_mem hcos_eq]

/-- `alphaBranch` agrees with `alphaPlus` on `(0, 2π) × (0, π) × (0, 2π)`. -/
theorem alphaBranch_eq_alphaPlus {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0 : 0 < lam) (hlam2π : lam < 2 * Real.pi) :
    alphaBranch μ β lam = alphaPlus μ β lam := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hk : ⌊lam / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_iff.mpr
      ⟨by simp [div_nonneg hlam0.le h2π.le], by simp [(div_lt_one h2π).mpr hlam2π]⟩
  have hα_mem : alphaBranch μ β lam ∈ Set.Icc 0 Real.pi := by
    rw [alphaBranch_def, hk]; simp only [Int.cast_zero, zero_mul, zero_add]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hαp_mem := alphaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  have hθ_mem := thetaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0 hlam2π
  have hsin_ne : Real.sin (thetaPlus μ β lam / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_mem.1]) (by linarith [hθ_mem.2])).ne'
  have heq := (thetaBranch_alphaBranch_equations hμ0 hμ2π hβ0 hβπ lam).2.1
  rw [thetaBranch_eq_thetaPlus hμ0 hμ2π hβ0 hβπ hlam0 hlam2π,
    ← (thetaPlus_alphaPlus_equations hμ0 hμ2π hβ0 hβπ hlam0 hlam2π).2.1] at heq
  exact Real.injOn_cos hα_mem ⟨hαp_mem.1.le, hαp_mem.2.le⟩ (mul_left_cancel₀ hsin_ne heq)

/-- On `(2π, 4π)`, `thetaBranch` equals `thetaMinus(μ, β, λ - 2π) - 2π`. -/
theorem thetaBranch_eq_thetaMinus_sub_two_pi {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam2π : 2 * Real.pi < lam) (hlam4π : lam < 4 * Real.pi) :
    thetaBranch μ β lam = thetaMinus μ β (lam - 2 * Real.pi) - 2 * Real.pi := by
  have h := thetaBranch_sub_two_pi μ β lam
  rw [thetaBranch_eq_thetaPlus hμ0 hμ2π hβ0 hβπ (by linarith) (by linarith)] at h
  rw [thetaMinus_def]; linarith

/-- On `(2π, 4π)`, `alphaBranch` equals `alphaMinus(μ, β, λ - 2π)`. -/
theorem alphaBranch_eq_alphaMinus {μ β lam : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam2π : 2 * Real.pi < lam) (hlam4π : lam < 4 * Real.pi) :
    alphaBranch μ β lam = alphaMinus μ β (lam - 2 * Real.pi) := by
  conv_lhs => rw [show lam = (lam - 2 * Real.pi) + 2 * Real.pi by ring]
  rw [alphaBranch_add_two_pi,
    alphaBranch_eq_alphaPlus hμ0 hμ2π hβ0 hβπ (by linarith) (by linarith), alphaMinus_def]

/-- Reversal of the Floquet rotation axis under `λ ↦ λ + 2π` and `λ ↦ λ - 2π`. -/
theorem floquetAxis_alphaBranch_shift (φ μ β lam : ℝ) :
    floquetAxis φ μ (alphaBranch μ β (lam + 2 * Real.pi)) =
        -floquetAxis φ μ (alphaBranch μ β lam) ∧
      floquetAxis φ μ (alphaBranch μ β (lam - 2 * Real.pi)) =
        -floquetAxis φ μ (alphaBranch μ β lam) := by
  rw [alphaBranch_add_two_pi, alphaBranch_sub_two_pi]
  exact ⟨floquetAxis_add_pi _ _ _, floquetAxis_sub_pi _ _ _⟩

/-! ### 5. Adiabatic Cycles `C₁`, `C₂`, `SU(2)` Lift, and Pulse-Field Threshold -/

/-- Continuity of `λ ↦ thetaBranch μ β lam`. -/
theorem continuous_thetaBranch (μ β : ℝ) : Continuous (thetaBranch μ β) := by
  have hc : Continuous (fun lam : ℝ ↦ cosHalfTheta μ β lam) := by
    have hfun : (fun lam : ℝ ↦ cosHalfTheta μ β lam) = fun lam ↦
        Real.cos (lam / 2) * Real.cos (μ / 2) -
          Real.cos β * Real.sin (lam / 2) * Real.sin (μ / 2) :=
      funext fun lam ↦ cosHalfTheta_def μ β lam
    rw [hfun]
    exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).mul continuous_const).sub
      (((continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)))).mul
        continuous_const)
  have htb : thetaBranch μ β = fun lam ↦ 2 * Real.arccos (cosHalfTheta μ β lam) :=
    funext fun lam ↦ thetaBranch_def μ β lam
  rw [htb]
  exact continuous_const.mul (Real.continuous_arccos.comp hc)

/-- In Cycle `C₁`, rotating `φ ↦ φ + 2π` leaves `pulseAxis β φ` unchanged. -/
theorem pulseAxis_add_two_pi (β φ : ℝ) : pulseAxis β (φ + 2 * Real.pi) = pulseAxis β φ := by
  rw [pulseAxis_eq, pulseAxis_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- In Cycle `C₁`, `floquetMatrix` is `2π`-periodic in `φ`. -/
theorem floquetMatrix_periodic_phi (μ β φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β (φ + 2 * Real.pi)) μ lam =
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam := by
  rw [pulseAxis_add_two_pi]

/-- In Cycle `C₁`, the rotation axis `n` makes one revolution around the `z`-axis and returns to
its initial vector (`floquetAxis (φ + 2π) μ α = floquetAxis φ μ α`), preserving `I(n) = n · S`. -/
theorem floquetAxis_add_two_pi_phi (φ μ α : ℝ) :
    floquetAxis (φ + 2 * Real.pi) μ α = floquetAxis φ μ α := by
  rw [floquetAxis_eq, floquetAxis_eq,
    show φ + 2 * Real.pi + μ / 2 = (φ + μ / 2) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Non-degeneracy of `α` in Sec. 5.1-2: if `0 < β < π` and `λ ∉ 2πℤ`, then `α ∉ πℤ`. -/
theorem alpha_not_int_mul_pi {β lam θ α : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam : ¬ ∃ m : ℤ, lam = 2 * Real.pi * m)
    (hsinα : Real.sin (θ / 2) * Real.sin α = Real.sin β * Real.sin (lam / 2)) :
    ¬ ∃ k : ℤ, α = k * Real.pi := by
  rintro ⟨k, rfl⟩
  rw [Real.sin_int_mul_pi, mul_zero] at hsinα
  have hsl : Real.sin (lam / 2) ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0; exact hlam ⟨m, by linarith⟩
  exact mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ).ne' hsl hsinα.symm

/-- Cycle `C₁` interior subcase (`|θ_vec| < π`, i.e. `normalizeAngle θ ≠ π`): the angle vector
`φ ↦ angleVectorOfAxisAngle (floquetAxis φ μ α) θ` is continuous, `2π`-periodic, stays strictly
inside the open ball `{v | v ⬝ᵥ v < π ^ 2}` (hence `ν(C₁) = 0`), and contracts to `0` inside the
open ball via `(1 - s) • v(φ)`. -/
theorem cycleC1_openBall (μ θ α : ℝ) (hθ_ne : normalizeAngle θ ≠ Real.pi) :
    let v : ℝ → Fin 3 → ℝ := fun φ ↦ angleVectorOfAxisAngle (floquetAxis φ μ α) θ
    Continuous v ∧ (∀ φ, v (φ + 2 * Real.pi) = v φ) ∧
      (∀ φ, v φ ⬝ᵥ v φ < Real.pi ^ 2) ∧
      (∀ φ, Matrix.angleVectorRot (v φ) = Matrix.rodrigues (floquetAxis φ μ α) θ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ φ,
        ((1 - s) • v φ) ⬝ᵥ ((1 - s) • v φ) < Real.pi ^ 2) := by
  classical
  have hcont_ax : Continuous (fun φ : ℝ ↦ floquetAxis φ μ α) := by
    have hfun : (fun φ ↦ floquetAxis φ μ α) = fun φ ↦
        ![Real.cos (φ + μ / 2) * Real.sin α,
          Real.sin (φ + μ / 2) * Real.sin α, Real.cos α] :=
      funext fun φ ↦ floquetAxis_eq φ μ α
    rw [hfun]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (Real.continuous_cos.comp (continuous_id.add continuous_const)).mul continuous_const
    · exact (Real.continuous_sin.comp (continuous_id.add continuous_const)).mul continuous_const
    · exact continuous_const
  have hnorm_lt : ∀ φ, angleVectorOfAxisAngle (floquetAxis φ μ α) θ ⬝ᵥ
      angleVectorOfAxisAngle (floquetAxis φ μ α) θ < Real.pi ^ 2 :=
    fun φ ↦ angleVectorOfAxisAngle_dot_lt_pi_sq (floquetAxis_dot_self φ μ α) hθ_ne
  refine ⟨?_, fun φ ↦ ?_, hnorm_lt,
    fun φ ↦ angleVectorRot_angleVectorOfAxisAngle (floquetAxis_dot_self φ μ α) θ,
    fun s hs φ ↦ ?_⟩
  · by_cases hle : normalizeAngle θ ≤ Real.pi
    · have hfun_v : (fun φ ↦ angleVectorOfAxisAngle (floquetAxis φ μ α) θ) =
          fun φ ↦ normalizeAngle θ • floquetAxis φ μ α :=
        funext fun φ ↦ by
          rw [angleVectorOfAxisAngle_apply, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
      rw [hfun_v]
      exact (continuous_const (y := normalizeAngle θ)).smul hcont_ax
    · have hfun_v : (fun φ ↦ angleVectorOfAxisAngle (floquetAxis φ μ α) θ) =
          fun φ ↦ -(2 * Real.pi - normalizeAngle θ) • floquetAxis φ μ α :=
        funext fun φ ↦ by
          rw [angleVectorOfAxisAngle_apply, ite_eq_right_iff.mpr fun h ↦ (hle h).elim, neg_smul]
      rw [hfun_v]
      exact (continuous_const (y := -(2 * Real.pi - normalizeAngle θ))).smul hcont_ax
  · simp only [angleVectorOfAxisAngle_apply, floquetAxis_add_two_pi_phi]
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hle1 : (1 - s) * (1 - s) ≤ 1 := by nlinarith [hs.1, hs.2]
    have hdot_nn : 0 ≤ angleVectorOfAxisAngle (floquetAxis φ μ α) θ ⬝ᵥ
        angleVectorOfAxisAngle (floquetAxis φ μ α) θ := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (angleVectorOfAxisAngle (floquetAxis φ μ α) θ 0),
        sq_nonneg (angleVectorOfAxisAngle (floquetAxis φ μ α) θ 1),
        sq_nonneg (angleVectorOfAxisAngle (floquetAxis φ μ α) θ 2)]
    nlinarith [hnorm_lt φ]

private lemma coe_toSO3_torusExp (t : ℝ) :
    (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp t) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.rotZ (-2 * t) := by
  rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom, Matrix.rotZ_eq]
  have hz : ((Circle.exp t : ℂ) ^ 2) = Circle.exp (2 * t) := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]
  rw [hz, Circle.coe_exp]
  have hre : (Complex.exp (↑(2 * t) * Complex.I)).re = Real.cos (-2 * t) := by
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
    simp [Real.cos_neg]
  have him : (Complex.exp (↑(2 * t) * Complex.I)).im = -Real.sin (-2 * t) := by
    rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re]
    simp [Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, hre, him, neg_neg]

/-- Cycle `C₁` `SU(2)` lift (covering Sec. 5.1-4 including `|θ_vec| = π`): for every `(μ, β, lam)`
and initial `φ₀`, the `SO(3)` loop `t ↦ floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2π t)) μ lam`
lifts continuously to a closed loop `g : ℝ → TauCeti.SU2` (`g 0 = g 1`), proving the `SO(3)` loop
represents the trivial element (`γ² ~ e`, contractible in `SO(3)`). -/
theorem cycleC1_su2_lift (μ β φ₀ lam : ℝ) :
    ∃ g : ℝ → TauCeti.SU2, Continuous g ∧ g 0 = g 1 ∧
      ∀ t : ℝ, (TauCeti.SU2.toSO3 (g t) : Matrix (Fin 3) (Fin 3) ℝ) =
        floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2 * Real.pi * t)) μ lam := by
  have hF₀ : floquetMatrix ![0, 0, 1] (pulseAxis β φ₀) μ lam ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    floquetMatrix_mem_specialOrthogonalGroup e3_dot_self (pulseAxis_dot_self β φ₀) μ lam
  obtain ⟨g₀, hg₀⟩ := TauCeti.SU2.toSO3_surjective ⟨_, hF₀⟩
  let u : ℝ → TauCeti.SU2 := fun t ↦ TauCeti.SU2.torusExp (-Real.pi * t)
  let g : ℝ → TauCeti.SU2 := fun t ↦ u t * g₀ * (u t)⁻¹
  refine ⟨g, ?_, ?_, fun t ↦ ?_⟩
  · have hu : Continuous u :=
      TauCeti.SU2.continuous_torusExp.comp (continuous_const.mul continuous_id)
    exact (hu.mul continuous_const).mul hu.inv
  · have hu0 : u 0 = 1 := by simp [u, TauCeti.SU2.torusExp_zero]
    have hu1_center : u 1 ∈ Subgroup.center TauCeti.SU2 := by
      rw [← TauCeti.SU2.ker_toSO3, MonoidHom.mem_ker, TauCeti.SU2.toSO3_torusExp_eq_one_iff]
      exact ⟨-1, by push_cast; ring⟩
    have hcomm : u 1 * g₀ = g₀ * u 1 := (Subgroup.mem_center_iff.mp hu1_center g₀).symm
    change u 0 * g₀ * (u 0)⁻¹ = u 1 * g₀ * (u 1)⁻¹
    rw [hu0, one_mul, inv_one, mul_one, hcomm, mul_inv_cancel_right]
  · have hproj_u : (TauCeti.SU2.toSO3 (u t) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.rotZ (2 * Real.pi * t) := by
      dsimp [u]; rw [coe_toSO3_torusExp]; congr 1; ring
    have hproj_u_inv : (TauCeti.SU2.toSO3 ((u t)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
        (Matrix.rotZ (2 * Real.pi * t))ᵀ := by
      rw [map_inv]
      calc (↑(TauCeti.SU2.toSO3 (u t))⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
          = ↑(TauCeti.SU2.toSO3 (u t))⁻¹ *
              (Matrix.rotZ (2 * Real.pi * t) * (Matrix.rotZ (2 * Real.pi * t))ᵀ) := by
              rw [rotZ_mul_transpose, Matrix.mul_one]
        _ = (↑(TauCeti.SU2.toSO3 (u t))⁻¹ * ↑(TauCeti.SU2.toSO3 (u t))) *
              (Matrix.rotZ (2 * Real.pi * t))ᵀ := by rw [hproj_u, Matrix.mul_assoc]
        _ = (Matrix.rotZ (2 * Real.pi * t))ᵀ := by
              rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mul]
    have hconj : floquetMatrix ![0, 0, 1] (pulseAxis β (φ₀ + 2 * Real.pi * t)) μ lam =
        Matrix.rotZ (2 * Real.pi * t) * floquetMatrix ![0, 0, 1] (pulseAxis β φ₀) μ lam *
          (Matrix.rotZ (2 * Real.pi * t))ᵀ := by
      have hsum : (φ₀ + 2 * Real.pi * t) + Real.pi / 2 =
          2 * Real.pi * t + (φ₀ + Real.pi / 2) := by ring
      rw [floquetMatrix_eq_conj_floquetF3, floquetMatrix_eq_conj_floquetF3, hsum, rotZ_add,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    dsimp [g]
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, hproj_u, hproj_u_inv,
      congrArg Subtype.val hg₀, hconj]

/-- In Cycle `C₂`, `floquetMatrix` is `2π`-periodic in `λ` under `λ ↦ λ + 2π` and `λ ↦ λ - 2π`. -/
theorem floquetMatrix_shift_lam (μ β φ lam : ℝ) :
    floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lam + 2 * Real.pi) =
        floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam ∧
      floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ (lam - 2 * Real.pi) =
        floquetMatrix ![0, 0, 1] (pulseAxis β φ) μ lam := by
  simp only [floquetMatrix_def, Matrix.rodrigues_add_two_pi, Matrix.rodrigues_sub_two_pi, and_self]

/-- In Cycle `C₂`, `λ ↦ λ + 2π` reflects `θ ↦ 2π - θ`, reverses `n ↦ -n`, reverses the action
variable `I(n_final) = -I(n_initial)`, and satisfies `R(-n, 2π - θ) = R(n, θ)`. -/
theorem cycleC2_holonomy (μ β φ lam : ℝ) (S : Fin 3 → ℝ) :
    let n₀ := floquetAxis φ μ (alphaBranch μ β lam)
    let n₁ := floquetAxis φ μ (alphaBranch μ β (lam + 2 * Real.pi))
    let θ₀ := thetaBranch μ β lam
    let θ₁ := thetaBranch μ β (lam + 2 * Real.pi)
    θ₁ = 2 * Real.pi - θ₀ ∧ n₁ = -n₀ ∧ n₁ ⬝ᵥ S = -(n₀ ⬝ᵥ S) ∧
      Matrix.rodrigues n₁ θ₁ = Matrix.rodrigues n₀ θ₀ := by
  refine ⟨thetaBranch_add_two_pi μ β lam, (floquetAxis_alphaBranch_shift φ μ β lam).1, ?_, ?_⟩
  · rw [(floquetAxis_alphaBranch_shift φ μ β lam).1, neg_dotProduct]
  · rw [thetaBranch_add_two_pi, (floquetAxis_alphaBranch_shift φ μ β lam).1,
      Matrix.rodrigues_neg_two_pi_sub]

/-- Cycle `C₂` interior crossing (Sec. 5.2-7): whenever `θ(μ, β, λ₀) ∈ (0, π)`, along
`t ↦ λ₀ + 2π t` (`t ∈ [0, 1]`) the endpoints lie on opposite sides of `π`, so by IVT there exists
`t* ∈ (0, 1)` where `θ(μ, β, λ₀ + 2π t*) = π` (crossing `∂B_π`). -/
theorem exists_cycleC2_theta_eq_pi_of_lt_pi {μ β lam₀ : ℝ}
    (hθ0 : thetaBranch μ β lam₀ ∈ Set.Ioo 0 Real.pi) :
    thetaBranch μ β (lam₀ + 2 * Real.pi) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, thetaBranch μ β (lam₀ + 2 * Real.pi * t) = Real.pi := by
  have hθ1 : thetaBranch μ β (lam₀ + 2 * Real.pi) ∈ Set.Ioo Real.pi (2 * Real.pi) := by
    rw [thetaBranch_add_two_pi]; exact ⟨by linarith [hθ0.2], by linarith [hθ0.1]⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ thetaBranch μ β (lam₀ + 2 * Real.pi * t))
      (Set.Icc 0 1) :=
    ((continuous_thetaBranch μ β).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hmem : Real.pi ∈ Set.Ioo (thetaBranch μ β (lam₀ + 2 * Real.pi * 0))
      (thetaBranch μ β (lam₀ + 2 * Real.pi * 1)) := by
    rw [mul_zero, add_zero, mul_one]; exact ⟨hθ0.2, hθ1.1⟩
  exact ⟨hθ1, intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont hmem⟩

/-- Cycle `C₂` interior crossing when `θ(μ, β, λ₀) ∈ (π, 2π)`: endpoints lie on opposite sides of
`π`, so by IVT there exists `t* ∈ (0, 1)` with `θ(μ, β, λ₀ + 2π t*) = π`. -/
theorem exists_cycleC2_theta_eq_pi_of_gt_pi {μ β lam₀ : ℝ}
    (hθ0 : thetaBranch μ β lam₀ ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    thetaBranch μ β (lam₀ + 2 * Real.pi) ∈ Set.Ioo 0 Real.pi ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, thetaBranch μ β (lam₀ + 2 * Real.pi * t) = Real.pi := by
  have hθ1 : thetaBranch μ β (lam₀ + 2 * Real.pi) ∈ Set.Ioo 0 Real.pi := by
    rw [thetaBranch_add_two_pi]; exact ⟨by linarith [hθ0.2], by linarith [hθ0.1]⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ thetaBranch μ β (lam₀ + 2 * Real.pi * t))
      (Set.Icc 0 1) :=
    ((continuous_thetaBranch μ β).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hmem : Real.pi ∈ Set.Ioo (thetaBranch μ β (lam₀ + 2 * Real.pi * 1))
      (thetaBranch μ β (lam₀ + 2 * Real.pi * 0)) := by
    rw [mul_zero, add_zero, mul_one]; exact ⟨hθ1.2, hθ0.1⟩
  exact ⟨hθ1, intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem⟩

/-- Cycle `C₂` boundary case (Sec. 5.2-8): when `θ(μ, β, λ₀) = π`, we have `θ₁ = π` and
`n₁ = -n₀`, so `π • n₁ = -(π • n₀)`; moreover for `μ ∈ (0, 2π)`, `β ∈ (0, π)`, `λ₀ ∈ (0, 2π)`
the interior path `t ∈ (0, 1)` avoids `θ = 0` and has `α(t) ∈ (α₀, α₀ + π)`, visiting neither
endpoint nor antipode on `(0, 1)`. -/
theorem cycleC2_antipodal_of_theta_eq_pi {μ β φ lam₀ : ℝ}
    (hμ0 : 0 < μ) (hμ2π : μ < 2 * Real.pi) (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hlam0_pos : 0 < lam₀) (hlam0_lt : lam₀ < 2 * Real.pi)
    (hθ0 : thetaBranch μ β lam₀ = Real.pi) :
    thetaBranch μ β (lam₀ + 2 * Real.pi) = Real.pi ∧
      Real.pi • floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi)) =
        -(Real.pi • floquetAxis φ μ (alphaBranch μ β lam₀)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        thetaBranch μ β (lam₀ + 2 * Real.pi * t) ∈ Set.Ioo 0 (2 * Real.pi) ∧
          floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi * t)) ≠
            floquetAxis φ μ (alphaBranch μ β lam₀) ∧
          floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi * t)) ≠
            -floquetAxis φ μ (alphaBranch μ β lam₀)) := by
  have hθ1 : thetaBranch μ β (lam₀ + 2 * Real.pi) = Real.pi := by
    rw [thetaBranch_add_two_pi, hθ0]; ring
  have hvec : Real.pi • floquetAxis φ μ (alphaBranch μ β (lam₀ + 2 * Real.pi)) =
      -(Real.pi • floquetAxis φ μ (alphaBranch μ β lam₀)) := by
    rw [(floquetAxis_alphaBranch_shift φ μ β lam₀).1, smul_neg]
  refine ⟨hθ1, hvec, fun t ht ↦ ?_⟩
  set lam := lam₀ + 2 * Real.pi * t
  have h2πt_pos : 0 < 2 * Real.pi * t := mul_pos (by positivity) ht.1
  have hlt := cos_half_theta_sq_lt_one hβ0 hβπ (not_exists_two_pi_mul_of_Ioo hμ0 hμ2π) lam
  have hθ_mem : thetaBranch μ β lam ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [thetaBranch_def]
    exact ⟨by linarith [Real.arccos_pos.mpr (by nlinarith : cosHalfTheta μ β lam < 1)],
      by linarith [Real.arccos_lt_pi.mpr (by nlinarith : -1 < cosHalfTheta μ β lam)]⟩
  have hα0_eq : alphaBranch μ β lam₀ = alphaPlus μ β lam₀ :=
    alphaBranch_eq_alphaPlus hμ0 hμ2π hβ0 hβπ hlam0_pos hlam0_lt
  have hα0_mem : alphaBranch μ β lam₀ ∈ Set.Ioo 0 Real.pi := by
    rw [hα0_eq]; exact alphaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ hlam0_pos hlam0_lt
  have hep2π : alphaBranch μ β (2 * Real.pi) = Real.pi :=
    (thetaBranch_alphaBranch_endpoints hμ0 hμ2π (β := β)).2.2.2
  have hα_lt : alphaBranch μ β lam₀ < alphaBranch μ β lam := by
    rcases lt_trichotomy lam (2 * Real.pi) with hlt2π | heq2π | hgt2π
    · rw [hα0_eq, alphaBranch_eq_alphaPlus hμ0 hμ2π hβ0 hβπ (by linarith) hlt2π]
      exact strictMonoOn_alphaPlus hμ0 hμ2π hβ0 hβπ ⟨hlam0_pos, hlam0_lt⟩
        ⟨by linarith, hlt2π⟩ (by linarith)
    · rw [heq2π, hep2π]; exact hα0_mem.2
    · have hlam_lt4π : lam < 4 * Real.pi := by nlinarith [ht.2, Real.pi_pos]
      rw [alphaBranch_eq_alphaMinus hμ0 hμ2π hβ0 hβπ hgt2π hlam_lt4π, alphaMinus_def]
      have hα_sub := alphaPlus_mem_Ioo (lam := lam - 2 * Real.pi)
        hμ0 hμ2π hβ0 hβπ (by linarith) (by linarith)
      linarith [hα0_mem.2, hα_sub.1]
  have hα_upper : alphaBranch μ β lam < alphaBranch μ β lam₀ + Real.pi := by
    have hlam_lt_shift : lam < lam₀ + 2 * Real.pi := by nlinarith [ht.2, Real.pi_pos]
    rcases lt_trichotomy lam (2 * Real.pi) with hlt2π | heq2π | hgt2π
    · rw [alphaBranch_eq_alphaPlus hμ0 hμ2π hβ0 hβπ (by linarith) hlt2π]
      linarith [hα0_mem.1, (alphaPlus_mem_Ioo hμ0 hμ2π hβ0 hβπ (by linarith) hlt2π).2]
    · rw [heq2π, hep2π]; linarith [hα0_mem.1]
    · have hlam_lt4π : lam < 4 * Real.pi := by nlinarith [ht.2, Real.pi_pos]
      rw [alphaBranch_eq_alphaMinus hμ0 hμ2π hβ0 hβπ hgt2π hlam_lt4π, alphaMinus_def, hα0_eq]
      have hmono := strictMonoOn_alphaPlus hμ0 hμ2π hβ0 hβπ
        ⟨sub_pos.mpr hgt2π, by linarith⟩ ⟨hlam0_pos, hlam0_lt⟩ (by linarith)
      dsimp only at hmono; linarith
  have hdot_eq (α₁ α₂ : ℝ) : floquetAxis φ μ α₁ ⬝ᵥ floquetAxis φ μ α₂ = Real.cos (α₁ - α₂) := by
    rw [floquetAxis_eq, floquetAxis_eq]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ]
    rw [Real.cos_sub]
    linear_combination (Real.sin α₁ * Real.sin α₂) * Real.sin_sq_add_cos_sq (φ + μ / 2)
  set δ := alphaBranch μ β lam - alphaBranch μ β lam₀
  have hδ0 : 0 < δ := sub_pos.mpr hα_lt
  have hδπ : δ < Real.pi := sub_lt_iff_lt_add'.mpr hα_upper
  refine ⟨hθ_mem, ?_, ?_⟩
  · intro heq
    have hd := congrArg (· ⬝ᵥ floquetAxis φ μ (alphaBranch μ β lam₀)) heq
    rw [hdot_eq, floquetAxis_dot_self] at hd
    have hlt1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ0
    rw [Real.cos_zero] at hlt1; linarith
  · intro heq
    have hd := congrArg (· ⬝ᵥ floquetAxis φ μ (alphaBranch μ β lam₀)) heq
    rw [hdot_eq, neg_dotProduct, floquetAxis_dot_self] at hd
    have hgt1 := Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le le_rfl hδπ
    rw [Real.cos_pi] at hgt1; linarith

/-- Pulse-field strength threshold for Cycle `C₂` (Sec. 5.2, end): for `T > 0` and `B_p_init ≥ 0`,
varying `λ = -γ_S |B_p| T` by `+2π` (when `γ_S > 0`) while keeping `B_p_final ≥ 0` is possible
if and only if `B_p_init ≥ 2π / (|γ_S| * T)`. -/
theorem pulseField_threshold_pos {γ_S B_p_init T : ℝ} (hγ : 0 < γ_S) (hT : 0 < T) :
    (∃ B_p_final ≥ 0, pulseAngle γ_S B_p_final T = pulseAngle γ_S B_p_init T + 2 * Real.pi) ↔
      2 * Real.pi / (|γ_S| * T) ≤ B_p_init := by
  have hγT : 0 < γ_S * T := mul_pos hγ hT
  rw [abs_of_pos hγ]
  constructor
  · rintro ⟨B_f, hBf, heq⟩
    rw [pulseAngle_def, pulseAngle_def] at heq
    exact (div_le_iff₀ hγT).mpr (by nlinarith)
  · intro hle
    refine ⟨B_p_init - 2 * Real.pi / (γ_S * T), sub_nonneg.mpr hle, ?_⟩
    rw [pulseAngle_def, pulseAngle_def]; field_simp [hγ.ne', hT.ne']; ring

/-- Pulse-field strength threshold for Cycle `C₂` when `γ_S < 0`: decreasing `λ` by `2π` while
keeping `B_p_final ≥ 0` is possible if and only if `B_p_init ≥ 2π / (|γ_S| * T)`. -/
theorem pulseField_threshold_neg {γ_S B_p_init T : ℝ} (hγ : γ_S < 0) (hT : 0 < T) :
    (∃ B_p_final ≥ 0, pulseAngle γ_S B_p_final T = pulseAngle γ_S B_p_init T - 2 * Real.pi) ↔
      2 * Real.pi / (|γ_S| * T) ≤ B_p_init := by
  have hγT : 0 < (-γ_S) * T := mul_pos (neg_pos.mpr hγ) hT
  rw [abs_of_neg hγ]
  constructor
  · rintro ⟨B_f, hBf, heq⟩
    rw [pulseAngle_def, pulseAngle_def] at heq
    exact (div_le_iff₀ hγT).mpr (by nlinarith)
  · intro hle
    refine ⟨B_p_init - 2 * Real.pi / ((-γ_S) * T), sub_nonneg.mpr hle, ?_⟩
    rw [pulseAngle_def, pulseAngle_def]; field_simp [hγ.ne, hT.ne']; ring

end Papers.arxiv_2610_40671
